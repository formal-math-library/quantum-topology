import Canon.CobordismLurie.LabelledSimplex.Category
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The diagram of the nerve of a group over labelled simplices

For a group `G` the simplices of its nerve of dimension `N` are the families of values at the pairs
of vertices of `⦋N⦌` that multiply along triples; such a family is its values on the spine. Read
as discrete categories they form a diagram over labelled simplices whose spine functors are
equivalences. Between any two labels the 1-morphisms are the elements of `G`, and along a
2-simplex the value of the long edge is the product of those of the short edges, the first one on
the left.

## Main definitions and results

* `CobordismLurie.MonoidNerveDiagram.diagram G O`: the diagram.
* `CobordismLurie.MonoidNerveDiagram.isEquivalence_spine`: its spine functors are equivalences.
* `CobordismLurie.MonoidNerveDiagram.valEquiv`: the objects at an edge are the elements.
* `CobordismLurie.MonoidNerveDiagram.val_long`: the long edge is the product.
-/

open CategoryTheory Opposite

namespace CobordismLurie.MonoidNerveDiagram

variable (G : Type) [Group G]

/-- The simplices of dimension `N` of the nerve of `G`: values at the pairs of vertices that
multiply along triples. -/
abbrev Simplices (N : ℕ) : Type :=
  {d : Fin (N + 1) → Fin (N + 1) → G // ∀ i j k, d i j * d j k = d i k}

variable {G}

/-- The values of a simplex on the spine. -/
def steps {N : ℕ} (d : Simplices G N) : Fin N → G := fun i => d.1 i.castSucc i.succ

/-- A simplex is a family of values on the spine. -/
theorem bijective_steps (N : ℕ) : Function.Bijective (steps (G := G) (N := N)) := by
  refine ⟨fun d d' h => ?_, fun v => ?_⟩
  · have h0 : ∀ i : Fin (N + 1), d.1 0 i = d'.1 0 i := fun i => by
      induction i using Fin.induction with
      | zero => rw [mul_eq_left.mp (d.2 0 0 0), mul_eq_left.mp (d'.2 0 0 0)]
      | succ j ih =>
        rw [← d.2 0 j.castSucc j.succ, ← d'.2 0 j.castSucc j.succ, ih]
        exact congrArg (d'.1 0 j.castSucc * ·) (congrFun h j)
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    have e := d.2 0 i j
    rw [h0 i, h0 j, ← d'.2 0 i j] at e
    exact mul_left_cancel e
  · refine ⟨⟨fun i j => (Fin.partialProd v i)⁻¹ * Fin.partialProd v j,
      fun _ _ _ => by simp only [mul_assoc, mul_inv_cancel_left]⟩, funext fun i => ?_⟩
    show (Fin.partialProd v i.castSucc)⁻¹ * Fin.partialProd v i.succ = v i
    rw [Fin.partialProd_succ, inv_mul_cancel_left]

/-- Restriction of simplices along a map of vertices. -/
def restrict {M N : ℕ} (φ : Fin (M + 1) → Fin (N + 1)) (d : Simplices G N) : Simplices G M :=
  ⟨fun i j => d.1 (φ i) (φ j), fun i j k => d.2 (φ i) (φ j) (φ k)⟩

/-- Restriction along a map of vertices, as a functor of discrete categories. -/
def restrictFunctor {M N : ℕ} (φ : Fin (M + 1) → Fin (N + 1)) :
    Discrete (Simplices G N) ⥤ Discrete (Simplices G M) :=
  Discrete.functor fun d => ⟨restrict φ d⟩

/-- Two functors of discrete categories with the same objects are equal. -/
theorem functor_ext {α β : Type} {F F' : Discrete α ⥤ Discrete β} (h : ∀ x, F.obj x = F'.obj x) :
    F = F' :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

variable (G)

/-- The diagram of discrete categories of simplices of the nerve of `G`. -/
def diagram (O : Type) : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{0, 0} where
  obj s := Cat.of (Discrete (Simplices G s.unop.len))
  map f := (restrictFunctor f.unop.1.toOrderHom).toCatHom
  map_id _ := Cat.Hom.ext (functor_ext fun _ => rfl)
  map_comp _ _ := Cat.Hom.ext (functor_ext fun _ => rfl)

/-- The spine functors of the diagram are equivalences. -/
theorem isEquivalence_spine (O : Type) (s : LabelledSimplex O) :
    (Functor.pi' fun i : Fin s.len =>
      ((diagram G O).map (s.spineEdge i).op).toFunctor).IsEquivalence := by
  refine { faithful := ⟨fun {p q} => fun {f g} _ => Subsingleton.elim
             (h := Discrete.instSubsingletonDiscreteHom p q) f g⟩,
           full := ⟨fun {p q} v => ?_⟩, essSurj := ⟨fun v => ?_⟩ }
  · have e : p = q := Discrete.ext ((bijective_steps s.len).1 (funext fun i =>
      congrArg (fun d : Simplices G 1 => d.1 0 1) (Discrete.eq_of_hom (v i))))
    exact ⟨eqToHom e, funext fun i => Subsingleton.elim
      (h := Discrete.instSubsingletonDiscreteHom _ _) _ _⟩
  · obtain ⟨d, hd⟩ := (bijective_steps s.len).2 fun i => (v i).as.1 0 1
    refine ⟨(⟨d⟩ : Discrete (Simplices G s.len)),
      ⟨Pi.isoMk fun i => Discrete.eqToIso ((bijective_steps 1).1 (funext fun k => ?_))⟩⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact congrFun hd i

variable {G} {O : Type}

/-- The objects at an edge are the elements of `G`. -/
noncomputable def valEquiv (a b : O) :
    (diagram G O).obj (op (LabelledSimplex.pair a b)) ≃ G :=
  discreteEquiv.trans ((Equiv.ofBijective _ (bijective_steps 1)).trans (Equiv.funUnique (Fin 1) G))

/-- Isomorphic objects at an edge have one element. -/
theorem valEquiv_eq_of_iso {a b : O} {f g : (diagram G O).obj (op (LabelledSimplex.pair a b))}
    (e : f ≅ g) : valEquiv a b f = valEquiv a b g :=
  congrArg (valEquiv a b) (Discrete.ext (Discrete.eq_of_hom e.hom))

/-- Along a 2-simplex the element of the long edge is the product of those of the short edges,
the first one on the left. -/
theorem val_long {a b c : O} (T : (diagram G O).obj (op (LabelledSimplex.triple a b c))) :
    valEquiv a b (((diagram G O).map (edge₀₁ a b c).op).toFunctor.obj T) *
        valEquiv b c (((diagram G O).map (edge₁₂ a b c).op).toFunctor.obj T) =
      valEquiv a c (((diagram G O).map (edge₀₂ a b c).op).toFunctor.obj T) :=
  T.as.2 0 1 2

end CobordismLurie.MonoidNerveDiagram

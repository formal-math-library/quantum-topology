import Canon.CobordismProgram.Submanifolds.Proofs.FamilySpace
import Canon.HigherCat.HomotopyClass
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Loop spaces of spaces of families

The families of generalised loops of members are the families over the product with the cube
whose values on the boundary of the cube are a base member; they form a class of families, whose
space is the iterated loop space of the space of families.  An operation which moves a member
along an interval between base members suspends loops, and a space classifying members gives a
map from the singular simplices of its loop space.

## Main definitions

* `CobordismProgram.Submanifolds.FamilyClass.loops`: the class of families of loops.
* `CobordismProgram.Submanifolds.FamilyClass.loopsHom`: its functoriality in operations.
* `CobordismProgram.Submanifolds.FamilyClass.suspendHom`: suspension of loops.
* `CobordismProgram.Submanifolds.FamilyClass.pushHomotopy`: the homotopy of two operations joined
  by an operation with values in families over the interval.
* `CobordismProgram.Submanifolds.FamilyClass.singularHom`,
  `CobordismProgram.Submanifolds.FamilyClass.singularLoopsHom`: maps from singular simplices.

## Main results

* `CobordismProgram.Submanifolds.FamilyClass.mk_pushHom_eq_of_homotopy`: operations joined by a
  family over the interval give homotopic maps of spaces.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set
open scoped unitInterval Topology.Homotopy
open Canon (TopologicalSimplex)

noncomputable section

namespace CobordismProgram.Submanifolds.FamilyClass

variable {M N : Type} (F : FamilyClass M) (G : FamilyClass N)

/-- The class of families of `q`-fold loops at the member `e`. -/
def loops (q : ℕ) (e : M) : FamilyClass ((Fin q → I) → M) where
  IsMember {P} _ v := F.IsMember (fun p : P × (Fin q → I) ↦ v p.1 p.2) ∧
    ∀ x, ∀ t ∈ Cube.boundary (Fin q), v x t = e
  comp {P Q} _ _ v hv φ :=
    ⟨F.comp hv.1 (φ.prodMap (ContinuousMap.id _)), fun x ↦ hv.2 (φ x)⟩
  glue {P ι} _ _ _ C hC hcov hv := by
    refine ⟨F.glue (fun j ↦ Prod.fst ⁻¹' C j) (fun j ↦ (hC j).preimage continuous_fst)
      (fun p ↦ hcov p.1) fun j ↦ ?_, fun x t ht ↦ ?_⟩
    · let φ : C((Prod.fst ⁻¹' C j : Set (P × (Fin q → I))), C j × (Fin q → I)) :=
        ⟨fun p ↦ (⟨p.1.1, p.2⟩, p.1.2),
          ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_snd.comp continuous_subtype_val)⟩
      exact F.comp (hv j).1 φ
    · obtain ⟨j, hj⟩ := hcov x
      exact (hv j).2 ⟨x, hj⟩ t ht

variable {F G}

/-- An operation on members which fixes the base member acts on families of loops. -/
def loopsHom (q : ℕ) {e : M} {e' : N} (f : M → N) (he : f e = e')
    (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (f ∘ v)) :
    (F.loops q e).space ⟶ (G.loops q e').space :=
  (F.loops q e).pushHom (G.loops q e') (fun γ ↦ f ∘ γ) fun _ hv ↦
    ⟨hf _ hv.1, fun x t ht ↦ (congrArg f (hv.2 x t ht)).trans he⟩

/-- The suspension of a loop of members along an operation: the new cube coordinate is the
first. -/
def suspend {q : ℕ} (s : I → M → N) (γ : (Fin q → I) → M) : (Fin (q + 1) → I) → N :=
  fun y ↦ s (y 0) (γ fun i ↦ y i.succ)

/-- An operation which moves members along an interval with ends at the base member suspends
families of loops. -/
def suspendHom (q : ℕ) {e : M} {e' : N} (s : I → M → N)
    (hs : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v →
      G.IsMember fun p : P × I ↦ s p.2 (v p.1))
    (h₀ : ∀ m, s 0 m = e') (h₁ : ∀ m, s 1 m = e') (he : ∀ t, s t e = e') :
    (F.loops q e).space ⟶ (G.loops (q + 1) e').space :=
  (F.loops q e).pushHom (G.loops (q + 1) e') (suspend s) fun {P} _ v hv ↦ by
    refine ⟨?_, fun x y hy ↦ ?_⟩
    · let φ : C(P × (Fin (q + 1) → I), (P × (Fin q → I)) × I) :=
        ⟨fun p ↦ ((p.1, fun i ↦ p.2 i.succ), p.2 0), by fun_prop⟩
      exact G.comp (hs _ hv.1) φ
    · obtain ⟨i, hi⟩ := hy
      show s (y 0) (v x fun i ↦ y i.succ) = e'
      induction i using Fin.cases with
      | zero =>
        rcases hi with h | h <;> rw [h]
        exacts [h₀ _, h₁ _]
      | succ j =>
        rw [hv.2 x _ ⟨j, hi⟩]
        exact he _

/-- The parameter of a constant simplex of the interval. -/
theorem intervalPoint_simplexMap_const (j : Fin 2) (L : SimplexCategoryᵒᵖ)
    (s : TopologicalSimplex L.unop.len) :
    intervalPoint (simplexMap (SSet.stdSimplex.const 1 j L : (Δ[1] : SSet.{0}).obj L) s) =
      if j = 0 then 0 else 1 := by
  have hconst : ∀ k, (SSet.stdSimplex.objEquiv (SSet.stdSimplex.const 1 j L :
      (Δ[1] : SSet.{0}).obj L)).toOrderHom k = j := fun k ↦ rfl
  refine Subtype.ext ?_
  fin_cases j
  · exact map_apply_eq_zero _ s (j := (1 : Fin 2)) fun k hk ↦
      absurd ((hconst k).symm.trans hk) zero_ne_one
  · have h := (simplexMap (SSet.stdSimplex.const 1 1 L : (Δ[1] : SSet.{0}).obj L) s).2.2
    rw [Fin.sum_univ_two, show (simplexMap (SSet.stdSimplex.const 1 1 L :
      (Δ[1] : SSet.{0}).obj L) s).1 0 = 0 from map_apply_eq_zero _ s (j := (0 : Fin 2))
        (fun k hk ↦ absurd ((hconst k).symm.trans hk) one_ne_zero), zero_add] at h
    exact h

/-- The homotopy of maps of spaces given by an operation with values in families over the
interval which joins two operations. -/
def pushHomotopy {f g : M → N}
    (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (f ∘ v))
    (hg : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (g ∘ v))
    (W : M → I → N)
    (hW : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v →
      G.IsMember fun p : P × I ↦ W (v p.1) p.2)
    (hW₀ : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → ∀ x, W (v x) 0 = f (v x))
    (hW₁ : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → ∀ x, W (v x) 1 = g (v x)) :
    SSet.Homotopy (F.pushHom G f hf) (F.pushHom G g hg) where
  h :=
    { app := fun L ↦ ↾fun z ↦ ⟨fun s ↦ W (z.1.1 s) (intervalPoint (simplexMap z.2 s)),
        G.comp (hW _ z.1.2) ((ContinuousMap.id _).prodMk (intervalPoint.comp (simplexMap z.2)))⟩
      naturality := fun L L' α ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| funext
        fun s ↦ congrArg (W (z.1.1 (TopologicalSimplex.map α.unop s)))
          (congrArg intervalPoint (simplexMap_map α z.2 s)) }
  h₀ := by
    ext L v
    refine Subtype.ext (funext fun s ↦ ?_)
    exact (congrArg (W (v.1 s)) (intervalPoint_simplexMap_const 0 L s)).trans (hW₀ _ v.2 s)
  h₁ := by
    ext L v
    refine Subtype.ext (funext fun s ↦ ?_)
    exact (congrArg (W (v.1 s)) (intervalPoint_simplexMap_const 1 L s)).trans (hW₁ _ v.2 s)
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- Two operations on members joined by an operation with values in families over the interval
give maps of spaces with the same homotopy class. -/
theorem mk_pushHom_eq_of_homotopy {f g : M → N}
    (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (f ∘ v))
    (hg : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (g ∘ v))
    (W : M → I → N)
    (hW : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v →
      G.IsMember fun p : P × I ↦ W (v p.1) p.2)
    (hW₀ : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → ∀ x, W (v x) 0 = f (v x))
    (hW₁ : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → ∀ x, W (v x) 1 = g (v x)) :
    HigherCat.HomotopyClass.mk (F.pushHom G f hf) =
      HigherCat.HomotopyClass.mk (F.pushHom G g hg) :=
  Quot.sound ⟨pushHomotopy hf hg W hW hW₀ hW₁⟩

variable (F) {T : Type} [TopologicalSpace T]

/-- A space classifying members maps by its singular simplices to the space of families. -/
def singularHom (h : T → M)
    (hh : ∀ {P : Type} [TopologicalSpace P] (f : C(P, T)), F.IsMember (h ∘ f)) :
    TopCat.toSSet.obj (TopCat.of T) ⟶ F.space where
  app L := ↾fun x ↦ ⟨h ∘ (TopCat.of T).toSSetObjEquiv L x, hh _⟩
  naturality _ _ _ := rfl

/-- A space classifying members maps by the singular simplices of its loop space to the space of
families of loops. -/
def singularLoopsHom (q : ℕ) {e : M} {t₀ : T} (h : T → M) (he : h t₀ = e)
    (hh : ∀ {P : Type} [TopologicalSpace P] (f : C(P, T)), F.IsMember (h ∘ f)) :
    TopCat.toSSet.obj (TopCat.of (Ω^ (Fin q) T t₀)) ⟶ (F.loops q e).space :=
  (F.loops q e).singularHom (fun γ ↦ h ∘ γ) fun {P} _ f ↦
    ⟨hh ⟨fun p : P × (Fin q → I) ↦ f p.1 p.2, (f.continuous.comp continuous_fst).eval
      continuous_snd⟩,
      fun x t ht ↦ (congrArg h ((f x).2 t ht)).trans he⟩

end CobordismProgram.Submanifolds.FamilyClass

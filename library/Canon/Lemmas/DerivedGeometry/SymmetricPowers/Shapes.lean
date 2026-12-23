import Canon.Lemmas.InfinityCat.SectionKan.FinPtdCombinatorics
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The diagram of tensor powers with units

The active objects over `{*, 1}` are the finite sets with injections.  For a set `ι` and a
commutative ring `k` they index the tensor powers of `k ⊕ kι`, with basis the partial words in `ι`,
and the products of the letters give a cocone to the polynomials in `ι`.

## Main definitions

* `DerivedGeometry.SymmetricPowers.tensorDiagram`, `DerivedGeometry.SymmetricPowers.tensorCocone`
-/

universe u

open CategoryTheory InfinityCat

noncomputable section

namespace DerivedGeometry.SymmetricPowers

/-- Finite sets and injections, as the active objects over `{*, 1}`. -/
abbrev Shapes : Type (u + 1) :=
  ActiveParts.Active FinPtd.semiInert.{u + 1} FinPtd.active.{u + 1} (FinPtd.of.{u + 1} 1)

/-- The number of points of a shape. -/
abbrev size (a : Shapes.{u}) : ℕ := a.obj.left.obj.card

/-- The shape with `n` points. -/
def shape (n : ℕ) : Shapes.{u} :=
  ⟨ActiveParts.Below.mk (a := FinPtd.of.{u + 1} n) fun _ => some (0 : Fin 1), fun _ => nofun⟩

theorem hom_eq_some_zero (a : Shapes.{u}) (i : Fin (size a)) :
    a.obj.hom i = some (0 : Fin 1) := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (a.property i)
  exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) j 0))

/-- A shape is that of its number of points. -/
theorem shape_size (a : Shapes.{u}) : shape.{u} (size a) = a := by
  have h := hom_eq_some_zero a
  obtain ⟨⟨⟨l⟩, ⟨⟨⟩⟩, f⟩, hf⟩ := a
  obtain rfl : f = fun _ => some (0 : Fin 1) := funext h
  rfl

variable {a b c : Shapes.{u}}

/-- The injection of an arrow of shapes. -/
def emb (g : a ⟶ b) : Fin (size a) ↪ Fin (size b) where
  toFun i := (g.hom.left.hom i).get (Option.ne_none_iff_isSome.1 (FinPtd.hom_ne_none g i))
  inj' i j h := g.hom.left.property i j (Option.get_inj.1 h) (FinPtd.hom_ne_none g i)

theorem hom_eq_some_emb (g : a ⟶ b) (i : Fin (size a)) : g.hom.left.hom i = some (emb g i) :=
  (Option.some_get _).symm

/-- An arrow of shapes is determined by its injection. -/
theorem hom_ext_emb {g g' : a ⟶ b} (h : ∀ i, emb g i = emb g' i) : g = g' :=
  ObjectProperty.hom_ext _ (ActiveParts.Below.hom_ext (funext fun i => by
    rw [hom_eq_some_emb, hom_eq_some_emb, h]))

/-- The arrow of an injection. -/
def homOfEmb (e : Fin (size a) ↪ Fin (size b)) : a ⟶ b :=
  ObjectProperty.homMk (ActiveParts.Below.homMk (fun i => some (e i))
    (fun _ _ h _ => e.injective (Option.some.inj h))
    (funext fun i => (hom_eq_some_zero b (e i)).trans (hom_eq_some_zero a i).symm))

theorem emb_homOfEmb (e : Fin (size a) ↪ Fin (size b)) (i : Fin (size a)) :
    emb (homOfEmb e) i = e i :=
  rfl

theorem emb_id (a : Shapes.{u}) (i : Fin (size a)) : emb (𝟙 a) i = i :=
  rfl

theorem emb_comp (g : a ⟶ b) (g' : b ⟶ c) (i : Fin (size a)) :
    emb (g ≫ g') i = emb g' (emb g i) := by
  refine Option.some_injective _ ((hom_eq_some_emb (g ≫ g') i).symm.trans ?_)
  change (g.hom.left.hom i).bind g'.hom.left.hom = _
  rw [hom_eq_some_emb g i]
  exact hom_eq_some_emb g' _

variable {ι : Type u} {n m l : ℕ}

/-- A partial word moved along an injection. -/
def push (e : Fin n ↪ Fin m) (v : Fin n → Option ι) : Fin m → Option ι :=
  Function.extend e v fun _ => none

theorem push_apply (e : Fin n ↪ Fin m) (v : Fin n → Option ι) (i : Fin n) :
    push e v (e i) = v i :=
  e.injective.extend_apply v _ i

theorem push_eq_none (e : Fin n ↪ Fin m) (v : Fin n → Option ι) {j : Fin m}
    (h : j ∉ Set.range e) : push e v j = none :=
  Function.extend_apply' v (fun _ => none) j fun ⟨i, hi⟩ => h ⟨i, hi⟩

theorem push_eq_self (e : Fin n ↪ Fin n) (he : ∀ i, e i = i) (v : Fin n → Option ι) :
    push e v = v :=
  funext fun i => ((congrArg (push e v) (he i).symm).trans (push_apply e v i))

theorem push_trans (e : Fin n ↪ Fin m) (e' : Fin m ↪ Fin l) (v : Fin n → Option ι) :
    push (e.trans e') v = push e' (push e v) := by
  funext j
  by_cases h : j ∈ Set.range e'
  · obtain ⟨i, rfl⟩ := h
    rw [push_apply]
    by_cases h' : i ∈ Set.range e
    · obtain ⟨x, rfl⟩ := h'
      rw [push_apply]
      exact push_apply (e.trans e') v x
    · rw [push_eq_none _ _ h', push_eq_none]
      rintro ⟨x, hx⟩
      exact h' ⟨x, e'.injective hx⟩
  · rw [push_eq_none _ _ h, push_eq_none]
    rintro ⟨x, rfl⟩
    exact h ⟨e x, rfl⟩

variable (k : Type u) [CommRing k] (ι)

/-- The tensor powers of `k ⊕ kι`, on the partial words. -/
def tensorDiagram : Shapes.{u} ⥤ ModuleCat.{u} k where
  obj a := ModuleCat.of k ((Fin (size a) → Option ι) →₀ k)
  map g := ModuleCat.ofHom (Finsupp.lmapDomain k k (push (emb g)))
  map_id a := ModuleCat.hom_ext (Finsupp.lhom_ext fun v t => by
    simp [push_eq_self _ (emb_id a) v])
  map_comp {a b c} g g' := ModuleCat.hom_ext (Finsupp.lhom_ext fun v t => by
    have e : emb (g ≫ g') = (emb g).trans (emb g') :=
      Function.Embedding.ext fun i => emb_comp g g' i
    simp [e, push_trans])

variable {ι} in
/-- The exponent of the product of a partial word. -/
def content (v : Fin n → Option ι) : ι →₀ ℕ :=
  ∑ i, (v i).elim 0 fun x => Finsupp.single x 1

variable {ι} in
/-- Moving a partial word keeps its content. -/
theorem content_push (e : Fin n ↪ Fin m) (v : Fin n → Option ι) :
    content (push e v) = content v := by
  refine ((Finset.sum_map Finset.univ e fun j => (push e v j).elim 0 fun x =>
    Finsupp.single x 1).symm.trans (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_)).symm
      |>.trans (Finset.sum_congr rfl fun i _ => by rw [push_apply])
  rw [push_eq_none]
  · rfl
  · rintro ⟨i, rfl⟩
    exact hj (Finset.mem_map_of_mem e (Finset.mem_univ i))

/-- The products of the letters, as a cocone. -/
def tensorCocone :
    tensorDiagram ι k ⟶ (Functor.const _).obj (ModuleCat.of k (MvPolynomial ι k)) where
  app a := ModuleCat.ofHom (Finsupp.linearCombination k fun v : Fin (size a) → Option ι =>
    MvPolynomial.monomial (content v) (1 : k))
  naturality a b g := ModuleCat.hom_ext (Finsupp.lhom_ext fun v t => by
    simp [tensorDiagram, content_push])

end DerivedGeometry.SymmetricPowers

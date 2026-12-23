/-
Locally finite abelian categories through filtrations of their objects.
-/
import Canon.Lemmas.TensorCat.JordanHolderSeries
import Canon.Lemmas.TensorCat.KrullSchmidt
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Locally finite abelian categories

`TensorCat.IsLocallyFinite k C` speaks of objects that are built from zero in finitely many steps.
Here the notion is compared with its usual form (Etingof–Gelaki–Nikshych–Ostrik, Definitions 1.8.1
and 1.5.3), in which an object of finite length has a filtration by subobjects with simple
quotients, and the theorems that hold in every such category are proved in that form.

## Main results

* `Checks.LocallyFiniteCategory.isLocallyFinite_iff`: a linear abelian category is locally finite
  exactly when its spaces of morphisms are finite dimensional and each object has a filtration
  `0 = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ = X` by subobjects with simple quotients.
* `Checks.LocallyFiniteCategory.exists_equiv_quotients`, the Jordan–Hölder theorem: the quotients
  of two such filtrations agree up to order and isomorphism.
* `Checks.LocallyFiniteCategory.exists_sum_indecomposable`, the Krull–Schmidt theorem.
* `Checks.LocallyFiniteCategory.hom_simple`: over an algebraically closed field, the morphisms
  between simple objects are zero if these are not isomorphic, and the endomorphisms of a simple
  object are the scalars (Proposition 1.8.4).
-/

namespace Checks.LocallyFiniteCategory

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v u

variable {C : Type u} [Category.{v} C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A filtration `0 = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ = X` of an object of an abelian category by subobjects
whose successive quotients are simple. -/
structure IsSimpleFiltration [Abelian C] {X : C} {n : ℕ} (F : Fin (n + 1) → Subobject X) :
    Prop where
  /-- The filtration starts with the zero subobject. -/
  zero : F 0 = ⊥
  /-- The filtration ends with the whole object. -/
  last : F (Fin.last n) = ⊤
  /-- Each term is contained in the next one. -/
  le (i : Fin n) : F i.castSucc ≤ F i.succ
  /-- The successive quotients are simple. -/
  simple (i : Fin n) : Simple (cokernel (Subobject.ofLE _ _ (le i)))

/-- The Jordan–Hölder series of the library that a filtration with simple quotients is. -/
def IsSimpleFiltration.series [Abelian C] {X : C} {n : ℕ} {F : Fin (n + 1) → Subobject X}
    (hF : IsSimpleFiltration F) : JordanHolderSeries X where
  length := n
  sub := F
  sub_zero := hF.zero
  sub_last := hF.last
  le_succ := hF.le
  simple_cokernel := hF.simple

/-- A linear abelian category is locally finite exactly when (i) its spaces of morphisms are
finite dimensional and (ii) each of its objects has a finite filtration by subobjects with simple
quotients. -/
theorem isLocallyFinite_iff (k : Type w) [Field k] [Abelian C] [Linear k C] :
    IsLocallyFinite k C ↔
      (∀ X Y : C, FiniteDimensional k (X ⟶ Y)) ∧
        ∀ X : C, ∃ (n : ℕ) (F : Fin (n + 1) → Subobject X), IsSimpleFiltration F := by
  refine ⟨fun h => ⟨h.finite_hom, fun X => ?_⟩, fun h => ⟨⟨inferInstance, rfl⟩, h.1, fun X => ?_⟩⟩
  · obtain ⟨s⟩ := (nonempty_jordanHolderSeries_iff_hasFiniteLength X).2 (h.hasFiniteLength X)
    exact ⟨s.length, s.sub, s.sub_zero, s.sub_last, s.le_succ, s.simple_cokernel⟩
  · obtain ⟨n, F, hF⟩ := h.2 X
    exact hF.series.hasFiniteLength

/-- **The Jordan–Hölder theorem** for filtrations: two filtrations of one object with simple
quotients have the same quotients, up to order and isomorphism. -/
theorem exists_equiv_quotients [Abelian C] {X : C} {m n : ℕ} {F : Fin (m + 1) → Subobject X}
    {G : Fin (n + 1) → Subobject X} (hF : IsSimpleFiltration F) (hG : IsSimpleFiltration G) :
    ∃ e : Fin m ≃ Fin n, ∀ i, Nonempty (cokernel (Subobject.ofLE _ _ (hF.le i)) ≅
      cokernel (Subobject.ofLE _ _ (hG.le (e i)))) := by
  classical
  let f : Fin m → Quotient (isIsomorphicSetoid C) := fun i =>
    ⟦cokernel (Subobject.ofLE _ _ (hF.le i))⟧
  let g : Fin n → Quotient (isIsomorphicSetoid C) := fun i =>
    ⟦cokernel (Subobject.ofLE _ _ (hG.le i))⟧
  have key (c : Quotient (isIsomorphicSetoid C)) :
      Fintype.card {i // f i = c} = Fintype.card {j // g j = c} := by
    have := hF.series.sum_eq
      (fun S : C => if (⟦S⟧ : Quotient (isIsomorphicSetoid C)) = c then 1 else 0)
      (fun S T _ _ e => by rw [Quotient.sound (s := isIsomorphicSetoid C) e]) hG.series
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    exact this
  refine ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (key c), fun i => ?_⟩
  exact Quotient.exact (s := isIsomorphicSetoid C)
    (Equiv.ofFiberEquiv_map (fun c => Fintype.equivOfCardEq (key c)) i).symm

/-- **The Krull–Schmidt theorem** in a locally finite category: each object is a direct sum of
finitely many indecomposable objects, and the summands are unique up to order and isomorphism. -/
theorem exists_sum_indecomposable (k : Type w) [Field k] [Abelian C] [Linear k C]
    [h : IsLocallyFinite k C] (X : C) :
    (∃ (n : ℕ) (S : Fin n → C), (∀ i, Indecomposable (S i)) ∧ Nonempty (X ≅ ⨁ S)) ∧
      ∀ (m n : ℕ) (S : Fin m → C) (T : Fin n → C), (∀ i, Indecomposable (S i)) →
        (∀ j, Indecomposable (T j)) → Nonempty (X ≅ ⨁ S) → Nonempty (X ≅ ⨁ T) →
          ∃ e : Fin m ≃ Fin n, ∀ i, Nonempty (S i ≅ T (e i)) := by
  obtain ⟨N, hN⟩ := (hasFiniteLength_iff_exists_compositionValue (fun _ : C => (1 : ℕ)) X).1
    (h.hasFiniteLength X)
  constructor
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_indecomposable_of_length N hN
    exact ⟨n, S, hS, ⟨e ≪≫ biproduct.uniqueUpToIso S hb⟩⟩
  · rintro m n S T hS hT ⟨eS⟩ ⟨eT⟩
    exact exists_equiv_of_bicone_indecomposable_of_length hN (biproduct.bicone S)
      (biproduct.bicone T) (biproduct.isBilimit S) (biproduct.isBilimit T) eS eT hS hT

/-- Over an algebraically closed field, there is no morphism except zero between two simple objects
of a locally finite category that are not isomorphic, and each endomorphism of a simple object is a
scalar. -/
theorem hom_simple (k : Type w) [Field k] [IsAlgClosed k] [Abelian C] [Linear k C]
    [h : IsLocallyFinite k C] {X Y : C} (hX : Simple X) (hY : Simple Y) :
    (IsEmpty (X ≅ Y) → ∀ f : X ⟶ Y, f = 0) ∧ ∀ f : X ⟶ X, ∃! a : k, f = a • 𝟙 X := by
  refine ⟨fun hXY f => ?_, fun f => ?_⟩
  · by_contra hf
    have := isIso_of_hom_simple hf
    exact hXY.false (asIso f)
  · have := h.finite_hom X X
    obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id k f
    refine ⟨a, ha.symm, fun b hb => ?_⟩
    have hab : (b - a) • 𝟙 X = 0 := by rw [sub_smul, ← hb, ha, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 hab).resolve_right (id_nonzero X))

end Checks.LocallyFiniteCategory

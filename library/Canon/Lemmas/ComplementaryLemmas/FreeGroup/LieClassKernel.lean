import Canon.Lemmas.GroupTheory.LieClass
import Canon.Lemmas.GroupTheory.LowerCentralFreeLie

/-!
# The kernel of the class in the free Lie algebra

Over a field of characteristic zero, an element of the term `F_{k+1}` of the lower central series
of a free group has class zero in the part of degree `k + 1` of the free Lie algebra exactly when
it lies in `F_{k+2}`: the map from `F_{k+1} / F_{k+2}` is one-to-one.

## Main result

* `ComplementaryLemmas.LieClassKernel.lieClass_eq_zero_iff`.
-/

namespace ComplementaryLemmas.LieClassKernel

open FreeLieAlgebra FreeGroup

variable {K : Type*} [Field K] {X : Type*}

variable (K X) in
/-- The change of coefficients from the integers on noncommutative polynomials. -/
noncomputable def polyOfInt : FreeAlgebra ℤ X →ₐ[ℤ] FreeAlgebra K X :=
  FreeAlgebra.lift ℤ (FreeAlgebra.ι K)

/-- In characteristic zero a noncommutative polynomial with integral coefficients is determined by
its image over the field. -/
theorem polyOfInt_injective [CharZero K] : Function.Injective (polyOfInt K X) := by
  let A := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := X)
  let B := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := X)
  let c := MonoidAlgebra.mapRingHom (FreeMonoid X) (Int.castRingHom K)
  have h : (B : FreeAlgebra K X →+* _).toIntAlgHom.comp (polyOfInt K X) =
      c.toIntAlgHom.comp A.toAlgHom := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    change B (FreeAlgebra.lift ℤ (FreeAlgebra.ι K) (FreeAlgebra.ι ℤ x)) =
      c (FreeAlgebra.lift ℤ _ (FreeAlgebra.ι ℤ x))
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact (FreeAlgebra.lift_ι_apply _ x).trans
      ((MonoidAlgebra.map_single _ _ _).trans (by simp)).symm
  have hc : Function.Injective (c ∘ A) :=
    (MonoidAlgebra.map_injective _ Int.cast_injective).comp A.injective
  exact fun p q e => hc ((DFunLike.congr_fun h p).symm.trans
    ((congrArg B e).trans (DFunLike.congr_fun h q)))

/-- An element of the term `k` of the lower central series leads, over the integers and over the
field, with Lie elements that have the same noncommutative polynomial. -/
theorem exists_leadsIn (k : ℕ) {g : FreeGroup X}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    ∃ (a : FreeLieAlgebra ℤ X) (b : FreeLieAlgebra K X), LeadsIn ℤ X (k + 1) g a ∧
      LeadsIn K X (k + 1) g b ∧
      toFreeAlgebra K X b = polyOfInt K X (toFreeAlgebra ℤ X a) := by
  have h1 (g : FreeGroup X) : ∃ (a : FreeLieAlgebra ℤ X) (b : FreeLieAlgebra K X),
      LeadsIn ℤ X 1 g a ∧ LeadsIn K X 1 g b ∧
        toFreeAlgebra K X b = polyOfInt K X (toFreeAlgebra ℤ X a) := by
    induction g using FreeGroup.induction_on with
    | C1 => exact ⟨0, 0, leadsIn_one 1, leadsIn_one 1, by simp⟩
    | of x => exact ⟨_, _, leadsIn_of x, leadsIn_of x, by simp [toFreeAlgebra_of, polyOfInt]⟩
    | inv_of x ih =>
      obtain ⟨a, b, ha, hb, h⟩ := ih
      exact ⟨_, _, ha.inv Nat.one_pos, hb.inv Nat.one_pos, by simp [h]⟩
    | mul g g' ih ih' =>
      obtain ⟨a, b, ha, hb, h⟩ := ih
      obtain ⟨a', b', ha', hb', h'⟩ := ih'
      exact ⟨_, _, ha.mul Nat.one_pos ha', hb.mul Nat.one_pos hb', by simp [h, h']⟩
  induction k generalizing g with
  | zero => exact h1 g
  | succ k ih =>
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, hp, q, -, rfl⟩ := hx
      obtain ⟨a, b, ha, hb, h⟩ := ih hp
      obtain ⟨a', b', ha', hb', h'⟩ := h1 q
      exact ⟨_, _, ha.commutator ha', hb.commutator hb', by
        rw [toFreeAlgebra_lie, toFreeAlgebra_lie, h, h', map_sub, _root_.map_mul, _root_.map_mul]⟩
    | one => exact ⟨0, 0, leadsIn_one _, leadsIn_one _, by simp⟩
    | mul x y _ _ ih ih' =>
      obtain ⟨a, b, ha, hb, h⟩ := ih
      obtain ⟨a', b', ha', hb', h'⟩ := ih'
      exact ⟨_, _, ha.mul (Nat.succ_pos _) ha', hb.mul (Nat.succ_pos _) hb', by simp [h, h']⟩
    | inv x _ ih =>
      obtain ⟨a, b, ha, hb, h⟩ := ih
      exact ⟨_, _, ha.inv (Nat.succ_pos _), hb.inv (Nat.succ_pos _), by simp [h]⟩

/-- An element of the term `k` of the lower central series of a free group has class zero in
degree `k + 1` exactly when it lies in the term `k + 1`. -/
theorem lieClass_eq_zero_iff [CharZero K] (k : ℕ) {g : FreeGroup X}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    lieClass K (k + 1) g = 0 ↔ g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1) := by
  refine ⟨fun h0 => ?_, fun h => (leadsIn_zero_of_mem_lowerCentralSeries_succ h).lieClass_eq⟩
  obtain ⟨a, b, ha, hb, h⟩ := exists_leadsIn (K := K) k hg
  have ha0 : a = 0 := eq_of_toFreeAlgebra_eq_of_charZero ha.2.1 (Submodule.zero_mem _)
    (polyOfInt_injective (K := K) (by rw [← h, ← hb.lieClass_eq, h0, map_zero, map_zero, map_zero]))
  have hker : (⟨g, hg⟩ : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) ∈
      (leadingLie X k).ker :=
    Multiplicative.toAdd.injective (Subtype.ext ((leadingLie_eq ha).trans ha0))
  rwa [leadingLie_ker] at hker

end ComplementaryLemmas.LieClassKernel

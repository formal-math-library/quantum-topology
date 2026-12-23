import Canon.Braid.UniversalVassiliev
import Canon.Lemmas.Braid.Magnus.Universal

/-!
# Universal Vassiliev invariants of pure braids: the filtration and the factorization

For a universal Vassiliev invariant `Z` of pure braids, with coefficients in a commutative ring,
the linear extension of `Z` maps the `n`-th power of the augmentation ideal of the group algebra
into the series without terms of degree less than `n`, and its term of degree `n` there is that
of the Magnus expansion. It follows that `Z` detects the powers of the augmentation ideal, that
every series of chord diagrams is a value of the linear extension of `Z` up to terms of high
degree, that every Vassiliev invariant of pure braids factors through `Z`, and that `Z` is
injective when the ring of coefficients has characteristic zero.
-/

open MonoidAlgebra GroupAlgebra ChordDiagram GradedCompletion

namespace Braid

namespace IsUniversalVassiliev

variable {k : Type*} [CommRing k] {m : ℕ}
  {Z : ↥(PureBraidGroup m) → GradedCompletion (HorizontalAlgebra.gradedPart k m)}

/-- The linear extension of a universal Vassiliev invariant maps the `n`-th power of the
augmentation ideal into the series without terms of degree less than `n`. -/
theorem lin_mem_degreeGE (hZ : IsUniversalVassiliev Z) {n : ℕ}
    {x : MonoidAlgebra k ↥(PureBraidGroup m)} (hx : x ∈ augPow k ↥(PureBraidGroup m) n) :
    lin k Z x ∈ degreeGE (HorizontalAlgebra.gradedPart k m) n := by
  rw [← span_singular_eq_augPow k m n] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, hsn, hys⟩ := hy
    obtain ⟨x', hx', hlow, -⟩ := hZ s hs
    obtain rfl : x' = y :=
      MonoidAlgebra.mapDomain_injective Subtype.val_injective (hx'.trans hys.symm)
    exact mem_degreeGE.2 fun d hd => hlow d (hsn ▸ hd)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy

/-- On the `n`-th power of the augmentation ideal, the term of degree `n` of a universal
Vassiliev invariant is that of the Magnus expansion. -/
theorem component_lin_eq_leading (hZ : IsUniversalVassiliev Z) {n : ℕ}
    {x : MonoidAlgebra k ↥(PureBraidGroup m)} (hx : x ∈ augPow k ↥(PureBraidGroup m) n) :
    component (HorizontalAlgebra.gradedPart k m) n (lin k Z x) = leading k m n x := by
  rw [← span_singular_eq_augPow k m n] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, hsn, hys⟩ := hy
    obtain ⟨x', hx', -, hlead⟩ := hZ s hs
    obtain rfl : x' = y :=
      MonoidAlgebra.mapDomain_injective Subtype.val_injective (hx'.trans hys.symm)
    subst hsn
    rw [lin_apply, hlead, leading_eq_chordDiagram hs hys]
  | zero => rw [map_zero, map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz]
  | smul a y _ hy => rw [map_smul, map_smul, map_smul, hy]

/-- A universal Vassiliev invariant detects the powers of the augmentation ideal: an element of
the group algebra whose value has no terms of degree less than `n` lies in the `n`-th power. -/
theorem mem_augPow_of_lin_mem_degreeGE (hZ : IsUniversalVassiliev Z) {n : ℕ}
    {x : MonoidAlgebra k ↥(PureBraidGroup m)}
    (hx : lin k Z x ∈ degreeGE (HorizontalAlgebra.gradedPart k m) n) :
    x ∈ augPow k ↥(PureBraidGroup m) n := by
  induction n with
  | zero => exact Submodule.mem_top
  | succ n ih =>
    have hxn := ih (degreeGE_antitone _ (Nat.le_succ n) hx)
    refine mem_augPow_succ_of_leading_eq_zero hxn ?_
    rw [← hZ.component_lin_eq_leading hxn]
    exact mem_degreeGE.1 hx n (Nat.lt_succ_self n)

/-- Every series of chord diagrams is, up to terms of degree at least `n`, a value of the linear
extension of a universal Vassiliev invariant. -/
theorem exists_lin_sub_mem_degreeGE (hZ : IsUniversalVassiliev Z)
    (y : GradedCompletion (HorizontalAlgebra.gradedPart k m)) (n : ℕ) :
    ∃ x : MonoidAlgebra k ↥(PureBraidGroup m),
      lin k Z x - y ∈ degreeGE (HorizontalAlgebra.gradedPart k m) n := by
  induction n with
  | zero => exact ⟨0, by rw [degreeGE_zero]; exact Submodule.mem_top⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨x', hx', hlead⟩ := exists_leading_eq (k := k)
      (component_mem (𝒜 := HorizontalAlgebra.gradedPart k m) n (lin k Z x - y))
    refine ⟨x - x', mem_degreeGE.2 fun d hd => ?_⟩
    have h1 : lin k Z (x - x') - y = (lin k Z x - y) - lin k Z x' := by
      rw [map_sub]
      abel
    rw [h1, map_sub]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hlt | rfl
    · rw [mem_degreeGE.1 hx d hlt, mem_degreeGE.1 (hZ.lin_mem_degreeGE hx') d hlt, sub_zero]
    · rw [hZ.component_lin_eq_leading hx', hlead, sub_self]

/-- Every Vassiliev invariant of pure braids of order at most `n`, with values in a module over
the ring of coefficients, is the composite of a universal Vassiliev invariant with a linear map
that vanishes on the series without terms of degree at most `n`. -/
theorem exists_linearMap_of_isVassilievOn (hZ : IsUniversalVassiliev Z)
    {V : Type*} [AddCommGroup V] [Module k V] {n : ℕ} {v : BraidGroup m → V}
    (hv : IsVassilievOn (1 : Equiv.Perm (Fin m)) n v) :
    ∃ w : ↥(GradedCompletion (HorizontalAlgebra.gradedPart k m)) →ₗ[k] V,
      (∀ y ∈ degreeGE (HorizontalAlgebra.gradedPart k m) (n + 1), w y = 0) ∧
        ∀ β : ↥(PureBraidGroup m), v β = w (Z β) := by
  let Φ : MonoidAlgebra k ↥(PureBraidGroup m) →ₗ[k]
      (↥(GradedCompletion (HorizontalAlgebra.gradedPart k m)) ⧸
        degreeGE (HorizontalAlgebra.gradedPart k m) (n + 1)) :=
    (degreeGE (HorizontalAlgebra.gradedPart k m) (n + 1)).mkQ ∘ₗ lin k Z
  let g : MonoidAlgebra k ↥(PureBraidGroup m) →ₗ[k] V :=
    lin k (fun p : ↥(PureBraidGroup m) => v p)
  have hker : LinearMap.ker Φ ≤ LinearMap.ker g := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    exact lin_eq_zero_of_isVassilievOn k m hv (hZ.mem_augPow_of_lin_mem_degreeGE hx)
  have hsurj : Function.Surjective Φ := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨x, hx⟩ := hZ.exists_lin_sub_mem_degreeGE y (n + 1)
    exact ⟨x, (Submodule.Quotient.eq _).2 hx⟩
  let w' := ((LinearMap.ker Φ).liftQ g hker) ∘ₗ
    (Φ.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hw' : ∀ x, w' (Φ x) = g x := by
    intro x
    have h1 : (Φ.quotKerEquivOfSurjective hsurj).symm (Φ x) = (LinearMap.ker Φ).mkQ x := by
      rw [LinearEquiv.symm_apply_eq]
      exact (LinearMap.quotKerEquivOfSurjective_apply_mk Φ hsurj x).symm
    change ((LinearMap.ker Φ).liftQ g hker) ((Φ.quotKerEquivOfSurjective hsurj).symm (Φ x)) = g x
    rw [h1]
    rfl
  refine ⟨w' ∘ₗ (degreeGE (HorizontalAlgebra.gradedPart k m) (n + 1)).mkQ, ?_, ?_⟩
  · intro y hy
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hy,
      map_zero]
  · intro β
    have h3 := hw' (single β 1)
    have h4 : Φ (single β 1) =
        (degreeGE (HorizontalAlgebra.gradedPart k m) (n + 1)).mkQ (Z β) := by
      change (degreeGE (HorizontalAlgebra.gradedPart k m) (n + 1)).mkQ
        (lin k Z (single β 1)) = _
      rw [lin_single, one_smul]
    have h5 : g (single β 1) = v β := by
      change lin k (fun p : ↥(PureBraidGroup m) => v p) (single β 1) = v β
      rw [lin_single, one_smul]
    rw [LinearMap.comp_apply, ← h4, h3, h5]

/-- A universal Vassiliev invariant of pure braids, over a ring of coefficients of
characteristic zero, is injective. -/
theorem injective [CharZero k] (hZ : IsUniversalVassiliev Z) : Function.Injective Z := by
  intro β γ h
  by_contra hne
  have hg : γ⁻¹ * β ≠ 1 := fun h1 => hne (inv_mul_eq_one.1 h1).symm
  obtain ⟨d, v, hv, hvne⟩ := dimSeparated_pureBraidGroup m (γ⁻¹ * β) hg
  have h1 : single β (1 : k) - single γ 1 ∈ augPow k ↥(PureBraidGroup m) d := by
    refine hZ.mem_augPow_of_lin_mem_degreeGE ?_
    rw [map_sub, lin_single, lin_single, one_smul, one_smul, h, sub_self]
    exact zero_mem _
  have h2 : single (γ⁻¹ * β) (1 : k) - 1 ∈ augPow k ↥(PureBraidGroup m) d := by
    have h3 := mul_mem_augPow_left (single γ⁻¹ (1 : k)) h1
    rwa [mul_sub, single_mul_single, single_mul_single, inv_mul_cancel, mul_one, ← one_def]
      at h3
  have h4 := lin_intCast_eq_zero k hv h2
  rw [map_sub, lin_single, one_def, lin_single, one_smul, one_smul, sub_eq_zero] at h4
  exact hvne (Int.cast_injective h4)

end IsUniversalVassiliev

end Braid

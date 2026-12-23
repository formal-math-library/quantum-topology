import Canon.DerivedGeometry.DG.FaithfullyFlat
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Splitting along an idempotent

A ring, and a module over it, are the products of their localisations at an idempotent and at its
complement.

## Main results

* `DerivedGeometry.SplitsOff`: localisations at idempotents, as quotients.
* `DerivedGeometry.bijective_prod_of_splitsOff`: the product.
-/

universe u

noncomputable section

namespace DerivedGeometry

variable {R : Type u} [CommRing R] {e : R} {M : Type u} [AddCommGroup M] [Module R M]
  {S N : Type u} [CommRing S] [AddCommGroup N] [Module S N] {φ : R →+* S} {g : M →ₛₗ[φ] N}

/-- An idempotent becomes one where it is inverted. -/
theorem map_eq_one_of_away (he : IsIdempotentElem e)
    (ha : letI := φ.toAlgebra; IsLocalization.Away e S) : φ e = 1 := by
  let := φ.toAlgebra
  exact (IsLocalization.Away.algebraMap_isUnit (S := S) e).mul_eq_left.1
    ((map_mul φ e e).symm.trans (congrArg φ he))

/-- The localisation at an idempotent is a quotient. -/
theorem surjective_of_away (he : IsIdempotentElem e)
    (ha : letI := φ.toAlgebra; IsLocalization.Away e S) : Function.Surjective φ := by
  intro y
  let := φ.toAlgebra
  obtain ⟨⟨x, _, n, rfl⟩, hx⟩ := IsLocalization.surj (Submonoid.powers e) y
  refine ⟨x, ?_⟩
  rw [RingHom.algebraMap_toAlgebra] at hx
  simpa [map_pow, map_eq_one_of_away he ha] using hx.symm

/-- What vanishes where an idempotent is inverted is killed by it. -/
theorem mul_eq_zero_of_away (he : IsIdempotentElem e)
    (ha : letI := φ.toAlgebra; IsLocalization.Away e S) {x : R} (hx : φ x = 0) : e * x = 0 := by
  let := φ.toAlgebra
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers e) S x).1 hx
  cases n with
  | zero => simp_all
  | succ n => simpa [he.pow_succ_eq] using hn

/-- The base change to the localisation at an idempotent is a quotient, with kernel killed by it. -/
theorem surjective_and_smul_eq_zero_of_away (hg : g.IsSemilinearBaseChange)
    (he : IsIdempotentElem e) (ha : letI := φ.toAlgebra; IsLocalization.Away e S) :
    Function.Surjective g ∧ ∀ m, g m = 0 → e • m = 0 := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g' : M →ₗ[R] N :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  have : IsLocalizedModule (Submonoid.powers e) g' :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers e) S g').2 hg
  refine ⟨fun y => ?_, fun m hm => ?_⟩
  · obtain ⟨⟨m, _, n, rfl⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers e) g' y
    refine ⟨m, Eq.trans hm.symm ?_⟩
    show φ (e ^ n) • y = y
    rw [map_pow, map_eq_one_of_away he ha, one_pow, one_smul]
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers e) g').1
      (show g' m = g' 0 from hm.trans (map_zero g).symm)
    cases n with
    | zero => simp_all [Submonoid.smul_def]
    | succ n => simpa [Submonoid.smul_def, he.pow_succ_eq] using hn

/-- A map of rings *splits off* an idempotent when it is surjective, sends the idempotent to one
and what it kills is killed by the idempotent: it is the localisation at the idempotent. -/
abbrev SplitsOff {C C' : Type u} [CommRing C] [CommRing C'] (ψ : C →+* C') (e : C) : Prop :=
  Function.Surjective ψ ∧ ψ e = 1 ∧ ∀ x, ψ x = 0 → e * x = 0

/-- The localisation at an idempotent splits it off. -/
theorem splitsOff_of_away (he : IsIdempotentElem e)
    (ha : letI := φ.toAlgebra; IsLocalization.Away e S) : SplitsOff φ e :=
  ⟨surjective_of_away he ha, map_eq_one_of_away he ha, fun _ => mul_eq_zero_of_away he ha⟩

/-- A map that splits off an idempotent is the localisation at it. -/
theorem isLocalization_of_splitsOff (h : SplitsOff φ e) :
    letI := φ.toAlgebra; IsLocalization.Away e S := by
  obtain ⟨hs, h₁, hz⟩ := h
  let := φ.toAlgebra
  refine IsLocalization.Away.mk e ?_ (fun y => ?_) fun a b hab => ?_
  · show IsUnit (φ e)
    rw [h₁]
    exact isUnit_one
  · obtain ⟨x, rfl⟩ := hs y
    exact ⟨0, x, by simp [RingHom.algebraMap_toAlgebra]⟩
  · refine ⟨1, ?_⟩
    have := hz (a - b) ((map_sub φ a b).trans (sub_eq_zero.2 hab))
    rwa [mul_sub, sub_eq_zero, ← pow_one e] at this

/-- Splitting off is invariant under isomorphisms. -/
theorem SplitsOff.of_equiv {C C' D D' : Type u} [CommRing C] [CommRing C'] [CommRing D]
    [CommRing D'] {ψ : C →+* C'} {χ : D →+* D'} (a : D ≃+* C) (b : C' ≃+* D')
    (h : ∀ x, χ x = b (ψ (a x))) {e : D} (hψ : SplitsOff ψ (a e)) : SplitsOff χ e := by
  obtain ⟨hs, h₁, hz⟩ := hψ
  refine ⟨fun y => ?_, by rw [h, h₁, map_one], fun x hx => a.injective ?_⟩
  · obtain ⟨x, hx⟩ := hs (b.symm y)
    exact ⟨a.symm x, by rw [h, a.apply_symm_apply, hx, b.apply_symm_apply]⟩
  · rw [map_mul, map_zero]
    exact hz _ (b.injective (by rw [← h, hx, map_zero]))

/-- A map of algebras with retractions onto rings splits off an idempotent of the ring when the
map of rings does and that of the kernels is surjective with kernel killed by it. -/
theorem splitsOff_of_retraction {C C' : Type u} [CommRing C] [CommRing C'] (a : C →+* R)
    (a' : C' →+* S) (c : R →+* C) (c' : S →+* C') (hc : ∀ x, a' (c' x) = x) (ψ : C →+* C')
    (ha : ∀ x, a' (ψ x) = φ (a x)) (hψc : ∀ x, ψ (c x) = c' (φ x)) (hac : ∀ x, a (c x) = x)
    (he : IsIdempotentElem e) (hφ : SplitsOff φ e)
    (hs : ∀ y, a' y = 0 → ∃ x, a x = 0 ∧ ψ x = y)
    (hz : ∀ x, a x = 0 → ψ x = 0 → c e * x = 0) : SplitsOff ψ (c e) := by
  obtain ⟨hsurj, hone, hzero⟩ := hφ
  refine ⟨fun y => ?_, by rw [hψc, hone, map_one], fun x hx => ?_⟩
  · obtain ⟨r, hr⟩ := hsurj (a' y)
    obtain ⟨z, -, hz'⟩ := hs (y - c' (φ r)) (by rw [map_sub, hc, hr, sub_self])
    exact ⟨c r + z, by rw [map_add, hψc, hz']; ring⟩
  · have h := hz (c e * x) (by
      rw [map_mul, hac, hzero (a x) (by rw [← ha, hx, map_zero])])
      (by rw [map_mul, hx, mul_zero])
    rwa [← mul_assoc, ← map_mul, he] at h

/-- A ring is the product of two rings that split off an idempotent and its complement. -/
theorem bijective_prod_of_splitsOff {C C₁ C₂ : Type u} [CommRing C] [CommRing C₁] [CommRing C₂]
    {ψ₁ : C →+* C₁} {ψ₂ : C →+* C₂} {e : C} (h₁ : SplitsOff ψ₁ e) (h₂ : SplitsOff ψ₂ (1 - e)) :
    Function.Bijective fun x => (ψ₁ x, ψ₂ x) := by
  obtain ⟨hs₁, ho₁, hz₁⟩ := h₁
  obtain ⟨hs₂, ho₂, hz₂⟩ := h₂
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have e₁ := hz₁ (x - y) ((map_sub ψ₁ x y).trans (sub_eq_zero.2 (congrArg Prod.fst hxy)))
    have e₂ := hz₂ (x - y) ((map_sub ψ₂ x y).trans (sub_eq_zero.2 (congrArg Prod.snd hxy)))
    rw [sub_mul, e₁, one_mul, sub_zero, sub_eq_zero] at e₂
    exact e₂
  · obtain ⟨x, hx⟩ := hs₁ y.1
    obtain ⟨x', hx'⟩ := hs₂ y.2
    rw [map_sub, map_one, sub_eq_self] at ho₂
    exact ⟨e * x + (1 - e) * x', Prod.ext (by simp [ho₁, hx]) (by simp [ho₂, hx'])⟩

end DerivedGeometry

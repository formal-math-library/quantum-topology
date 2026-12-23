import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.Continuity
import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.Defect
import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.WittLift
import Mathlib.RingTheory.WittVector.Compare

/-!
# The universal deformation of the multiplicative group

Over the ring of Witt vectors of a perfect field `k` of characteristic `p`, the multiplicative
formal group law `X + Y + X Y` is the universal deformation of the multiplicative law over `k`.

## Main results

* `ComplementaryLemmas.FormalDeformation.exists_isUniversal_multiplicative`
* `ComplementaryLemmas.FormalDeformation.isUniversal_multiplicative`: the case of the `p`-adic integers.
-/

universe u v w

open IsLocalRing CategoryTheory FormalGroup ComplementaryLemmas.FunctionalEquation ComplementaryLemmas.FormalGroup

namespace ComplementaryLemmas.FormalDeformation

/-- Base change of the multiplicative group is the multiplicative group. -/
theorem map_multiplicative {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (𝔾ₘ : FormalGroup R).map φ = 𝔾ₘ := FormalGroup.ext (by
  rw [FormalGroup.map_toPowerSeries, FormalGroup.𝔾ₘ_toPowerSeries, FormalGroup.𝔾ₘ_toPowerSeries]
  simp only [map_add, map_mul, MvPowerSeries.map_X])

variable (p : ℕ) [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] {Γ : FGL k} {B : Type v}
  [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]

include p hp

/-- A deformation with multiplicative law is isomorphic to every deformation of the same law over
the same map of residue fields. -/
theorem nonempty_hom_of_eq_multiplicative {X Y : Def Γ B} (hX : X.G.toFormalGroup = 𝔾ₘ)
    (hi : X.i = Y.i) : Nonempty (X ⟶ Y) := by
  obtain ⟨⟨G, _⟩, i, hG⟩ := X
  obtain rfl : G = 𝔾ₘ := hX
  obtain rfl : i = Y.i := hi
  have h1 : (𝔾ₘ : FormalGroup B).map (residue B) = Y.G.toFormalGroup.map (residue B) :=
    congrArg FGL.toFormalGroup (hG.symm.trans Y.reduction)
  have hpB : (p : B) ∈ maximalIdeal B := by
    rw [← residue_eq_zero_iff, map_natCast, ← map_natCast Y.i, CharP.cast_eq_zero, map_zero]
  have h2 : Y.G.toFormalGroup.toPowerSeries - (𝔾ₘ : FormalGroup B).toPowerSeries ∈
      coeffIdeal (Fin 2) (maximalIdeal B) := by
    rw [← ker_residue]
    exact sub_mem_coeffIdeal_ker (congrArg FormalGroup.toPowerSeries h1.symm)
  obtain ⟨α, hα⟩ := exists_hom_multiplicative hp.out hpB h2
  have h3 : PowerSeries.map (residue B) α.toPowerSeries = PowerSeries.X := by
    rw [← PowerSeries.map_X (residue B), ← sub_eq_zero, ← map_sub]
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff]
    exact mem_coeffIdeal.1 hα _
  have h4 : IsUnit (PowerSeries.coeff 1 α.toPowerSeries) := by
    rw [← residue_ne_zero_iff_isUnit, ← PowerSeries.coeff_map, h3, PowerSeries.coeff_one_X]
    exact one_ne_zero
  refine ⟨Groupoid.inv (?_ : Y ⟶ _)⟩
  exact Def.StarIso.mk (isoOfHom α h4) rfl h3

variable {E : Type v} [CommRing E] [IsLocalRing E] [IsAdicComplete (maximalIdeal E) E]

/-- Let every homomorphism from the residue field of `E` to that of a complete local ring lift to
exactly one homomorphism of the rings. Then a deformation to `E` with multiplicative law is
universal if its map to the residue field of `E` is bijective. -/
theorem isUniversal_of_eq_multiplicative {X : Def Γ E} (hX : X.G.toFormalGroup = 𝔾ₘ)
    (hi : Function.Bijective X.i)
    (hE : ∀ (B : Type v) [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]
      (j : ResidueField E →+* ResidueField B),
        ∃! φ : E →+* B, (residue B).comp φ = j.comp (residue E)) : X.IsUniversal :=
  fun B _ _ _ Y ↦ by
    let e := RingEquiv.ofBijective X.i hi
    obtain ⟨φ, hφ, h⟩ := hE B (Y.i.comp e.symm)
    have h1 (a : k) : e.symm (X.i a) = a := e.symm_apply_apply a
    have hloc : IsLocalHom φ := ⟨fun a ha ↦ by
      rw [← residue_ne_zero_iff_isUnit] at ha ⊢
      intro h0
      refine ha ((RingHom.congr_fun hφ a).trans ?_)
      rw [RingHom.comp_apply, h0, map_zero]⟩
    have h2 : (ResidueField.map φ).comp X.i = Y.i := RingHom.ext fun a ↦ by
      obtain ⟨b, hb⟩ := residue_surjective (X.i a)
      have h3 := RingHom.congr_fun hφ b
      rw [RingHom.comp_apply, RingHom.comp_apply, hb] at h3
      rw [RingHom.comp_apply, ← hb, ResidueField.map_residue, h3]
      exact congrArg Y.i (h1 a)
    refine ⟨φ, ⟨hloc, nonempty_hom_of_eq_multiplicative p ?_ h2⟩, fun ψ ⟨_, ⟨f⟩⟩ ↦
      h ψ (RingHom.ext fun b ↦ ?_)⟩
    · change X.G.toFormalGroup.map φ = 𝔾ₘ
      rw [hX, map_multiplicative]
    · obtain ⟨a, ha⟩ := hi.2 (residue E b)
      have h3 : ResidueField.map ψ (X.i a) = Y.i a := RingHom.congr_fun (Def.StarIso.i_eq f) a
      rw [RingHom.comp_apply, RingHom.comp_apply, ← ResidueField.map_residue, ← ha, h3]
      exact congrArg Y.i (h1 a).symm

variable {κ : Type w} [Field κ] [CharP κ p]

omit [CharP κ p] [IsAdicComplete (maximalIdeal E) E] in
/-- An isomorphism from the ring of Witt vectors of a field to a local ring identifies the field
with the residue field. -/
theorem exists_residue_eq (e : WittVector p κ ≃+* E) : ∃ ι : κ →+* ResidueField E,
    Function.Bijective ι ∧ ∀ x, ι (WittVector.constantCoeff x) = residue E (e x) := by
  have hker : RingHom.ker (WittVector.constantCoeff : WittVector p κ →+* κ) ≤
      RingHom.ker ((residue E).comp (e : WittVector p κ →+* E)) := fun x hx ↦ by
    rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff, mem_maximalIdeal]
    exact fun h ↦ (((MulEquiv.isUnit_map e).1 h).map WittVector.constantCoeff).ne_zero hx
  let ι : κ →+* ResidueField E := RingHom.liftOfSurjective WittVector.constantCoeff
    (WittVector.constantCoeff_surjective p) ⟨_, hker⟩
  have hι (x : WittVector p κ) : ι (WittVector.constantCoeff x) = residue E (e x) :=
    RingHom.liftOfSurjective_comp_apply ..
  refine ⟨ι, ⟨ι.injective, fun y ↦ ?_⟩, hι⟩
  obtain ⟨b, rfl⟩ := residue_surjective y
  exact ⟨WittVector.constantCoeff (e.symm b), by rw [hι, e.apply_symm_apply]⟩

variable [PerfectRing κ p]

/-- **The universal deformation of the multiplicative group.** Let `E` be isomorphic to the ring of
Witt vectors of a perfect field of characteristic `p`. A deformation to `E` with multiplicative law
is universal if its map to the residue field of `E` is bijective. -/
theorem isUniversal_of_wittVector_equiv (e : WittVector p κ ≃+* E) {X : Def Γ E}
    (hX : X.G.toFormalGroup = 𝔾ₘ) (hi : Function.Bijective X.i) : X.IsUniversal :=
  isUniversal_of_eq_multiplicative p hX hi fun B _ _ _ j ↦ by
    obtain ⟨ι, -, hι⟩ := exists_residue_eq p e
    obtain ⟨φ, hφ, h⟩ := existsUnique_wittLift_of_isAdicComplete (p := p) (maximalIdeal B)
      (j.comp ι)
    refine ⟨φ.comp e.symm, RingHom.ext fun b ↦ (RingHom.congr_fun hφ (e.symm b)).trans
      (congrArg j ((hι _).trans (congrArg (residue E) (e.apply_symm_apply b)))), fun ψ hψ ↦ ?_⟩
    rw [← h (ψ.comp e) (RingHom.ext fun x ↦ (RingHom.congr_fun hψ (e x)).trans
      (congrArg j (hι x).symm))]
    exact RingHom.ext fun b ↦ congrArg ψ (e.apply_symm_apply b).symm

/-- Over every ring isomorphic to the Witt vectors of a perfect field of characteristic `p`, the
multiplicative group is a universal deformation of the multiplicative group over the field. -/
theorem exists_isUniversal_multiplicative (e : WittVector p κ ≃+* E) :
    ∃ X : Def (⟨𝔾ₘ⟩ : FGL κ) E, X.G.toFormalGroup = 𝔾ₘ ∧ X.IsUniversal := by
  obtain ⟨ι, h, -⟩ := exists_residue_eq p e
  have hext {F G : FGL (ResidueField E)} (h : F.toFormalGroup = G.toFormalGroup) : F = G := by
    obtain ⟨F, _⟩ := F
    obtain ⟨G, _⟩ := G
    cases h
    rfl
  exact ⟨⟨⟨𝔾ₘ⟩, ι, hext ((map_multiplicative ι).trans (map_multiplicative _).symm)⟩, rfl,
    isUniversal_of_wittVector_equiv p e rfl h⟩

omit [CharP k p] in
/-- **The multiplicative group over the `p`-adic integers is the universal deformation of the
multiplicative group over their residue field.** -/
theorem isUniversal_multiplicative : (Def.mk ⟨𝔾ₘ⟩ (RingHom.id _) rfl :
    Def ((FGL.baseChange (residue ℤ_[p])).obj ⟨𝔾ₘ⟩) ℤ_[p]).IsUniversal :=
  haveI : CharP (ResidueField ℤ_[p]) p :=
    charP_of_injective_ringHom (PadicInt.residueField (p := p)).symm.toRingHom.injective p
  isUniversal_of_wittVector_equiv p (WittVector.equiv p) rfl Function.bijective_id

end ComplementaryLemmas.FormalDeformation

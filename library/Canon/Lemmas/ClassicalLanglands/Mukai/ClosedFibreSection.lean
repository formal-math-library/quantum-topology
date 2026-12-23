import Canon.Lemmas.ClassicalLanglands.Connection.FlatGenerator
import Canon.Lemmas.ClassicalLanglands.Mukai.GlobalGenerator
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-!
# Sections that do not vanish on the closed fibre

A line bundle on a family over a local ring, with closed map to the base, is trivial if it is
trivial on the closed fibre, the only functions there are constants, and some global section does
not vanish there.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_iso_unit_of_pullbackSection_ne_zero`
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R K : CommRingCat.{u}} [IsLocalRing R] {X X' : Scheme.{u}} {f : X ⟶ Spec R}
  [UniversallyClosed f] {f' : X' ⟶ Spec K} {g : X' ⟶ X} {φ : R ⟶ K}

/-- The closure of every point of a family over a local ring with closed map meets the closed
fibre. -/
lemma exists_specializes_closedFibre (x : X) : ∃ y, x ⤳ y ∧ f y = IsLocalRing.closedPoint R := by
  have hc : IsClosed (f '' closure {x}) := f.isClosedMap _ isClosed_closure
  have h : IsLocalRing.closedPoint R ∈ f '' closure {x} := by
    by_contra hne
    obtain ⟨y, hy⟩ : (f '' closure {x}).Nonempty := ⟨_, Set.mem_image_of_mem f (subset_closure rfl)⟩
    exact hne ((IsLocalRing.specializes_closedPoint y).mem_closed hc hy)
  obtain ⟨y, hy, hfy⟩ := h
  exact ⟨y, specializes_iff_mem_closure.2 hy, hfy⟩

/-- A line bundle trivial on the closed fibre with a section which does not vanish there is
trivial, if the closed fibre has only constant functions. -/
theorem nonempty_iso_unit_of_pullbackSection_ne_zero (hK : IsField K)
    (hφ : Function.Surjective φ) (H : IsPullback g f' f (Spec.map φ))
    (hconst : Function.Bijective (baseToSections f' ⊤)) {L : X.Modules} (hL : L.IsInvertible)
    (θ : (pullback g).obj L ≅ SheafOfModules.unit X'.ringCatSheaf) (σ : Γ(L, ⊤))
    (hσ : pullbackSectionHom g L (le_top : (⊤ : X'.Opens) ≤ g ⁻¹ᵁ ⊤) σ ≠ 0) :
    Nonempty (L ≅ SheafOfModules.unit X.ringCatSheaf) := by
  let τ := pullbackSectionHom g L (le_top : (⊤ : X'.Opens) ≤ g ⁻¹ᵁ ⊤) σ
  let one : Γ(X', ⊤) := 1
  have hτ : θ.inv.app ⊤ (show Γ(X', ⊤) from θ.hom.app ⊤ τ) = τ :=
    congr(Hom.app $(θ.hom_inv_id) ⊤ τ)
  obtain ⟨a, ha⟩ := hconst.2 (θ.hom.app ⊤ τ)
  have ha0 : a ≠ 0 := fun h ↦ hσ (by
    change τ = 0
    rw [← hτ, ← ha, h, map_zero]
    exact map_zero (θ.inv.app ⊤).hom)
  obtain ⟨b, hb⟩ := hK.mul_inv_cancel ha0
  have hunit : IsUnit (baseToSections f' ⊤ a) := (IsUnit.of_mul_eq_one b hb).map _
  have hgen : IsGenerator ((pullback g).obj L) τ := by
    have h := (isGenerator_of_iso_unit θ).unit_smul hunit
    rw [← Hom.app_smul] at h
    convert h using 1
    rw [← hτ, ← ha]
    exact congrArg _ (mul_one _).symm
  refine nonempty_iso_unit_of_forall_isGenerator σ fun x ↦ ?_
  obtain ⟨y, hxy, hy⟩ := exists_specializes_closedFibre (f := f) x
  have := hK.nontrivial
  obtain ⟨p⟩ : Nonempty (Spec K) := inferInstance
  have hp : Spec.map φ p = IsLocalRing.closedPoint R := by
    have := IsLocalRing.of_surjective' φ.hom hφ
    refine PrimeSpectrum.ext ?_
    change Ideal.comap φ.hom p.asIdeal = _
    let := hK.toField
    rw [(Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top]
    exact IsLocalRing.eq_maximalIdeal ((RingHom.ker_isMaximal_of_surjective φ.hom hφ))
  obtain ⟨y', hy'⟩ : y ∈ Set.range g := by
    rw [← H.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      H.isoPullback.hom.surjective.range_eq, Set.image_univ, Scheme.Pullback.range_fst]
    exact ⟨p, hp.trans hy.symm⟩
  obtain ⟨U, hU, hgenU⟩ := hL.exists_isGenerator_of_pullbackSection g σ
    (x := y') (W := ⊤) trivial hgen
  exact ⟨U, hxy.mem_open U.2 (hy' ▸ hU), hgenU⟩

end AlgebraicGeometry.Scheme.Modules

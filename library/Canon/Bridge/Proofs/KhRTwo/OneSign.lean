/-
Carried maps that are multiples of a map with integral coefficients, up to sign.
-/
import Canon.Bridge.Proofs.KhRTwo.Carried

/-!
# One sign

If a foam map with an inverse on one side is carried to an integral multiple of a map of labelled
states, then the integer is a sign.

## Main results

* `KhRTwo.exists_sign_of_left`, `KhRTwo.exists_sign_of_right`: the integer is a sign.
-/

noncomputable section

open FoamCat GlFoam
open Canon.LinkHomology

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink} {φ : ∀ i, X.diagram.Chain 2 ℤ i →+ MirrorChains X}
  {φ' : ∀ i, Y.diagram.Chain 2 ℤ i →+ MirrorChains Y} {d : ℤ}
  {F : GradedChainMap 2 X.diagram Y.diagram d} {u : MirrorChains X →ₗ[ℤ] MirrorChains Y} {n : ℤ}

/-- A multiple of a map that is minus the identity is a multiple by a sign. -/
theorem isUnit_of_smul_eq_neg {E : MirrorChains X →ₗ[ℤ] MirrorChains X}
    (h : n • E = -LinearMap.id) : IsUnit n := by
  classical
  let g : KhovanovGenerator (mirrorDrawn X).diagram.toUnorientedDiagram := ⟨∅, fun _ => .one⟩
  have e := congrFun (LinearMap.congr_fun h (Pi.single g 1)) g
  refine isUnit_of_dvd_unit ⟨E (Pi.single g 1) g, ?_⟩ isUnit_one.neg
  simpa using e.symm

/-- The carried map of a map that turns signs round. -/
theorem carry_eq_neg (h : IsComparison X φ)
    {T : ∀ i, X.diagram.Chain 2 ℤ i →ₗ[SymPoly 2 ℤ] X.diagram.Chain 2 ℤ i}
    (hT : ∀ i x, T i x = -x) : carry h φ T = -LinearMap.id :=
  h.hom_ext fun i x => by
    rw [carry_apply h h, hT, map_neg]
    rfl

/-- **One sign**, for a foam map with a left inverse up to sign. -/
theorem exists_sign_of_left (h : IsComparison X φ) (h' : IsComparison Y φ')
    (hF : carry h φ' F.toFun = n • u) (hL : ∀ i, ∃ L : Y.diagram.Chain 2 ℤ i →ₗ[SymPoly 2 ℤ]
      X.diagram.Chain 2 ℤ i, ∀ x, L (F.toFun i x) = -x) :
    ∃ ε : ℤˣ, carry h φ' F.toFun = (ε : ℤ) • u := by
  choose L hL using hL
  have e := carry_eq_neg h (T := fun i => (L i).comp (F.toFun i)) hL
  rw [carry_comp h h' h, hF, LinearMap.comp_smul] at e
  obtain ⟨ε, rfl⟩ := isUnit_of_smul_eq_neg e
  exact ⟨ε, hF⟩

/-- **One sign**, for a foam map with a right inverse up to sign. -/
theorem exists_sign_of_right (h : IsComparison X φ) (h' : IsComparison Y φ')
    (hF : carry h φ' F.toFun = n • u) (hR : ∀ i, ∃ R : Y.diagram.Chain 2 ℤ i →ₗ[SymPoly 2 ℤ]
      X.diagram.Chain 2 ℤ i, ∀ x, F.toFun i (R x) = -x) :
    ∃ ε : ℤˣ, carry h φ' F.toFun = (ε : ℤ) • u := by
  choose R hR using hR
  have e := carry_eq_neg h' (T := fun i => (F.toFun i).comp (R i)) hR
  rw [carry_comp h' h h', hF, LinearMap.smul_comp] at e
  obtain ⟨ε, rfl⟩ := isUnit_of_smul_eq_neg e
  exact ⟨ε, hF⟩

end KhRTwo

end

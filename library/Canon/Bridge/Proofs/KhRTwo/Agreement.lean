/-
Foam maps that agree with the values of cobordisms, along isotopies and stacks.
-/
import Canon.Bridge.Proofs.KhRTwo.FormalValues
import Canon.Bridge.Proofs.KhRTwo.Unique
import Canon.Knot.BallSurface.Proofs.Khovanov.FormalPullback

/-!
# Agreement along isotopies and stacks

A foam map that agrees with the value of the mirror image of a cobordism does so under all
comparisons and for all formal values, and this passes to homotopic maps, along isotopies and to
stacks.

## Main results

* `KhRTwo.Agrees.agreesUnder`: the agreement depends on no choices.
* `KhRTwo.Agrees.of_isotopicB`, `KhRTwo.Agrees.stack`, `KhRTwo.Agrees.of_isHomotopic`.
-/

noncomputable section

open CategoryTheory FoamCat
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology
open FloerLinks (FoamKom)
open FurtherProofs.LasagnaAlgebra
open TopologicalFour.BallSurfaces

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y Z : DrawnLink} {d d' : ℤ} {S S' : Knot.LinkCobordism X.link Y.link}
  {T : Knot.LinkCobordism Y.link Z.link} {F : GradedChainMap 2 X.diagram Y.diagram d}

/-- A map that agrees does so under all comparisons and for all formal values. -/
theorem Agrees.agreesUnder (h : Agrees S F) {φ φ' ψ} (hφ : IsComparison X φ)
    (hφ' : IsComparison Y φ')
    (hψ : (mirrorCobordism S).toSlab.IsFormalValue (mirrorRecord X).frame.toDrawing
      (mirrorRecord Y).frame.toDrawing ((toKobUpToSign ℤ).map ψ)) : AgreesUnder φ φ' F ψ := by
  obtain ⟨φ₀, φ₀', ψ₀, hφ₀, hφ₀', hψ₀, ε, m, hm, hF⟩ := h
  obtain ⟨ε₁, h₁⟩ := hφ.eq_or_eq_neg hφ₀
  obtain ⟨ε₂, h₂⟩ := hφ₀'.eq_or_eq_neg hφ'
  obtain ⟨σ, hσ⟩ := exists_eqOnHomology_of_toKobUpToSign_map_eq ℤ (Z := mirrorDrawn X)
    (Z' := mirrorDrawn Y) (hψ₀.eq hψ)
  refine ⟨ε₂ * ε * ε₁ * σ, m, hm, fun i x hx => ?_⟩
  have h₃ := hF i x (by rw [h₁, map_zsmul, hx, smul_zero])
  have h₄ := hσ (φ i x) hx
  rw [h₁] at h₃
  convert add_mem (zsmul_mem h₃ (ε₂ : ℤ)) (zsmul_mem h₄ (ε₂ * m * ε * ε₁ : ℤ)) using 1
  rw [h₂, map_zsmul]
  push_cast
  simp only [LinearMap.smul_apply]
  module

theorem Agrees.of_isotopicB (h : Agrees S F) (hS : S.IsotopicB S') : Agrees S' F := by
  obtain ⟨φ, φ', ψ, hφ, hφ', hψ, hF⟩ := h
  exact ⟨φ, φ', ψ, hφ, hφ', hψ.of_isotopic (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab
    (isotopicB_mirrorCobordism hS).symm), hF⟩

theorem Agrees.stack {G : GradedChainMap 2 Y.diagram Z.diagram d'} (h : Agrees S F)
    (h' : Agrees T G) : Agrees (S.stack T) (FoamKom.compose F G) := by
  obtain ⟨φ, φ', ψ, hφ, hφ', hψ, ε, m, hm, hF⟩ := h
  have ⟨_, φ'', ψ', _, hφ'', hψ', _⟩ := h'
  obtain ⟨ε', m', hm', hG⟩ := h'.agreesUnder hφ' hφ'' hψ'
  refine ⟨φ, φ'', ψ ≫ ψ', hφ, hφ'', (isFormalValue_stack_map (F := (mirrorRecord X).frame)
    (G := (mirrorRecord Y).frame) (H := (mirrorRecord Z).frame) hψ hψ').of_isotopic
    (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab (mirrorCobordism_stack S T)),
    ε * ε', m * m', mul_ne_zero hm hm', fun i x hx => ?_⟩
  have hF' : khovanovDifferential ℤ (mirrorDrawn Y).diagram (φ' i (F.toFun i x)) = 0 := by
    have e := carry_apply hφ hφ' F.toFun i x
    rw [← e, ← LinearMap.comp_apply, khovanovDifferential_comp_carry hφ hφ', LinearMap.comp_apply,
      hx, map_zero]
  obtain ⟨w, hw⟩ := hF i x hx
  have e := LinearMap.congr_fun (khovanovDifferential_comp_formalChains ψ') w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hw] at e
  convert add_mem (zsmul_mem (hG i _ hF') m)
    (zsmul_mem (LinearMap.mem_range.2 ⟨_, e⟩) (ε' * m' : ℤ)) using 1
  rw [formalChains_comp, map_zsmul, map_sub, map_zsmul]
  push_cast
  show _ • (φ'' i (G.toFun i (F.toFun i x)) - _ • formalChains ℤ ψ' (formalChains ℤ ψ (φ i x))) = _
  module

/-- Homotopic foam maps agree alike. -/
theorem Agrees.of_isHomotopic {G : GradedChainMap 2 X.diagram Y.diagram d'} (h : Agrees S F)
    (hFG : FoamKom.IsHomotopic F G) : Agrees S G := by
  obtain ⟨φ, φ', ψ, hφ, hφ', hψ, ε, m, hm, hF⟩ := h
  refine ⟨φ, φ', ψ, hφ, hφ', hψ, ε, m, hm, fun i x hx => ?_⟩
  have e := eqOnHomology_carry hφ hφ' hFG (φ i x) hx
  rw [carry_apply hφ hφ', carry_apply hφ hφ'] at e
  convert sub_mem (hF i x hx) (zsmul_mem e m) using 1
  module

end KhRTwo

end

/-
Homotopic diffeomorphisms of a punctured surface have one mapping class.
-/
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Bridge.Proofs.Surface.PunctureNormal.SmoothBaer

/-!
# Mapping classes of diffeomorphisms of punctured surfaces

On a surface with punctures, without boundary, of negative Euler characteristic, a diffeomorphism
homotopic to the identity is smoothly isotopic to it, so homotopic diffeomorphisms have one mapping
class.

Route: the surface is diffeomorphic to the standard closed surface less points, where a map
homotopic to the identity fixes the points (`Surface.ClosedOriented.apply_eq_self_of_inner`), and
`Surface.ClosedOriented.smoothIsotopicThrough_one_of_inner` applies.

## Main results

* `Surface.IsOfType.mem_smoothIsotopicToOne_of_homotopic`
* `Surface.IsOfType.mk_eq_mk_of_homotopic`
-/

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] {o : Manifold.Orientation I S} {g n : ℕ}

/-- A diffeomorphism homotopic to the identity is smoothly isotopic to it. -/
theorem IsOfType.mem_smoothIsotopicToOne_of_homotopic (hS : IsOfType S g 0 n)
    (hgn : 2 < 2 * g + n) {f : diffeoGroup o (∅ : Set S)}
    (hf : ((f : S ≃ₜ S) : C(S, S)).Homotopic (ContinuousMap.id S)) :
    f ∈ smoothIsotopicToOne o (∅ : Set S) := by
  classical
  let Sg : ClosedOriented (standard g) g :=
    ⟨standardOrientation g, isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))⟩
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  have : Infinite (standard g) := by
    refine not_finite_iff_infinite.1 fun h => ?_
    obtain ⟨x⟩ : Nonempty (standard g) := inferInstance
    have hd : Dense ((⊥ : Opens (standard g)) : Set (standard g)) :=
      dense_of_cofinite (toFinite _)
    simpa using hd x
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq (standard g) n
  let U : Opens (standard g) := ⟨(P : Set (standard g))ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩
  have hUc : (U : Set (standard g))ᶜ = P := compl_compl _
  have hU : ((U : Set (standard g))ᶜ).Finite := hUc ▸ P.finite_toSet
  have hcard : ((U : Set (standard g))ᶜ).ncard = n := by rw [hUc, ncard_coe_finset, hP]
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_isOfType_punctured o
    (Sg.orientation.restrictOpens U) hS (hcard ▸ Sg.isOfType.of_finite_compl U hU)
  obtain ⟨fU, hfUd⟩ : { h : U ≃ₜ U // h = (diffeoGroupCongr Φ hΦ f : U ≃ₜ U) } := ⟨_, rfl⟩
  have hhom : (fU : C(U, U)).Homotopic (ContinuousMap.id U) := by
    have h := ((ContinuousMap.Homotopic.refl (Φ.toHomeomorph : C(S, U))).comp hf).comp
      (ContinuousMap.Homotopic.refl (Φ.toHomeomorph.symm : C(U, S)))
    convert h using 1
    · exact ContinuousMap.ext fun z => by rw [hfUd]; rfl
    · exact ContinuousMap.ext fun z => (Φ.apply_symm_apply z).symm
  have hinner : ∀ x, fU.Induces (MonoidHom.id (FundamentalGroup U x)) 1 := fun x =>
    Homeomorph.induces_id_one_of_homotopic hhom
  obtain ⟨F, hF⟩ := exists_homeomorph_extension hU fU
  have h := Sg.smoothIsotopicThrough_one_of_inner (f := F) U hU
    (fun q hq => Sg.apply_eq_self_of_inner U hU (fun hg => by omega) fU (fun x => (hF x).symm)
      hinner hq)
    fU (hfUd ▸ (diffeoGroupCongr Φ hΦ f).2) (fun x => (hF x).symm) hinner
  have hmem : diffeoGroupCongr Φ hΦ f ∈
      smoothIsotopicToOne (Sg.orientation.restrictOpens U) (∅ : Set U) := by
    rw [hfUd] at h
    exact h
  have h2 := diffeoGroupCongr_mem_smoothIsotopicToOne Φ.symm (preserves_diffeomorph_symm Φ hΦ) hmem
  convert h2 using 1
  exact ((diffeoGroupCongr Φ hΦ).symm_apply_apply f).symm

/-- Homotopic diffeomorphisms have one mapping class. -/
theorem IsOfType.mk_eq_mk_of_homotopic (hS : IsOfType S g 0 n) (hgn : 2 < 2 * g + n)
    {f h : diffeoGroup o (∅ : Set S)}
    (hfh : ((f : S ≃ₜ S) : C(S, S)).Homotopic ((h : S ≃ₜ S) : C(S, S))) :
    (QuotientGroup.mk f : Mod o (∅ : Set S)) = QuotientGroup.mk h := by
  refine QuotientGroup.eq.2 (hS.mem_smoothIsotopicToOne_of_homotopic hgn ?_)
  have h1 := (ContinuousMap.Homotopic.refl ((f : S ≃ₜ S).symm : C(S, S))).comp hfh.symm
  convert h1 using 1
  · exact ContinuousMap.ext fun z => rfl
  · exact ContinuousMap.ext fun z => ((f : S ≃ₜ S).symm_apply_apply z).symm

end Surface

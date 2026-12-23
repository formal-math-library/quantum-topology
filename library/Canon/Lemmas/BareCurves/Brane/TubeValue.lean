/-
Lemmas only: the value of the curves in the tube near the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.Brane.Chains
import Canon.Lemmas.BareCurves.Brane.PhaseValue
import Canon.Lemmas.BareCurves.Brane.TubeDirection
import Canon.Lemmas.BareCurves.Brane.TubeHits
import Canon.Lemmas.BareCurves.Brane.TubeLink
import Canon.Lemmas.BareCurves.ReducedValue
import Canon.Lemmas.BareCurves.Value.RestrictValue

/-!
# The value of the curves in a tube

At the end of the path of almost complex structures the curves between the zero section and the
shifted conormal of a knot lie in a tube near the knot.  They have no hits with the chains, and they
bound a satellite of the knot and a closed braid in the shifted conormal.

## Main definitions

* `BareCurves.IsDualField K N N' ξ`: fields of covectors that are dual to `-N` near the knot.
* `BareCurves.IsSheetSystem`: the chains of two sheets over the zero section and the conormal.

## Main result

* `BareCurves.exists_forall_value_tubeMap`: the value of a curve in the tube.
-/

open Homfly hiding thickening
open AlgebraicTopology KnotContact Manifold Metric Set SkeinCount Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- The covectors `ξ` have no zeros, and near the knot `K` they are dual to `-N`. -/
def IsDualField (K : SpaceKnot) (N N' : ℝ → Space) (ξ : Space → Space) : Prop :=
  ContDiff ℝ ∞ ξ ∧ (∀ x, ξ x ≠ 0) ∧ ∃ δ > (0 : ℝ), ∀ t c c' : ℝ, |c| < δ → |c'| < δ →
    let η := ξ (K 0 t + c • N t + c' • N' t)
    ⟪η, deriv (K 0) t + c • deriv N t + c' • deriv N' t⟫ = 0 ∧ ⟪η, N t⟫ = -1 ∧ ⟪η, N' t⟫ = 0

variable {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {β s δ : ℝ} {ξ : Space → Space}

/-- The values of the covectors at the knot. -/
theorem IsDualField.inner_eq (h : IsDualField K N N' ξ) (t : ℝ) :
    ⟪ξ (K 0 t), deriv (K 0) t⟫ = 0 := by
  obtain ⟨-, -, δ, hδ, h⟩ := h
  simpa using (h t 0 0 (by simpa) (by simpa)).1

/-- The chains `S` are those of the sheets in the directions `ξ` and `r`, as in
`BareCurves.exists_chainSystem_phaseBrane`. -/
def IsSheetSystem (K : SpaceKnot) (b g : ℝ → ℝ) (N N' : ℝ → Space) (ξ : Space → Space) (r : ℝ)
    {J : ℝ → EndoField Phase Phase} (S : ChainSystem phasePart J (phaseBrane K b g N N')) : Prop :=
  (∀ t (u : BareMap (range (phaseBrane K b g N N'))),
    S.hits 0 (t, 0) u univ =
      sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet ξ) (zeroSheet (-ξ)) u.toFun ∧
    S.hits 1 (t, 0) u univ = sheetHits (U := thickening Annulus.region)
      (conormalSheet K b g N N' r (Real.smoothTransition t))
      (conormalSheet K b g N N' (-r) (Real.smoothTransition t)) u.toFun) ∧
  ∀ (t : ℝ) (m : thickening phaseRegion) (v v' : EuclideanSpace ℝ (Fin 3)) (c : ℝ), 0 < c →
    let d (v : EuclideanSpace ℝ (Fin 3)) : Phase :=
      mfderiv (𝓡 3) 𝓘(ℝ, Phase) (phaseBrane K b g N N') m v
    let e : Phase := if phasePart m = 0 then (0, ξ (discPoint m)) else
      deriv (fun x => conormalPoint K b g N N' x (Real.smoothTransition t) 0 (torusCoord 0 m)) 0
    (show Phase from J t (phaseBrane K b g N N' m) (d v)) = c • e + d v' →
    ∃ c' : ℝ, 0 < c' ∧ S.direction (t, 0) m = c' • v

/-- The parts of the threefold are open. -/
theorem eventually_phasePart_eq' (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ Homfly.thickening phaseRegion) : ∀ᶠ q in 𝓝 p, phasePart q = phasePart p := by
  have h1 := (thickening phaseRegion).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨p, hp⟩
  exact h1.ge (eventually_phasePart_eq ⟨p, hp⟩)

/-- The threefold is embedded. -/
theorem isSmoothEmbedding_phaseBrane (h : IsConormalFrame K b g N N') :
    Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, Phase) ∞ (phaseBrane K b g N N') := by
  obtain ⟨hL, -, -⟩ := (isLagrangianEmbedding_phaseBrane h).1
  exact ⟨isImmersion_of_injective_mfderiv (by simp) hL.contMDiff hL.injective_mfderiv,
    hL.isEmbedding⟩

/-- **The value of a curve in the tube** that bounds the closed braids `β₀` and `β₁`: the first one
counts with its value `H` in space. -/
theorem exists_forall_value_tubeMap (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β)
    (hs : 0 < s) (hδ : IsTubeRadius K₁ (N ∘ φ) (N' ∘ φ) δ) (hξ : IsDualField K N N' ξ)
    {J : ℝ → EndoField Phase Phase} {V : Set Phase}
    (hJ : IsTubeStructure K₁ (N ∘ φ) (N' ∘ φ) s δ (J 1) V) :
    ∃ δ₁ > 0, ∀ δ' ∈ Ioo 0 δ₁, range (tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ') ⊆ V → ∀ r ∈ Ioo 0 δ₁,
      ∀ S : ChainSystem phasePart J (phaseBrane K b g N N'), IsSheetSystem K b g N N' ξ r S →
      ∀ {closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
        {σ' : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube} {J' : EndoField (Fin 3 → ℂ) tube}
        {closes : C(Circle, OrientedFrameBundle (thickeningOrientation phaseRegion)) → Prop}
        {ψ : thickening tubeRegion → thickening phaseRegion}
        (hψ : IsOpenPart closes' σ' J' tubeBrane closes phase (J 1) (phaseBrane K b g N N')
          (tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ') ψ) {z : Scalarsˣ},
        (z : Scalars) = ↑rootVar - ↑rootVar⁻¹ → ∀ {M P Φ}, IsPhaseValue M P Φ →
        ∀ {L T} (hT : IsTubularFamily L T), IsBackwards K N L →
        ∀ {k} {H : Braid.BraidGroup k → Scalars}, IsBraidValue hT M H →
        ∀ (u : BareMap (range tubeBrane)) (β₀ β₁ : Braid.BraidGroup k), IsClean (Fin 3 → ℂ) u →
          IsEdgeHolomorphic J' u.toFun → HasBraids u β₀ β₁ →
          S.value ![rootVar ^ M, framingVar] z 1 Φ (1, hψ.push u) =
            (HahnSeries.single (-eulerCharacteristic u.carrier) 1 * H β₀ : Scalars) •
              Annulus.braidClosure 1 framingVar⁻¹ _ β₁ := by
  obtain ⟨hξs, -, δ₀, hδ₀, hξN⟩ := hξ
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_structure_tubeMap h hφ hs hδ hJ hδ₀ hξN
  obtain ⟨δ₂, hδ₂, h2⟩ := sheetHits_tubeMap (g := g) h hφ hs hξs.continuous hδ₀ fun t c c' hc hc' =>
    (hξN t c c' hc hc').1
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ' hδ' hV r hr S ⟨hS, hS'⟩ closes' σ' J' closes ψ hψ z hz
    M P Φ hΦ L T hT hL k H hH u β₀ β₁ hu hu' hb => ?_⟩
  have hi := isSmoothEmbedding_phaseBrane h
  have hψi := hψ.isEmbedding.injective
  -- the boundary link
  let w : ∀ m : thickening phaseRegion, TangentSpace (𝓡 3) m :=
    Function.extend ψ (fun m => (mfderiv (𝓡 3) (𝓡 3) ψ m vertical : EuclideanSpace ℝ (Fin 3))) 0
  have hw (m) : w (ψ m) = mfderiv (𝓡 3) (𝓡 3) ψ m vertical := hψi.extend_apply _ _ m
  obtain ⟨hb1, hb2, D, D', hD, hD', hDp, hDu⟩ := id hb
  have hl := isBoundaryLink_push hψ.contMDiff hψi hψ.preserves hψ.comm hw hDu
  -- the direction of the chains
  have h3 (m : thickening phaseRegion) (hm : phaseBrane K b g N N' m ∈ range (hψ.push u).toFun) :
      ∃ c : ℝ, 0 < c ∧ S.direction (1, 0) m = c • w m := by
    obtain ⟨p, hp⟩ := hm
    obtain ⟨m, hm, rfl⟩ := hψ.exists_eq _ _ hp
    obtain ⟨c, rfl, hc⟩ := exists_vertical_curve m
    have hm' := hψ.comm (c 0)
    have h4 := hasDerivAt_comp_vertical hc (i := phaseBrane K b g N N' ∘ ψ)
      ((hi.contMDiff.comp hψ.contMDiff).mdifferentiableAt (by simp))
    have h5 : phaseBrane K b g N N' ∘ ψ =
        tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' ∘ tubeBrane := funext fun m => (hψ.comm m).symm
    rw [mfderiv_comp _ (hi.contMDiff.mdifferentiableAt (by simp))
      (hψ.contMDiff.mdifferentiableAt (by simp)), h5] at h4
    obtain ⟨r', hr', h6⟩ := h1 δ' ⟨hδ'.1, hδ'.2.trans_le (min_le_left _ _)⟩ hV hc (ψ (c 0)) hm'.symm
      _ h4
    rw [hw]
    refine hS' 1 (ψ (c 0)) _ 0 r' hr' (h6.trans ?_)
    simp only [Real.smoothTransition.one]
    exact (add_eq_left.2 (map_zero _)).symm
  -- there are no hits
  obtain ⟨h4, h5⟩ := h2 δ' ⟨hδ'.1, hδ'.2.trans_le (min_le_right _ _)⟩ r
    ((abs_of_pos hr.1).trans_lt (hr.2.trans_le (min_le_right _ _))) u hb1
  obtain ⟨h6, h7⟩ := hS 1 (hψ.push u)
  rw [Real.smoothTransition.one] at h7
  rw [S.value_eq eventually_phasePart_eq' hi (hz ▸ hΦ.isSkeinValue) (hψ.isClean_push hu)
    (hψ.isEdgeHolomorphic_comp hu') hb2 h3 hl, Fin.prod_univ_two, h6.trans h4, h7.trans h5,
    zpow_zero, zpow_zero, mul_one, mul_one, coe_zpow_eq_single hz,
    apply_eq_of_hasBraids h hφ hs hδ'.1 hψ (a := ![rootVar ^ M, framingVar]) hΦ.isSkeinValue_space
      hΦ.apply_empty hΦ.apply_eq hL hT hH hw hu.1 hb hl]
  exact smul_smul _ _ _

end BareCurves

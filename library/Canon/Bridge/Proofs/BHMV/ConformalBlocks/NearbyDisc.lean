import Canon.Bridge.Proofs.BHMV.ConformalBlocks.DiscCoords
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.RimSqueeze
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.SideChart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDisc

/-!
# A meridian disc in a given neighbourhood of a singular one

A singular disc below a level of the collar whose rim runs once round a curve at that level,
followed by the vertical annulus over the curve, has meridian discs of the curve in every
neighbourhood.

## Main results

* `Canon.exists_meridianDisc_subset`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A chart that carries the open round cylinder onto the positive side of a function without
critical zeros meets the zero set transversally along the flat disc. -/
theorem fderiv_ne_zero_of_cylinderChart {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ) h x ≠ 0)
    {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target)
    (hzero : ∀ p ∈ e.source, h (e p) = 0 ↔ ‖p.1‖ = 1) {w : ℂ} (hw : ‖w‖ = 1)
    (hws : (w, (0 : ℝ)) ∈ e.source) : fderiv ℝ (fun y => h (e (y, 0))) w w ≠ 0 := by
  intro h0
  set p : ℂ × ℝ := (w, 0)
  let G : ℂ × ℝ → ℝ := fun q => h (e q)
  have hes := (he.contMDiffAt (e.open_source.mem_nhds hws)).mdifferentiableAt (by simp)
  have hG : DifferentiableAt ℝ G p :=
    ((hh.contMDiffAt.comp p (he.contMDiffAt (e.open_source.mem_nhds hws))).mdifferentiableAt
      (by simp)).differentiableAt
  have hwin : ∀ {k : ℝ → ℂ × ℝ} {X : ℂ × ℝ}, HasDerivAt k X 0 → k 0 = p →
      (∀ s, ‖(k s).1‖ = 1) → fderiv ℝ G p X = 0 := by
    intro k X hk hk0 hkn
    have h2 : HasDerivAt (fun s => G (k s)) (fderiv ℝ G p X) 0 :=
      hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hk hk0.symm
    refine h2.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hk.continuousAt.eventually_mem (e.open_source.mem_nhds (hk0 ▸ hws))] with s hs
    exact (hzero _ hs).2 (hkn s)
  have hV : fderiv ℝ G p ((0 : ℂ), (1 : ℝ)) = 0 :=
    hwin ((hasDerivAt_const 0 w).prodMk (hasDerivAt_id' 0)) rfl fun s => hw
  have hI : fderiv ℝ G p (w * Complex.I, (0 : ℝ)) = 0 := by
    refine hwin (k := fun s => (w * circleMap 0 1 s, 0))
        (HasDerivAt.prodMk ?_ (hasDerivAt_const 0 0))
      (by simp [p, circleMap]) fun s => by simp [hw]
    simpa [circleMap] using (hasDerivAt_circleMap (0 : ℂ) 1 0).const_mul w
  have hR : fderiv ℝ G p (w, (0 : ℝ)) = 0 := by
    have hincl : HasFDerivAt (fun y : ℂ => (y, (0 : ℝ))) ((ContinuousLinearMap.id ℝ ℂ).prod 0) w :=
      (hasFDerivAt_id w).prodMk (hasFDerivAt_const (0 : ℝ) w)
    rw [show (fun y => h (e (y, 0))) = G ∘ fun y => (y, (0 : ℝ)) from rfl,
      fderiv_comp w hG hincl.differentiableAt, hincl.fderiv] at h0
    exact h0
  have hzeroD : fderiv ℝ G p = 0 := by
    refine ContinuousLinearMap.ext fun X => ?_
    have hw' : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
    have hX : X = (X.1 / w).re • ((w, (0 : ℝ)) : ℂ × ℝ) +
        (X.1 / w).im • ((w * Complex.I, (0 : ℝ)) : ℂ × ℝ) + X.2 • ((0 : ℂ), (1 : ℝ)) := by
      refine Prod.ext ?_ (by simp)
      simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Complex.real_smul]
      calc X.1 = X.1 / w * w := (div_mul_cancel₀ _ hw').symm
        _ = ((X.1 / w).re + (X.1 / w).im * Complex.I) * w := by rw [Complex.re_add_im]
        _ = _ := by ring
    rw [hX, map_add, map_add, map_smul, map_smul, map_smul, hR, hI, hV]
    simp
  refine hreg (e p) ((hzero p hws).2 hw) ?_
  -- the differential of the chart is onto
  have hes' := (he'.contMDiffAt (e.open_target.mem_nhds (e.map_source hws))).mdifferentiableAt
    (by simp)
  have hr := mfderiv_comp (e p) (by rw [e.left_inv hws]; exact hes) hes'
  have hid : e ∘ e.symm =ᶠ[𝓝 (e p)] id :=
    eventually_of_mem (e.open_target.mem_nhds (e.map_source hws)) fun q hq => e.right_inv hq
  rw [hid.mfderiv_eq, mfderiv_id, e.left_inv hws] at hr
  have hG' := mfderiv_comp p (hh.mdifferentiableAt (by simp)) hes
  rw [show h ∘ e = G from rfl, mfderiv_eq_fderiv, hzeroD] at hG'
  refine ContinuousLinearMap.ext fun Y => ?_
  rw [show Y = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e p (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm (e p) Y) from
    DFunLike.congr_fun hr Y]
  exact (DFunLike.congr_fun hG' (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm (e p) Y)).symm

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {oP : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
  {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}

/-- A curve with a singular disc below a level of the collar has a meridian disc in every open
set that holds the singular disc and the vertical annulus over the curve above the level. -/
theorem exists_meridianDisc_subset (hc : IsBoundaryCollar oP oU c) (o : ManifoldOrientation (𝓡 2) F)
    (γ : SimpleClosedCurve (𝓡 2) F) (a : openUnitInterval) {N : Set U} (hN : IsOpen N)
    (hγN : ∀ p ∈ γ.range, ∀ r : openUnitInterval, a ≤ r → c (p, r) ∈ N)
    {D₀ : ℂ → U} (hD₀ : ContinuousOn D₀ (closedBall 0 1)) (hD₀i : InjOn D₀ (sphere 0 1))
    (hD₀N : ∀ z ∈ closedBall (0 : ℂ) 1, D₀ z ∈ N)
    (hlow : ∀ z ∈ closedBall (0 : ℂ) 1, D₀ z ∉ c '' (univ ×ˢ Ioi a))
    (hD₀rim : c '' (γ.range ×ˢ {a}) ⊆ D₀ '' sphere 0 1) :
    ∃ d : openUnitDisc → U, IsMeridianDisc hc γ d ∧ range d ⊆ N := by
  classical
  have : Nonempty F := ⟨γ 0⟩
  let T : openUnitInterval := ⟨((a : ℝ) + 1) / 2, by
    show (0 : ℝ) < _; linarith [a.2.1], by show _ < (1 : ℝ); linarith [a.2.2]⟩
  have haT : (a : ℝ) < T := by show (a : ℝ) < ((a : ℝ) + 1) / 2; linarith [a.2.2]
  obtain ⟨h, a₁, ha₁, ha₁T, hh, hreg, hhi, hlo⟩ := hc.exists_sideFunction a T haT
  obtain ⟨b, Θ, Ξ, hb, hΘc, hΘ, hΞ⟩ := hc.exists_bandCoords o γ
  set D : Set (ℂ × ℝ) := {q | q.1 ≠ 0 ∧ q.2 ∈ Ioo 0 1}
  have hDo : IsOpen D :=
    (isOpen_ne.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)
  have hsph : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z ≠ 0 := fun hz h0 => by simp [h0] at hz
  have hpos : ∀ p (r : openUnitInterval), (r : ℝ) < T → 0 < h (c (p, r)) := fun p r hr => by
    by_contra hle
    obtain ⟨p', r', hr', he⟩ := hlo _ (lt_of_le_of_lt (not_lt.1 hle) (sub_pos.2 ha₁T))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hc.injective he)
    rw [hhi p r hr'.le] at hle
    linarith
  -- the singular disc with the rim read on the unit circle
  have hrimc : ∀ z, c (b z, a) = Θ (z, (a : ℝ)) := fun z => (hΘc z a).symm
  obtain ⟨D₁, hD₁, hD₁sub, hD₁rim⟩ := exists_disc_eqOn_sphere hD₀ hD₀i
    (a := fun z => c (b z, a))
    ((hΘ.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun z hz => ⟨hsph hz, a.2⟩).congr fun z _ => hrimc z)
    (image_subset_iff.2 fun z hz => show c (b z, a) ∈ D₀ '' sphere 0 1 from
      hD₀rim ⟨(b z, a), ⟨hb ▸ mem_image_of_mem b hz, rfl⟩, rfl⟩)
  -- the open set as a manifold
  let NO : TopologicalSpace.Opens U := ⟨N, hN⟩
  let base : NO := ⟨D₀ 0, hD₀N 0 (mem_closedBall_self zero_le_one)⟩
  let lift : U → NO := fun y => if hy : y ∈ NO then ⟨y, hy⟩ else base
  have hlift : ∀ {y}, y ∈ N → (lift y).1 = y := fun {y} hy =>
    congrArg Subtype.val (dif_pos (show y ∈ NO from hy))
  have hliftc : ∀ {X : Type} [TopologicalSpace X] {φ : X → U} {s : Set X},
      ContinuousOn φ s → MapsTo φ s N → ContinuousOn (lift ∘ φ) s := by
    intro X _ φ s hφ hm
    exact IsInducing.subtypeVal.continuousOn_iff.2 (hφ.congr fun x hx => hlift (hm hx))
  -- an annulus round the rim
  set G : Set ℂ := (fun z : ℂ => (z, (T : ℝ))) ⁻¹' (D ∩ Θ ⁻¹' N)
  have hG : IsOpen G := (hΘ.continuousOn.isOpen_inter_preimage hDo hN).preimage (by fun_prop)
  obtain ⟨δ, hδ, hδG⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hG fun z hz =>
    ⟨⟨hsph hz, T.2⟩, show Θ (z, (T : ℝ)) ∈ N from
      hΘc z T ▸ hγN _ (hb ▸ mem_image_of_mem b hz) _ haT.le⟩
  set δ' := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  have hann : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 - δ') (1 + δ') → z ∈ G := fun z hz => by
    have hn : 0 < ‖z‖ := lt_trans (by linarith [min_le_right δ (1 / 2 : ℝ)]) hz.1
    refine hδG (mem_thickening_iff.2 ⟨‖z‖⁻¹ • z,
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (norm_pos_iff.1 hn)), ?_⟩)
    rw [dist_eq_norm, show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn,
      show (1 - ‖z‖⁻¹) * ‖z‖ = ‖z‖ - 1 by field_simp]
    refine lt_of_lt_of_le ?_ (min_le_left δ (1 / 2))
    exact abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let rim : ℂ → NO := fun z => lift (Θ (z, (T : ℝ)))
  have hannO : IsOpen {z : ℂ | ‖z‖ ∈ Ioo (1 - δ') (1 + δ')} :=
    isOpen_Ioo.preimage continuous_norm
  have hrimv : ∀ z ∈ G, (rim z).1 = Θ (z, (T : ℝ)) := fun z hz => hlift hz.2
  have hrims : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ rim {z | ‖z‖ ∈ Ioo (1 - δ') (1 + δ')} := fun z hz => by
    refine ((ContMDiffAt.subtypeVal_comp_iff _ _ z).1 ?_).contMDiffWithinAt
    exact ((hΘ.contMDiffAt (hDo.mem_nhds (hann z hz).1)).comp z
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt).congr_of_eventuallyEq
        ((hannO.eventually_mem hz).mono fun y hy => hrimv y (hann y hy))
  have hrimi : InjOn rim {z | ‖z‖ ∈ Ioo (1 - δ') (1 + δ')} := fun z hz z' hz' he => by
    have he' : Θ (z, (T : ℝ)) = Θ (z', (T : ℝ)) :=
      (hrimv z (hann z hz)).symm.trans ((congrArg Subtype.val he).trans (hrimv z' (hann z' hz')))
    exact congrArg Prod.fst
      ((hΞ _ (hann z hz).1).1.symm.trans ((congrArg Ξ he').trans (hΞ _ (hann z' hz').1).1))
  have hleft : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 - δ') (1 + δ') → ∃ P : NO → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (rim z) ∧ ∀ᶠ y in 𝓝 z, P (rim y) = y := fun z hz => by
    refine ⟨fun y => (Ξ y.1).1, ?_, (hannO.eventually_mem hz).mono fun y hy => ?_⟩
    · exact contDiff_fst.contMDiff.contMDiffAt.comp _
        (ContMDiffAt.comp_of_eq ((hΞ _ (hann z hz).1).2.2.2) contMDiff_subtype_val.contMDiffAt
          (hrimv z (hann z hz)))
    · show (Ξ (rim y).1).1 = y
      rw [hrimv y (hann y hy), (hΞ _ (hann y hy).1).1]
  have hrim0 : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 - δ') (1 + δ') → h (rim z).1 = 0 := fun z hz => by
    rw [hrimv z (hann z hz), hΘc z T, hhi _ _ ha₁T.le, sub_self]
  -- the disc pushed off the level inside
  let lev : ℂ → ℝ := fun z => a + ((T : ℝ) - a) * (2 * ‖z‖ - 1)
  let F₀ : ℂ → U := fun z =>
    if ‖z‖ ≤ 1 / 2 then D₁ ((2 : ℝ) • z) else Θ (‖z‖⁻¹ • z, lev z)
  have h2 : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → (2 : ℝ) • z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
    linarith
  set A : Set ℂ := closedBall 0 1 ∩ {z | 1 / 2 ≤ ‖z‖}
  have hA : ∀ z ∈ A, ‖z‖⁻¹ • z ∈ sphere (0 : ℂ) 1 ∧ lev z ∈ Icc (a : ℝ) T := fun z hz => by
    have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.1
    have h2 : 1 / 2 ≤ ‖z‖ := hz.2
    refine ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (norm_pos_iff.1 (by linarith))), ?_⟩
    simp only [lev]
    constructor <;> nlinarith
  have hAD : ∀ z ∈ A, (‖z‖⁻¹ • z, lev z) ∈ D := fun z hz =>
    ⟨hsph (hA z hz).1, a.2.1.trans_le (hA z hz).2.1, (hA z hz).2.2.trans_lt T.2.2⟩
  have hAeq : ∀ z ∈ A, ‖z‖ ≤ 1 / 2 → D₁ ((2 : ℝ) • z) = Θ (‖z‖⁻¹ • z, lev z) := fun z hz hle => by
    have hn : ‖z‖ = 1 / 2 := le_antisymm hle hz.2
    have h2z : (2 : ℝ) • z = ‖z‖⁻¹ • z := by rw [hn]; norm_num
    rw [show lev z = a by simp [lev, hn], h2z]
    exact (hD₁rim (hA z hz).1).trans (hrimc _)
  have hsplit : closedBall (0 : ℂ) 1 = (closedBall 0 1 ∩ {z | ‖z‖ ≤ 1 / 2}) ∪ A := by
    rw [← inter_union_distrib_left]
    exact (inter_eq_left.2 fun z _ => le_total ‖z‖ (1 / 2)).symm
  have hF₀c : ContinuousOn F₀ (closedBall 0 1) := by
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed
      ((hD₁.comp (continuous_const_smul (2 : ℝ)).continuousOn fun z hz => h2 z hz.2).congr
        fun z hz => if_pos hz.2)
      ((hΘ.continuousOn.comp ?_ hAD).congr fun z hz => ?_)
      (isClosed_closedBall.inter (isClosed_le continuous_norm continuous_const))
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    · refine ContinuousOn.prodMk (fun z hz => ?_) (by fun_prop)
      exact ((continuous_norm.continuousAt.inv₀
        (lt_of_lt_of_le (by norm_num) hz.2 : (0 : ℝ) < ‖z‖).ne').smul
          continuousAt_id).continuousWithinAt
    · by_cases hle : ‖z‖ ≤ 1 / 2
      · exact (if_pos hle).trans (hAeq z hz hle)
      · exact if_neg hle
  have hF₀ : ∀ z ∈ closedBall (0 : ℂ) 1, F₀ z ∈ N ∧ (‖z‖ < 1 → 0 < h (F₀ z)) := fun z hz => by
    by_cases hle : ‖z‖ ≤ 1 / 2
    · simp only [F₀, hle, if_true]
      obtain ⟨w, hw, hwz⟩ := hD₁sub (mem_image_of_mem D₁ (h2 z hle))
      rw [← hwz]
      refine ⟨hD₀N w hw, fun _ => ?_⟩
      by_contra hn
      obtain ⟨p, r, hr, he⟩ := hlo _ (lt_of_le_of_lt (not_lt.1 hn) (sub_pos.2 ha₁T))
      exact hlow w hw ⟨(p, r), ⟨trivial, show (a : ℝ) < r from ha₁.trans hr⟩, he.symm⟩
    · simp only [F₀, hle, if_false]
      have hzA : z ∈ A := ⟨hz, (not_le.1 hle).le⟩
      obtain ⟨hu, h3, h4⟩ := hA z hzA
      rw [hΘc _ ⟨lev z, (hAD z hzA).2⟩]
      refine ⟨hγN _ (hb ▸ mem_image_of_mem b hu) _ h3, fun h1 => hpos _ _ ?_⟩
      show lev z < T
      simp only [lev]
      nlinarith
  have hF1 : ∀ z : ℂ, ‖z‖ = 1 → lift (F₀ z) = rim z := fun z hz => by
    have hzv : F₀ z = Θ (z, (T : ℝ)) := by
      simp only [F₀, hz, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, if_false, inv_one, one_smul]
      refine congrArg (fun r => Θ (z, r)) ?_
      simp only [lev, hz]
      ring
    exact congrArg lift hzv
  -- the chart
  have hregN : ∀ x : NO, h x.1 = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ) (fun y : NO => h y.1) x ≠ 0 := fun x hx h0 => by
    refine hreg x.1 hx (ContinuousLinearMap.ext fun Y => ?_)
    obtain ⟨X, hX⟩ := (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) NO x).2 Y
    rw [show (fun y : NO => h y.1) = h ∘ Subtype.val from rfl,
      mfderiv_comp x (hh.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))] at h0
    rw [← hX]
    exact DFunLike.congr_fun h0 X
  have hhN : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y : NO => h y.1 := hh.comp contMDiff_subtype_val
  obtain ⟨e, hes, hes', hsrc, hsides, hrimeq⟩ :=
    Chartwise.exists_meridianChart_of_pos hhN hregN (r := 1 - δ') (R := 1 + δ')
      (by linarith [min_le_right δ (1 / 2 : ℝ)]) (by linarith) (by linarith) hrims hrimi hleft hrim0
      (hliftc hF₀c fun z hz => (hF₀ z hz).1)
      (fun z hz => by
        show 0 < h (lift (F₀ z)).1
        rw [hlift (hF₀ z (mem_closedBall_zero_iff.2 hz.le)).1]
        exact (hF₀ z (mem_closedBall_zero_iff.2 hz.le)).2 hz)
      hF1
  let O : Set ℂ := (fun z : ℂ => (z, (0 : ℝ))) ⁻¹' e.source
  have hO : IsOpen O := e.open_source.preimage (by fun_prop)
  have hmem : ∀ w ∈ closedBall (0 : ℂ) 1, (w, (0 : ℝ)) ∈ e.source := fun w hw => hsrc ⟨hw, rfl⟩
  have hfs : ∀ w ∈ O, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun w => (e (w, (0 : ℝ)) : U)) w := fun w hw =>
    contMDiff_subtype_val.contMDiffAt.comp w ((hes.contMDiffAt (e.open_source.mem_nhds hw)).comp w
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
  refine exists_meridianDisc_of_transversal hc hb hΘc hΘ hΞ (lt_trans a.2.1 ha₁) ha₁T hh hhi hN
    (fun p hp r hr => hγN p hp r (show (a : ℝ) ≤ r by linarith))
    (f := fun w => (e (w, 0) : U)) hO hmem (fun w hw => (hfs w hw).contMDiffWithinAt)
    (fun w hw => ?_) (fun w hw w' hw' he => congrArg Prod.fst
      (e.injOn (hmem w hw) (hmem w' hw') (Subtype.ext he)))
    (fun w _ => (e (w, 0)).2) (fun w hw => (hsides _ hw).1)
    (((image_image Subtype.val (fun z => e (z, (0 : ℝ))) (sphere 0 1)).symm.trans
      (congrArg (Subtype.val '' ·) hrimeq)).trans ((image_image _ _ _).trans
        (image_congr fun z hz => hrimv z (hann z (by
          rw [mem_sphere_zero_iff_norm.1 hz]; constructor <;> linarith)))))
    fun w hw => ?_
  · have hd : HasFDerivAt (fun v : ℂ => (v, (0 : ℝ))) ((ContinuousLinearMap.id ℝ ℂ).prod 0) w :=
      (hasFDerivAt_id w).prodMk (hasFDerivAt_const (0 : ℝ) w)
    have hes₁ := (hes.contMDiffAt (e.open_source.mem_nhds (hmem w hw))).mdifferentiableAt (by simp)
    have hes₂ := (hes'.contMDiffAt (e.open_target.mem_nhds
      (e.map_source (hmem w hw)))).mdifferentiableAt (by simp)
    have hid : e.symm ∘ e =ᶠ[𝓝 (w, (0 : ℝ))] id :=
      eventually_of_mem (e.open_source.mem_nhds (hmem w hw)) fun q hq => e.left_inv hq
    have hl := mfderiv_comp (w, (0 : ℝ)) hes₂ hes₁
    rw [hid.mfderiv_eq, mfderiv_id] at hl
    show Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (Subtype.val ∘ (e ∘ fun v : ℂ => (v, (0 : ℝ)))) w)
    rw [mfderiv_comp w ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hes₁.comp w hd.differentiableAt.mdifferentiableAt),
      mfderiv_comp w hes₁ hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
    refine (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) NO _).1.comp
      (Injective.comp (f := (ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ)) (fun u v huv => ?_)
        fun u v huv => congrArg Prod.fst huv)
    exact (DFunLike.congr_fun hl u).trans ((congrArg _ huv).trans (DFunLike.congr_fun hl v).symm)
  · exact fderiv_ne_zero_of_cylinderChart hhN hregN hes hes' (fun p hp => (hsides p hp).2)
      (mem_sphere_zero_iff_norm.1 hw) (hmem w (sphere_subset_closedBall hw))

end Canon

end

/-
A splitting of the three-sphere read in space for the sweep.
-/
import Canon.Bridge.Proofs.Waldhausen.Sweep.Endpoint
import Canon.Bridge.Proofs.Waldhausen.Sweep.SideDiscs
import Canon.Bridge.Proofs.Waldhausen.Sweep.SurfaceClasses
import Canon.Lemmas.Kirby.SplitUnknotSphere
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Regular.LevelSet
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The transfer of a splitting to space

Seen from a point of its positive side off a compressing disc, a free splitting of the three-sphere
of genus at least two is the zero set of a regular function on space, with the same sides, four
independent maps to the circle, a smooth compressing disc in either side, and bands that go back
to bands of the sphere.

## Main results

* `WaldhausenSphere.Sweep.exists_sphereTransfer`
-/

open Set Metric Filter Function Topology Canon Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere.Sweep

/-- Stereographic coordinates with a given pole. -/
theorem exists_stereo (q : SphereThree) :
    ∃ (τ : EuclideanSpace ℝ (Fin 3) → SphereThree) (π : SphereThree → EuclideanSpace ℝ (Fin 3)),
      ContMDiff (𝓡 3) (𝓡 3) ∞ τ ∧
      Topology.IsOpenEmbedding τ ∧ (∀ x, τ x ≠ q) ∧ (∀ x, π (τ x) = x) ∧
      ∀ y, y ≠ q → τ (π y) = y ∧ ContMDiffAt (𝓡 3) (𝓡 3) ∞ π y := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  set p := Knot.spherePole
  set A := (ℝ ∙ ((p : EuclideanSpace ℝ (Fin 4)) - q))ᗮ.reflection
  set M := Manifold.sphereDiffeomorph (n := 3) A
  have hMp : M p = q := Subtype.ext (Submodule.reflection_sub (by simp))
  have hM : ∀ y, y ≠ q → M.symm y ≠ p := fun y hy h => hy (by rw [← hMp, ← h, M.apply_symm_apply])
  refine ⟨M ∘ Knot.stereoInv, fun y => Knot.stereoProj (M.symm y : EuclideanSpace ℝ (Fin 4)),
    (M.contMDiff.of_le le_top).comp Knot.contMDiff_stereoInv,
    M.toHomeomorph.isOpenEmbedding.comp Knot.isOpenEmbedding_stereoInv,
    fun x h => Knot.stereoInv_ne_spherePole x (M.injective (h.trans hMp.symm)), fun x => ?_,
    fun y hy => ⟨?_, ?_⟩⟩
  · show Knot.stereoProj (M.symm (M (Knot.stereoInv x)) : EuclideanSpace ℝ (Fin 4)) = x
    rw [M.symm_apply_apply, Knot.stereoProj_stereoInv]
  · show M (Knot.stereoInv (Knot.stereoProj (M.symm y : EuclideanSpace ℝ (Fin 4)))) = y
    rw [Knot.stereoInv_stereoProj_of_ne_spherePole (hM y hy), M.apply_symm_apply]
  · exact (Kirby.contMDiffAt_stereoProj_coe
      (Knot.apply_three_ne_one_of_ne_spherePole (hM y hy))).comp y
        (M.symm.contMDiff.contMDiffAt.of_le le_top)

variable {h : SphereThree → ℝ} {τ : EuclideanSpace ℝ (Fin 3) → SphereThree}
  {π : SphereThree → EuclideanSpace ℝ (Fin 3)}
    {q : SphereThree}

/-- The zeros seen from a pole off them are the zeros on the sphere. -/
def zerosHomeomorph (hτ : ContMDiff (𝓡 3) (𝓡 3) ∞ τ) (hπτ : ∀ x, π (τ x) = x) (hq : h q ≠ 0)
    (hπ : ∀ y, y ≠ q → τ (π y) = y ∧ ContMDiffAt (𝓡 3) (𝓡 3) ∞ π y) :
    {x // (h ∘ τ) x = 0} ≃ₜ {y // h y = 0} where
  toFun x := ⟨τ x.1, x.2⟩
  invFun y := ⟨π y.1, by
    show h (τ (π y.1)) = 0
    rw [(hπ _ fun e => hq (e ▸ y.2)).1]
    exact y.2⟩
  left_inv x := Subtype.ext (hπτ _)
  right_inv y := Subtype.ext (hπ _ fun e => hq (e ▸ y.2)).1
  continuous_toFun :=
    IsInducing.subtypeVal.continuous_iff.2 (hτ.continuous.comp continuous_subtype_val)
  continuous_invFun :=
    IsInducing.subtypeVal.continuous_iff.2 (continuous_iff_continuousAt.2 fun y =>
      (hπ _ fun e => hq (e ▸ y.2)).2.continuousAt.comp continuous_subtype_val.continuousAt)

/-- A band of the picture in space is carried to a band of the splitting. -/
theorem exists_band_of_stereo (hτ : ContMDiff (𝓡 3) (𝓡 3) ∞ τ) (hπτ : ∀ x, π (τ x) = x)
    (hτq : ∀ x, τ x ≠ q) (hq : h q ≠ 0)
    (hπ : ∀ y, y ≠ q → τ (π y) = y ∧ ContMDiffAt (𝓡 3) (𝓡 3) ∞ π y) (a : Band (h ∘ τ)) :
    ∃ b : Band h, b.core = τ '' a.core ∧ (a.IsEssential → b.IsEssential) ∧
      ∀ S : Set SphereThree, a.IsNullIn (τ ⁻¹' S) → b.IsNullIn S := by
  let b : Band h :=
    { toFun := fun z => τ (a.toFun z)
      contMDiffOn := hτ.comp_contMDiffOn a.contMDiffOn
      injOn := fun z hz w hw e => a.injOn hz hw ((hπτ _).symm.trans ((congrArg π e).trans (hπτ _)))
      exists_leftInverse := fun z hz => by
        obtain ⟨P, hP, hPa⟩ := a.exists_leftInverse z hz
        refine ⟨P ∘ π, ContMDiffAt.comp (g := P) _ (by rw [hπτ]; exact hP) (hπ _ (hτq _)).2, ?_⟩
        filter_upwards [hPa] with v hv
        rw [comp_apply, hπτ, hv]
      map_eq_zero := a.map_eq_zero }
  refine ⟨b, (image_image τ a.toFun _).symm, fun ha hb => ha ?_, fun S ⟨F, hF, hFS, hFa⟩ =>
    ⟨τ ∘ F, hτ.continuous.comp_continuousOn hF, hFS, fun z hz => congrArg τ (hFa hz)⟩⟩
  let φ : C({y // h y = 0}, {x // (h ∘ τ) x = 0}) :=
    ((zerosHomeomorph hτ hπτ hq hπ).symm : C(_, _))
  rw [show a.loop = φ.comp b.loop from ContinuousMap.ext fun z => Subtype.ext (hπτ _).symm]
  exact hb.comp_right φ

/-- A smooth disc of the sphere off the pole is a compressing disc in space. -/
theorem exists_compressingDisc_of_stereo (hτ : ContMDiff (𝓡 3) (𝓡 3) ∞ τ)
    (hπ : ∀ y, y ≠ q → τ (π y) = y ∧ ContMDiffAt (𝓡 3) (𝓡 3) ∞ π y)
    (G : RegularFunction) (hG : G.toFun = h ∘ τ) {T : Set SphereThree}
    {D : ℂ → SphereThree} {U : Set ℂ} (hU : IsOpen U) (hBU : closedBall 0 1 ⊆ U)
    (hD : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ D U) (hinj : InjOn D (closedBall 0 1))
    (hleft : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ L : SphereThree → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ L (D z) ∧ ∀ᶠ v in 𝓝 z, L (D v) = v)
    (hrim : ∀ z ∈ sphere (0 : ℂ) 1, h (D z) = 0 ∧ fderiv ℝ (h ∘ D) z ≠ 0)
    (hball : ∀ z ∈ ball (0 : ℂ) 1, h (D z) ≠ 0) (hT : MapsTo D (closedBall 0 1) T)
    (hspan : ¬ SpansIn D {x | h x = 0}) (hqD : q ∉ D '' closedBall 0 1) :
    ∃ D', IsCompressingDisc G (τ ⁻¹' T) D' := by
  set U' := U ∩ D ⁻¹' {q}ᶜ
  have hU' : IsOpen U' := hD.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have hBU' : closedBall 0 1 ⊆ U' := fun z hz => ⟨hBU hz, fun e => hqD ⟨z, hz, e⟩⟩
  have heq : ∀ z ∈ U', τ (π (D z)) = D z := fun z hz => (hπ _ hz.2).1
  have hD' : ContDiffOn ℝ ∞ (π ∘ D) U' := contMDiffOn_iff_contDiffOn.1 fun z hz =>
    ((hπ _ hz.2).2.comp z (hD.contMDiffAt (hU.mem_nhds hz.1))).contMDiffWithinAt
  refine ⟨π ∘ D, ⟨U', hU', hBU', hD'⟩, fun z hz w hw e => hinj hz hw (by
    rw [← heq z (hBU' hz), ← heq w (hBU' hw)]
    exact congrArg τ e), fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun hs => hspan ?_⟩
  · obtain ⟨L, hL, hLD⟩ := hleft z hz
    have hd := ((hD'.contDiffAt (hU'.mem_nhds (hBU' hz))).differentiableAt (by simp)).hasFDerivAt
    have hLs : ContDiffAt ℝ ∞ (L ∘ τ) ((π ∘ D) z) := contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp (g := L) _ (by rw [comp_apply, heq z (hBU' hz)]; exact hL) hτ.contMDiffAt)
    have hid : HasFDerivAt ((L ∘ τ) ∘ π ∘ D) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq (by
        filter_upwards [hLD, hU'.mem_nhds (hBU' hz)] with v hv hv'
        simp only [comp_apply, heq v hv', hv, id])
    have := ((hLs.differentiableAt (by simp)).hasFDerivAt.comp z hd).unique hid
    exact Function.LeftInverse.injective (g := fderiv ℝ (L ∘ τ) ((π ∘ D) z))
      fun v => DFunLike.congr_fun this v
  · rw [hG, comp_apply, comp_apply, heq z (hBU' (sphere_subset_closedBall hz))]
    exact (hrim z hz).1
  · rw [hG, show fderiv ℝ ((h ∘ τ) ∘ π ∘ D) z = fderiv ℝ (h ∘ D) z from EventuallyEq.fderiv_eq
      (eventually_of_mem (hU'.mem_nhds (hBU' (sphere_subset_closedBall hz))) fun v hv =>
        congrArg h (heq v hv))]
    exact (hrim z hz).2
  · rw [hG, comp_apply, comp_apply, heq z (hBU' (ball_subset_closedBall hz))]
    exact hball z hz
  · show τ (π (D z)) ∈ T
    rw [heq z (hBU' hz)]
    exact hT hz
  · exact (hs.map hτ.continuous.continuousOn (U := {x | h x = 0})
      fun x (hx : G.toFun x = 0) => by rwa [hG] at hx).congr
      fun z hz => heq z (hBU' (sphere_subset_closedBall hz))

/-- A free splitting of genus at least two of the three-sphere read in space. -/
theorem exists_sphereTransfer {h : SphereThree → ℝ} (hh : IsFreeSplitting h) {g : ℕ}
    (hgen : HasGenus h g) (hg : 2 ≤ g) :
    ∃ G : RegularFunction, IsCompact {x | G.toFun x = 0} ∧ IsConnected {x | G.toFun x = 0} ∧
      (∃ e : Fin 4 → G.ZeroSet → Circle, (∀ j, Continuous (e j)) ∧
        ∀ n : Fin 4 → ℤ, n ≠ 0 → ¬ HasLift (combination e n) univ) ∧
      (∃ D, IsCompressingDisc G {x | G.toFun x ≤ 0} D) ∧
      (∃ D, IsCompressingDisc G {x | 0 ≤ G.toFun x} D) ∧
      ∃ τ : EuclideanSpace ℝ (Fin 3) → SphereThree, Injective τ ∧ (∀ x, h (τ x) = G.toFun x) ∧
        ∀ a : Band G.toFun, ∃ b : Band h, b.core = τ '' a.core ∧
          (a.IsEssential → b.IsEssential) ∧
          (a.IsNullIn {x | G.toFun x ≤ 0} → b.IsNullIn {x | h x ≤ 0}) ∧
          (a.IsNullIn {x | 0 ≤ G.toFun x} → b.IsNullIn {x | 0 ≤ h x}) := by
  obtain ⟨φ⟩ := nonempty_homeomorph_of_hasGenus hgen
  have hside : Chartwise.IsCompactSide h :=
    ⟨hh.contMDiff, hh.regular,
      (isClosed_le continuous_const hh.contMDiff.continuous).isCompact⟩
  have hside' : Chartwise.IsCompactSide fun x => -h x :=
    ⟨hh.contMDiff.neg, fun x hx => by
      rw [show (fun x => -h x) = -h from rfl, mfderiv_neg]
      exact fun h0 => hh.regular x (neg_eq_zero.1 hx) (neg_eq_zero.1 h0),
      (isClosed_le continuous_const hh.contMDiff.neg.continuous).isCompact⟩
  -- the two discs
  obtain ⟨γ, hγ, hjγ⟩ := exists_essential_loop (by omega) φ hh.isFreeGroup_nonneg
    ⟨fun x => ⟨x.1, x.2.ge⟩, by fun_prop⟩
  obtain ⟨D₁, U₁, q, hU₁, hB₁, hD₁, hi₁, hl₁, hr₁, hp₁, hs₁, hq, hqD⟩ :=
    exists_sideDisc hside hγ (fun _ => rfl) hjγ
  obtain ⟨γ', hγ', hjγ'⟩ := exists_essential_loop (by omega) φ hh.isFreeGroup_nonpos
    ⟨fun x => ⟨x.1, x.2.le⟩, by fun_prop⟩
  let flip : C({x // h x = 0}, {x // -h x = 0}) :=
    ⟨fun x => ⟨x.1, neg_eq_zero.2 x.2⟩, by fun_prop⟩
  let unflip : C({x // -h x = 0}, {x // h x = 0}) :=
    ⟨fun x => ⟨x.1, neg_eq_zero.1 x.2⟩, by fun_prop⟩
  let turn : C({x // h x ≤ 0}, {x // 0 ≤ -h x}) :=
    ⟨fun x => ⟨x.1, neg_nonneg.2 x.2⟩, by fun_prop⟩
  obtain ⟨D₂, U₂, -, hU₂, hB₂, hD₂, hi₂, hl₂, hr₂, hp₂, hs₂, -, -⟩ :=
    exists_sideDisc hside' (γ := flip.comp γ') (fun hn => hγ' (by
        rw [show γ' = unflip.comp (flip.comp γ') from ContinuousMap.ext fun z => rfl]
        exact hn.comp_right unflip))
      (j := ⟨fun x => ⟨x.1, x.2.ge⟩, by fun_prop⟩) (fun _ => rfl) (hjγ'.comp_right turn)
  have hqD₂ : q ∉ D₂ '' closedBall 0 1 := by
    rintro ⟨z, hz, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · linarith [hp₂ z (mem_ball_zero_iff.2 hlt)]
    · linarith [(hr₂ z (mem_sphere_zero_iff_norm.2 heq)).1]
  -- the picture
  obtain ⟨τ, π, hτ, hemb, hτq, hπτ, hπ⟩ := exists_stereo q
  let G : RegularFunction :=
    { toFun := h ∘ τ
      contDiff := contMDiff_iff_contDiff.1 (hh.contMDiff.comp hτ)
      fderiv_ne_zero := fun x hx hd => hh.regular (τ x) hx (by
        have hev : h =ᶠ[𝓝 (τ x)] (h ∘ τ) ∘ π := by
          filter_upwards [isOpen_compl_singleton.mem_nhds (hτq x)] with y hy
          exact (congrArg h (hπ y hy).1).symm
        have hG : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (h ∘ τ) (π (τ x))
            (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
          rw [hπτ, ← hd]
          exact ((contMDiff_iff_contDiff.1 (hh.contMDiff.comp hτ)).differentiable (by simp)
            x).hasFDerivAt.hasMFDerivAt
        rw [hev.mfderiv_eq,
          (hG.comp (τ x) ((hπ _ (hτq x)).2.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
        exact ContinuousLinearMap.zero_comp _) }
  have hzero : {x | G.toFun x = 0} = τ ⁻¹' {y | h y = 0} := rfl
  have hrange : {y | h y = 0} ⊆ range τ := fun y (hy : h y = 0) =>
    ⟨π y, (hπ y fun e => by rw [e] at hy; linarith).1⟩
  let ζ : G.ZeroSet ≃ₜ {y // h y = 0} := zerosHomeomorph hτ hπτ hq.ne' hπ
  refine ⟨G, ?_, ?_, exists_four_circleMaps hg (ζ.trans φ), ?_, ?_, τ, hemb.injective,
    fun _ => rfl, fun a => ?_⟩
  · rw [hzero]
    exact hemb.isInducing.isCompact_preimage'
      (isClosed_eq hh.contMDiff.continuous continuous_const).isCompact hrange
  · rw [hzero]
    exact hh.isConnected_zeros.preimage_of_isOpenMap hemb.injective hemb.isOpenMap hrange
  · refine exists_compressingDisc_of_stereo hτ hπ G rfl (T := {y | h y ≤ 0}) hU₂ hB₂ hD₂ hi₂ hl₂
      (fun z hz => ⟨neg_eq_zero.1 (hr₂ z hz).1, fun hd => (hr₂ z hz).2 (by
        rw [show (fun x => -h x) ∘ D₂ = -(h ∘ D₂) from rfl, fderiv_neg, hd, neg_zero])⟩)
      (fun z hz => (neg_pos.1 (hp₂ z hz)).ne) (fun z hz => ?_)
      (by simpa only [neg_eq_zero] using hs₂) hqD₂
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · exact (neg_pos.1 (hp₂ z (mem_ball_zero_iff.2 hlt))).le
    · exact (neg_eq_zero.1 (hr₂ z (mem_sphere_zero_iff_norm.2 heq)).1).le
  · refine exists_compressingDisc_of_stereo hτ hπ G rfl (T := {y | 0 ≤ h y}) hU₁ hB₁ hD₁ hi₁ hl₁
      hr₁ (fun z hz => (hp₁ z hz).ne') (fun z hz => ?_) hs₁ hqD
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · exact (hp₁ z (mem_ball_zero_iff.2 hlt)).le
    · exact (hr₁ z (mem_sphere_zero_iff_norm.2 heq)).1.ge
  · obtain ⟨b, hb, hess, hnull⟩ := exists_band_of_stereo hτ hπτ hτq hq.ne' hπ a
    exact ⟨b, hb, hess, hnull {y | h y ≤ 0}, hnull {y | 0 ≤ h y}⟩

end WaldhausenSphere.Sweep

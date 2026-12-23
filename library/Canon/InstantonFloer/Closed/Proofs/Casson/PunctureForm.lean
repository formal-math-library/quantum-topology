/-
The two-form at the puncture of a collar along a family of flat connections.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.AngularStep
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarTube
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The puncture part of the slab forms

Two functions `W`, `P` of the disc whose cross product of differentials lives in a smaller disc
give, against parallel functions of a family of flat connections, one-forms `-W dP ⊗ η` on the
tube, and their curls extend by zero to two-forms on the slab: closed, supported over the disc,
with the density as their only component, and continuous in the family.

## Main results

* `FarTopology.InstantonClosed.Casson.fderiv_mul_fderiv_antisymm`: the rotation of `-W dP`.
* `FarTopology.InstantonClosed.Casson.sum_layerMinor_mul_cross`: a cross product against minors.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_punctureForm`: the two-forms.
-/

open InstantonFloer.Closed Set Filter Metric
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- **The rotation of `-W dP`** is minus the cross product of the differentials. -/
theorem fderiv_mul_fderiv_antisymm {W P : E2 → ℝ} (hW : ContDiff ℝ ∞ W) (hP : ContDiff ℝ ∞ P)
    (v a b : E2) :
    fderiv ℝ (fun y => -(W y * fderiv ℝ P y b)) v a -
        fderiv ℝ (fun y => -(W y * fderiv ℝ P y a)) v b =
      -(fderiv ℝ W v a * fderiv ℝ P v b - fderiv ℝ W v b * fderiv ℝ P v a) := by
  have hsym := (hP.contDiffAt (x := v)).isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.2 le_top)
  have hDP : DifferentiableAt ℝ (fderiv ℝ P) v :=
    ((hP.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) v
  have h2 : ∀ x y, fderiv ℝ (fun w => -(W w * fderiv ℝ P w x)) v y =
      -(fderiv ℝ W v y * fderiv ℝ P v x + W v * fderiv ℝ (fderiv ℝ P) v y x) := fun x y => by
    rw [fderiv_fun_neg, fderiv_fun_mul (hW.differentiable (by simp) v)
      (hDP.clm_apply (differentiableAt_const x)), fderiv_clm_apply hDP (differentiableAt_const x)]
    simp
    ring
  rw [h2, h2, hsym.eq a b]
  ring

section Minors

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : P → M}

/-- **A cross product against the minors** is the wedge of the two pull-backs. -/
theorem sum_layerMinor_mul_cross (t u w : P) (X Y : Fin 3 → ℝ) :
    ∑ c, layerMinor e φ t u w c * (X (c + 1) * Y (c + 2) - X (c + 2) * Y (c + 1)) =
      (∑ c, layerCoeff e φ t u c * X c) * (∑ c, layerCoeff e φ t w c * Y c) -
        (∑ c, layerCoeff e φ t w c * X c) * (∑ c, layerCoeff e φ t u c * Y c) := by
  simp only [layerMinor, Fin.sum_univ_three,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

end Minors

namespace CollarLayers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o o' : Manifold.Orientation (𝓡 3) M} {g : ℕ} (C : CollarLayers o g)
  {e : OrientedFrame o'} {Q : Type*} [TopologicalSpace Q] {F₃ : Type*} [AddCommGroup F₃]
  [Module ℝ F₃]

/-- **The two-forms at the puncture.**  The functions `Wc`, `Pc` of compact support are `W`, `P`
on the disc of radius `r₃`, and their density vanishes outside that of radius `r₂`.  The unit
gauges `k` make the family flat on the tube and `K` gives the parallel values. -/
theorem exists_punctureForm {A : Q → Form M} (hA : ∀ q, IsConnection (A q)) {a₁ b₁ : ℝ}
    {θ : ℝ → ℝ} {J : Set ℝ} (hJ : IsCompact J) (hθ0 : ∀ t ∉ J, θ t = 0) (hθs : ContDiff ℝ ∞ θ)
    (hθ1 : ∀ t ∈ Ioo a₁ b₁, θ =ᶠ[𝓝 t] fun _ => 1)
    {W P Wc Pc : E2 → ℝ} (hW : ContDiff ℝ ∞ W) (hP : ContDiff ℝ ∞ P) {D : Set E2}
    (hD : IsCompact D) (hWc : ContDiff ℝ ∞ Wc) (hPc : ContDiff ℝ ∞ Pc)
    (hW0 : ∀ v ∉ D, Wc v = 0) (hP0 : ∀ v ∉ D, Pc v = 0) {r₂ r₃ : ℝ} (hr₂ : 0 ≤ r₂) (hr : r₂ < r₃)
    (hWP : ∀ v ∈ closedBall (0 : E2) r₃, Wc v = W v ∧ Pc v = P v)
    (hout : ∀ v, r₂ < ‖v‖ → puncDensity W P v = 0)
    {T : Set M} (hT : IsOpen T)
    (hTube : C.heightMap C.disc '' (Ioo a₁ b₁ ×ˢ ball (0 : E2) r₃) ⊆ T)
    (hAc : ∀ c, ContinuousOn (fun p : Q × M => A p.1 c p.2) (univ ×ˢ T))
    {k : Q → M → unitary ℍ[ℝ]} (hk : ∀ q, IsUnitGauge e (A q) T (k q))
    (hkc : ContinuousOn (fun p : Q × M => (k p.1 p.2 : ℍ[ℝ])) (univ ×ˢ T))
    {K : Q → F₃ →ₗ[ℝ] ℍ[ℝ]} (hKre : ∀ q u, (K q u).re = 0)
    (hKc : ∀ u, Continuous fun q => K q u) :
    ∃ β : Q → F₃ →ₗ[ℝ] Form M,
      (∀ q u c, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (β q u c) (C.heights (Ioo a₁ b₁))) ∧
      (∀ q u c, ∀ x ∈ C.heights (Ioo a₁ b₁), (β q u c x).re = 0) ∧
      (∀ u c, ContinuousOn (fun p : Q × M => β p.1 u c p.2) (univ ×ˢ C.heights (Ioo a₁ b₁))) ∧
      (∀ u c i, ContinuousOn (fun p : Q × M => e.deriv i (β p.1 u c) p.2)
        (univ ×ˢ C.heights (Ioo a₁ b₁))) ∧
      (∀ q u, ∀ x ∈ C.heights (Ioo a₁ b₁), covAdjoint e (A q) (β q u) x = 0) ∧
      (∀ q u, ∀ p, p ∉ C.disc '' closedBall (0 : E2) r₃ → ∀ t ∈ Ioo a₁ b₁,
        ∀ c, β q u c (C.collar (p, t)) = 0) ∧
      (∀ q u, ∀ s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r₃,
        (∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 1)
            (layerVec 2) c • β q u c (C.collar (C.disc s.2, s.1)) = puncDensity W P s.2 •
              transportVector (k q (C.collar (C.disc s.2, s.1))) (K q u)) ∧
        (∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 0)
            (layerVec 1) c • β q u c (C.collar (C.disc s.2, s.1)) = 0) ∧
        ∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 0)
            (layerVec 2) c • β q u c (C.collar (C.disc s.2, s.1)) = 0) ∧
      ∀ q u, ∀ s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r₃, ∀ c,
        starCovCurl e (A q) (fun a x => -(C.tubeFun θ Wc x *
            Manifold.frameDeriv e.toFun a (C.tubeFun θ Pc) x) • transportVector (k q x) (K q u)) c
          (C.collar (C.disc s.2, s.1)) = β q u c (C.collar (C.disc s.2, s.1)) := by
  set φ : ℝ × E2 → M := fun s => C.collar (C.disc s.2, s.1) with hφdef
  have hφ : ContMDiff 𝓘(ℝ, ℝ × E2) (𝓡 3) ∞ φ :=
    C.contMDiff_heightMap C.isLocalDiffeomorph_disc.contMDiff
  -- the cut-off inside the disc
  let bump : ContDiffBump (0 : E2) :=
    ⟨(2 * r₂ + r₃) / 3, (r₂ + 2 * r₃) / 3, by linarith, by linarith⟩
  have hρ0 : ∀ v ∉ closedBall (0 : E2) bump.rOut, bump v = 0 := fun v hv =>
    bump.zero_of_le_dist (not_le.1 hv).le
  set Wf : M → ℝ := C.tubeFun θ Wc
  set Pf : M → ℝ := C.tubeFun θ Pc
  set χ : M → ℝ := C.tubeFun θ bump
  have hWs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Wf := C.contMDiff_tubeFun hJ hD hθ0 hW0 hθs hWc
  have hPs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Pf := C.contMDiff_tubeFun hJ hD hθ0 hP0 hθs hPc
  have hχs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ :=
    C.contMDiff_tubeFun hJ (isCompact_closedBall 0 bump.rOut) hθ0 hρ0 hθs bump.contDiff
  let cross : Fin 3 → M → ℝ := fun c x =>
    Manifold.frameDeriv e.toFun (c + 1) Wf x * Manifold.frameDeriv e.toFun (c + 2) Pf x -
      Manifold.frameDeriv e.toFun (c + 2) Wf x * Manifold.frameDeriv e.toFun (c + 1) Pf x
  set g₂ : Fin 3 → M → ℝ := fun c x => -(χ x * cross c x)
  have hg₂ : ∀ c, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (g₂ c) := fun c =>
    (hχs.mul (((contMDiff_frameDeriv_real (e := e) hWs _).mul
      (contMDiff_frameDeriv_real (e := e) hPs _)).sub
      ((contMDiff_frameDeriv_real (e := e) hWs _).mul
        (contMDiff_frameDeriv_real (e := e) hPs _)))).neg
  let η : Q → F₃ → M → ℍ[ℝ] := fun q u x => transportVector (k q x) (K q u)
  have hη : ∀ q u, IsPrimitiveOn e (A q) 0 T (η q u) := fun q u =>
    isPrimitiveOn_transportVector hT (hk q) (hKre q u)
  have hpar : ∀ q u, ∀ x ∈ T, ∀ a, covDeriv e (A q) (η q u) a x = 0 := fun q u x hx a =>
    ((hη q u x hx).2.2 a).trans rfl
  let β : Q → F₃ →ₗ[ℝ] Form M := fun q =>
    { toFun := fun u c x => g₂ c x • η q u x
      map_add' := fun u v => funext fun c => funext fun x => by
        simp [η, transportVector_add]
      map_smul' := fun r u => funext fun c => funext fun x => by
        simp [η, transportVector, smul_comm r] }
  -- at each height of the slab a point is in the open tube or the form vanishes about it
  have hcases : ∀ x ∈ C.heights (Ioo a₁ b₁),
      (∃ s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r₃, φ s = x) ∨ ∀ c, g₂ c =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    by_cases hK : x ∈ C.heightMap C.disc '' (J ×ˢ closedBall (0 : E2) bump.rOut)
    · obtain ⟨s, ⟨-, hs⟩, rfl⟩ := hK
      refine Or.inl ⟨s, ⟨?_, closedBall_subset_ball (by simp only [bump]; linarith) hs⟩, rfl⟩
      exact C.collar_mem_heights.1 hx
    · exact Or.inr fun c => (C.tubeFun_eventuallyEq_zero hJ (isCompact_closedBall 0 _) hθ0 hρ0
        hK).mono fun y hy => by simp only [g₂, show χ y = 0 from hy, zero_mul, neg_zero]
  have hmemT : ∀ s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r₃, φ s ∈ T := fun s hs =>
    hTube ⟨s, hs, rfl⟩
  -- the components against the minors
  have hrot : ∀ v ∈ ball (0 : E2) r₃, ∀ a b : E2,
      fderiv ℝ Wc v a * fderiv ℝ Pc v b - fderiv ℝ Wc v b * fderiv ℝ Pc v a =
        fderiv ℝ W v a * fderiv ℝ P v b - fderiv ℝ W v b * fderiv ℝ P v a := by
    intro v hv a b
    have hev : ∀ᶠ y in 𝓝 v, Wc y = W y ∧ Pc y = P y :=
      eventually_of_mem (isOpen_ball.mem_nhds hv) fun y hy => hWP y (ball_subset_closedBall hy)
    rw [EventuallyEq.fderiv_eq (hev.mono fun y hy => hy.1),
      EventuallyEq.fderiv_eq (hev.mono fun y hy => hy.2)]
  have hsum : ∀ s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r₃, ∀ u w : ℝ × E2,
      ∑ c, layerMinor e φ s u w c * g₂ c (φ s) = -(bump s.2 *
        (fderiv ℝ W s.2 u.2 * fderiv ℝ P s.2 w.2 - fderiv ℝ W s.2 w.2 * fderiv ℝ P s.2 u.2)) := by
    intro s hs u w
    have hd : ∀ {F : E2 → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (C.tubeFun θ F) → ContDiff ℝ ∞ F →
        ∀ x : ℝ × E2, ∑ a, layerCoeff e φ s x a *
          Manifold.frameDeriv e.toFun a (C.tubeFun θ F) (φ s) = fderiv ℝ F s.2 x.2 :=
      fun hF hF' x =>
        C.sum_layerCoeff_smul_frameDeriv_tubeFun hF (hF'.differentiable (by simp)) (hθ1 _ hs.1) x
    have hχ : χ (φ s) = bump s.2 :=
      (C.tubeFun_apply θ _ s).trans (by rw [(hθ1 _ hs.1).self_of_nhds, one_mul])
    calc ∑ c, layerMinor e φ s u w c * g₂ c (φ s)
        = -(χ (φ s) * ∑ c, layerMinor e φ s u w c * cross c (φ s)) := by
          simp only [g₂, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun c _ => by ring
      _ = _ := by
          rw [sum_layerMinor_mul_cross s u w (fun c => Manifold.frameDeriv e.toFun c Wf (φ s))
            fun c => Manifold.frameDeriv e.toFun c Pf (φ s)]
          simp only [Wf, Pf, hd hWs hWc, hd hPs hPc, hχ, hrot _ hs.2]
  have hbump : ∀ v : E2, bump v * puncDensity W P v = puncDensity W P v := fun v => by
    by_cases hv : ‖v‖ ≤ r₂
    · rw [bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hv.trans
        (show r₂ ≤ (2 * r₂ + r₃) / 3 by linarith))), one_mul]
    · rw [hout v (not_le.1 hv), mul_zero]
  have hdens : ∀ v, puncDensity W P v =
      -(fderiv ℝ W v (EuclideanSpace.single 0 1) * fderiv ℝ P v (EuclideanSpace.single 1 1) -
        fderiv ℝ W v (EuclideanSpace.single 1 1) * fderiv ℝ P v (EuclideanSpace.single 0 1)) :=
    fun v => fderiv_mul_fderiv_antisymm hW hP v _ _
  have hminor : ∀ q u, ∀ s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r₃,
      (∑ c, layerMinor e φ s (layerVec 1) (layerVec 2) c • β q u c (φ s) =
          puncDensity W P s.2 • η q u (φ s)) ∧
        (∑ c, layerMinor e φ s (layerVec 0) (layerVec 1) c • β q u c (φ s) = 0) ∧
        ∑ c, layerMinor e φ s (layerVec 0) (layerVec 2) c • β q u c (φ s) = 0 := by
    intro q u s hs
    simp only [β, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, ← Finset.sum_smul, hsum s hs]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hbump, hdens]
      congr 1
      simp [layerVec]
      ring
    all_goals simp [layerVec]
  refine ⟨β, fun q u c x hx => ?_, fun q u c x _ => ?_, fun u c => ?_, fun u c i => ?_,
    fun q u x hx => ?_, fun q u p hp t ht c => ?_, hminor, fun q u s hs c => ?_⟩
  · rcases hcases x hx with ⟨s, hs, rfl⟩ | h
    · exact ((hg₂ c (φ s)).smul (hη q u _ (hmemT s hs)).1).contMDiffWithinAt
    · exact ((contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq
        ((h c).mono fun y hy => show g₂ c y • η q u y = 0 by simp [hy])).contMDiffWithinAt
  · show (g₂ c x • η q u x).re = 0
    simp [η, re_transportVector _ (hKre q u)]
  · rintro ⟨q, x⟩ ⟨-, hx⟩
    refine ContinuousAt.continuousWithinAt ?_
    rcases hcases x hx with ⟨s, hs, rfl⟩ | h
    · have hc : ContinuousAt (fun p : Q × M => (k p.1 p.2 : ℍ[ℝ])) (q, φ s) :=
        hkc.continuousAt ((isOpen_univ.prod hT).mem_nhds ⟨trivial, hmemT s hs⟩)
      exact ((hg₂ c).continuous.comp continuous_snd).continuousAt.smul
        ((hc.star.mul ((hKc u).comp continuous_fst).continuousAt).mul hc)
    · refine (continuousAt_const (y := (0 : ℍ[ℝ]))).congr ?_
      filter_upwards [(continuous_snd.tendsto (q, x)).eventually (h c)] with p hp
      show 0 = g₂ c p.2 • η p.1 u p.2
      simp [hp]
  · rintro ⟨q, x⟩ ⟨-, hx⟩
    refine ContinuousAt.continuousWithinAt ?_
    rcases hcases x hx with ⟨s, hs, rfl⟩ | h
    · have hn : univ ×ˢ T ∈ 𝓝 (q, φ s) :=
        (isOpen_univ.prod hT).mem_nhds ⟨trivial, hmemT s hs⟩
      have hc : ContinuousAt (fun p : Q × M => (k p.1 p.2 : ℍ[ℝ])) (q, φ s) := hkc.continuousAt hn
      have hηc : ContinuousAt (fun p : Q × M => η p.1 u p.2) (q, φ s) :=
        (hc.star.mul ((hKc u).comp continuous_fst).continuousAt).mul hc
      refine ContinuousAt.congr (f := fun p : Q × M => g₂ c p.2 • -⁅A p.1 i p.2, η p.1 u p.2⁆ +
        Manifold.frameDeriv e.toFun i (g₂ c) p.2 • η p.1 u p.2) ?_ ?_
      · simp only [Ring.lie_def]
        exact (((hg₂ c).continuous.comp continuous_snd).continuousAt.smul
          ((((hAc i).continuousAt hn).mul hηc).sub (hηc.mul ((hAc i).continuousAt hn))).neg).add
          (((contMDiff_frameDeriv_real (e := e) (hg₂ c) i).continuous.comp
            continuous_snd).continuousAt.smul hηc)
      · filter_upwards [hn] with p hp
        show _ = e.deriv i (fun y => g₂ c y • η p.1 u y) p.2
        rw [deriv_fun_smul_apply i ((hg₂ c p.2).mdifferentiableAt (by simp))
            ((hη p.1 u _ hp.2).1.mdifferentiableAt (by simp))]
        have h := hpar p.1 u _ hp.2 i
        rw [covDeriv] at h
        rw [eq_neg_of_add_eq_zero_left h]
    · refine (continuousAt_const (y := (0 : ℍ[ℝ]))).congr ?_
      filter_upwards [(continuous_snd.tendsto (q, x)).eventually (h c).eventuallyEq_nhds] with p hp
      rw [deriv_congr_germ e i (f := β p.1 u c) (f' := fun _ => (0 : ℍ[ℝ]))
        (hp.mono fun y hy => show g₂ c y • η p.1 u y = 0 by simp [hy])]
      exact (Manifold.frameDeriv_fun_const e.toFun i (0 : ℍ[ℝ]) p.2).symm
  · rcases hcases x hx with ⟨s, hs, rfl⟩ | h
    · obtain ⟨G, hG, hGre, hev⟩ := exists_imaginary_eventuallyEq hT
        (fun y hy => (hη q u y hy).1) (fun y hy => (hη q u y hy).2.1) (hmemT s hs)
      let b' : Form M := fun c y => g₂ c y • G y
      have hb' : IsConnection b' := fun c =>
        ⟨(hg₂ c).smul hG, fun y => by simp [b', hGre y]⟩
      have hbev : ∀ c, β q u c =ᶠ[𝓝 (φ s)] b' c := fun c =>
        hev.mono fun y hy => show g₂ c y • η q u y = _ by simp only [b', hy]
      rw [show covAdjoint e (A q) (β q u) (φ s) = covAdjoint e (A q) b' (φ s) by
        simp only [covAdjoint, deriv_congr_germ e _ (hbev _), fun c => (hbev c).eq_of_nhds]]
      have hU : ∀ᶠ y in 𝓝 s, y ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r₃ ∧ G (φ y) = η q u (φ y) :=
        (eventually_mem_set.2 ((isOpen_Ioo.prod isOpen_ball).mem_nhds hs)).and
          ((hφ.continuous.tendsto s).eventually hev)
      have hmin : ∀ i j, ∀ y, G (φ y) = η q u (φ y) →
          ∑ c, layerMinor e φ y (layerVec i) (layerVec j) c • b' c (φ y) =
            ∑ c, layerMinor e φ y (layerVec i) (layerVec j) c • β q u c (φ y) := fun i j y hy =>
        Finset.sum_congr rfl fun c _ => by
          show _ = _ • g₂ c (φ y) • η q u (φ y)
          simp only [b', hy]
      refine covAdjoint_eq_zero_of_parallel (χ := puncDensity W P) hφ (hA q)
        (fun c => (hb' c).1) ?_
        (layerJacobian_ne_zero e (C.isLocalDiffeomorph_heightMap C.isLocalDiffeomorph_disc) s) hT
        (hmemT s hs) (hk q) (hη q u) ?_ (hU.mono fun y hy => ?_) (hU.mono fun y hy => ?_)
        (hU.mono fun y hy => ?_)
      · simp [covAdjoint, Fin.sum_univ_three, re_deriv_eq_zero e (hb' _).1 (hb' _).2,
          Ring.lie_def, (hA q _).2, (hb' _).2]
        ring
      · rw [show puncDensity W P = _ from funext hdens]
        have hd1 : ∀ F : E2 → ℝ, ContDiff ℝ ∞ F → ∀ z : E2,
            ContDiff ℝ ∞ fun v => fderiv ℝ F v z := fun F hF z =>
          (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        exact ((((hd1 W hW _).mul (hd1 P hP _)).sub ((hd1 W hW _).mul
          (hd1 P hP _))).neg.differentiable (by simp)) _
      · exact (hmin 1 2 y hy.2).trans (hminor q u y hy.1).1
      · exact (hmin 0 1 y hy.2).trans (hminor q u y hy.1).2.1
      · exact (hmin 0 2 y hy.2).trans (hminor q u y hy.1).2.2
    · have hev : ∀ c, β q u c =ᶠ[𝓝 x] fun _ => 0 := fun c =>
        (h c).mono fun y hy => show g₂ c y • η q u y = 0 by simp [hy]
      simp only [covAdjoint, deriv_congr_germ e _ (hev _), fun c => (hev c).eq_of_nhds]
      simp [OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Ring.lie_def]
  · show g₂ c (C.collar (p, t)) • η q u (C.collar (p, t)) = 0
    have hK : C.collar (p, t) ∉ C.heightMap C.disc '' (J ×ˢ closedBall (0 : E2) bump.rOut) := by
      rintro ⟨s, ⟨-, hs⟩, he⟩
      exact hp ⟨s.2, closedBall_subset_closedBall (by simp only [bump]; linarith) hs,
        (Prod.ext_iff.1 (C.injective he)).1⟩
    have hz : χ (C.collar (p, t)) = 0 :=
      (C.tubeFun_eventuallyEq_zero hJ (isCompact_closedBall 0 _) hθ0 hρ0 hK).self_of_nhds
    simp [g₂, hz]
  · obtain ⟨G, hG, hGre, hev⟩ := exists_imaginary_eventuallyEq hT
      (fun y hy => (hη q u y hy).1) (fun y hy => (hη q u y hy).2.1) (hmemT s hs)
    let ν : Form M := fun a y => -(Wf y * Manifold.frameDeriv e.toFun a Pf y) • G y
    have hν : IsConnection ν := fun a =>
      ⟨(hWs.mul (contMDiff_frameDeriv_real (e := e) hPs a)).neg.smul hG,
        fun y => by simp [ν, hGre y]⟩
    have hGpar : ∀ a, covDeriv e (A q) G a (φ s) = 0 := fun a => by
      rw [covDeriv_congr_germ hev, hpar q u _ (hmemT s hs)]
    rw [starCovCurl_congr_germ (b' := ν) fun a => hev.mono fun y hy => by
      show _ • η q u y = _
      simp only [ν, hy, Wf, Pf]]
    set m : ℝ × E2 → ℝ × E2 → ℝ := fun y x => -(Wc y.2 * fderiv ℝ Pc y.2 x.2)
    have hpull : ∀ᶠ y in 𝓝 s, ∀ x, layerPullback e φ ν y x = m y x • G (φ y) := by
      filter_upwards [continuousAt_fst.eventually ((hθ1 _ hs.1).eventuallyEq_nhds)] with y hy x
      simp only [layerPullback, ν, smul_smul, ← Finset.sum_smul]
      congr 1
      simp only [m, ← C.sum_layerCoeff_smul_frameDeriv_tubeFun (e := e) hPs
        (hPc.differentiable (by simp)) hy x, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show Wf (φ y) = Wc y.2 from (C.tubeFun_apply θ Wc y).trans
        (by rw [hy.self_of_nhds, one_mul])]
      show layerCoeff e φ y x a * -(Wc y.2 * Manifold.frameDeriv e.toFun a Pf (φ y)) =
        -(Wc y.2 * (layerCoeff e φ y x a * Manifold.frameDeriv e.toFun a Pf (φ y)))
      ring
    have hm : ∀ x : E2, ContDiff ℝ ∞ fun v => -(Wc v * fderiv ℝ Pc v x) := fun x =>
      (hWc.mul ((hPc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).neg
    have hcurl : ∀ x z : ℝ × E2, ∑ a, layerMinor e φ s x z a • starCovCurl e (A q) ν a (φ s) =
        (-(fderiv ℝ W s.2 x.2 * fderiv ℝ P s.2 z.2 - fderiv ℝ W s.2 z.2 * fderiv ℝ P s.2 x.2)) •
          G (φ s) := by
      intro x z
      have hd : ∀ x : ℝ × E2, HasFDerivAt (fun y => m y x)
          ((fderiv ℝ (fun v => -(Wc v * fderiv ℝ Pc v x.2)) s.2).comp
            (ContinuousLinearMap.snd ℝ ℝ E2)) s := fun x =>
        (((hm x.2).differentiable (by simp)) s.2).hasFDerivAt.comp s hasFDerivAt_snd
      rw [← layerLinearCurvature_eq hφ (hA q) hν, layerLinearCurvature_parallel hφ
        (Eventually.of_forall fun y => (hG y).mdifferentiableAt (by simp)) hGpar hpull
        (hd x).differentiableAt (hd z).differentiableAt, (hd x).fderiv, (hd z).fderiv]
      congr 1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
      rw [fderiv_mul_fderiv_antisymm hWc hPc, hrot _ hs.2]
    obtain ⟨h12, h01, h02⟩ := hminor q u s hs
    refine sub_eq_zero.1 (eq_zero_of_minors (e := e) (φ := φ) (t := s)
      (G := fun a => starCovCurl e (A q) ν a (φ s) - β q u a (φ s))
      (layerJacobian_ne_zero e (C.isLocalDiffeomorph_heightMap C.isLocalDiffeomorph_disc) s)
      ?_ ?_ ?_ c)
    all_goals simp only [smul_sub, Finset.sum_sub_distrib, hcurl, h12, h01, h02]
    · simp [layerVec]
    · simp [layerVec]
    · rw [hdens, hev.self_of_nhds, show (layerVec 1).2 = EuclideanSpace.single 0 1 from rfl,
        show (layerVec 2).2 = EuclideanSpace.single 1 1 from rfl, sub_self]

end CollarLayers

end FarTopology.InstantonClosed.Casson

end

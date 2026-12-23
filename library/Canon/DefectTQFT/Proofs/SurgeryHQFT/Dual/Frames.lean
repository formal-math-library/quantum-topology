/-
The framed strands of the dual graph in a regular system.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Legs
import Canon.Lemmas.CGP.EndFlow
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk

/-!
# The framed strands

Across a common face two legs make one smooth framed curve, in the sewn chart a straight line
through the origin with a constant framing; at a free face the framed leg is the segment of the
collar over one point of the end.

## Main definitions

* `DefectTQFT.TetraSystem.arcFrame`: the framed strand through a face.

## Main results

* `DefectTQFT.TetraSystem.arcFrame_smooth`: it is smooth and its framing is nowhere tangent.
* `DefectTQFT.TetraSystem.legFrame_eq_collar`: legs at free faces.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB

noncomputable section

namespace DefectTQFT

theorem eventually_abs_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, |z.1| < δ ∧ |z.2| < δ :=
  eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun z hz => by
    simpa [Prod.norm_def] using hz

section Germs

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}

/-- The velocity of a curve that is near `s` a reparametrised map. -/
theorem velocity_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → V.carrier}
    {U : Set E} {φ : ℝ → E} {γ : ℝ → V.carrier} {s : ℝ} {v : E} (hs : s ∈ Icc (0 : ℝ) 1)
    (hF : MDifferentiableWithinAt 𝓘(ℝ, E) (𝓡∂ (2 + 1)) F U (φ s)) (hφ : HasDerivAt φ v s)
    (hU : MapsTo φ (Icc 0 1) U) (h : γ =ᶠ[𝓝[Icc 0 1] s] F ∘ φ) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) γ (Icc 0 1) s (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))) =
      (mfderivWithin 𝓘(ℝ, E) (𝓡∂ (2 + 1)) F U (φ s) : E →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) v := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt
  have h1 := mfderivWithin_comp s hF hφ.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    hU hu
  have h2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) φ (Icc 0 1) s = fderivWithin ℝ φ (Icc 0 1) s :=
    mfderivWithin_eq_fderivWithin
  rw [h2, fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one s hs) hφ.differentiableAt] at h1
  have h3 : γ =ᶠ[𝓝[Icc 0 1] s] F ∘ φ := h
  refine Eq.trans (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1)
    ((h3.mfderivWithin_eq (h3.self_of_nhdsWithin hs)).trans h1)) ?_
  show (mfderivWithin 𝓘(ℝ, E) (𝓡∂ (2 + 1)) F U (φ s) : E →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)))
    (fderiv ℝ φ s 1) = _
  rw [hφ.hasFDerivAt.fderiv]
  simp

/-- A framed curve that is near `s` the image of a framed curve of space under a local
diffeomorphism is smooth there, and framed where that curve is. -/
theorem germ_of_localDiffeomorph {F : ℝ × ℝ × ℝ → V.carrier}
    {γ : ℝ → TangentBundle (𝓡∂ (2 + 1)) V.carrier} {φ ν : ℝ → ℝ × ℝ × ℝ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hF : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ F (φ s))
    (hφ : ContDiff ℝ ∞ φ) (hν : ContDiff ℝ ∞ ν)
    (hind : LinearIndependent ℝ ![deriv φ s, ν s])
    (h : γ =ᶠ[𝓝[Icc 0 1] s] fun u =>
      tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F ⟨φ u, ν u⟩) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ γ (Icc 0 1) s ∧
      LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (γ u).proj) (Icc 0 1) s
          (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))), (γ s).2] := by
  obtain ⟨Φ, hmem, heq⟩ := hF
  constructor
  · have hO : IsOpen {p : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) | p.proj ∈ Φ.source} :=
      Φ.open_source.preimage (FiberBundle.continuous_proj _ _)
    have h1 := ((Φ.contMDiffOn.congr heq).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
      Φ.open_source.uniqueMDiffOn).congr (f₁ := tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F)
      fun p hp => (tangentMapWithin_eq_tangentMap (Φ.open_source.uniqueMDiffOn _ hp)
        (((Φ.contMDiffOn.congr heq).contMDiffAt (Φ.open_source.mem_nhds hp)).mdifferentiableAt
          (by simp))).symm
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞
        (fun u => (⟨φ u, ν u⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) univ :=
      Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
        ⟨hφ.contMDiff.contMDiffOn, hν.contMDiff.contMDiffOn⟩
    exact ((h1.contMDiffAt (hO.mem_nhds hmem)).comp_contMDiffWithinAt s
      ((contMDiffOn_univ.1 h2).contMDiffAt.contMDiffWithinAt)).congr_of_eventuallyEq h
      (h.self_of_nhdsWithin hs)
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F (φ s) :=
      IsLocalDiffeomorphAt.mdifferentiableAt (n := ∞) ⟨Φ, hmem, heq⟩ (by simp)
    set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F (φ s) with hL
    have hker : LinearMap.ker (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) = ⊥ :=
      LinearMap.ker_eq_bot.2 ((IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (n := ∞)
        ⟨Φ, hmem, heq⟩ (by simp)).injective)
    have hv := velocity_eq (γ := fun u => (γ u).proj) hs (F := F) (U := univ)
      hd.mdifferentiableWithinAt (hφ.differentiable (by simp) s).hasDerivAt (mapsTo_univ _ _)
      (h.mono fun u hu => congrArg Bundle.TotalSpace.proj hu)
    rw [mfderivWithin_univ] at hv
    have hn : ((γ s).2 : EuclideanSpace ℝ (Fin (2 + 1))) = L (ν s) :=
      congrArg (fun p : TangentBundle (𝓡∂ (2 + 1)) V.carrier =>
        (p.2 : EuclideanSpace ℝ (Fin (2 + 1)))) (h.self_of_nhdsWithin hs)
    rw [hv, hn]
    have e : (![L (deriv φ s), L (ν s)] : Fin 2 → EuclideanSpace ℝ (Fin (2 + 1))) =
        L ∘ ![deriv φ s, ν s] := by
      funext i
      fin_cases i <;> rfl
    show LinearIndependent ℝ (![L (deriv φ s), L (ν s)] : Fin 2 → EuclideanSpace ℝ (Fin (2 + 1)))
    rw [e]
    exact hind.map' (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) hker

/-- A framed curve that is near its end a segment of a collar is smooth there, and framed. -/
theorem germ_of_collar {F : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F.carrier → V.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) {x : F.carrier}
    {w : TangentSpace (𝓡 2) x} (hw : w ≠ 0) {γ : ℝ → TangentBundle (𝓡∂ (2 + 1)) V.carrier}
    {s k l : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hkl : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ k * u + l)
    (h0 : k * s + l = 0) (hk : k ≠ 0)
    (h : γ =ᶠ[𝓝[Icc 0 1] s] fun u => CGP.collarFlow c x w (k * u + l)) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ γ (Icc 0 1) s ∧
      LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (γ u).proj) (Icc 0 1) s
          (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))), (γ s).2] := by
  have hmaps : MapsTo (fun u => k * u + l) (Icc 0 1) (Ici 0) := hkl
  have hsm : ContDiff ℝ ∞ fun u : ℝ => k * u + l := by fun_prop
  have h1 := (CGP.contMDiffOn_collarFlow hc x w).comp hsm.contMDiff.contMDiffOn hmaps
  refine ⟨(h1 s hs).congr_of_eventuallyEq h (h.self_of_nhdsWithin hs), ?_⟩
  have hproj : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (fun u => (CGP.collarFlow c x w u).proj)
      (Ici 0) :=
    (Bundle.contMDiff_proj _).comp_contMDiffOn (CGP.contMDiffOn_collarFlow hc x w)
  have hv := velocity_eq (γ := fun u => (γ u).proj) hs
    (F := fun u => (CGP.collarFlow c x w u).proj) (φ := fun u => k * u + l) (v := k)
    ((hproj _ (hmaps hs)).mdifferentiableWithinAt (by simp))
    (by simpa using ((hasDerivAt_id s).const_mul k).add_const l) hmaps
    (h.mono fun u hu => congrArg Bundle.TotalSpace.proj hu)
  have hn : ((γ s).2 : EuclideanSpace ℝ (Fin (2 + 1))) = (CGP.collarFlow c x w (k * s + l)).2 :=
    congrArg (fun p : TangentBundle (𝓡∂ (2 + 1)) V.carrier =>
      (p.2 : EuclideanSpace ℝ (Fin (2 + 1)))) (h.self_of_nhdsWithin hs)
  rw [hv, hn, h0]
  have hsplit : ∀ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)), L k = k • L 1 := fun L => by
    rw [← map_smul, smul_eq_mul, mul_one]
  set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (CGP.collarFlow c x w u).proj) (Ici 0) 0
  set n : EuclideanSpace ℝ (Fin (2 + 1)) := (CGP.collarFlow c x w 0).2
  have := LinearIndependent.pair_iff.1 (CGP.linearIndependent_collarFlow_zero hc x hw)
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have hab' : (a * k) • L 1 + b • n = 0 := by
    rw [mul_smul, ← hsplit L]
    exact hab
  exact ⟨(mul_eq_zero.1 (this _ _ hab').1).resolve_right hk, (this _ _ hab').2⟩

/-- The derivative of a map into a parallel surface of a collar. -/
theorem tangentMap_collar {F : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F.carrier → V.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) {g : ℝ × ℝ → F.carrier}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0) (s : ℝ) (v : ℝ × ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (fun z => c (Manifold.halfLineMk s, g z)) ⟨0, v⟩ =
      CGP.collarFlow c (g 0) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0 v) s := by
  refine Manifold.tangentBundle_ext rfl ?_
  rw [CGP.collarFlow_snd hc]
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L v)
    (mfderiv_comp (0 : ℝ × ℝ) (g := fun y => c (Manifold.halfLineMk s, y))
      ((hc.mdifferentiable (by simp) _).comp _
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) hg)

end Germs

namespace TetraSystem

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

theorem leg_mem_regularSet (j : Fin 4) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    DualModel.leg j t ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1 :=
  Or.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)

/-- Off the face the framed leg is that of the model in the chart. -/
theorem legFrame_of_ne (a : Fin T.card × Fin 4) {t : ℝ} (ht : t ≠ 1) :
    T.legFrame a t = tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart a.1)
      ⟨DualModel.leg a.2 t, DualModel.legFraming a.2 t⟩ :=
  Manifold.tangentBundle_ext rfl (if_neg ht)

variable (T) in
/-- The slice of a tetrahedron parallel to a face, at the depth `σ`. -/
def faceSlice (a : Fin T.card × Fin 4) (σ : ℝ) (z : ℝ × ℝ) : V.carrier :=
  T.chart a.1 (inward a.2 z.1 z.2 σ)

theorem hasFDerivAt_inward (j : Fin 4) (σ : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => inward j z.1 z.2 σ)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (DualModel.vertex (j.succAbove 0) - DualModel.vertex (j.succAbove 2)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (DualModel.vertex (j.succAbove 1) - DualModel.vertex (j.succAbove 2))) z := by
  have e : (fun z : ℝ × ℝ => inward j z.1 z.2 σ) = fun z => inward j 0 0 σ +
      (z.1 • (DualModel.vertex (j.succAbove 0) - DualModel.vertex (j.succAbove 2)) +
        z.2 • (DualModel.vertex (j.succAbove 1) - DualModel.vertex (j.succAbove 2))) := by
    funext z
    simp only [inward]
    module
  rw [e]
  exact ((hasFDerivAt_fst.smul_const _).add (hasFDerivAt_snd.smul_const _)).const_add _

/-- Near the face the framed leg is the middle of a slice with half its first direction. -/
theorem legFrame_eq_slice (hT : T.IsRegular) (a : Fin T.card × Fin 4) {t : ℝ}
    (ht : 9 / 10 ≤ t) (ht' : t ≤ 1) :
    T.legFrame a t = tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
      (T.faceSlice a (17 / 20 * (1 - t))) ⟨0, ((1 / 2 : ℝ), (0 : ℝ))⟩ := by
  have hp : T.legPoint a t = T.faceSlice a (17 / 20 * (1 - t)) 0 := by
    simp only [legPoint, faceSlice, Prod.fst_zero, Prod.snd_zero]
    rw [leg_eq_inward (by linarith)]
  refine Manifold.tangentBundle_ext hp ?_
  rcases ht'.lt_or_eq with hlt | rfl
  · have hd := (hT.chart_regular a.1 _ (leg_mem_regularSet a.2 ⟨by linarith, hlt⟩)).1
      |>.mdifferentiableAt (by simp)
    have hl : DualModel.leg a.2 t = inward a.2 0 0 (17 / 20 * (1 - t)) :=
      leg_eq_inward (by linarith)
    rw [hl] at hd
    have hA := hasFDerivAt_inward a.2 (17 / 20 * (1 - t)) 0
    refine (if_neg hlt.ne).trans ?_
    have h := mfderiv_comp (0 : ℝ × ℝ) (g := T.chart a.1)
      (f := fun z : ℝ × ℝ => inward a.2 z.1 z.2 (17 / 20 * (1 - t))) hd
      hA.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hA.fderiv] at h
    refine Eq.trans ?_ (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
      L ((1 / 2 : ℝ), (0 : ℝ))) h).symm
    rw [hl]
    refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart a.1) _) ?_
    show DualModel.legFraming a.2 t =
      (1 / 2 : ℝ) • (DualModel.vertex (a.2.succAbove 0) - DualModel.vertex (a.2.succAbove 2)) +
        (0 : ℝ) • (DualModel.vertex (a.2.succAbove 1) - DualModel.vertex (a.2.succAbove 2))
    rw [DualModel.legFraming_eq ht]
    generalize a.2 = j
    fin_cases j <;> simp [DualModel.firstVertex, DualModel.lastVertex, Fin.succAbove]
  · refine (if_pos rfl).trans ?_
    rw [show (17 / 20 * (1 - 1) : ℝ) = 0 by norm_num]
    rfl

/-- Around a common face the two framed legs are the straight line of the sewn chart. -/
theorem legFrame_eq_sew (hT : T.IsRegular) {a b : Fin T.card × Fin 4} (h : T.mate a = some b) :
    ∃ ε > (0 : ℝ), ε ≤ 1 / 10 ∧ ∀ t ∈ Icc (1 - ε) 1,
      T.legFrame a t = tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.sew a b)
          ⟨((0 : ℝ), (0 : ℝ), -(17 / 20 * (1 - t))), ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ))⟩ ∧
      T.legFrame b t = tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.sew a b)
          ⟨((0 : ℝ), (0 : ℝ), 17 / 20 * (1 - t)), ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ))⟩ := by
  obtain ⟨Φ, hmem, heq⟩ := hT.sew_regular a b h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_source 0 hmem
  refine ⟨min (1 / 10) r, lt_min (by norm_num) hr, min_le_left _ _, fun t ht => ?_⟩
  have ht9 : 9 / 10 ≤ t := le_trans (by linarith [min_le_left (1 / 10) r]) ht.1
  set σ := 17 / 20 * (1 - t) with hσ
  have hσ0 : 0 ≤ σ := by rw [hσ]; linarith [ht.2]
  have hσr : σ < r := by rw [hσ]; linarith [ht.1, min_le_right (1 / 10) r, hr]
  have hd : ∀ w : ℝ, |w| ≤ σ →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.sew a b) ((0 : ℝ), (0 : ℝ), w) := by
    intro w hw
    refine IsLocalDiffeomorphAt.mdifferentiableAt (n := ∞) ⟨Φ, hball ?_, heq⟩ (by simp)
    simp [Prod.norm_def, lt_of_le_of_lt hw hσr]
  -- a slice of the sewn chart
  have key : ∀ (w : ℝ) (f : ℝ × ℝ → V.carrier), |w| ≤ σ →
      (fun z : ℝ × ℝ => T.sew a b (z.1, z.2, w)) =ᶠ[𝓝 0] f →
      tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.sew a b)
          ⟨((0 : ℝ), (0 : ℝ), w), ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ))⟩ =
        tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) f ⟨0, ((1 / 2 : ℝ), (0 : ℝ))⟩ := by
    intro w f hw hf
    have hA : HasFDerivAt (fun z : ℝ × ℝ => (z.1, z.2, w))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) 0 :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const w _))
    rw [← tangentMap_congr_germ hf]
    refine Manifold.tangentBundle_ext rfl ?_
    have h := mfderiv_comp (0 : ℝ × ℝ) (g := T.sew a b) (f := fun z : ℝ × ℝ => (z.1, z.2, w))
      (hd w hw) hA.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hA.fderiv] at h
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
      L ((1 / 2 : ℝ), (0 : ℝ))) h).symm
  rw [legFrame_eq_slice hT a ht9 ht.2, legFrame_eq_slice hT b ht9 ht.2]
  refine ⟨(key (-σ) _ (by simp [abs_of_nonneg hσ0]) (.of_forall fun z => ?_)).symm,
    (key σ _ (by simp [abs_of_nonneg hσ0]) ?_).symm⟩
  · simp [sew, faceSlice, ← hσ, hσ0]
  · rcases hσ0.eq_or_lt with h0 | h0
    · filter_upwards [eventually_abs_lt (show (0 : ℝ) < 1 / 6 by norm_num)] with z hz
      simp [sew, faceSlice, ← hσ, ← h0, T.chart_inward_mate h hz.1 hz.2]
    · exact .of_forall fun z => by simp [sew, faceSlice, ← hσ, not_le.2 h0]

/-- At a free face the framed leg is a segment of the collar. -/
theorem legFrame_eq_collar (hT : T.IsRegular) {a : Fin T.card × Fin 4} (h : T.mate a = none) :
    ∃ ε > (0 : ℝ), ε ≤ 1 / 10 ∧
      ((∃ (x : P.carrier) (w : TangentSpace (𝓡 2) x), w ≠ 0 ∧ ∀ t ∈ Icc (1 - ε) 1,
          T.legFrame a t = CGP.collarFlow V.inCollar x w (17 / 20 * (1 - t))) ∨
        ∃ (x : Q.carrier) (w : TangentSpace (𝓡 2) x), w ≠ 0 ∧ ∀ t ∈ Icc (1 - ε) 1,
          T.legFrame a t = CGP.collarFlow V.outCollar x w (17 / 20 * (1 - t))) := by
  obtain ⟨δ, hδ, hg⟩ := hT.collar_regular a h
  refine ⟨min (1 / 10) δ, lt_min (by norm_num) hδ, min_le_left _ _, ?_⟩
  have hU := eventually_abs_lt hδ
  have key : ∀ (F : ClosedOrientedManifold 2) (c : EuclideanHalfSpace 1 × F.carrier → V.carrier)
      (g : ℝ × ℝ → F.carrier), IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 →
      (∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
        T.chart a.1 (inward a.2 u v s) = c (Manifold.halfLineMk s, g (u, v))) →
      ∃ (x : F.carrier) (w : TangentSpace (𝓡 2) x), w ≠ 0 ∧ ∀ t ∈ Icc (1 - min (1 / 10) δ) 1,
        T.legFrame a t = CGP.collarFlow c x w (17 / 20 * (1 - t)) := by
    intro F c g hc hg he
    refine ⟨g 0, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0 ((1 / 2 : ℝ), (0 : ℝ)), fun h0 => ?_,
      fun t ht => ?_⟩
    · have h1 : ((1 / 2 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) :=
        (hg.mfderivToContinuousLinearEquiv (by simp)).injective (h0.trans (map_zero _).symm)
      simp at h1
    · have ht9 : 9 / 10 ≤ t := le_trans (by linarith [min_le_left (1 / 10) δ]) ht.1
      have hσδ : 17 / 20 * (1 - t) < δ := by linarith [ht.1, min_le_right (1 / 10) δ]
      rw [legFrame_eq_slice hT a ht9 ht.2, tangentMap_congr_germ (g := fun z =>
        c (Manifold.halfLineMk (17 / 20 * (1 - t)), g z))
        (by filter_upwards [hU] with z hz; exact he _ _ _ hz.1 hz.2 (by linarith [ht.2]) hσδ)]
      exact tangentMap_collar hc (hg.mdifferentiableAt (by simp)) _ _
  rcases hg with ⟨g, hg, he⟩ | ⟨g, hg, he⟩
  · exact Or.inl (key P _ g V.isLocalDiffeomorph_inCollar hg he)
  · exact Or.inr (key Q _ g V.isLocalDiffeomorph_outCollar hg he)

variable (T) in
/-- The framed strand through the face `a`: the leg to it and, behind it, the one from it. -/
def arcFrame (a : Fin T.card × Fin 4) (s : ℝ) : TangentBundle (𝓡∂ (2 + 1)) V.carrier :=
  (T.mate a).elim (T.legFrame a (if T.outgoing a then s else 1 - s)) fun b =>
    if s ≤ 1 / 2 then T.legFrame a (2 * s) else T.legFrame b (2 - 2 * s)

theorem arcFrame_of_none {a : Fin T.card × Fin 4} (h : T.mate a = none) (s : ℝ) :
    T.arcFrame a s = T.legFrame a (if T.outgoing a then s else 1 - s) := by
  simp [arcFrame, h]

theorem arcFrame_of_some {a b : Fin T.card × Fin 4} (h : T.mate a = some b) (s : ℝ) :
    T.arcFrame a s =
      if s ≤ 1 / 2 then T.legFrame a (2 * s) else T.legFrame b (2 - 2 * s) := by
  simp [arcFrame, h]

theorem germ_of_leg (hT : T.IsRegular) (a : Fin T.card × Fin 4)
    {γ : ℝ → TangentBundle (𝓡∂ (2 + 1)) V.carrier} {s k l : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hk : k ≠ 0) (ht : k * s + l ∈ Ico (0 : ℝ) 1)
    (h : γ =ᶠ[𝓝[Icc 0 1] s] fun u => T.legFrame a (k * u + l)) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ γ (Icc 0 1) s ∧
      LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (γ u).proj) (Icc 0 1) s
          (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))), (γ s).2] := by
  have hsm : ContDiff ℝ ∞ fun u : ℝ => k * u + l := by fun_prop
  refine germ_of_localDiffeomorph (F := T.chart a.1) (φ := fun u => DualModel.leg a.2 (k * u + l))
    (ν := fun u => DualModel.legFraming a.2 (k * u + l)) hs
    (hT.chart_regular a.1 _ (leg_mem_regularSet a.2 ht)).1
    ((DualModel.contDiff_leg a.2).comp hsm) ((DualModel.contDiff_legFraming a.2).comp hsm) ?_ ?_
  · have hd : deriv (fun u => DualModel.leg a.2 (k * u + l)) s =
        k • deriv (DualModel.leg a.2) (k * s + l) :=
      (((DualModel.contDiff_leg a.2).differentiable (by simp) _).hasDerivAt.scomp s
        (by simpa using ((hasDerivAt_id s).const_mul k).add_const l)).deriv
    rw [hd]
    have := LinearIndependent.pair_iff.1
      (DualModel.linearIndependent_legFraming a.2 (Ico_subset_Icc_self ht))
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [smul_smul] at hxy
    exact ⟨(mul_eq_zero.1 (this _ _ hxy).1).resolve_right hk, (this _ _ hxy).2⟩
  · refine h.trans ?_
    have : ∀ᶠ u in 𝓝[Icc 0 1] s, k * u + l < 1 := mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds ht.2)
    filter_upwards [this] with u hu
    exact legFrame_of_ne a hu.ne

theorem arcFrame_smooth_none (hT : T.IsRegular) {a : Fin T.card × Fin 4} (hm : T.mate a = none)
    {s k l : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hkl : ∀ u, (if T.outgoing a then u else 1 - u) = k * u + l)
    (hk : k ≠ 0) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ (T.arcFrame a) (Icc 0 1) s ∧
      LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (T.arcFrame a u).proj)
          (Icc 0 1) s (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))), (T.arcFrame a s).2] := by
  have hrange : ∀ u ∈ Icc (0 : ℝ) 1, k * u + l ∈ Icc (0 : ℝ) 1 := fun u hu => by
    rw [← hkl]; split <;> constructor <;> linarith [hu.1, hu.2]
  have he : T.arcFrame a = fun u => T.legFrame a (k * u + l) :=
    funext fun u => by rw [arcFrame_of_none hm, hkl]
  rcases (hrange s hs).2.lt_or_eq with hlt | heq
  · exact germ_of_leg hT a hs hk ⟨(hrange s hs).1, hlt⟩ (by rw [he])
  · obtain ⟨ε, hε, -, hcol⟩ := legFrame_eq_collar hT hm
    have hev : ∀ᶠ u in 𝓝[Icc 0 1] s, k * u + l ∈ Icc (1 - ε) 1 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const (by fun_prop :
        Continuous fun u : ℝ => k * u + l)).mem_nhds (show 1 - ε < k * s + l by linarith)),
        self_mem_nhdsWithin] with u hu hu'
      exact ⟨hu.le, (hrange u hu').2⟩
    have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ -(17 / 20) * k * u + 17 / 20 * (1 - l) := fun u hu => by
      nlinarith [(hrange u hu).2]
    rcases hcol with ⟨x, w, hw, hl⟩ | ⟨x, w, hw, hl⟩
    · refine germ_of_collar V.isLocalDiffeomorph_inCollar hw hs hpos (by linarith)
        (mul_ne_zero (by norm_num) hk) (hev.mono fun u hu => ?_)
      rw [he]
      exact (hl _ hu).trans (congrArg _ (by ring))
    · refine germ_of_collar V.isLocalDiffeomorph_outCollar hw hs hpos (by linarith)
        (mul_ne_zero (by norm_num) hk) (hev.mono fun u hu => ?_)
      rw [he]
      exact (hl _ hu).trans (congrArg _ (by ring))

/-- The framed strand is smooth and its framing is nowhere tangent to it. -/
theorem arcFrame_smooth (hT : T.IsRegular) (a : Fin T.card × Fin 4) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ (T.arcFrame a) (Icc 0 1) s ∧
      LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (T.arcFrame a u).proj)
          (Icc 0 1) s (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))), (T.arcFrame a s).2] := by
  cases hm : T.mate a with
  | none =>
    cases ho : T.outgoing a
    · exact arcFrame_smooth_none hT hm hs (k := -1) (l := 1) (fun u => by simp [ho]; ring)
        (by norm_num)
    · exact arcFrame_smooth_none hT hm hs (k := 1) (l := 0) (fun u => by simp [ho]) one_ne_zero
  | some b =>
    rcases lt_trichotomy s (1 / 2) with hlt | rfl | hgt
    · refine germ_of_leg hT a hs (k := 2) (l := 0) two_ne_zero
        ⟨by linarith [hs.1], by linarith⟩ ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hlt)] with u hu
      rw [arcFrame_of_some hm, if_pos hu.le, add_zero]
    · obtain ⟨ε, hε, -, hsew⟩ := legFrame_eq_sew hT hm
      refine germ_of_localDiffeomorph (F := T.sew a b)
        (φ := fun u => ((0 : ℝ), (0 : ℝ), 17 / 10 * (u - 1 / 2)))
        (ν := fun _ => ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ))) hs ?_ (by fun_prop) contDiff_const ?_ ?_
      · have e : ((0 : ℝ), (0 : ℝ), (17 / 10 * (1 / 2 - 1 / 2) : ℝ)) = (0 : ℝ × ℝ × ℝ) := by simp
        exact e ▸ hT.sew_regular a b hm
      · have hd : deriv (fun u => ((0 : ℝ), (0 : ℝ), 17 / 10 * (u - 1 / 2))) (1 / 2 : ℝ) =
            ((0 : ℝ), (0 : ℝ), (17 / 10 : ℝ)) := by
          refine HasDerivAt.deriv ?_
          simpa using (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_const _ (0 : ℝ)).prodMk
            (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul (17 / 10 : ℝ)))
        rw [hd]
        refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
        simp at hxy
        exact ⟨hxy.2, hxy.1⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds
          (show 1 / 2 - ε / 2 < (1 / 2 : ℝ) by linarith)
          (show (1 / 2 : ℝ) < 1 / 2 + ε / 2 by linarith))] with u hu
        rw [arcFrame_of_some hm]
        split <;> rename_i hu'
        · rw [(hsew (2 * u) ⟨by linarith [hu.1], by linarith⟩).1]
          congr 4
          ring
        · rw [(hsew (2 - 2 * u) ⟨by linarith [hu.2], by linarith [not_le.1 hu']⟩).2]
          congr 4
          ring
    · refine germ_of_leg hT b hs (k := -2) (l := 2) (by norm_num)
        ⟨by linarith [hs.2], by linarith⟩ ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds hgt)] with u hu
      rw [arcFrame_of_some hm, if_neg (not_le.2 hu)]
      congr 1
      ring

end TetraSystem

end DefectTQFT

end

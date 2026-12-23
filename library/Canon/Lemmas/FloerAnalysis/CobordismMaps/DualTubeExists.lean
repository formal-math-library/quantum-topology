/-
Existence of dual tubes.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualRegluing
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# Existence of dual tubes

The manifold reglued along the twist of a tube, with the tube of its new core and the identity
as identification, is a dual tube.

## Main result

* `FloerAnalysis.exists_dualTube`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

/-- A map into an open subset is smooth where it is continuous and its composite with the
inclusion is smooth; here for maps given with a default value outside. -/
theorem Manifold.contMDiffAt_opensLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] (U : TopologicalSpace.Opens N) {f : M → U} {g : M → N} {x : M}
    (hg : ContMDiffAt I J ∞ g x) (h : Subtype.val ∘ f =ᶠ[𝓝 x] g) : ContMDiffAt I J ∞ f x := by
  exact (ContMDiffAt.subtypeVal_comp_iff U f x).1 (hg.congr_of_eventuallyEq h)

namespace FloerAnalysis

open Knot.Tube

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} (T : Knot.Tube K)

/-- The standard orientation of the coordinates of a tube. -/
abbrev tubeModelOrientation : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex

open Classical in
/-- The tube of the new core of the reglued manifold. -/
def dualTubeMap (hT : T.PreservesOrientation X.orientation) (p : ℝ × ℂ) :
    (dualRegluing T hT).Space :=
  ⟨if p.2 = 0 then T 0 p else T.dualTurnMap p⟩

/-- A map of `ℝ × ℂ` lifted to an open set preserves orientation where the map does. -/
theorem preservesAt_opensLift {U : TopologicalSpace.Opens X.carrier} {f : ℝ × ℂ → U}
    {g : ℝ × ℂ → X.carrier} {p : ℝ × ℂ} (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g p)
    (ho : tubeModelOrientation.PreservesAt X.orientation g p) (h : Subtype.val ∘ f =ᶠ[𝓝 p] g) :
    tubeModelOrientation.PreservesAt (X.orientation.restrictOpens U) f p :=
  Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val) (o'' := X.orientation)
    (X.orientation.restrictOpens_preserves U _) (ho.congr_of_eventuallyEq h.symm)
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((Manifold.contMDiffAt_opensLift U hg h).mdifferentiableAt (by simp))

section

variable (hT : T.PreservesOrientation X.orientation)
  [IsManifold (𝓡 3) ∞ (dualRegluing T hT).Space]
  {oS : Manifold.Orientation (𝓡 3) (dualRegluing T hT).Space}
  (hU : (X.orientation.restrictOpens (dualRegluing T hT).U).Preserves oS (dualRegluing T hT).inU)
  (hZ : (X.orientation.restrictOpens (dualRegluing T hT).Z).Preserves oS (dualRegluing T hT).inZ)

include hU hZ in
open Classical in
/-- The tube of the new core is smooth and preserves orientation. -/
theorem contMDiffAt_dualTubeMap_and_preservesAt (p : ℝ × ℂ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (dualTubeMap T hT) p ∧
      tubeModelOrientation.PreservesAt oS (dualTubeMap T hT) p := by
  by_cases hp : p.2 = 0
  · let f : ℝ × ℂ → (dualRegluing T hT).Z := fun q =>
      if h : T 0 q ∈ T.openTube then ⟨_, h⟩ else
        ⟨T 0 p, T.apply_mem_openTube_iff.2 (by simp [hp])⟩
    have hb : {q : ℝ × ℂ | ‖q.2‖ < 1} ∈ 𝓝 p :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by simp [hp])
    have hf : Subtype.val ∘ f =ᶠ[𝓝 p] T 0 := Filter.mem_of_superset hb fun q hq => by
      show (f q : X.carrier) = T 0 q
      simp only [f]
      rw [dif_pos (T.apply_mem_openTube_iff.2 hq)]
    have hev : (dualRegluing T hT).inZ ∘ f =ᶠ[𝓝 p] dualTubeMap T hT := by
      filter_upwards [hb, hf] with q hq hfq
      refine congrArg Manifold.Regluing.Space.mk ?_
      show torusTurn T (f q : X.carrier) = _
      rw [show (f q : X.carrier) = T 0 q from hfq]
      split_ifs with h0
      · exact torusTurn_of_notMem T fun hm =>
          ((mem_puncturedTorus_iff T).1 hm).1 (T.apply_mem_range_core_iff.2 h0)
      · rw [torusTurn, if_pos ⟨q, ⟨hq, h0⟩, rfl⟩, T.dualDescend_apply T.dualTurnMap_add_two_pi]
    have hs := Manifold.contMDiffAt_opensLift _ (T.contMDiff_self 0).contMDiffAt hf
    have hi := Manifold.Regluing.contMDiff_inZ (dualRegluing_isSmooth T hT)
    exact ⟨(hi.contMDiffAt.comp p hs).congr_of_eventuallyEq hev.symm,
      ((hZ (f p)).comp (preservesAt_opensLift (T.contMDiff_self 0).contMDiffAt (hT 0 p) hf)
        (hi.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
        ).congr_of_eventuallyEq hev⟩
  · have hne : ∀ q : ℝ × ℂ, T.dualTurnMap q ∉ range (K 0) := fun q h =>
      Complex.exp_ne_zero _ (T.apply_mem_range_core_iff.1 h)
    let f : ℝ × ℂ → (dualRegluing T hT).U := fun q => ⟨T.dualTurnMap q, hne q⟩
    have hev : (dualRegluing T hT).inU ∘ f =ᶠ[𝓝 p] dualTubeMap T hT := by
      filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp] with q hq
      exact congrArg Manifold.Regluing.Space.mk (if_neg hq).symm
    obtain ⟨hs', ho⟩ := T.contMDiffAt_dualTurnMap_and_preservesAt hT hp
    have hs := Manifold.contMDiffAt_opensLift _ hs' (f := f) EventuallyEq.rfl
    have hi := Manifold.Regluing.contMDiff_inU (dualRegluing_isSmooth T hT)
    exact ⟨(hi.contMDiffAt.comp p hs).congr_of_eventuallyEq hev.symm,
      ((hU (f p)).comp (preservesAt_opensLift hs' ho EventuallyEq.rfl)
        (hi.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
        ).congr_of_eventuallyEq hev⟩

end

/-- The tube of the new core is periodic. -/
theorem dualTubeMap_add_two_pi (hT : T.PreservesOrientation X.orientation) (t : ℝ) (w : ℂ) :
    dualTubeMap T hT (t + 2 * Real.pi, w) = dualTubeMap T hT (t, w) := by
  simp only [dualTubeMap, T.periodic 0, T.dualTurnMap_add_two_pi]

/-- Points of the tube of the new core agree only modulo the period. -/
theorem dualTubeMap_injective (hT : T.PreservesOrientation X.orientation) {s t : ℝ} {w w' : ℂ}
    (h : dualTubeMap T hT (s, w) = dualTubeMap T hT (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hv := congrArg Manifold.Regluing.Space.val h
  simp only [dualTubeMap] at hv
  split_ifs at hv with hw hw' hw'
  · exact (T.injective hv).2
  · exact absurd (T.apply_mem_range_core_iff.2 hw)
      (by rw [hv]; exact fun h => Complex.exp_ne_zero _ (T.apply_mem_range_core_iff.1 h))
  · exact absurd (T.apply_mem_range_core_iff.2 hw')
      (by rw [← hv]; exact fun h => Complex.exp_ne_zero _ (T.apply_mem_range_core_iff.1 h))
  · obtain ⟨q, hq⟩ : ∃ q, dualPolarMap q = (s, w) := ⟨_, dualPolarMap_log (p := (s, w)) hw⟩
    obtain ⟨q', hq'⟩ : ∃ q', dualPolarMap q' = (t, w') := ⟨_, dualPolarMap_log (p := (t, w')) hw'⟩
    rw [← hq, ← hq', T.dualTurnMap_dualPolarMap, T.dualTurnMap_dualPolarMap] at hv
    have h1 := congrArg (T.dualDescend T.dualTurnMap) hv
    rw [T.dualDescend_apply T.dualTurnMap_add_two_pi, T.dualDescend_apply T.dualTurnMap_add_two_pi,
      T.dualTurnMap_dualPolarMap, T.dualTurnMap_dualPolarMap] at h1
    have h2 := congrArg (T.dualDescend T.dualTurnMap) h1
    rw [T.dualDescend_apply T.dualTurnMap_add_two_pi, T.dualDescend_apply T.dualTurnMap_add_two_pi,
      T.dualTurnMap_dualPolarMap, T.dualTurnMap_dualPolarMap, dualTurn_cube, dualTurn_cube, hq, hq'] at h2
    exact (T.injective h2).2

/-- **Existence of dual tubes.** -/
theorem exists_dualTube (hT : T.PreservesOrientation X.orientation)
    (hb : X.basepoint ∉ range (K 0)) : ∃ X' : BasedThreeManifold, Nonempty (DualTube X X' T) := by
  let D := dualRegluing T hT
  have hD := dualRegluing_isSmooth T hT
  have : IsManifold (𝓡 3) ∞ D.Space := Manifold.Regluing.isManifold hD
  have : T2Space D.Space := t2Space_dualRegluing T hT
  have : CompactSpace D.Space := compactSpace_dualRegluing T hT
  have hD1 : D.IsSmooth (𝓡 3) 1 := ⟨fun y hU hZ => (hD.1 y hU hZ).of_le (by simp),
    fun y hU hZ => (hD.2 y hU hZ).of_le (by simp)⟩
  have : IsManifold (𝓡 3) 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨oS, hoU, hoZ⟩ := Manifold.Regluing.exists_orientation hD1 X.orientation fun y hU hZ =>
    (contMDiffAt_torusTurn_and_preservesAt T hT ((mem_puncturedTorus_iff T).2 ⟨hU, hZ⟩)).2
  have : ConnectedSpace D.Space := by
    have : LocallyPathConnectedSpace X.carrier :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
    have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have hUc : IsConnected (range D.inU) := by
      have : ConnectedSpace D.U :=
        Subtype.connectedSpace (T.isPathConnected_compl_range 0).isConnected
      exact isConnected_range D.continuous_inU
    have hS : IsConnected (T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) 1)) :=
      (isConnected_univ.prod ((convex_ball (0 : ℂ) 1).isConnected
        ⟨0, Metric.mem_ball_self one_pos⟩)).image _ (T.continuous 0).continuousOn
    have hO : T.openTube = T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) 1) := by
      ext y; simp [Knot.Tube.openTube, Fin.exists_fin_one]
    have hZc : IsConnected (range D.inZ) := by
      have : ConnectedSpace D.Z := Subtype.connectedSpace (s := (D.Z : Set X.carrier))
        (show IsConnected T.openTube by rw [hO]; exact hS)
      exact isConnected_range D.continuous_inZ
    refine connectedSpace_iff_univ.2 ?_
    have hun : (univ : Set D.Space) = range D.inU ∪ range D.inZ := by
      refine (eq_univ_of_forall fun x => ?_).symm
      obtain ⟨a | b, rfl⟩ := D.surjective_proj x
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨b, rfl⟩
    rw [hun]
    refine hUc.union ?_ hZc
    let b : D.Z := ⟨T 0 (0, 1 / 2), T.apply_mem_openTube_iff.2 (by norm_num)⟩
    have hbU : (b : X.carrier) ∈ D.U :=
      fun h => by simpa using T.apply_mem_range_core_iff.1 h
    exact ⟨D.inZ b, ⟨_, (D.inZ_eq_inU hbU).symm⟩, b, rfl⟩
  let X' : BasedThreeManifold :=
    { carrier := D.Space, orientation := oS, basepoint := D.inU ⟨X.basepoint, hb⟩ }
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (dualTubeMap T hT) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact fun p => (contMDiffAt_dualTubeMap_and_preservesAt T hT hoU hoZ p).1
  have hinj : ∀ p, Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (dualTubeMap T hT) p) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    intro p
    obtain ⟨A, hA, -⟩ := (contMDiffAt_dualTubeMap_and_preservesAt T hT hoU hoZ p).2
    rw [show (⇑(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (dualTubeMap T hT) p)) = A from
      funext fun v => (hA v).symm]
    exact A.injective
  let K' : Knot.Link (𝓡 3) X'.carrier 1 :=
    { toFun := fun _ t => dualTubeMap T hT (t, 0)
      contMDiff' := fun _ => contMDiff_comp_curve hsm contDiff_id contDiff_const
      periodic' := fun _ t => dualTubeMap_add_two_pi T hT t 0
      mfderiv_ne_zero' := fun _ t => mfderiv_comp_ne_zero hsm (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hinj _)
      injective' := fun i j s t h => ⟨Subsingleton.elim i j, (dualTubeMap_injective T hT h).2⟩ }
  refine ⟨X', ⟨{
    knot := K'
    tube :=
      { toFun := fun _ => dualTubeMap T hT
        contMDiff' := fun _ => hsm
        periodic' := fun _ => dualTubeMap_add_two_pi T hT
        mfderiv_injective' := fun _ => hinj
        injective' := fun i j s t w w' h =>
          ⟨Subsingleton.elim i j, dualTubeMap_injective T hT h⟩
        core' := fun _ _ => rfl }
    preservesOrientation := fun _ p =>
      (contMDiffAt_dualTubeMap_and_preservesAt T hT hoU hoZ p).2
    toBase := ⟨Manifold.Regluing.Space.val, Manifold.Regluing.Space.mk, fun _ => rfl, fun _ => rfl⟩
    toBase_dualPolarMap := fun q => ?_
    toBase_mem_core_iff := fun y => ?_
    contMDiffAt_toBase := fun y hy => ?_
    preservesAt_toBase := fun y hy => ?_
    toBase_basepoint := rfl }⟩⟩
  · show (if (dualPolarMap q).2 = 0 then _ else _) = _
    rw [if_neg (show (dualPolarMap q).2 ≠ 0 from Complex.exp_ne_zero _), T.dualTurnMap_dualPolarMap]
  · constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, congrArg Manifold.Regluing.Space.mk ?_⟩
      simp only [if_true]
      exact (T.core 0 t).trans ht
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      show K 0 t = if (0 : ℂ) = 0 then T 0 (t, 0) else _
      rw [if_pos rfl, T.core]
  all_goals
    obtain ⟨y⟩ := y
    have hyU : y ∈ D.U := fun ⟨t, ht⟩ => hy ⟨t, congrArg Manifold.Regluing.Space.mk
      (by simp only [if_true]; exact (T.core 0 t).trans ht)⟩
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D.inU ⟨y, hyU⟩ :=
      (isLocalDiffeomorphAt_comp_inl_iff (f := D.proj)).2
        (Manifold.Regluing.isLocalDiffeomorph_proj hD (Sum.inl ⟨y, hyU⟩))
    have hval : ContMDiffAt (𝓡 3) (𝓡 3) ∞ Manifold.Regluing.Space.val (D.inU ⟨y, hyU⟩) :=
      hl.contMDiffAt_comp_iff.1 contMDiff_subtype_val.contMDiffAt
  · exact hval
  · exact Manifold.Orientation.PreservesAt.of_comp_right (j := D.inU) (hoU ⟨y, hyU⟩)
      (X.orientation.restrictOpens_preserves D.U _) (hval.mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp))

end FloerAnalysis

end

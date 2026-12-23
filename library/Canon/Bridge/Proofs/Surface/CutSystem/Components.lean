/-
The components over a simple closed curve in a simply connected covering.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Crossings
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimpleLoopRoot

/-!
# Components over a curve

The component over a simple closed curve through a lifted point is the lift of the curve through
it.  A loop whose lift ends on the component where it starts is homotopic to a power of the
curve, which has exponent one up to sign when the loop is simple and does not separate.

## Main results

* `Canon.SimpleClosedCurve.component_eq_range`: the component is the lifted curve.
* `Canon.SimpleClosedCurve.smul_mem_component_iff`: the deck transformations keeping it.
* `Canon.SimpleClosedCurve.loopHomotopic_of_lift_end`, `natAbs_eq_one_of_lift_end`: a loop whose
  lift moves along a lift of a curve by `j` periods is homotopic to the power `j` of the curve, and
  `j = ± 1` when it is simple and not null-homotopic.
-/

noncomputable section

open Set Function Filter Surface Topology
open scoped Manifold ContDiff Topology unitInterval

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {E : Type} [TopologicalSpace E] {p : E → F}

/-- Near a point of a lifted curve, every point over the curve is on that lift. -/
theorem SimpleClosedCurve.eventually_mem_lift [T2Space F] (a : SimpleClosedCurve (𝓡 2) F)
    (hp : IsCoveringMap p) {L : ℝ → E} (hL : Continuous L) (hLa : ∀ t, p (L t) = a t) (x : ℝ) :
    ∀ᶠ z in 𝓝 (L x), p z ∈ a.range → z ∈ Set.range L := by
  obtain ⟨φ, hφ, hpφ⟩ := hp.isLocalHomeomorph (L x)
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1
    (hL.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hφ) : L ⁻¹' φ.source ∈ 𝓝 x)
  set r := min η (1 / 2)
  have hr : 0 < r := lt_min hη (by norm_num)
  have hK : IsClosed (a.toFun '' Icc (x + r) (x + 1 - r)) :=
    (isCompact_Icc.image a.contMDiff_toFun.continuous).isClosed
  have hx : p (L x) ∈ (a.toFun '' Icc (x + r) (x + 1 - r))ᶜ := by
    rintro ⟨t, ht, hta⟩
    obtain ⟨m, hm⟩ := a.injective_mod x t (by rw [hta, hLa])
    have h0 : ((0 : ℤ) : ℝ) < m := by push_cast; linarith [ht.1]
    have h1 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2]
    have : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
    omega
  filter_upwards [φ.open_source.mem_nhds hφ,
    hp.continuous.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hx)] with z hz hzK
  rintro ⟨t, ht⟩
  obtain ⟨u, hu, htu⟩ := a.periodic.exists_mem_Ico one_pos t (x - r)
  have hux : |u - x| < r := by
    rw [abs_lt]
    refine ⟨?_, not_le.1 fun h => hzK ⟨u, ⟨by linarith, by linarith [hu.2]⟩, htu.symm.trans ht⟩⟩
    rcases hu.1.eq_or_lt with h | h
    · exfalso
      refine hzK ⟨u + 1, ⟨by linarith [min_le_right η (1 / 2 : ℝ)], by linarith⟩, ?_⟩
      rw [show a.toFun (u + 1) = a u from a.periodic u]
      exact htu.symm.trans ht
    · linarith
  have hLu : L u ∈ φ.source := hsub (by
    rw [Metric.mem_ball, Real.dist_eq]; exact hux.trans_le (min_le_left _ _))
  refine ⟨u, φ.injOn hLu hz ?_⟩
  rw [← hpφ, hLa]
  exact htu.symm.trans ht

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- A homotopy of loops read on one period gives a free homotopy of the periodic loops. -/
theorem loopHomotopic_of_homotopy {f g : ℝ → F} (hf : Periodic f 1) (hg : Periodic g 1)
    (G : I × I → F) (hG : Continuous G) (h01 : ∀ u, G (u, 0) = G (u, 1))
    (h0 : ∀ t : I, G (0, t) = f t) (h1 : ∀ t : I, G (1, t) = g t) : LoopHomotopic f g := by
  let H : ℝ × ℝ → F := fun q =>
    G (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one (Int.fract q.2))
  have hH : Continuous H := by
    refine ContinuousOn.comp_fract
      (f := fun (q : ℝ × ℝ) s => G (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one s))
      ?_ continuous_snd fun u => ?_
    · exact (hG.comp ((continuous_projIcc.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_projIcc.comp continuous_snd))).continuousOn
    · rw [projIcc_left, projIcc_right]
      exact h01 _
  have hproj : ∀ t, ((projIcc 0 1 zero_le_one (Int.fract t) : I) : ℝ) = Int.fract t := fun t => by
    rw [projIcc_of_mem _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]
  refine ⟨H, hH, fun t => ?_, fun t => ?_, fun u t => by simp [H]⟩
  · show G (projIcc 0 1 zero_le_one 0, _) = f t
    rw [projIcc_left]
    refine (h0 _).trans ?_
    rw [hproj, ← Int.self_sub_floor]
    simpa using hf.sub_int_mul_eq (x := t) ⌊t⌋
  · show G (projIcc 0 1 zero_le_one 1, _) = g t
    rw [projIcc_right]
    refine (h1 _).trans ?_
    rw [hproj, ← Int.self_sub_floor]
    simpa using hg.sub_int_mul_eq (x := t) ⌊t⌋

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- The component over a curve through a point of a lift is the range of the lift. -/
theorem SimpleClosedCurve.component_eq_range [T2Space F] (a : SimpleClosedCurve (𝓡 2) F)
    (hp : IsCoveringMap p) {L : ℝ → E} (hL : Continuous L) (hLa : ∀ t, p (L t) = a t) (x : ℝ) :
    connectedComponentIn (p ⁻¹' a.range) (L x) = Set.range L := by
  have hmem : ∀ t, L t ∈ p ⁻¹' a.range := fun t => ⟨t, (hLa t).symm⟩
  refine Subset.antisymm (fun z hz => by_contra fun hzL => ?_)
    ((isPreconnected_range hL).subset_connectedComponentIn ⟨x, rfl⟩ (Set.range_subset_iff.2 hmem))
  -- near a point over the curve off the lift there is none on it
  have hoff : ∀ y ∈ p ⁻¹' a.range, y ∉ Set.range L →
      ∀ᶠ w in 𝓝 y, p w ∈ a.range → w ∉ Set.range L := by
    rintro y ⟨s, hs⟩ hy
    obtain ⟨M, ⟨hMs, hM⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      ⟨a.toFun, a.contMDiff_toFun.continuous⟩ s y hs.symm
    have hMa : ∀ t, p (M t) = a t := congrFun hM
    filter_upwards [hMs ▸ a.eventually_mem_lift hp M.continuous hMa s] with w hw hwa
    rintro ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := hw hwa
    obtain ⟨m, hm⟩ := a.injective_mod u v (by rw [← hMa, ← hLa, hu])
    have heq := congrFun (hp.eq_of_comp_eq M.continuous (hL.comp (continuous_add_const (m : ℝ)))
      (funext fun t => show p (M t) = p (L (t + m)) by
        rw [hMa, hLa, show t + (m : ℝ) = t + m * 1 by ring, a.periodic.int_mul m t])
      u (by rw [hu, Function.comp_apply, ← hm])) s
    exact hy ⟨s + m, by rw [← hMs]; exact heq.symm⟩
  have hon : ∀ t, ∀ᶠ w in 𝓝 (L t), p w ∈ a.range → w ∈ Set.range L :=
    a.eventually_mem_lift hp hL hLa
  obtain ⟨V, hV, hVsub⟩ : ∃ V, IsOpen V ∧ p ⁻¹' a.range ∩ V = Set.range L := by
    refine ⟨interior {w | p w ∈ a.range → w ∈ Set.range L}, isOpen_interior, Subset.antisymm
      (fun w hw => interior_subset hw.2 hw.1) ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨hmem t, mem_interior_iff_mem_nhds.2 (hon t)⟩
  obtain ⟨V', hV', hV'sub⟩ : ∃ V', IsOpen V' ∧ p ⁻¹' a.range ∩ V' = p ⁻¹' a.range \ Set.range L := by
    refine ⟨interior {w | p w ∈ a.range → w ∉ Set.range L}, isOpen_interior, Subset.antisymm
      (fun w hw => ⟨hw.1, interior_subset hw.2 hw.1⟩) fun w hw => ⟨hw.1,
        mem_interior_iff_mem_nhds.2 (hoff w hw.1 hw.2)⟩⟩
  have hsub := connectedComponentIn_subset (p ⁻¹' a.range) (L x)
  obtain ⟨w, hw, hwV, hwV'⟩ :=
    (isPreconnected_connectedComponentIn (F := p ⁻¹' a.range) (x := L x)) V V' hV hV'
      (fun w hw => by
        by_cases h : w ∈ Set.range L
        · exact .inl (hVsub.symm.subset h).2
        · exact .inr (hV'sub.symm.subset ⟨hsub hw, h⟩).2)
      ⟨L x, mem_connectedComponentIn (hmem x), (hVsub.symm.subset ⟨x, rfl⟩).2⟩
      ⟨z, hz, (hV'sub.symm.subset ⟨hsub hz, hzL⟩).2⟩
  exact (hV'sub.subset ⟨hsub hw, hwV'⟩).2 (hVsub.subset ⟨hsub hw, hwV⟩)

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A deck transformation takes one point of a component back to it exactly if it takes any
other. -/
theorem SimpleClosedCurve.smul_mem_component_iff (a : SimpleClosedCurve (𝓡 2) F)
    (h : deckTransformations p) {e y z : E}
    (hy : y ∈ connectedComponentIn (p ⁻¹' a.range) e)
    (hz : z ∈ connectedComponentIn (p ⁻¹' a.range) e) :
    h • y ∈ connectedComponentIn (p ⁻¹' a.range) e ↔
      h • z ∈ connectedComponentIn (p ⁻¹' a.range) e := by
  suffices key : ∀ {y z}, y ∈ connectedComponentIn (p ⁻¹' a.range) e →
      z ∈ connectedComponentIn (p ⁻¹' a.range) e →
      h • y ∈ connectedComponentIn (p ⁻¹' a.range) e →
      h • z ∈ connectedComponentIn (p ⁻¹' a.range) e from ⟨key hy hz, key hz hy⟩
  intro y z hy hz hhy
  have hsub : (fun w => h • w) '' connectedComponentIn (p ⁻¹' a.range) e ⊆ p ⁻¹' a.range := by
    rintro _ ⟨w, hw, rfl⟩
    show p (h • w) ∈ a.range
    rw [show p (h • w) = p w from h.2 w]
    exact connectedComponentIn_subset (p ⁻¹' a.range) e hw
  rw [connectedComponentIn_eq hhy]
  exact (isPreconnected_connectedComponentIn.image _ h.1.continuous.continuousOn
    ).subset_connectedComponentIn ⟨y, hy, rfl⟩ hsub ⟨z, hz, rfl⟩

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

omit [LocallyPathConnectedSpace E] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A loop whose lift runs from a point of a lift of a curve to the point `j` periods on is freely
homotopic to the power `j` of the curve. -/
theorem SimpleClosedCurve.loopHomotopic_of_lift_end (hp : IsCoveringMap p)
    {a γ : SimpleClosedCurve (𝓡 2) F} (L A : C(ℝ, E)) (hLγ : ∀ t, p (L t) = γ t)
    (hAa : ∀ t, p (A t) = a t) {x : ℝ} {j : ℤ} (hAx : A x = L 0) (hu : A (x + j) = L 1) :
    LoopHomotopic γ.toFun fun t => a ((j : ℝ) * t) := by
  -- the two lifted paths with the same ends
  let P : Path (L 0) (L 1) := ⟨⟨fun s => L (s : ℝ), by fun_prop⟩, by simp, by simp⟩
  let Q : Path (L 0) (L 1) :=
    ⟨⟨fun s => A (x + (j : ℝ) * (s : ℝ)), by fun_prop⟩, by simp [hAx], by simp [hu]⟩
  obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic P Q
  have hper : Periodic (fun t => a (x + (j : ℝ) * t)) 1 := fun t => by
    show a.toFun _ = a.toFun _
    rw [show x + (j : ℝ) * (t + 1) = x + j * t + (j : ℝ) * 1 by ring]
    exact a.periodic.int_mul j _
  have hhom : LoopHomotopic γ.toFun fun t => a (x + j * t) :=
    loopHomotopic_of_homotopy γ.periodic hper (fun q => p (G q)) (hp.continuous.comp G.continuous)
      (fun u => by
        show p (G (u, 0)) = p (G (u, 1))
        rw [Path.Homotopy.source, Path.Homotopy.target, hLγ, hLγ, ← zero_add (1 : ℝ), γ.periodic])
      (fun t => (congrArg p (G.apply_zero t)).trans (hLγ t))
      fun t => (congrArg p (G.apply_one t)).trans (hAa _)
  refine hhom.trans ⟨fun q => a ((1 - q.1) * x + j * q.2),
    a.contMDiff_toFun.continuous.comp (by fun_prop), fun t => by simp, fun t => by simp,
    fun u t => ?_⟩
  show a.toFun _ = a.toFun _
  rw [show (1 - u) * x + (j : ℝ) * (t + 1) = (1 - u) * x + j * t + (j : ℝ) * 1 by ring]
  exact a.periodic.int_mul j _

/-- A simple loop that is not null-homotopic and is lifted from a point of a lift of a curve to
the point `j` periods on has `j = ± 1`. -/
theorem SimpleClosedCurve.natAbs_eq_one_of_lift_end [ConnectedSpace F]
    (o : ManifoldOrientation (𝓡 2) F) {a γ : SimpleClosedCurve (𝓡 2) F} (hp : IsCoveringMap p)
    (hs : Surjective p) (hγ : ∀ z, ¬ LoopHomotopic γ.toFun fun _ => z) (L A : C(ℝ, E))
    (hLγ : ∀ t, p (L t) = γ t) (hAa : ∀ t, p (A t) = a t) {x : ℝ} {j : ℤ} (hAx : A x = L 0)
    (hu : A (x + j) = L 1) : j.natAbs = 1 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hq := isQuotientCoveringMap_deckTransformations hp hs
  let pγ : Path (γ 0) (γ 0) :=
    ⟨⟨fun t => γ (t : ℝ), γ.contMDiff_toFun.continuous.comp continuous_subtype_val⟩, by simp,
      by simpa using γ.periodic 0⟩
  have hax : a x = γ 0 := by rw [← hAa, hAx, hLγ]
  let pa : Path (γ 0) (γ 0) :=
    ⟨⟨fun t => a (x + (t : ℝ)), a.contMDiff_toFun.continuous.comp (by fun_prop)⟩,
      by simpa using hax, by simpa using (a.periodic x).trans hax⟩
  set Φ := hq.fundamentalGroupToMulOpposite (x := γ 0) ⟨L 0, hLγ 0⟩
  have hmon : ∀ (P : Path (γ 0) (γ 0)) (f : C(ℝ, E)), f 0 = L 0 →
      (∀ t : I, p (f t) = P t) → (Φ (FundamentalGroup.fromPath (.mk P))).unop • L 0 = f 1 := by
    intro P f hf0 hf
    refine (hq.unop_fundamentalGroupToMulOpposite_smul (e := ⟨L 0, hLγ 0⟩)
      (γ := FundamentalGroup.fromPath (.mk P))).trans ?_
    show hp.liftPath P.toContinuousMap (L 0) _ 1 = f 1
    rw [← (hp.eq_liftPath_iff' (Γ := f.comp ⟨Subtype.val, continuous_subtype_val⟩)
      (by rw [P.coe_toContinuousMap, P.source, hLγ])).2 ⟨funext hf, hf0⟩]
    rfl
  have hδγ := hmon pγ L rfl fun t => hLγ t
  have hδa := hmon pa ⟨fun t => A (x + t), by fun_prop⟩ (by simp [hAx]) fun t => hAa _
  set δa := (Φ (FundamentalGroup.fromPath (.mk pa))).unop
  have hshift : ∀ t, A (t + 1) = δa • A t := congrFun (hp.eq_of_comp_eq
    (A.continuous.comp (continuous_add_const 1)) (δa.1.continuous.comp A.continuous)
    (funext fun t => show p (A (t + 1)) = p (δa • A t) by
      rw [show p (δa • A t) = p (A t) from δa.2 _, hAa, hAa, a.periodic t]) x
    (show A (x + 1) = δa • A x by rw [hAx, hδa]; rfl))
  refine γ.natAbs_eq_one_of_zpow_eq o pγ (fun t => rfl) (fun hone => ?_)
    (d := FundamentalGroup.fromPath (.mk pa)) (n := j) ?_
  · obtain ⟨K⟩ := (Path.Homotopic.Quotient.eq).1
      (show Path.Homotopic.Quotient.mk pγ = Path.Homotopic.Quotient.mk (Path.refl (γ 0)) from
        congrArg FundamentalGroup.toPath hone)
    exact hγ (γ 0)
      (loopHomotopic_of_homotopy γ.periodic (fun _ => rfl) K K.continuous
        (fun u => by rw [Path.Homotopy.source, Path.Homotopy.target])
        (fun t => (K.apply_zero t).trans rfl) fun t => (K.apply_one t).trans rfl)
  · refine hq.fundamentalGroupToMulOpposite_injective ⟨L 0, hLγ 0⟩ (MulOpposite.unop_injective
      (Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq
        (Homeomorph.continuous _) (Homeomorph.continuous _)
        (funext fun e => ((Φ _).unop.2 e).trans ((Φ _).unop.2 e).symm) (L 0) ?_)))))
    show (Φ (FundamentalGroup.fromPath (.mk pa) ^ j)).unop • L 0 =
      (Φ (FundamentalGroup.fromPath (.mk pγ))).unop • L 0
    rw [hδγ, map_zpow, MulOpposite.unop_zpow, ← hAx,
      ← deckTransformations_apply_add_int δa hshift, hu]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A lift of a null-homotopic loop is periodic. -/
theorem lift_one_eq_of_loopHomotopic_const {f : ℝ → F} (hp : IsCoveringMap p) {L : C(ℝ, E)}
    (hLf : ∀ t, p (L t) = f t) {z : F} (h : LoopHomotopic f fun _ => z) : L 1 = L 0 := by
  obtain ⟨H, hH, hH0, hH1, hHp⟩ := h
  obtain ⟨Ĥ, ⟨hĤ0, hĤ⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    (⟨H, hH⟩ : C(ℝ × ℝ, F)) ((0 : ℝ), (0 : ℝ)) (L 0) (by simp [hLf, hH0])
  have hĤp : ∀ q, p (Ĥ q) = H q := congrFun hĤ
  have hL : ∀ t, Ĥ (0, t) = L t := congrFun (hp.eq_of_comp_eq (g₁ := fun t : ℝ => Ĥ (0, t))
    (by fun_prop) L.continuous (funext fun t => by simp [hĤp, hH0, hLf]) 0 hĤ0)
  have hconst : Ĥ (1, 1) = Ĥ (1, 0) := congrFun (hp.eq_of_comp_eq (g₁ := fun t : ℝ => Ĥ (1, t))
    (g₂ := fun _ => Ĥ (1, 0)) (by fun_prop) continuous_const
    (funext fun t => by simp [hĤp, hH1]) 0 rfl) 1
  have := congrFun (hp.eq_of_comp_eq (g₁ := fun u : ℝ => Ĥ (u, 1)) (g₂ := fun u => Ĥ (u, 0))
    (by fun_prop) (by fun_prop) (funext fun u => by simp [hĤp, ← hHp u 0]) 1 hconst) 0
  simpa [hL] using this

/-- A lift of a simple closed curve that is not null-homotopic has no period. -/
theorem SimpleClosedCurve.eq_zero_of_lift_periodic [ConnectedSpace F]
    (o : ManifoldOrientation (𝓡 2) F) {a : SimpleClosedCurve (𝓡 2) F} (hp : IsCoveringMap p)
    (hs : Surjective p) (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) (A : C(ℝ, E))
    (hAa : ∀ t, p (A t) = a t) {x : ℝ} {m : ℤ} (h : A (x + m) = A x) : m = 0 := by
  have hper : ∀ t, A (t + m) = A t := congrFun (hp.eq_of_comp_eq
    (g₁ := fun t : ℝ => A (t + m)) (by fun_prop) A.continuous (funext fun t => by
      simp only [Function.comp_apply, hAa]
      simpa using a.periodic.int_mul m t) x h)
  have key : ∀ l : ℤ, A (1 + l * m) = A 1 → (1 + l * m).natAbs = 1 := fun l hl =>
    SimpleClosedCurve.natAbs_eq_one_of_lift_end o hp hs ha A A hAa hAa (x := 0) rfl
      (by push_cast; rw [zero_add, hl])
  have h1 := key 1 (by push_cast; rw [one_mul]; exact hper 1)
  have h2 := key 2 (by
    push_cast
    rw [show (1 : ℝ) + 2 * m = 1 + m + m by ring, hper, hper])
  omega

end Canon

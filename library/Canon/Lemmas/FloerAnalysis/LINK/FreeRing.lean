/-
The outer points of a disc of a small free pair in a ball about a crossing.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FloerAnalysis.LINK.FreePairCurve
import Canon.Lemmas.FloerAnalysis.LINK.InnerSquares
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.CrossingPoints
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.DivisorIsolated
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathHolomorphic
import Canon.Lemmas.FloerAnalysis.Stab.GlueDisk

/-!
# The outer points in a ball about a crossing

Let a solution of the path of a small free pair keep, on a closed ball of the open strip, two
points in `‖ζ‖ < 1` and none in `1/2 ≤ ‖ζ‖ ≤ 2`, and have on the frontier outer points that are,
with the centre, in the region of a tuple.  The other points move holomorphically, so by the open
image none enters the connected set of the region, and they stay, with the centre, near the tuple.

## Main results

* `FloerAnalysis.Link.IsFreeNeckModel.notMem_ring_ball`: the connected set is missed.
* `FloerAnalysis.Link.IsFreeNeckModel.outer_mem_ball`: the outer tuples stay in the open set.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η t : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
  {T₀ T₁ : Set (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  {v : ℝ × ℝ → SymmetricProductSpace P.D.Surface (P.D.d + 1)}
  (hv : IsStripSolution T₀ T₁ (fun z => J' z.1) univ v)
  {a : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hball : closedBall a r ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))

open Classical

variable
  (h2 : ∀ z ∈ closedBall a r, (points (v z)).countP (· ∈ coordDisc S.coord 1) = 2)
  (hband : ∀ z ∈ closedBall a r, ∀ p ∈ points (v z),
    ¬ (p ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 p‖ ∈ Icc (1 / 2 : ℝ) 2))
include hM hv hball h2 hband

omit hM hv hball h2 in
/-- A point of the solution is inside the disc of radius one or outside that of radius two. -/
theorem mem_coordDisc_or_notMem {z : ℝ × ℝ} (hz : z ∈ closedBall a r) {p : P.D.Surface}
    (hp : p ∈ points (v z)) :
    p ∈ coordDisc S.coord 1 ∨
      ¬ (p ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 p‖ ≤ 2) := by
  by_cases hs : p ∈ (S.coord.coord 0).source
  · rcases lt_or_ge ‖S.coord.coord 0 p‖ 1 with h1 | h1
    · exact Or.inl ⟨hs, mem_ball_zero_iff.2 h1⟩
    · exact Or.inr fun h => hband z hz p hp ⟨hs, by linarith, h.2⟩
  · exact Or.inr fun h => hs h.1

/-- **The component.**  At a time with distinct points a point outside the disc is a single
component in an open set about it. -/
theorem IsFreeNeckModel.exists_isSingleComponent_outer {w : ℂ}
    (hw : Complex.equivRealProdCLM w ∈ ball a r)
    (hn : (points (v (Complex.equivRealProdCLM w))).Nodup) {p : P.D.Surface}
    (hp : p ∈ points (v (Complex.equivRealProdCLM w))) (hp1 : p ∉ coordDisc S.coord 1) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ (chartAt ℂ p).source ∧
      IsSingleComponent (chartAt ℂ p) U (v ∘ Complex.equivRealProdCLM) w := by
  set e := Complex.equivRealProdCLM with he
  set Ω : Set ℂ := e ⁻¹' ball a r with hΩdef
  have hΩ : IsOpen Ω := isOpen_ball.preimage e.continuous
  have hΩO : ∀ y ∈ Ω, e y ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun y hy =>
    hball (ball_subset_closedBall hy)
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) ∞ (v ∘ e) Ω :=
    hv.contMDiffOn.comp e.toContinuousLinearMap.contMDiff.contMDiffOn fun y hy =>
      ⟨mem_univ _, prod_mono Ioo_subset_Icc_self Subset.rfl (hΩO y hy)⟩
  obtain ⟨W, Q, hwW, hQ⟩ := exists_isLocalLift hΩ hsm (z := w) hw hn
  obtain ⟨hmk, hinj, hmd, -⟩ := hQ.2 w hwW
  rw [← show SymmetricProductSpace.mk (Q w) = v (e w) from hmk] at hp
  obtain ⟨n, rfl⟩ := mem_points_mk.1 hp
  obtain ⟨N, hN, hNd⟩ := (finite_range (Q w)).t2_separation
  set φ := chartAt ℂ (Q w n) with hφ
  have hfar : Q w n ∉ closure (coordDisc S.coord 1) := by
    rcases mem_coordDisc_or_notMem hband (ball_subset_closedBall hw)
      (show Q w n ∈ points (v (e w)) from
        (show SymmetricProductSpace.mk (Q w) = v (e w) from hmk) ▸ mem_points_mk.2 ⟨n, rfl⟩)
      with h | h
    · exact absurd h hp1
    · intro hcl
      have hsub : closure (coordDisc S.coord 1) ⊆
          (S.coord.coord 0).source ∩ S.coord.coord 0 ⁻¹' closedBall 0 2 :=
        closure_minimal (fun x hx => ⟨hx.1, mem_closedBall_zero_iff.2
          ((mem_ball_zero_iff.1 hx.2).le.trans one_le_two)⟩)
          (Stab.isClosed_closedDisc_of_target S.coord S.target (by norm_num))
      exact h ⟨(hsub hcl).1, mem_closedBall_zero_iff.1 (hsub hcl).2⟩
  refine ⟨N (Q w n) ∩ φ.source, (hN _).2.inter φ.open_source, ⟨(hN _).1, mem_chart_source _ _⟩,
    inter_subset_right, fun y => Q y n, (hmd n).continuousAt, ?_⟩
  have hQc : ContinuousAt Q w := continuousAt_pi.2 fun m => (hmd m).continuousAt
  filter_upwards [hQ.1.mem_nhds hwW, hΩ.mem_nhds hw,
    eventually_all.2 fun m => (hmd m).continuousAt.eventually ((hN (Q w m)).2.mem_nhds (hN _).1),
    (hmd n).continuousAt.eventually (φ.open_source.mem_nhds (mem_chart_source _ _)),
    (hmd n).continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hfar)]
    with y hyW hyΩ hyN hyφ hyout
  obtain ⟨hmky, hinjy, hmdy, hdy⟩ := hQ.2 y hyW
  have hval : SymmetricProductSpace.mk (Q y) = v (e y) := hmky
  refine ⟨hmky ▸ mem_points_mk.2 ⟨n, rfl⟩, fun q hq hqU => ?_, ?_⟩
  · rw [← hmky] at hq
    obtain ⟨m, rfl⟩ := mem_points_mk.1 hq
    by_contra hne
    have hmn : Q w m ≠ Q w n := fun h => hne (by rw [hinj h])
    exact disjoint_left.1 (hNd ⟨m, rfl⟩ ⟨n, rfl⟩ hmn) (hyN m) hqU.1
  -- the derivative of the component commutes with `i`
  have hyO := hΩO y hyΩ
  obtain ⟨i, j, hij, hi, hj, hout⟩ := exists_pair_mem (p := Q y) (c := S.coord) (δ := 1)
    (by rw [hval]; convert h2 _ (ball_subset_closedBall hyΩ))
  have hni : n ≠ i := fun h' => hyout (subset_closure (h' ▸ hi))
  have hnj : n ≠ j := fun h' => hyout (subset_closure (h' ▸ hj))
  have hs : (e y).1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hyO.1
  have hab : J' (e y).1 (SymmetricProductSpace.mk (Q y))
      (mkDeriv (Q y) fun m => derivAt (fun x => Q x m) y 1) =
        mkDeriv (Q y) fun m => derivAt (fun x => Q x m) y Complex.I := by
    rw [hdy, hdy, hval]
    have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) v (e y) :=
      ((hv.contMDiffOn _ ⟨mem_univ _, prod_mono Ioo_subset_Icc_self Subset.rfl hyO⟩).contMDiffAt
        (inter_mem univ_mem (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hyO)
          (prod_mono Ioo_subset_Icc_self Subset.rfl)))).mdifferentiableAt (by simp)
    have hfd : ∀ x : ℂ, planeDeriv (v ∘ e) y x =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) v (e y) (e x) := fun x => by
      rw [planeDeriv, mfderiv_comp y hvd e.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        ContinuousLinearEquiv.fderiv]
      rfl
    rw [hfd, hfd, show e (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) by simp [he],
      show e Complex.I = ((0 : ℝ), (1 : ℝ)) by simp [he]]
    exact (eq_apply_of_add_apply_eq_zero (J' (e y).1 (v (e y)))
      (A'.sq_apply_of_isPath hM.isPath _ hs _) (hv.equation _ ⟨mem_univ _, hyO⟩)).symm
  have hδ : t ^ 6 ≤ (1 : ℝ) := pow_le_one₀ hM.pos.le (by linarith [hM.lt_half])
  have hI := (hM.apply_pair hs hδ one_le_two hij hi hj hout hinjy hab).1 n hni hnj
  exact mdifferentiableAt_iff_differentiableAt.1
    ((((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (Q w n))).contMDiffAt
      (φ.open_source.mem_nhds hyφ)).mdifferentiableAt (by simp)).comp y
      (Stab.mdifferentiableAt_complex_of_real (hmdy n) hI))

include hr

/-- **The connected set is missed.**  If on the frontier no point is in the connected set `L` off
the closed disc, which reaches a point inside radius `3/2`, then no point is in it on the ball. -/
theorem IsFreeNeckModel.notMem_ring_ball {L : Set P.D.Surface} (hL : IsPreconnected L)
    (hL₁ : ∀ p ∈ L, ¬ (p ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 p‖ ≤ 1))
    (hL₂ : ∃ p ∈ L, p ∈ (S.coord.coord 0).source ∧ 1 < ‖S.coord.coord 0 p‖ ∧
      ‖S.coord.coord 0 p‖ < 3 / 2)
    (hsph : ∀ z ∈ sphere a r, ∀ p ∈ points (v z), p ∉ L) :
    ∀ z ∈ closedBall a r, ∀ p ∈ points (v z), p ∉ L := by
  have : CompactSpace P.D.Surface := P.D.isOfType.compactSpace
  intro z hz p hp hpL
  obtain ⟨q, hqL, hq, hq1, hq2⟩ := hL₂
  set e := Complex.equivRealProdCLM with he
  set Qc : Set ℂ := e.toHomeomorph ⁻¹' closedBall a r with hQc
  have hQcc : IsCompact Qc := e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  have hintc : interior Qc = e.toHomeomorph ⁻¹' ball a r := by
    rw [hQc, ← e.toHomeomorph.preimage_interior, interior_closedBall a hr.ne']
  obtain ⟨z₀, hz₀⟩ : (sphere a r).Nonempty := NormedSpace.sphere_nonempty.2 hr.le
  have hvc : ContinuousOn v (closedBall a r) := hv.contMDiffOn.continuousOn.mono fun w hw =>
    ⟨mem_univ _, prod_mono Ioo_subset_Icc_self Subset.rfl (hball hw)⟩
  have hgc : ContinuousOn (v ∘ e) Qc := hvc.comp e.continuous.continuousOn fun w hw => hw
  obtain ⟨J₀, ⟨-, -, hV, hdiag, -, -, -⟩, -⟩ := A'.exists_isNearlySymmetric
  have hCR : ∀ w ∈ interior Qc, (v ∘ e) w ∈ A'.nearDiagonal →
      planeDeriv (v ∘ e) w Complex.I = Complex.I • planeDeriv (v ∘ e) w 1 := fun w hw hwV => by
    rw [hintc] at hw
    have hwT := hball (ball_subset_closedBall hw)
    exact (Bubble.mdifferentiableAt_comp_equivRealProd hv (w := w) ⟨mem_univ _, hwT⟩).2
      fun ξ => hM.isPath.2.1 _ (Ioo_subset_Icc_self hwT.1) _ hwV ξ
  have hmd : ∀ w ∈ interior Qc, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) (v ∘ e) w :=
    fun w hw => by
      rw [hintc] at hw
      exact (Bubble.mdifferentiableAt_comp_equivRealProd hv (w := w)
        ⟨mem_univ _, hball (ball_subset_closedBall hw)⟩).1
  have hbd : ∀ b ∈ L, ∀ w ∈ Qc, w ∉ interior Qc → b ∉ points ((v ∘ e) w) :=
    fun b hb w hw hwi hbw => by
      rw [hintc] at hwi
      exact hsph (e w) ((mem_closedBall.1 hw).eq_of_not_lt hwi) b hbw hb
  have hL1 : ∀ b ∈ L, b ∉ coordDisc S.coord 1 := fun b hb hd =>
    hL₁ b hb ⟨hd.1, (mem_ball_zero_iff.1 hd.2).le⟩
  have hrep : ∀ w, ¬ (points ((v ∘ e) w)).Nodup → (v ∘ e) w ∈ A'.nearDiagonal := fun w hn => by
    obtain ⟨s, hs⟩ := mk_surjective ((v ∘ e) w)
    exact hdiag ⟨s, fun hinj => hn (hs ▸ nodup_points_mk.2 hinj), hs⟩
  obtain ⟨w, hw, hqw⟩ := Bubble.forall_exists_mem_points_of_nhds (f := v ∘ e) (Q := Qc) hQcc hL hgc
    (fun b hb w hw hbw => by
      have hwi : w ∈ interior Qc := by_contra fun h' => hbd b hb w hw h' hbw
      refine ⟨hwi, ?_⟩
      suffices hdich : ∀ y ∈ interior Qc, b ∈ points ((v ∘ e) y) →
          (∀ᶠ x in 𝓝 y, b ∈ points ((v ∘ e) x)) ∨ ∀ᶠ x in 𝓝[≠] y, b ∉ points ((v ∘ e) x) by
        obtain ⟨-, hiso⟩ := Bubble.mem_interior_and_isolated_of_dichotomy hQcc
          (hintc ▸ (e.toHomeomorph.isPreconnected_preimage).2 (convex_ball a r).isPreconnected)
          (by rw [hintc, ← e.toHomeomorph.preimage_closure, closure_ball a hr.ne'])
          ⟨e.symm z₀, show e (e.symm z₀) ∈ closedBall a r by
            rw [e.apply_symm_apply]; exact sphere_subset_closedBall hz₀, fun h' => by
            rw [hintc] at h'
            have h'' : e (e.symm z₀) ∈ ball a r := h'
            rw [e.apply_symm_apply] at h''
            exact (mem_ball.1 h'').ne (mem_sphere.1 hz₀)⟩
          hgc (p := b) hdich (hbd b hb) hw hbw
        by_cases hn : (points ((v ∘ e) w)).Nodup
        · obtain ⟨U, hU, hbU, hUc, hc⟩ := hM.exists_isSingleComponent_outer hv hball h2 hband
            (hintc ▸ hwi : w ∈ e.toHomeomorph ⁻¹' ball a r) hn hbw (hL1 b hb)
          exact hc.eventually_exists_mem_points hU hUc hbw hbU hiso
            (isOpen_interior.mem_nhds hwi)
        · obtain ⟨ρ, hρ, hρsub⟩ := nhds_basis_closedBall.mem_iff.1
            (inter_mem (isOpen_interior.mem_nhds hwi) (eventually_nhdsWithin_iff.1 hiso))
          have hgK : ContinuousOn (v ∘ e) (closedBall w ρ) :=
            hgc.mono fun y hy => interior_subset (hρsub hy).1
          refine (Bubble.eventually_exists_mem_points (l := 𝓝 b) (f := fun _ => v ∘ e)
            (g := v ∘ e) (q := id) hV hρ (hrep w hn) hbw
            (fun y hy hby => by_contra fun hne => (hρsub hy).2 hne hby) hgK
            (fun y hy => (hgK y hy).tendsto.comp tendsto_snd) tendsto_id
            (Eventually.of_forall fun _ y hy => ?_)).mono
              fun b' ⟨y, hy, hby⟩ => ⟨y, (hρsub (ball_subset_closedBall hy)).1, hby⟩
          have hyi := (hρsub (ball_subset_closedBall hy)).1
          exact ⟨hmd y hyi, hCR y hyi⟩
      intro y hy hby
      by_cases hn : (points ((v ∘ e) y)).Nodup
      · obtain ⟨U, hU, hbU, hUc, hc⟩ := hM.exists_isSingleComponent_outer hv hball h2 hband
          (hintc ▸ hy : y ∈ e.toHomeomorph ⁻¹' ball a r) hn hby (hL1 b hb)
        exact hc.eventually_mem_points_or_notMem hU hUc hbU hby
      · have hyc : ContinuousAt (v ∘ e) y := (hmd y hy).continuousAt
        refine Bubble.eventually_mem_points_or_notMem hyc ?_ hby
        filter_upwards [isOpen_interior.mem_nhds hy,
          hyc.eventually (hV.mem_nhds (hrep y hn))] with x hx hxV
        exact ⟨hmd x hx, hCR x hx hxV⟩)
    hpL (z₁ := e.symm z) (show e (e.symm z) ∈ closedBall a r by rwa [e.apply_symm_apply])
    (show p ∈ points (v (e (e.symm z))) by rwa [e.apply_symm_apply]) q hqL
  rw [hintc] at hw
  exact hband (e w) (ball_subset_closedBall hw) q hqw ⟨hq, by linarith, by linarith⟩

/-- **The outer tuples stay in the open set.**  If on the frontier the outer points with the
centre form tuples of the region `W` of a tuple, they form tuples of its open set on the ball. -/
theorem IsFreeNeckModel.outer_mem_ball {W O₁ : Set (SymmetricProductSpace P.D.Surface P.D.d)}
    {L : Set P.D.Surface} (hL : IsPreconnected L)
    (hL₁ : ∀ p ∈ L, ¬ (p ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 p‖ ≤ 1))
    (hL₂ : ∃ p ∈ L, p ∈ (S.coord.coord 0).source ∧ 1 < ‖S.coord.coord 0 p‖ ∧
      ‖S.coord.coord 0 p‖ < 3 / 2)
    (hW : ∀ x ∈ W, ∀ p ∈ points x,
      (p ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 p‖ < 1 / 4) ∨ p ∉ L)
    (hcont : ∀ (T : Set (ℝ × ℝ)) (G : ℝ × ℝ → SymmetricProductSpace P.D.Surface (P.D.d + 1)),
      IsPreconnected T → ContinuousOn G T →
      (∀ z ∈ T, ∀ p ∈ points (G z), p = S.coord.point 0 ∨
        (p ∉ L ∧ p ∉ coordDisc S.coord (3 / 2))) →
      ∀ z₀ ∈ T, (∃ x ∈ W, G z₀ = appendPoint
        (SymmetricProductSpace.map (Stab.collapseDisc S.coord 1) x, S.coord.point 0)) →
      ∀ z ∈ T, G z ∈ (fun x => appendPoint (x, S.coord.point 0)) '' O₁)
    (hsph : ∀ z ∈ sphere a r, ∀ x : SymmetricProductSpace P.D.Surface P.D.d,
      points x = S.coord.point 0 ::ₘ (points (v z)).filter (· ∉ coordDisc S.coord 1) → x ∈ W)
    {z : ℝ × ℝ} (hz : z ∈ closedBall a r) {x : SymmetricProductSpace P.D.Surface P.D.d}
    (hx : points x = S.coord.point 0 ::ₘ (points (v z)).filter (· ∉ coordDisc S.coord 1)) :
    x ∈ O₁ := by
  set c := S.coord.point 0 with hc
  set f := Stab.collapseDisc S.coord 1 with hf
  have hfin : ∀ {p}, p ∈ coordDisc S.coord 1 → f p = c := fun {p} hp =>
    if_pos ⟨hp.1, mem_ball_zero_iff.1 hp.2⟩
  have hfout : ∀ {p}, p ∉ coordDisc S.coord 1 → f p = p := fun {p} hp =>
    if_neg fun h' => hp ⟨h'.1, mem_ball_zero_iff.2 h'.2⟩
  have hcd : c ∈ coordDisc S.coord 1 :=
    ⟨S.coord.point_mem 0, by rw [mem_preimage, hc, S.coord.coord_point 0]; simp⟩
  -- the points of the collapsed tuples
  have hpts : ∀ w ∈ closedBall a r, points (SymmetricProductSpace.map f (v w)) =
      c ::ₘ c ::ₘ (points (v w)).filter (· ∉ coordDisc S.coord 1) := fun w hw => by
    rw [points_map]
    conv_lhs => rw [← Multiset.filter_add_not (· ∈ coordDisc S.coord 1) (points (v w))]
    rw [Multiset.map_add,
      Multiset.map_congr rfl fun p hp => hfin (Multiset.mem_filter.1 hp).2,
      Multiset.map_congr rfl fun p hp => hfout (Multiset.mem_filter.1 hp).2, Multiset.map_id',
      Multiset.map_const', ← Multiset.countP_eq_card_filter, h2 w hw]
    simp [Multiset.replicate_succ]
  have hexists : ∀ w ∈ closedBall a r, ∃ y : SymmetricProductSpace P.D.Surface P.D.d,
      points y = c ::ₘ (points (v w)).filter (· ∉ coordDisc S.coord 1) := fun w hw => by
    refine ⟨⟨c ::ₘ (points (v w)).filter (· ∉ coordDisc S.coord 1), ?_⟩, rfl⟩
    have h' := congrArg Multiset.card (hpts w hw)
    rw [card_points, Multiset.card_cons] at h'
    omega
  obtain ⟨z₀, hz₀⟩ : (sphere a r).Nonempty := NormedSpace.sphere_nonempty.2 hr.le
  obtain ⟨x₀, hx₀⟩ := hexists z₀ (sphere_subset_closedBall hz₀)
  have hsphL : ∀ w ∈ sphere a r, ∀ p ∈ points (v w), p ∉ L := fun w hw p hp hpL => by
    by_cases hpd : p ∈ coordDisc S.coord 1
    · exact hL₁ p hpL ⟨hpd.1, (mem_ball_zero_iff.1 hpd.2).le⟩
    obtain ⟨y, hy⟩ := hexists w (sphere_subset_closedBall hw)
    rcases hW y (hsph w hw y hy) p
      (hy ▸ Multiset.mem_cons_of_mem (Multiset.mem_filter.2 ⟨hp, hpd⟩)) with h' | h'
    · exact hL₁ p hpL ⟨h'.1, h'.2.le.trans (by norm_num)⟩
    · exact h' hpL
  have hmiss := hM.notMem_ring_ball hv hr hball h2 hband hL hL₁ hL₂ hsphL
  have hvc : ContinuousOn v (closedBall a r) := hv.contMDiffOn.continuousOn.mono fun w hw =>
    ⟨mem_univ _, prod_mono Ioo_subset_Icc_self Subset.rfl (hball hw)⟩
  have hGc : ContinuousOn (fun w => SymmetricProductSpace.map f (v w)) (closedBall a r) :=
    fun w hw => by
      refine ContinuousAt.comp_continuousWithinAt (g := SymmetricProductSpace.map f) ?_ (hvc w hw)
      refine (Stab.mdifferentiableAt_map fun p hp => ?_).continuousAt
      rcases mem_coordDisc_or_notMem hband hw hp with h' | h'
      · filter_upwards [(isOpen_coordDisc S.coord 1).mem_nhds h'] with p' hp'
        refine (mdifferentiableAt_const (c := c)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_coordDisc S.coord 1).mem_nhds hp'] with p'' hp''
        exact hfin hp''
      · have hmem : ((S.coord.coord 0).source ∩ S.coord.coord 0 ⁻¹' closedBall 0 2)ᶜ ∈ 𝓝 p :=
          (Stab.isClosed_closedDisc_of_target S.coord S.target (by norm_num)).isOpen_compl.mem_nhds
            fun hp2 => h' ⟨hp2.1, mem_closedBall_zero_iff.1 hp2.2⟩
        filter_upwards [eventually_mem_nhds_iff.2 hmem] with p' hp'
        refine mdifferentiableAt_id.congr_of_eventuallyEq ?_
        filter_upwards [hp'] with p'' hp''
        exact hfout fun hd => hp'' ⟨hd.1, mem_closedBall_zero_iff.2
          ((mem_ball_zero_iff.1 hd.2).le.trans one_le_two)⟩
  have hG₀ : SymmetricProductSpace.map f (v z₀) =
      appendPoint (SymmetricProductSpace.map f x₀, c) := by
    refine SymmetricProductSpace.ext ?_
    rw [hpts z₀ (sphere_subset_closedBall hz₀), points_appendPoint, points_map, hx₀,
      Multiset.map_cons, hfin hcd]
    congr 1
    congr 1
    exact (Multiset.map_id' _).symm.trans
      (Multiset.map_congr rfl fun p hp => (hfout (Multiset.mem_filter.1 hp).2).symm)
  obtain ⟨y, hy, hyG⟩ := hcont (closedBall a r) (fun w => SymmetricProductSpace.map f (v w))
    (convex_closedBall a r).isPreconnected hGc
    (fun w hw p hp => by
      rw [hpts w hw, Multiset.mem_cons, Multiset.mem_cons] at hp
      rcases hp with hp | hp | hp
      · exact Or.inl hp
      · exact Or.inl hp
      · obtain ⟨hpv, hpd⟩ := Multiset.mem_filter.1 hp
        refine Or.inr ⟨hmiss w hw p hpv, fun h32 => ?_⟩
        rcases mem_coordDisc_or_notMem hband hw hpv with h' | h'
        · exact hpd h'
        · exact h' ⟨h32.1, (mem_ball_zero_iff.1 h32.2).le.trans (by norm_num)⟩)
    z₀ (sphere_subset_closedBall hz₀) ⟨x₀, hsph z₀ hz₀ x₀ hx₀, hG₀⟩ z hz
  have hxy : y = x := by
    refine SymmetricProductSpace.ext ?_
    have h' := congrArg points hyG
    rw [points_appendPoint, hpts z hz] at h'
    rw [hx]
    exact (Multiset.cons_inj_right c).1 h'
  exact hxy ▸ hy

end FloerAnalysis.Link

end

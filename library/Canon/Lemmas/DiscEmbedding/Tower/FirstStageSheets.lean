/-
First stages whose couples lie on one sheet of a covering.
-/
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Sockets
import Canon.Lemmas.DiscEmbedding.Grope.PlumbedMeridians
import Canon.Lemmas.DiscEmbedding.Main.FirstStageInput
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# First stages of discs with crossings balanced on every sheet

Let `p : E → M` be a quotient covering by a group `G` and let the discs have lifts.  A crossing of
two discs lies on one sheet, a deck element.  When the signs of the crossings on each sheet add up
to zero, the discs become paired discs in which the two crossings of a couple lie on one sheet.
Then both sockets of every couple lift to closed circles, and as negligible sets leave simply
connected preimages simply connected, these circles have null-homotopic parallels off the first
stages: this is what the dual tori of the children need.  No condition on `G` is used.

## Main results

* `DiscEmbedding.exists_pairedDiscs_isDualSphere_of_sheets`: couples on one sheet.
* `DiscEmbedding.isSimplyConnected_preimage_diff_of_isNegligible`: negligible sets and coverings.
* `DiscEmbedding.PairedDiscs.eventually_isSimplyConnected_preimage_stages`: thin first stages
  leave a simply connected preimage simply connected.
* `DiscEmbedding.PairedDiscs.exists_socket_lift`: sockets lift to periodic maps.
-/

open Set Metric Function Filter Module Complex Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace DiscEmbedding

section covering

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] {p : E → M}

/-- A map of a convex open set lifts through a covering, with any value over one point. -/
theorem exists_continuousOn_lift_of_isCoveringMap (hp : IsCoveringMap p) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} (hU : IsOpen U) (hUc : Convex ℝ U)
    {f : V → M} (hf : ContinuousOn f U) {x₀ : V} (hx₀ : x₀ ∈ U) {e₀ : E} (he₀ : p e₀ = f x₀) :
    ∃ F : V → E, ContinuousOn F U ∧ (∀ x ∈ U, p (F x) = f x) ∧ F x₀ = e₀ := by
  classical
  have : ContractibleSpace U := hUc.contractibleSpace ⟨x₀, hx₀⟩
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨_, hf.domRestrict⟩
    ⟨x₀, hx₀⟩ e₀ he₀
  refine ⟨fun x => if h : x ∈ U then F ⟨x, h⟩ else e₀, ?_, fun x hx => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    ext x
    exact dif_pos x.2
  · simp only [dif_pos hx]
    exact congr_fun hF ⟨x, hx⟩
  · simp only [dif_pos hx₀, hF₀]

/-- A periodic map of `ℂ × ℂ` has a periodic lift when one turn of it lifts to a closed path. -/
theorem exists_periodic_lift_of_closed (hp : IsCoveringMap p) {C : ℂ × ℂ → M} (hC : Continuous C)
    (hper : ∀ z w, C (z + 1, w) = C (z, w)) {L : ℝ → E} {a : ℝ}
    (hL : ContinuousOn L (Icc a (a + 1))) (hLp : ∀ x ∈ Icc a (a + 1), p (L x) = C ((x : ℂ), 0))
    (hclosed : L (a + 1) = L a) :
    ∃ C' : ℂ × ℂ → E, Continuous C' ∧ (∀ z w, C' (z + 1, w) = C' (z, w)) ∧
      ∀ q, p (C' q) = C q := by
  have ha : a ∈ Icc a (a + 1) := left_mem_Icc.2 (by linarith)
  obtain ⟨C', hC', hC'p, h₀⟩ := exists_continuousOn_lift_of_isCoveringMap hp isOpen_univ
    convex_univ hC.continuousOn (mem_univ ((a : ℂ), (0 : ℂ))) (hLp a ha)
  rw [continuousOn_univ] at hC'
  have hline := hp.eqOn_of_comp_eqOn (g₁ := fun x : ℝ => C' ((x : ℂ), 0)) isPreconnected_Icc
    (hC'.comp (by fun_prop)).continuousOn hL
    (fun x hx => (hC'p _ (mem_univ _)).trans (hLp x hx).symm) ha h₀
  have hshift := hp.eq_of_comp_eq (g₁ := fun q : ℂ × ℂ => C' (q.1 + 1, q.2))
    (hC'.comp (by fun_prop)) hC' (funext fun q => by
      show p (C' _) = p (C' q)
      rw [hC'p _ (mem_univ _), hC'p _ (mem_univ _), hper]) ((a : ℂ), 0) (by
      have h1 := hline (right_mem_Icc.2 (by linarith : a ≤ a + 1))
      dsimp only at h1 ⊢
      rw [ofReal_add, ofReal_one] at h1
      rw [h1, hclosed, h₀])
  exact ⟨C', hC', fun z w => congr_fun hshift (z, w), fun q => hC'p q (mem_univ q)⟩

/-- A flat set has flat preimage under a local homeomorphism. -/
theorem IsFlatAt.preimage (hp : IsLocalHomeomorph p) {C : Set M} {y : E} (h : IsFlatAt C (p y)) :
    IsFlatAt (p ⁻¹' C) y := by
  obtain ⟨e, hy, he⟩ := h
  obtain ⟨φ, hyφ, hφ⟩ := hp y
  have hφy : φ y = p y := by rw [hφ]
  refine ⟨e.trans φ.symm, ?_, fun q hq => ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, φ.symm_target]
    refine ⟨hyφ, ?_⟩
    show φ.symm.symm y ∈ e.target
    rwa [φ.symm_symm, hφy]
  · obtain ⟨h1, h2⟩ := hq
    show p (φ.symm (e q)) ∈ C ↔ _
    rw [hφ, φ.right_inv (show e q ∈ φ.target from h2)]
    exact he q h1

/-- Removing a negligible set from a set with simply connected preimage leaves the preimage
simply connected if it leaves it path connected. -/
theorem isSimplyConnected_preimage_diff_of_isPathConnected (hp : IsCoveringMap p) {W C : Set M}
    (hWs : IsSimplyConnected (p ⁻¹' W)) (hpc : IsPathConnected (p ⁻¹' (W \ C)))
    (h : IsNegligible W C) : IsSimplyConnected (p ⁻¹' (W \ C)) := by
  have := hWs.simplyConnectedSpace
  set P : C(E, M) := ⟨p, hp.continuous⟩
  rw [IsSimplyConnected, simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.1 hpc, fun x γ => ?_⟩
  have hcov : IsCoveringMap ((W \ C).restrictPreimage p) :=
    IsCoveringMapOn.isCoveringMap_restrictPreimage (W \ C)
      fun y _ => hp.isCoveringMapOn y (mem_univ y)
  set q : C(p ⁻¹' (W \ C), ↥(W \ C)) := P.restrictPreimage (W \ C)
  set ι' : C(↥(W \ C), W) := ContinuousMap.inclusion sdiff_subset
  set j : C(p ⁻¹' (W \ C), p ⁻¹' W) :=
    ContinuousMap.inclusion (preimage_mono sdiff_subset)
  set r : C(p ⁻¹' W, W) := P.restrictPreimage W
  -- below, the loop is null off `C`
  have hnull : (γ.map q.continuous).Homotopic ((Path.refl x).map q.continuous) := by
    have h1 : ((γ.map j.continuous).map r.continuous).Homotopic
        (((Path.refl x).map j.continuous).map r.continuous) :=
      (SimplyConnectedSpace.paths_homotopic (γ.map j.continuous)
        ((Path.refl x).map j.continuous)).map r
    have h2 : FundamentalGroup.map ι' (q x)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map q.continuous))) =
        FundamentalGroup.map ι' (q x)
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((Path.refl x).map q.continuous))) :=
      Quotient.sound (s := Path.Homotopic.setoid _ _) h1
    exact Quotient.exact (s := Path.Homotopic.setoid _ _) (h.injective_map (q x) h2)
  exact (Quotient.exact (s := Path.Homotopic.setoid _ _) <| hcov.injective_path_homotopic_map x x
    (Quotient.sound (s := Path.Homotopic.setoid _ _) hnull))

/-- **Negligible sets and coverings**: removing a flat negligible set from an open set with simply
connected preimage leaves the preimage simply connected. -/
theorem isSimplyConnected_preimage_diff_of_isNegligible [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {W C : Set M} (hW : IsOpen W) (hWs : IsSimplyConnected (p ⁻¹' W))
    (hC : IsClosed (Subtype.val ⁻¹' C : Set W)) (hflat : ∀ y ∈ W ∩ C, IsFlatAt C y)
    (h : IsNegligible W C) : IsSimplyConnected (p ⁻¹' (W \ C)) := by
  refine isSimplyConnected_preimage_diff_of_isPathConnected hp hWs ?_ h
  rw [preimage_sdiff]
  exact isPathConnected_diff_of_isFlatAt (hW.preimage hp.continuous) hWs.isPathConnected
    (hC.preimage ((⟨p, hp.continuous⟩ : C(E, M)).restrictPreimage W).continuous)
    fun y hy => (hflat (p y) hy).preimage hp.isLocalHomeomorph

end covering

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type*} [TopologicalSpace E] {p : E → M} {G : Type*} [Group G] [MulAction G E] {ι : Type*}

/-- **First stages on sheets.** Discs with lifts, their crossings balanced on every sheet, and
spheres meeting them once become paired discs with dual spheres, unchanged near the circles, with
lifts that agree with the given ones on the circles and make both ends of each couple lie on one
sheet. -/
theorem exists_pairedDiscs_isDualSphere_of_sheets [FiniteDimensional ℝ EM] [T2Space M]
    [IsManifold J ∞ M] [Finite ι] {o : Manifold.Orientation J M}
    {oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))} {h : ι → ℂ × ℂ → M} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsmooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ (h i) (ball 0 2 ×ˢ ball 0 r₀))
    (hint : ∀ i, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀, h i q ∈ J.interior M)
    (hpos : ∀ i, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀,
      (squareOrientation oc).PreservesAt o (h i) q)
    (hnorm : ∀ z ∈ Plumbing.coincidences h, ‖z.1.2‖ < 1)
    (hspan : ∀ z ∈ Plumbing.coincidences h, Surjective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) J
      (fun x => h z.1.1 (x, 0)) (fun x => h z.2.1 (x, 0)) z.1.2 z.2.2))
    (huniq : ∀ z ∈ Plumbing.coincidences h, ∀ z' ∈ Plumbing.coincidences h,
      z.1 = z'.1 → z.2 = z'.2)
    (hp : IsQuotientCoveringMap p G) {L : ι → ℂ → E}
    (hL : ∀ i, ContinuousOn (L i) (closedBall 0 1))
    (hLp : ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1, p (L i x) = h i (x, 0))
    (hbal : ∀ i j (g : G), ∑ᶠ z ∈ {z | z ∈ Plumbing.coincidences h ∧
      z.1.1 = i ∧ z.2.1 = j ∧ L i z.1.2 = g • L j z.2.2}, coreSign o oc h z = 0)
    {X : Set M} (hX : ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1, h i (x, 0) ∈ X ↔ ‖x‖ = 1)
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {y : ι → ℂ}
    (hg : ∀ i, ContMDiff (𝓡 2) J ∞ (g i)) (hgX : ∀ i a, g i a ∈ J.interior M \ X)
    (hgy : ∀ i, h i (y i, 0) = g i (c i)) (hy : ∀ i, ‖y i‖ < 1)
    (hgone : ∀ i a j, ∀ x ∈ closedBall (0 : ℂ) 1,
      h j (x, 0) = g i a → a = c i ∧ j = i ∧ x = y i)
    (hgspan : ∀ i, Surjective (sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) J
      (fun x => h i (x, 0)) (g i) (y i) (c i))) :
    ∃ P : PairedDiscs J M ι, P.radius ≤ r₀ ∧ P.AttachedTo X ∧
      P.PreservesOrientation (_root_.Orientation.prod oc oc) o ∧
      (∃ r' < (1 : ℝ), ∀ i (x v : ℂ), r' ≤ ‖x‖ → P.toFun i (x, v) = h i (x, v)) ∧
      (∀ i, P.disc i = (fun x => h i (x, 0)) '' closedBall 0 1) ∧
      (∀ i, ∃ x, P.IsDualSphere X i (g i) (c i) x) ∧
      ∃ L' : ι → ℂ × ℂ → E, (∀ i, ContinuousOn (L' i) (ball 0 2 ×ˢ ball 0 P.radius)) ∧
        (∀ i, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius, p (L' i q) = P.toFun i q) ∧
        (∀ i (x : ℂ), ‖x‖ = 1 → L' i (x, 0) = L i x) ∧
        ∀ k ∈ P.couples, ∃ a : G, ∀ b, L' k.1.1 (k.1.2 + endShift P.halfLength b, 0) =
          a • L' k.2.1 (k.2.2 + endShift P.halfLength b, 0) := by
  classical
  have := hp.isCancelSMul
  -- the sheets of the crossings
  set lab : (ι × ℂ) × (ι × ℂ) → ι × ι × G := fun z => (z.1.1, z.2.1,
    if hz : ∃ a : G, L z.1.1 z.1.2 = a • L z.2.1 z.2.2 then hz.choose else 1) with hlab
  have key : ∀ z (a : G), L z.1.1 z.1.2 = a • L z.2.1 z.2.2 → lab z = (z.1.1, z.2.1, a) :=
    fun z a ha => by
      have hex : ∃ b : G, L z.1.1 z.1.2 = b • L z.2.1 z.2.2 := ⟨a, ha⟩
      simp only [hlab, dif_pos hex]
      rw [IsCancelSMul.right_cancel _ _ (L z.2.1 z.2.2) (hex.choose_spec.symm.trans ha)]
  have hex : ∀ z ∈ Plumbing.coincidences h, ∃ a : G, L z.1.1 z.1.2 = a • L z.2.1 z.2.2 :=
    fun z hz => by
      obtain ⟨a, ha⟩ := hp.apply_eq_iff_mem_orbit.1 (((hLp _ _ (mem_closedBall_zero_iff.2
        hz.2.1)).trans hz.2.2.2).trans (hLp _ _ (mem_closedBall_zero_iff.2 hz.2.2.1)).symm)
      exact ⟨a, ha.symm⟩
  obtain ⟨P, hPr, hPX, hPo, hrim, hdisc, hdual, φ, hφ, hφball, hφid, hPcore, hPlab⟩ :=
    exists_pairedDiscs_isDualSphere hr₀ hsmooth hint hpos hnorm hspan huniq lab
      (fun a => (a.2.1, a.1, a.2.2⁻¹))
      (fun z z' he => ⟨congrArg (fun a : ι × ι × G => a.1) he,
        congrArg (fun a : ι × ι × G => a.2.1) he⟩)
      (fun z hz => by
        obtain ⟨a, ha⟩ := hex z hz
        rw [key z a ha, key z.swap a⁻¹ (eq_inv_smul_iff.2 ha.symm)]
        rfl)
      (fun a => by
        refine Eq.trans (finsum_mem_congr ?_ fun _ _ => rfl) (hbal a.1 a.2.1 a.2.2)
        ext z
        refine ⟨fun ⟨hz, he⟩ => ?_, fun ⟨hz, h1, h2, h3⟩ => ⟨hz, ?_⟩⟩
        · subst he
          obtain ⟨b, hb⟩ := hex z hz
          rw [key z b hb]
          exact ⟨hz, rfl, rfl, hb⟩
        · rw [key z a.2.2 (by rw [h1, h2, h3]), h1, h2])
      hX hg hgX hgy hy hgone hgspan
  -- the lifts of the paired discs
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius :=
    ⟨mem_ball_self two_pos, mem_ball_self P.radius_pos⟩
  choose L' hL' hL'p hL'0 using fun i => exists_continuousOn_lift_of_isCoveringMap hp.isCoveringMap
    (isOpen_ball.prod isOpen_ball) ((convex_ball _ _).prod (convex_ball _ _))
    (P.contMDiffOn i).continuousOn h0 (e₀ := L i (φ i 0)) (by
      rw [hLp i _ (mem_closedBall_zero_iff.2 (hφball i 0 (by simp))), hPcore])
  have hcore : ∀ i, EqOn (fun x => L' i (x, 0)) (fun x => L i (φ i x)) (closedBall 0 1) := fun i =>
    hp.isCoveringMap.eqOn_of_comp_eqOn (convex_closedBall _ _).isPreconnected
      ((hL' i).comp (by fun_prop) fun x hx => P.mk_zero_mem_domain (mem_closedBall_zero_iff.1 hx))
      ((hL i).comp (hφ i).continuousOn fun x hx =>
        mem_closedBall_zero_iff.2 (hφball i x (mem_closedBall_zero_iff.1 hx)))
      (fun x hx => by
        show p (L' i (x, 0)) = p (L i (φ i x))
        rw [hL'p i _ (P.mk_zero_mem_domain (mem_closedBall_zero_iff.1 hx)), hPcore,
          hLp i _ (mem_closedBall_zero_iff.2 (hφball i x (mem_closedBall_zero_iff.1 hx)))])
      (mem_closedBall_self zero_le_one) (hL'0 i)
  refine ⟨P, hPr, hPX, hPo, hrim, hdisc, hdual, L', hL', hL'p, fun i x hx => ?_, fun k hk => ?_⟩
  · rw [show L' i (x, 0) = L i (φ i x) from hcore i (mem_closedBall_zero_iff.2 hx.le), hφid i x hx]
  obtain ⟨a, ha⟩ := hPlab k hk
  refine ⟨a.2.2, fun b => ?_⟩
  obtain ⟨hb, -⟩ := P.mem_pairs k hk b
  have hin := P.norm_pairs _ hb
  simp only [endPair] at hin
  have h1 : k.1.2 + endShift P.halfLength b ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (by linarith [hin.1, P.radius_pos])
  have h2 : k.2.2 + endShift P.halfLength b ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (by linarith [hin.2, P.radius_pos])
  set z := Prod.map (fun q => (q.1, φ q.1 q.2)) (fun q => (q.1, φ q.1 q.2))
    (endPair P.halfLength k b) with hz
  have hpl := P.plumbed _ hb 0 0 (by simpa using P.radius_pos) (by simpa using P.radius_pos)
  simp only [endPair, sheetFlip_zero, add_zero, hPcore] at hpl
  have hhit : ∃ d : G, L z.1.1 z.1.2 = d • L z.2.1 z.2.2 := by
    obtain ⟨d, hd⟩ := hp.apply_eq_iff_mem_orbit.1 (((hLp _ _ (mem_closedBall_zero_iff.2
      (hφball _ _ (mem_closedBall_zero_iff.1 h1)))).trans hpl).trans (hLp _ _
        (mem_closedBall_zero_iff.2 (hφball _ _ (mem_closedBall_zero_iff.1 h2)))).symm)
    exact ⟨d, hd.symm⟩
  obtain ⟨d, hd⟩ := hhit
  have had := (ha b).symm.trans (key z d hd)
  rw [show L' k.1.1 (k.1.2 + endShift P.halfLength b, 0) = _ from hcore _ h1,
    show L' k.2.1 (k.2.2 + endShift P.halfLength b, 0) = _ from hcore _ h2,
    show a.2.2 = d from congrArg (fun q => q.2.2) had]
  exact hd

namespace PairedDiscs

variable (P : PairedDiscs J M ι) {ε δ : ℝ}

/-- **Thin first stages keep the preimage simply connected.** -/
theorem eventually_isSimplyConnected_preimage_stages [T2Space M] [IsManifold J ∞ M] [Finite ι]
    [LocallyPathConnectedSpace M] [LocallyPathConnectedSpace E] (hp : IsCoveringMap p) {X : Set M}
    (hXc : IsClosed X)
    (hX : P.AttachedTo X) {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {x : ι → ℂ}
    (hg : ∀ i, P.IsDualSphere X i (g i) (c i) (x i))
    (hs : IsSimplyConnected (p ⁻¹' (J.interior M \ X))) :
    ∀ᶠ ε in 𝓝[>] 0, IsSimplyConnected (p ⁻¹' (J.interior M \ (X ∪ ⋃ i, P.stage ε i))) := by
  filter_upwards [eventually_hasNullMeridianAt_stages hXc hX hg] with ε ⟨hε, hεr, _, hy⟩
  have hW : IsOpen (J.interior M \ X) := (J.isOpen_interior (n := ∞) (by simp)).sdiff hXc
  have hC : IsClosed (Subtype.val ⁻¹' (⋃ i, P.stage ε i) : Set ↥(J.interior M \ X)) :=
    (isClosed_iUnion_of_finite fun i => (P.isCompact_stage hε hεr i).isClosed).preimage
      continuous_subtype_val
  rw [← Set.sdiff_sdiff]
  exact isSimplyConnected_preimage_diff_of_isNegligible hp hW hs hC (fun y h => (hy y h).1)
    (isNegligible_of_hasNullMeridianAt hW hC (fun y h => (hy y h).1) fun y h => (hy y h).2)

variable {L : ι → ℂ × ℂ → E}

/-- In a box of a double point the lifts of the two sheets differ by the sheet of the point. -/
theorem eq_smul_of_box (hp : IsQuotientCoveringMap p G)
    (hL : ∀ i, ContinuousOn (L i) (ball 0 2 ×ˢ ball 0 P.radius))
    (hLp : ∀ i, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius, p (L i q) = P.toFun i q)
    {k : (ι × ℂ) × (ι × ℂ)} (h : k ∈ P.couples) {b : Bool} {a : G}
    (ha : L k.1.1 (k.1.2 + endShift P.halfLength b, 0) =
      a • L k.2.1 (k.2.2 + endShift P.halfLength b, 0))
    {u v : ℂ} (hu : ‖u‖ < P.radius) (hv : ‖v‖ < P.radius) :
    L k.1.1 (k.1.2 + endShift P.halfLength b + u, v) =
      a • L k.2.1 (k.2.2 + endShift P.halfLength b + sheetFlip b v, sheetFlip b u) := by
  obtain ⟨hb, hs⟩ := P.mem_pairs k h b
  have hin := P.norm_pairs _ hb
  simp only [endPair] at hin
  set f₁ : ℂ × ℂ → ℂ × ℂ := fun q => (k.1.2 + endShift P.halfLength b + q.1, q.2)
  set f₂ : ℂ × ℂ → ℂ × ℂ := fun q =>
    (k.2.2 + endShift P.halfLength b + sheetFlip b q.2, sheetFlip b q.1)
  have hf₂ : Continuous f₂ := by
    cases b <;> simp only [f₂, sheetFlip, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  set U := ball (0 : ℂ) P.radius ×ˢ ball (0 : ℂ) P.radius
  have h₁ : MapsTo f₁ U (ball 0 2 ×ˢ ball 0 P.radius) := fun q hq => by
    refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_), hq.2⟩
    linarith [hin.1, mem_ball_zero_iff.1 hq.1, P.radius_pos]
  have h₂ : MapsTo f₂ U (ball 0 2 ×ˢ ball 0 P.radius) := fun q hq => by
    refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_), ?_⟩
    · rw [PlumbedDiscs.norm_sheetFlip]
      linarith [hin.2, mem_ball_zero_iff.1 hq.2, P.radius_pos]
    · exact mem_ball_zero_iff.2 ((PlumbedDiscs.norm_sheetFlip _ _).trans_lt
        (mem_ball_zero_iff.1 hq.1))
  have heq : EqOn (fun q => L k.1.1 (f₁ q)) (fun q => a • L k.2.1 (f₂ q)) U :=
    hp.isCoveringMap.eqOn_of_comp_eqOn (((convex_ball _ _).prod (convex_ball _ _)).isPreconnected)
      ((hL _).comp (by fun_prop) h₁)
      ((hp.continuous_const_smul a).comp_continuousOn ((hL _).comp hf₂.continuousOn h₂))
      (fun q hq => by
        show p (L k.1.1 (f₁ q)) = p (a • L k.2.1 (f₂ q))
        rw [hLp _ _ (h₁ hq), hp.map_smul, hLp _ _ (h₂ hq)]
        have hpl := P.plumbed _ hb q.1 q.2 (mem_ball_zero_iff.1 hq.1) (mem_ball_zero_iff.1 hq.2)
        rw [hs] at hpl
        exact hpl)
      (a := ((0 : ℂ), (0 : ℂ))) ⟨mem_ball_self P.radius_pos, mem_ball_self P.radius_pos⟩
      (by simpa [f₁, f₂, sheetFlip_zero] using ha)
  exact heq (x := (u, v)) ⟨mem_ball_zero_iff.2 hu, mem_ball_zero_iff.2 hv⟩

/-- **The sockets lift to periodic maps** when the two ends of every couple lie on one sheet. -/
theorem exists_socket_lift (hp : IsQuotientCoveringMap p G) (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius)
    (hL : ∀ i, ContinuousOn (L i) (ball 0 2 ×ˢ ball 0 P.radius))
    (hLp : ∀ i, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius, p (L i q) = P.toFun i q)
    (hsheet : ∀ k ∈ P.couples, ∃ a : G, ∀ b, L k.1.1 (k.1.2 + endShift P.halfLength b, 0) =
      a • L k.2.1 (k.2.2 + endShift P.halfLength b, 0))
    (k : {k // k ∈ P.couples}) (s : Bool)
    (hsock : IsTube J circlePeriods (P.socket ε δ s k)) :
    ∃ S : ℂ × ℂ → E, Continuous S ∧ (∀ z w, S (z + 1, w) = S (z, w)) ∧
      ∀ q, p (S q) = P.socket ε δ s k q := by
  obtain ⟨k, hk⟩ := k
  have h16 : 16 * ε ≤ P.radius := by linarith
  have hper : ∀ z w, P.socket ε δ s ⟨k, hk⟩ (z + 1, w) = P.socket ε δ s ⟨k, hk⟩ (z, w) :=
    fun z w => hsock.apply_add (mem_circlePeriods.2 ⟨1, by simp⟩) z w
  set T : ℂ → ℂ × ℂ := fun z => (k.2.2, 0) + PairTube.tubeModel ε P.halfLength (z, 0)
  have hT : Continuous T := continuous_const.add
    ((PairTube.contDiff_tubeModel ε P.halfLength).continuous.comp (by fun_prop))
  cases s
  · obtain ⟨a, ha⟩ := hsheet k hk
    set τ : ℝ → ℂ := fun x => ((1 / 2 : ℝ) : ℂ) + ((8 * x : ℝ) : ℂ) * I
    set S₁ : ℝ → E := fun x => a • L k.2.1 (T (τ x))
    set S₂ : ℝ → E := fun x =>
      L k.1.1 (k.1.2 + (PairTube.loopAxis ε P.halfLength x : ℂ), 0)
    have hτ : ∀ x ∈ Icc (-(3 / 16) : ℝ) (3 / 16), T (τ x) ∈ ball 0 2 ×ˢ ball 0 P.radius :=
      fun x hx => P.mem_domain_tube hε h16 hk (by
        simp [τ, abs_mul]
        linarith [abs_le.2 hx])
    have haxis : Continuous fun x : ℝ => PairTube.loopAxis ε P.halfLength x :=
      continuous_iff_continuousAt.2 fun x => (PairTube.hasDerivAt_loopAxis _ _ x).continuousAt
    have hS₂ : ∀ x ∈ Icc (3 / 16 : ℝ) (13 / 16),
        (k.1.2 + (PairTube.loopAxis ε P.halfLength x : ℂ), (0 : ℂ)) ∈
          ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius := fun x hx =>
      P.mk_zero_mem_domain (P.loopAxis_outside hε hεr hk
        ⟨by linarith [hx.1], by linarith [hx.2]⟩).1.le
    -- the two agreements in the boxes at the ends
    have hR : ∀ b : Bool, ‖((if b then (-1 : ℂ) else 1) * ((ε * (1 + (3 / 2) ^ 2) : ℝ) : ℂ))‖ <
        P.radius := fun b => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      cases b <;> simp <;> linarith
    have hend₁ : S₂ (3 / 16) = S₁ (3 / 16) := by
      have hbox := P.eq_smul_of_box hp hL hLp hk (ha true) (hR true) (v := 0)
        (by simpa using P.radius_pos)
      simp only [S₁, S₂, T, τ]
      rw [PairTube.tubeModel_of_three_quarters_lt _ _ (by simp; norm_num)]
      convert hbox using 3
      · simp [endShift, PairTube.loopAxis, PairTube.blend_eq_zero (s := (3 / 16 : ℝ)) (by norm_num),
          PairTube.rightRadius]
        norm_num
        ring
      · simp [endShift, sheetFlip, polarPoint, circlePoint]
        norm_num
        rw [show (2 : ℂ) * Real.pi * (1 / 2) * I = Real.pi * I by ring, Complex.exp_pi_mul_I]
        ring
    have hend₂ : S₂ (13 / 16) = S₁ (-(3 / 16)) := by
      have hbox := P.eq_smul_of_box hp hL hLp hk (ha false) (hR false) (v := 0)
        (by simpa using P.radius_pos)
      simp only [S₁, S₂, T, τ]
      rw [PairTube.tubeModel_of_lt_neg _ _ (by simp; norm_num)]
      convert hbox using 3
      · simp [endShift, PairTube.loopAxis, PairTube.blend_eq_one (s := (13 / 16 : ℝ)) (by norm_num),
          PairTube.leftRadius]
        norm_num
        ring
      · simp [endShift, sheetFlip, polarPoint, circlePoint]
        norm_num [Complex.conj_ofNat, Complex.exp_two_pi_mul_I]
    set S : ℝ → E := fun x => if x ≤ 3 / 16 then S₁ x else S₂ x
    have e₁ : EqOn S S₁ (Icc (-(3 / 16)) (3 / 16)) := fun x hx => if_pos hx.2
    have e₂ : EqOn S S₂ (Icc (3 / 16) (13 / 16)) := fun x hx => by
      rcases hx.1.eq_or_lt with rfl | hlt
      · exact (if_pos le_rfl).trans hend₁.symm
      · exact if_neg hlt.not_ge
    refine exists_periodic_lift_of_closed hp.isCoveringMap hsock.contMDiff.continuous hper
      (L := S) (a := -(3 / 16)) ?_ (fun x hx => ?_) ?_
    · rw [show (-(3 / 16) + 1 : ℝ) = 13 / 16 by norm_num,
        ← Icc_union_Icc_eq_Icc (by norm_num : (-(3 / 16) : ℝ) ≤ 3 / 16)
          (by norm_num : (3 / 16 : ℝ) ≤ 13 / 16)]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine ContinuousOn.congr ?_ e₁
        exact (hp.continuous_const_smul a).comp_continuousOn
          ((hL _).comp (hT.comp (by fun_prop)).continuousOn hτ)
      · refine ContinuousOn.congr ?_ e₂
        exact (hL _).comp ((continuous_const.add (continuous_ofReal.comp haxis)).prodMk
          continuous_const).continuousOn hS₂
    · have hsx : P.socket ε δ false ⟨k, hk⟩ ((x : ℂ), 0) = P.loopMap ε k ((x : ℂ), 0) := by
        simp [socket_false, longitude, PairTube.bandCircle,
          OpenPartialHomeomorph.univBall_apply_zero]
      rw [hsx]
      rcases le_or_gt x (3 / 16) with hle | hlt
      · have hx' : x ∈ Icc (-(3 / 16) : ℝ) (3 / 16) := ⟨hx.1, hle⟩
        rw [e₁ hx', P.loopMap_line_tube hε h16 hk (n := 0)
          (by simp; linarith [abs_le.2 hx'])]
        simp only [S₁, hp.map_smul, hLp _ _ (hτ x hx')]
        simp [τ, T, tubeMap]
      · have hx' : x ∈ Icc (3 / 16 : ℝ) (13 / 16) := ⟨hlt.le, by linarith [hx.2]⟩
        have hf : Int.fract x = x :=
          Int.fract_eq_self.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
        rw [e₂ hx', P.loopMap_line_sheet hε h16 hk
          (by rw [hf]; exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩), hf]
        exact hLp _ _ (hS₂ x hx')
    · rw [show (-(3 / 16) + 1 : ℝ) = 13 / 16 by norm_num, e₂ (right_mem_Icc.2 (by norm_num)),
        e₁ (left_mem_Icc.2 (by norm_num))]
      exact hend₂
  · have hdom : ∀ x : ℝ, T (x : ℂ) ∈ ball 0 2 ×ˢ ball 0 P.radius := fun x =>
      P.mem_domain_tube hε h16 hk (by simp)
    refine exists_periodic_lift_of_closed hp.isCoveringMap hsock.contMDiff.continuous hper
      (L := fun x : ℝ => L k.2.1 (T (x : ℂ))) (a := 0)
      ((hL _).comp (hT.comp continuous_ofReal).continuousOn fun x _ => hdom x) (fun x _ => ?_) ?_
    · rw [hLp _ _ (hdom x)]
      simp [T, socket_true, meridian, PairTube.bandCircle, tubeMap,
        OpenPartialHomeomorph.univBall_apply_zero]
    · dsimp only [T]
      congr 2
      simpa using PairTube.tubeModel_add ε P.halfLength (mem_circlePeriods.2 ⟨1, rfl⟩)
        (z := ((0 : ℝ) : ℂ)) (w := 0)

end PairedDiscs

end DiscEmbedding

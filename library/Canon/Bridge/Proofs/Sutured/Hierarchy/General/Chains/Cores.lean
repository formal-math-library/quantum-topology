/-
The cores of a side into which discs retreat from the manifold.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.HandlePush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldOver

/-!
# Cores of a side

Disc cuts end in components which are balls or stages, the cores of the side.  Maps to the circle
on the cores come from the side up to lifts, a map with a lift on the edge of the side has one on
the edges of the cores, and a chain of stages in the side is moved into one of the cores.

## Main definitions

* `Canon.Chartwise.HasCores`

## Main results

* `Canon.Chartwise.IsHandleCut.hasLiftOn_zeros`
* `Canon.Chartwise.IsCompactSide.hasCores`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Stages in the side to which all maps to the circle on them extend up to lifts, on whose edges
a map has lifts if it has one on the edge of the side, and into the open part of one of which
every chain in the side moves, a map to the circle keeping a lift on the first stage. -/
def HasCores (h : N → ℝ) : Prop :=
  ∃ (ι : Type) (c : ι → N → ℝ),
    (∀ i, IsStage univ (c i) ∧ {x | 0 ≤ c i x} ⊆ {x | 0 ≤ h x}) ∧
    (∀ g : ι → N → Circle, (∀ i, ContinuousOn (g i) {x | 0 ≤ c i x}) →
      ∃ G : N → Circle, ContinuousOn G {x | 0 ≤ h x} ∧
        ∀ i, Sutured.HasLiftOn (fun x => G x / g i x) {x | 0 ≤ c i x}) ∧
    (∀ d : N → Circle, ContinuousOn d {x | 0 ≤ h x} → Sutured.HasLiftOn d {x | h x = 0} →
      ∀ i, Sutured.HasLiftOn d {x | c i x = 0}) ∧
    ∀ (s : ℕ → N → ℝ) (g : ℕ → N → Circle) (n : ℕ) (φ : N → Circle),
      IsStageChain univ s g n → {x | 0 ≤ s 0 x} ⊆ {x | 0 ≤ h x} →
      ContinuousOn φ {x | 0 ≤ h x} → Sutured.HasLiftOn φ {x | 0 ≤ s 0 x} →
      ∃ i s' g', IsStageChain univ s' g' n ∧ {x | 0 ≤ s' 0 x} ⊆ {x | 0 < c i x} ∧
        Sutured.HasLiftOn φ {x | 0 ≤ s' 0 x}

variable [T2Space N] {k h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- A map to the circle on a side has a lift on the edge of the cut side if it has one on the edge
of the side. -/
theorem IsHandleCut.hasLiftOn_zeros (hc : IsHandleCut k e τ h₁) (he : IsMeridianChart k e)
    (hk : Continuous k) {d : N → Circle} (hd : ContinuousOn d {x | 0 ≤ k x})
    (hl : Sutured.HasLiftOn d {x | k x = 0}) : Sutured.HasLiftOn d {x | h₁ x = 0} := by
  classical
  obtain ⟨θ, hθ, hθd⟩ := hl
  set C := closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ
  have hCs : C ⊆ e.source := fun p hp => hc.slab_subset
    ⟨closedBall_subset_closedBall (by linarith [hc.pos]) hp.1, hp.2⟩
  have hCk : MapsTo e C {x | 0 ≤ k x} := fun p hp => by
    rcases (mem_closedBall_zero_iff.1 hp.1).lt_or_eq with hlt | heq
    · exact ((he.pos_iff p (hCs hp)).2 hlt).le
    · exact ((he.eq_zero_iff p (hCs hp)).2 heq).ge
  -- a lift on the cell
  have hττ : -τ ≤ τ := by linarith [hc.pos]
  let r : ℂ × ℝ → ℂ × ℝ := fun p =>
    (discRetraction p.1, (projIcc (-τ) τ hττ p.2 : ℝ))
  have hr : ∀ p, r p ∈ C := fun p => ⟨discRetraction_mem _, (projIcc (-τ) τ hττ p.2).2⟩
  let G : C(ℂ × ℝ, Circle) := ⟨fun p => d (e (r p)), (hd.comp (e.continuousOn.mono hCs) hCk
    ).comp_continuous ((continuous_discRetraction.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))) hr⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective (G 0)
  obtain ⟨η, ⟨-, hη⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G 0 t ht
  have hηd : ∀ p ∈ C, Circle.exp (η p) = d (e p) := fun p hp => by
    refine (congrFun hη p).trans (congrArg (fun q => d (e q)) (Prod.ext
      (discRetraction_of_mem hp.1) ?_))
    exact congrArg Subtype.val (projIcc_of_mem hττ hp.2)
  -- it differs from the given one by a constant on the rim
  set R := sphere (0 : ℂ) 1 ×ˢ Icc (-τ) τ
  have hRC : R ⊆ C := Set.prod_mono sphere_subset_closedBall subset_rfl
  have hRz : MapsTo e R {x | k x = 0} := fun p hp =>
    (he.eq_zero_iff p (hCs (hRC hp))).2 (mem_sphere_zero_iff_norm.1 hp.1)
  have hRconn : IsConnected R :=
    (isConnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) zero_le_one).prod
      (isConnected_Icc (by linarith [hc.pos]))
  obtain ⟨p₀, hp₀⟩ := hRconn.nonempty
  set cst := η p₀ - θ (e p₀) with hcst
  have hexp : Circle.exp cst = 1 := by
    rw [hcst, Circle.exp_sub, hηd p₀ (hRC hp₀), hθd _ (hRz hp₀), div_self']
  have heq : EqOn η (fun p => θ (e p) + cst) R :=
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hRconn.isPreconnected η.continuous.continuousOn
      ((hθ.comp (e.continuousOn.mono (hRC.trans hCs)) hRz).add continuousOn_const)
      (fun p hp => by
        simp only [comp_apply, Circle.exp_add, hexp, mul_one, hηd p (hRC hp), hθd _ (hRz hp)])
      hp₀ (by simp [hcst])
  -- glue
  let L : N → ℝ := fun x => if k x = 0 then θ x else η (e.symm x) - cst
  have hMc : IsClosed (e '' C) := ((((isCompact_closedBall _ _).prod isCompact_Icc)
    ).image_of_continuousOn (e.continuousOn.mono hCs)).isClosed
  have hMt : e '' C ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_source (hCs hp)
  have hL : ContinuousOn L ({x | k x = 0} ∪ e '' C) := by
    refine (hθ.congr fun x hx => if_pos hx).union_of_isClosed ?_
      (isClosed_eq hk continuous_const) hMc
    refine ((η.continuous.comp_continuousOn (e.continuousOn_symm.mono hMt)).sub
      (continuousOn_const (c := cst))).congr ?_
    rintro _ ⟨p, hp, rfl⟩
    simp only [Pi.sub_apply, comp_apply, e.left_inv (hCs hp)]
    split_ifs with h0
    · have hpR : p ∈ R :=
        ⟨mem_sphere_zero_iff_norm.2 ((he.eq_zero_iff p (hCs hp)).1 h0), hp.2⟩
      linarith [show η p = θ (e p) + cst from heq hpR]
    · rfl
  have hcover : {x | h₁ x = 0} ⊆ {x | k x = 0} ∪ e '' C := fun x (hx : h₁ x = 0) => by
    by_cases hm : x ∈ e '' slab τ
    · obtain ⟨p, hp, rfl⟩ := hm
      have hle := hc.nonneg_of_nonneg he hx.ge
      refine .inr ⟨p, ⟨mem_closedBall_zero_iff.2 (not_lt.1 fun hlt => ?_), hp.2⟩, rfl⟩
      rcases hle.lt_or_eq with h2 | h2
      · exact hlt.not_gt ((he.pos_iff p (hc.slab_subset hp)).1 h2)
      · exact hlt.ne' ((he.eq_zero_iff p (hc.slab_subset hp)).1 h2.symm)
    · exact .inl ((hc.eq_zero_iff x hm).1 hx)
  refine ⟨L, hL.mono hcover, fun x hx => ?_⟩
  by_cases h0 : k x = 0
  · simpa [L, h0] using hθd x h0
  · obtain ⟨p, hp, rfl⟩ := (hcover hx).resolve_left h0
    simp only [L, if_neg h0, e.left_inv (hCs hp), Circle.exp_sub, hexp, div_one]
    exact hηd p hp

variable [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [ConnectedSpace N] {h : N → ℝ}

/-- A stage of the manifold does not lie inside a ball. -/
theorem IsStageChain.not_subset_ball {s : ℕ → N → ℝ} {g : ℕ → N → Circle} {n : ℕ}
    (hc : IsStageChain univ s g n) (hk : IsCompactSide k) (hkc : IsConnected {x | 0 ≤ k x})
    (hkb : SpheresBoundBalls {x | 0 < k x}) {x₀ : N} (hx₀ : k x₀ = 0)
    (hsph : Nonempty (connectedComponentIn {y | k y = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ {x | 0 ≤ s 0 x} ⊆ {x | 0 < k x} := fun hsub => by
  classical
  obtain ⟨Ψ⟩ := hk.nonempty_homeomorph_closedBall hkb hx₀ hsph
  have hwhole : connectedComponentIn {x | 0 ≤ k x} x₀ = {x | 0 ≤ k x} :=
    (connectedComponentIn_subset _ _).antisymm
      (hkc.isPreconnected.subset_connectedComponentIn hx₀.ge subset_rfl)
  let f : EuclideanSpace ℝ (Fin 3) → N := fun v =>
    if hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then Ψ.symm ⟨v, hv⟩ else x₀
  have hf : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, f v = Ψ.symm v := fun v =>
    dif_pos v.2
  obtain ⟨x, hx⟩ := (hc.isCompactSide 0 (Nat.zero_le n)).nonempty_edge
    (hc.isConnected 0 (Nat.zero_le n)).nonempty
    fun hu => (show 0 < k x₀ from hsub (hu ▸ mem_univ x₀)).ne' hx₀
  refine hc.not_component_subset_cell (Nat.zero_le n) hx
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (convex_closedBall _ _) (e := f)
    ?_ ?_ (mapsTo_univ _ _) fun y hy => ?_
  · exact continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp
      Ψ.symm.continuous).congr fun v => (hf v).symm)
  · intro v hv w hw hvw
    rw [hf ⟨v, hv⟩, hf ⟨w, hw⟩] at hvw
    exact congrArg Subtype.val (Ψ.symm.injective (Subtype.ext hvw))
  · have hy0 : y ∈ connectedComponentIn {x | 0 ≤ k x} x₀ := by
      rw [hwhole]
      exact (show 0 < k y from hsub (show 0 ≤ s 0 y from
        (show s 0 y = 0 from connectedComponentIn_subset {y | s 0 y = 0} _ hy).ge)).le
    refine ⟨Ψ ⟨y, hy0⟩, (Ψ ⟨y, hy0⟩).2, ?_⟩
    rw [hf, Ψ.symm_apply_apply]

/-- A side with injective edge into which discs retreat from the manifold has cores. -/
theorem HasInjectiveEdge.hasCores (hi : HasInjectiveEdge h) (hh : IsCompactSide h)
    (hb : SpheresBoundBalls {x | 0 < h x}) (hr : DiscsRetreat univ {x | 0 ≤ h x})
    (hne : {x | 0 ≤ h x} ≠ univ) : HasCores h := by
  classical
  have := hh.locallyPathConnectedSpace
  let ι := {P : Set N // ∃ c, IsStage univ c ∧ {x | 0 ≤ c x} = P ∧
    {x | c x = 0} = P ∩ {x | h x = 0} ∧ ∃ x, 0 ≤ h x ∧ P = connectedComponentIn {y | 0 ≤ h y} x}
  choose c hc hcP hcz hcx using fun i : ι => i.2
  have hPh : ∀ i : ι, i.1 ⊆ {x | 0 ≤ h x} := fun i => by
    obtain ⟨x, -, hx⟩ := hcx i
    exact hx.trans_subset (connectedComponentIn_subset _ _)
  have huniq : ∀ {i j : ι} {x}, x ∈ i.1 → x ∈ j.1 → i = j := fun {i j x} hi hj => by
    obtain ⟨a, -, ha⟩ := hcx i
    obtain ⟨b, -, hb'⟩ := hcx j
    refine Subtype.ext ?_
    rw [ha] at hi ⊢
    rw [hb'] at hj ⊢
    rw [connectedComponentIn_eq hi, connectedComponentIn_eq hj]
  refine ⟨ι, c, fun i => ⟨hc i, hcP i ▸ hPh i⟩, fun g hg => ?_, fun d _ hl i => ?_,
    fun s gs n φ hs hsh hφ hl => ?_⟩
  · let G : N → Circle := fun x => if hx : ∃ i : ι, x ∈ i.1 then g hx.choose x else 1
    have hGi : ∀ i : ι, EqOn G (g i) i.1 := fun i x hx => by
      have hex : ∃ i : ι, x ∈ i.1 := ⟨i, hx⟩
      rw [show G x = g hex.choose x from dif_pos hex, huniq hex.choose_spec hx]
    refine ⟨G, fun x hx => ?_, fun i => ⟨fun _ => 0, continuousOn_const, fun x hx => ?_⟩⟩
    · obtain ⟨k, hk, ⟨U, hU, hKU, hkU⟩, hk0, -, -⟩ := hh.exists_component_eqOn hx
      have hxK : x ∈ connectedComponentIn {y | 0 ≤ h y} x := mem_connectedComponentIn hx
      have hUK : ∀ y ∈ U, 0 ≤ h y → y ∈ connectedComponentIn {y | 0 ≤ h y} x := fun y hy hy0 =>
        hk0.subset (show 0 ≤ k y from (hkU hy).symm ▸ hy0)
      by_cases hex : ∃ i : ι, x ∈ i.1
      · obtain ⟨i, hi⟩ := hex
        have hKi : connectedComponentIn {y | 0 ≤ h y} x = i.1 := by
          obtain ⟨a, -, ha⟩ := hcx i
          rw [ha] at hi ⊢
          exact (connectedComponentIn_eq hi).symm
        refine ((hg i).mono (hcP i).ge x hi).congr (hGi i) (hGi i hi) |>.mono_of_mem_nhdsWithin ?_
        exact mem_of_superset (inter_mem_nhdsWithin _ (hU.mem_nhds (hKU hxK)))
          fun y hy => hKi.subset (hUK y hy.2 hy.1)
      · refine (continuousWithinAt_const (b := (1 : Circle))).congr_of_eventuallyEq ?_ (dif_neg hex)
        refine mem_of_superset (inter_mem_nhdsWithin _ (hU.mem_nhds (hKU hxK))) fun y hy => ?_
        refine dif_neg fun ⟨i, hi⟩ => hex ⟨i, ?_⟩
        clear hxK
        obtain ⟨a, -, ha⟩ := hcx i
        rw [ha] at hi ⊢
        rw [connectedComponentIn_eq hi, ← connectedComponentIn_eq (hUK y hy.2 hy.1)]
        exact mem_connectedComponentIn hx
    · show Circle.exp 0 = G x / g i x
      rw [Circle.exp_zero, show G x = g i x from hGi i ((hcP i).subset hx), div_self']
  · exact hl.mono ((hcz i).trans_subset inter_subset_right)
  -- a chain lies in a component, which is not a ball
  obtain ⟨δ, hδ, hpush⟩ := hh.exists_push
  obtain ⟨s', g', hs', hs'h, hl'⟩ := (hpush δ hδ.le le_rfl).exists_chain hs hsh hφ hl
  have hpos : {x | 0 ≤ s' 0 x} ⊆ {x | 0 < h x} := fun x hx => hδ.trans (hs'h hx)
  obtain ⟨x, hx⟩ := (hs'.isConnected 0 (Nat.zero_le n)).nonempty
  have hxh : 0 ≤ h x := le_of_lt (hpos hx)
  obtain ⟨k, hk, hk0, hkp, hkz⟩ := hh.exists_component hxh
  have hP : ∃ y, connectedComponentIn {y | 0 ≤ h y} x = connectedComponentIn {y | 0 ≤ h y} y :=
    ⟨x, rfl⟩
  have hin : {x | 0 ≤ s' 0 x} ⊆ {x | 0 < k x} := fun y hy => hkp.ge
    ⟨(hs'.isConnected 0 (Nat.zero_le n)).isPreconnected.subset_connectedComponentIn hx
      (fun z hz => show 0 ≤ h z from le_of_lt (hpos hz)) hy, hpos hy⟩
  have hkb : SpheresBoundBalls {y | 0 < k y} := hkp ▸ hb.component hP
  have hkc : IsConnected {y | 0 ≤ k y} := hk0 ▸
    (⟨⟨x, mem_connectedComponentIn (show x ∈ {y | 0 ≤ h y} from hxh)⟩,
      isPreconnected_connectedComponentIn⟩ : IsConnected _)
  have hkh : {y | 0 ≤ k y} ⊆ {y | 0 ≤ h y} := hk0.le.trans (connectedComponentIn_subset _ _)
  have hstage : IsStage univ k :=
    ⟨hk, hkc, subset_univ _, hkb, hk0 ▸ hr.component hP, hi.component hP hk0 hkz,
      hk.nonempty_edge hkc.nonempty fun hu => hne (univ_subset_iff.1 (hu ▸ hkh)),
      fun z hz => ⟨fun q => hs'.not_subset_ball hk hkc hkb hz ⟨q⟩ hin⟩⟩
  let i : ι := ⟨_, k, hstage, hk0, hkz, x, hxh, rfl⟩
  refine ⟨i, s', g', hs', fun y hy => ?_, hl'⟩
  -- the chosen function of the component has the same open side
  have h1 : 0 ≤ c i y := (hcP i).superset (hk0.subset (show 0 ≤ k y from le_of_lt (hin hy)))
  refine h1.lt_of_ne fun h0 => ?_
  exact (show 0 < h y from hpos hy).ne' ((hcz i).subset h0.symm).2

/-- A compact side in which spheres bound balls and into which discs retreat from the manifold has
cores, if it is not the whole manifold. -/
theorem IsCompactSide.hasCores (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x})
    (hr : DiscsRetreat univ {x | 0 ≤ h x}) (hne : {x | 0 ≤ h x} ≠ univ) : HasCores h := by
  refine IsCompactSide.induction_disc (Q := fun h => DiscsRetreat univ {x | 0 ≤ h x} →
      {x | 0 ≤ h x} ≠ univ → HasCores h)
    (R := fun h ε => IsShrinkHeight h ε ∧ HasPush h ε) (fun h hh => ?_)
    (fun h hh hb hi hr hne => hi.hasCores hh hb hr hne) ?_ hh hb hr hne
  · obtain ⟨δ₁, hδ₁, h1⟩ := hh.exists_shrink
    obtain ⟨δ₂, hδ₂, h2⟩ := hh.exists_push
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hεδ =>
      ⟨h1 ε hε (hεδ.trans (min_le_left _ _)), h2 ε hε (hεδ.trans (min_le_right _ _))⟩⟩
  intro h ε e τ h₁ hh hb hε ⟨hs, hp⟩ hhε hbε he _ hc hb₁ ih hr hne
  have hh₁ : IsCompactSide h₁ := hc.isCompactSide he hhε
  obtain ⟨hsub₁, hr₁⟩ := hc.discsRetreat he hh hh₁ hε hs
  have hsub : {x | 0 ≤ h₁ x} ⊆ {x | 0 ≤ h x} := hsub₁.trans fun x (hx : 0 < h x) => hx.le
  obtain ⟨ι, c, hstage, hext, hedge, hpush⟩ := ih (hr.trans hr₁ hsub)
    fun hu => hne (univ_subset_iff.1 (hu ▸ hsub))
  obtain ⟨T, F, hF, hT, hT'⟩ := id hs
  have hhom : ∀ {G : N → Circle}, ContinuousOn G {x | 0 ≤ h x - ε} →
      Sutured.HasLiftOn (fun x => G (T x) / G x) {x | 0 ≤ h x - ε} := fun {G} hG => by
    refine (Sutured.hasLiftOn_div_of_homotopy hG (S := {x | 0 ≤ h x - ε})
      (H := fun p => F (projIcc 0 1 zero_le_one p.1, p.2)) (by fun_prop)
      (fun p hp => sub_nonneg.2 ((sub_nonneg.1 hp.2).trans (hF _ _)))
      fun x _ => by simp).congr fun x _ => ?_
    simp only [projIcc_right]
    exact congrArg (fun y => G y / G x) (F.apply_one x)
  refine ⟨ι, c, fun i => ⟨(hstage i).1, (hstage i).2.trans hsub⟩, fun g hg => ?_,
    fun d hd hl => hedge d (hd.mono hsub) ?_, fun s gs n φ hsc hsh hφ hl => ?_⟩
  · obtain ⟨G₁, hG₁, hlift⟩ := hext g hg
    obtain ⟨G, hG, hGeq⟩ := Sutured.exists_extend_handleCut he hc hG₁
    refine ⟨fun x => G (T x), hG.comp T.continuous.continuousOn
      fun x hx => sub_nonneg.2 ((hT x).2 hx), fun i => ?_⟩
    refine ((((hhom hG).mono fun x hx => hc.nonneg_of_nonneg he ((hstage i).2 hx)).congr
      fun x hx => ?_).mul (hlift i)).congr fun x _ => div_mul_div_cancel _ _ _
    exact congrArg (fun y => G (T x) / y) (hGeq ((hstage i).2 hx))
  · -- the lift on the edge moves to the edge at the height and on to that of the cut side
    refine hc.hasLiftOn_zeros he hhε.contMDiff.continuous
      (hd.mono fun x hx => show 0 ≤ h x by linarith [show 0 ≤ h x - ε from hx]) ?_
    have hTz : ∀ x, h x = 0 ↔ h (T x) - ε = 0 := fun x => by
      refine ⟨fun h0 => sub_eq_zero.2 (le_antisymm (not_lt.1 fun hlt => ?_) ((hT x).2 h0.ge)),
        fun h0 => le_antisymm (not_lt.1 fun hlt => ?_) ((hT x).1 (sub_eq_zero.1 h0).ge)⟩
      · exact ((hT' x).1 hlt).ne' h0
      · exact ((hT' x).2 hlt).ne' (sub_eq_zero.1 h0)
    have hd' : Sutured.HasLiftOn (fun x => d (T x)) {x | h x = 0} := by
      refine ((Sutured.hasLiftOn_div_of_homotopy hd (S := {x | h x = 0})
        (H := fun p => F (projIcc 0 1 zero_le_one p.1, p.2)) (by fun_prop)
        (fun p hp => (show 0 ≤ h p.2 from (Eq.ge hp.2)).trans (hF _ _))
        fun x _ => by simp).mul hl).congr fun x _ => ?_
      simp only [projIcc_right]
      exact (div_mul_cancel _ _).trans (congrArg d (F.apply_one x))
    refine (Sutured.HasLiftOn.comp_mapsTo hd' (e := T.symm) T.symm.continuous.continuousOn
      (A := {x | h x - ε = 0}) fun x hx => (hTz _).2 (by simpa using hx)).congr fun x _ => by simp
  · obtain ⟨s', g', hs', hs'h, hl'⟩ := hc.exists_chain he hh hr hε hs hp hbε hsc hsh hφ hl
    exact hpush s' g' n φ hs' hs'h (hφ.mono hsub) hl'

end Canon.Chartwise

/-
Neighbourhoods of the points of top strata.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.LocalModels
import Canon.Lemmas.DefectTQFT.SmoothBord.TopOriented
import Canon.Lemmas.OrientedStratified.ExtremeStrata
import Canon.Lemmas.OrientedStratified.OrientationInterior
import Canon.Lemmas.OrientedStratified.SmoothStructure
import Canon.Lemmas.TQFT.Defect.SignedLift
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Neighbourhoods of the points of top strata

Each system of adjacency maps allows Euclidean space as a single stratum, with each label of the top
strata.  So a decorated manifold is always modelled on it in its top strata.

## Main results

* `DefectTQFT.exists_mem_models`: Euclidean space as a single stratum.
* `DefectTQFT.isModelledAt_of_mem_stratum`: the points of top strata.
-/

open Set Filter Topology SignedModel OrientedStratified Stratification
open scoped ContDiff Manifold

noncomputable section

universe v

namespace MaximalAtlas

variable {H X Y : Type*} [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y]
  {G : StructureGroupoid H} {a : MaximalAtlas G X} {b : MaximalAtlas G Y} {f : X → Y} {x : X}

/-- Isomorphisms pull charts back. -/
theorem IsIsoAt.exists_chart (h : a.IsIsoAt b f x) {c : OpenPartialHomeomorph Y H}
    (hc : c ∈ b.charts) (hx : f x ∈ c.source) :
    ∃ d ∈ a.charts, x ∈ d.source ∧ ∀ᶠ y in 𝓝 x, d y = c (f y) := by
  obtain ⟨e, he, e', he', hxe, hm, heq⟩ := h
  have hf {y : X} (hy : y ∈ e.source) : e'.symm (e y) = f y := by
    rw [← heq hy]
    exact e'.left_inv (hm hy)
  refine ⟨_, a.trans_mem he (b.compatible e' he' c hc), ⟨hxe, ?_, ?_⟩, ?_⟩
  · change e x ∈ e'.target
    exact heq hxe ▸ e'.map_source (hm hxe)
  · change e'.symm (e x) ∈ c.source
    rwa [hf hxe]
  · filter_upwards [e.open_source.mem_nhds hxe] with y hy
    exact congrArg c (hf hy)

/-- A map that is the identity in charts near a point is an isomorphism there. -/
theorem isIsoAt_of_eventually [ClosedUnderRestriction G] {c : OpenPartialHomeomorph X H}
    (hc : c ∈ a.charts) (hx : x ∈ c.source) {d : OpenPartialHomeomorph Y H} (hd : d ∈ b.charts)
    (h : ∀ᶠ y in 𝓝 x, f y ∈ d.source ∧ d (f y) = c y) : a.IsIsoAt b f x := by
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 h
  refine ⟨c.restr O, a.restr_mem hc hOo, d, hd, ?_⟩
  rw [c.restr_source' _ hOo]
  exact ⟨⟨hx, hxO⟩, fun y hy => (hO y hy.2).1, fun y hy => (hO y hy.2).2⟩

end MaximalAtlas

namespace DefectTQFT

/-- Among the models there is Euclidean space as a single stratum with a given label, with the
standard coordinates of either sign. -/
theorem exists_mem_models {n : ℕ} {L : Fin (n + 1) → Type v} (F : (adjacencyLevel n).Maps L)
    (y : L (Fin.last n)) (σ : ℤˣ) : ∃ T ∈ (adjacencyLevel n).models F, ∀ z,
      T.label z = ⟨Fin.last n, y⟩ ∧ T.HasCoordinates n σ (fun w => WithLp.ofLp w) z := by
  induction n with
  | zero =>
    refine ⟨{ toStratification := StratifiedComplex.signedPoint σ
              label _ := ⟨Fin.last 0, y⟩
              mem_stratum _ := ⟨trivial, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
              isLocallyConstant _ := IsLocallyConstant.const _ },
      StratifiedComplex.isTopOriented_signedPoint σ, fun z => ⟨rfl,
        ⟨trivial, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, ?_⟩⟩
    obtain ⟨c, hc, hz⟩ := ((StratifiedComplex.signedPoint σ).strataAtlas 0).exists_mem_source
      ⟨z, trivial, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    refine ⟨c, hc, hz, Eventually.of_forall fun w => ⟨?_, Subsingleton.elim _ _⟩⟩
    exact MarkedCircle.sign_of_mem_signAtlas σ hc (Subsingleton.elim (⟨z, _⟩ : Subtype _) w ▸ hz)
  | succ n ih =>
    obtain ⟨T, hT, h⟩ := ih F.1 y
    refine ⟨T.lineCylinder, .inl ⟨T, hT, rfl⟩, fun z => ⟨congrArg Decorated.raise (h _).1, ?_⟩⟩
    obtain ⟨-, hx, c, hc, hxc, hq⟩ := h (eucProdHomeomorph n z).1
    have hz : z ∈ T.lineCylinder.stratum (n + 1) := mem_stratumOf_prodSkeleton.2 hx
    let ψ := prodStratumHomeomorph T.skeleton univ n
    have h1 := (MaximalAtlas.isIsoAt_comap (T.prodLine.strataAtlas (n + 1)) _
      ((eucProdHomeomorph n).isOpenEmbedding.restrictPreimage _).isLocalHomeomorph ⟨z, hz⟩).comp
        (MaximalAtlas.isIsoAt_comap ((T.strataAtlas n).prod univ
          (G' := smoothGroupoid (lastIn n univ)) fun _ => liftPartial_mem_smoothGroupoid univ)
            ψ ψ.isLocalHomeomorph _)
    obtain ⟨d, hd, hzd, hdc⟩ := h1.exists_chart (MaximalAtlas.prodChart_mem_prod
      (G' := smoothGroupoid (lastIn n (univ : Set ℝ))) _
        (fun _ => liftPartial_mem_smoothGroupoid univ) hc) ⟨⟨hxc, trivial⟩, trivial⟩
    refine ⟨hz, d, hd, hzd, ?_⟩
    filter_upwards [hdc, (continuous_fst.continuousAt.comp h1.continuousAt).eventually hq]
      with w h2 h3
    exact ⟨(congrArg Prod.fst h2).trans h3.1, (congrArg (fun p => p.2.1) h2).trans
      ((congrArg (fun v => snocEquiv n (v, (eucProdHomeomorph n w).2)) h3.2).trans
        ((snocEquiv n).apply_symm_apply (WithLp.ofLp (w : Euc (n + 1)))))⟩

/-- Euclidean space is diffeomorphic to a ball, with a Jacobian of constant sign. -/
theorem exists_sign_univBall {n : ℕ} (c : Euc n) {r : ℝ} (hr : 0 < r) : ∃ τ : ℤˣ, ∀ v : Fin n → ℝ,
    0 < sign τ * (fderiv ℝ (fun v => WithLp.ofLp (OpenPartialHomeomorph.univBall c r
      (WithLp.toLp 2 v))) v).det := by
  let U : OpenPartialHomeomorph (Euc n) (Euc n) := .univBall c r
  let g (v : Fin n → ℝ) : Fin n → ℝ := WithLp.ofLp (U (WithLp.toLp 2 v))
  have hs (v : Euc n) : v ∈ U.source := OpenPartialHomeomorph.univBall_source c r ▸ mem_univ v
  have hg : ContDiff ℝ 1 g :=
    PiLp.contDiff_ofLp.comp (OpenPartialHomeomorph.contDiff_univBall.comp PiLp.contDiff_toLp)
  have hd (v : Fin n → ℝ) : (fderiv ℝ g v).det ≠ 0 := fun h0 => by
    have hk : DifferentiableAt ℝ (fun w : Fin n → ℝ => WithLp.ofLp (U.symm (WithLp.toLp 2 w)))
        (g v) := by
      have h1 : ContDiffAt ℝ 1 U.symm (U (WithLp.toLp 2 v)) :=
        OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (Metric.isOpen_ball.mem_nhds
          (OpenPartialHomeomorph.univBall_target c hr ▸ U.map_source (hs _)))
      exact (PiLp.contDiff_ofLp.contDiffAt.comp (g v) (ContDiffAt.comp (g v) h1
        PiLp.contDiff_toLp.contDiffAt)).differentiableAt one_ne_zero
    have h1 := hk.hasFDerivAt.comp v (hg.differentiable one_ne_zero v).hasFDerivAt
    have h3 := congrArg ContinuousLinearMap.det (h1.unique ((hasFDerivAt_id v).congr_of_eventuallyEq
      (Eventually.of_forall fun w => congrArg WithLp.ofLp (U.left_inv (hs (WithLp.toLp 2 w))))))
    simp [h0, ContinuousLinearMap.det] at h3
  have hc : Continuous fun v => (fderiv ℝ g v).det :=
    ContinuousLinearMap.continuous_det.comp (hg.continuous_fderiv one_ne_zero)
  have key (τ : ℤˣ) (h : 0 < sign τ * (fderiv ℝ g 0).det) (v : Fin n → ℝ) :
      0 < sign τ * (fderiv ℝ g v).det := by
    by_contra hv
    obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge (hc.const_mul (sign τ))
      ⟨v, not_lt.1 hv⟩ ⟨0, h.le⟩
    exact (mul_eq_zero.1 hw).elim (fun h0 => by simp [h0] at h) (hd w)
  rcases (hd 0).lt_or_gt with h | h
  · exact ⟨-1, key _ (by simpa [sign] using h)⟩
  · exact ⟨1, key _ (by simpa [sign] using h)⟩

/-- A point of a top stratum has all neighbourhoods that adjacency maps allow there. -/
theorem isModelledAt_of_mem_stratum {n : ℕ} {L : Fin (n + 1) → Type v} {X : Type}
    [TopologicalSpace X] {S : Decorated fullSpace L X} (hS : S.IsTopOriented)
    (F : (adjacencyLevel n).Maps L) {x : X} (hx : x ∈ S.stratum n) :
    S.IsModelledAt ((adjacencyLevel n).models F) x := by
  obtain ⟨y, hy⟩ : ∃ y, S.label x = ⟨Fin.last n, y⟩ := by
    have h := S.stratum_unique (S.mem_stratum x) hx
    generalize S.label x = z at h
    obtain ⟨i, y⟩ := z
    obtain rfl : i = Fin.last n := Fin.ext h
    exact ⟨y, rfl⟩
  obtain ⟨c, hc, hxc⟩ := (S.strataAtlas n).exists_mem_source ⟨x, hx⟩
  let e := c ≫ₕ sheet n (c ⟨x, hx⟩).1
  have hxe : (⟨x, hx⟩ : S.stratum n) ∈ e.source := ⟨hxc, rfl⟩
  have h1 : ∀ᶠ v in 𝓝 (e ⟨x, hx⟩), v ∈ e.target ∧ S.label (e.symm v) = S.label x := by
    refine Eventually.and (e.open_target.mem_nhds (e.map_source hxe)) ?_
    have h2 := e.symm.continuousAt (e.map_source hxe)
    rw [ContinuousAt, e.left_inv hxe] at h2
    exact h2.eventually ((S.isLocallyConstant n).eventually_eq _)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  let U : OpenPartialHomeomorph (Euc n) (Euc n) := .univBall (e ⟨x, hx⟩) r
  have hUs (w : Euc n) : w ∈ U.source :=
    OpenPartialHomeomorph.univBall_source (e ⟨x, hx⟩) r ▸ mem_univ w
  have hU (w : Euc n) : U w ∈ Metric.ball (e ⟨x, hx⟩) r :=
    OpenPartialHomeomorph.univBall_target (e ⟨x, hx⟩) hr ▸ U.map_source (hUs w)
  obtain ⟨τ, hτ⟩ := exists_sign_univBall (e ⟨x, hx⟩) hr
  obtain ⟨T, hT, h⟩ := exists_mem_models F y ((c ⟨x, hx⟩).1 * τ)
  have hf : IsOpenEmbedding fun w => (e.symm (U w) : X) :=
    S.isOpen_stratum_self.isOpenEmbedding_subtypeVal.comp
      ((U ≫ₕ e.symm).isOpenEmbedding (eq_univ_of_forall fun w => ⟨hUs w, (hball _ (hU w)).1⟩))
  refine ⟨T, hT, _, hf, ⟨0, ?_⟩, fun w => ⟨?_, ?_⟩⟩
  · show (e.symm (OpenPartialHomeomorph.univBall _ _ 0) : X) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero, e.left_inv hxe]
  · have hTn (w : Euc n) : w ∈ T.stratum n := (h w).2.1
    have h3 : T.toStratification.IsIsoAt S.toStratification (fun w => (e.symm (U w) : X)) w := by
      refine ⟨Eventually.of_forall fun w j => ?_, fun j hj => ?_⟩
      · rw [mem_skeleton_iff_le (hTn w), mem_skeleton_iff_le (e.symm (U w)).2]
      · obtain rfl := T.stratum_unique (hTn w) hj
        refine ⟨fun w => e.symm (U w), Eventually.of_forall fun _ => rfl, ?_⟩
        have hk (v : Fin n → ℝ) : ContDiffAt ℝ ∞ (fun v => WithLp.ofLp (U (WithLp.toLp 2 v))) v :=
          (PiLp.contDiff_ofLp.comp (OpenPartialHomeomorph.contDiff_univBall.comp
            PiLp.contDiff_toLp)).contDiffAt
        obtain ⟨_, c₁, hc₁, hxc₁, hq⟩ := (h w).2.change (σ' := (c ⟨x, hx⟩).1)
          (Eventually.of_forall fun v => ⟨hk v, by
            rw [mul_right_comm, Int.units_mul_self, one_mul]; exact hτ v⟩)
          (q' := fun w => WithLp.ofLp (U w)) (Eventually.of_forall fun _ _ => rfl)
        refine MaximalAtlas.isIsoAt_of_eventually hc₁ hxc₁ hc (hq.mono fun w hw => ?_)
        obtain ⟨h4, h5⟩ := (hball _ (hU w)).1
        refine ⟨c.map_target h5, ?_⟩
        refine (c.right_inv h5).trans (Prod.ext hw.1.symm (Subtype.ext hw.2.symm))
    exact ⟨h3.orientation (isTopOriented_of_mem_models hT) hS
      (mem_of_superset univ_mem fun w _ => hTn w), h3⟩
  · rw [(h w).1, (hball _ (hU w)).2, hy]

end DefectTQFT

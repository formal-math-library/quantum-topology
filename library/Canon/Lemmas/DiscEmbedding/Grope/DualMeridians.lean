import Canon.Lemmas.DiscEmbedding.Grope.DualTori
import Canon.Lemmas.DiscEmbedding.Grope.LocalHomeomorph
import Canon.Lemmas.DiscEmbedding.Grope.PlumbedMeridians
import Canon.Lemmas.DiscEmbedding.Grope.TorusLoops
import Canon.Lemmas.DiscEmbedding.Grope.TransverseCircle

/-!
# The meridians of discs with dual tori are commutators

A dual torus crosses its disc once, and automatically transversally, as it contains a whole
half-plane of points of the disc over its point `0`.  So its puncture loop is, in the complement
`S` of the discs in an open set `W` off their rims, the meridian up to orientation, and it is the
commutator of two curves which die in `W`.  Hence every meridian lies in the commutator subgroup of the
kernel of `π₁(S) → π₁(W)`: finitely many commutations of meridians kill it.

## Main results

* `DiscEmbedding.exists_hasFDerivAt_lift`: a regular map read in another one.
* `DiscEmbedding.PlumbedDiscs.exists_meridian_mem_commutator`: a torus in an open set off the rims.
-/

open Set Metric Filter Topology Complex
open scoped Manifold ContDiff unitInterval commutatorElement
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath RepresentsLoop circleLoop)

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]

omit [IsManifold J ∞ M] in
/-- Near a point a smooth map with bijective differential factors through every other one with the
same value, by a map with invertible differential. -/
theorem exists_hasFDerivAt_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → M} {p q : E} (hf : ContMDiffAt 𝓘(ℝ, E) J ∞ f p)
    (hg : ContMDiffAt 𝓘(ℝ, E) J ∞ g q) (hbf : Function.Bijective (mfderiv 𝓘(ℝ, E) J f p))
    (hbg : Function.Bijective (mfderiv 𝓘(ℝ, E) J g q)) (hpq : f p = g q) :
    ∃ (Φ : E → E) (L : E ≃L[ℝ] E), Φ q = p ∧ HasFDerivAt Φ (L : E →L[ℝ] E) q ∧
      ∀ᶠ z in 𝓝 q, f (Φ z) = g z ∧ ContinuousAt Φ z := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set κ := extChartAt J (f p) with hκ
  have hh : ContDiffAt ℝ ∞ (κ ∘ f) p := by
    simpa [hκ, chartAt_self_eq, contDiffWithinAt_univ] using (contMDiffAt_iff.1 hf).2
  have hk : ContDiffAt ℝ ∞ (κ ∘ g) q := by
    simpa [hκ, hpq, chartAt_self_eq, contDiffWithinAt_univ] using (contMDiffAt_iff.1 hg).2
  have key : ∀ {φ : E → M} {x : E}, ContMDiffAt 𝓘(ℝ, E) J ∞ φ x → φ x = f p →
      Function.Bijective (mfderiv 𝓘(ℝ, E) J φ x) →
      Function.Bijective (fderiv ℝ (κ ∘ φ) x) := by
    intro φ x hφ hx hb
    have : mfderiv 𝓘(ℝ, E) J φ x = fderiv ℝ (κ ∘ φ) x := by
      rw [(hφ.mdifferentiableAt (by simp)).mfderiv]
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        modelWithCornersSelf_coe, range_id, fderivWithin_univ, id_eq, hκ, hx]
      rfl
    rwa [this] at hb
  have hbh := key hf rfl hbf
  have hbk := key hg hpq.symm hbg
  have : FiniteDimensional ℝ EM :=
    Module.Finite.of_surjective (fderiv ℝ (κ ∘ f) p).toLinearMap hbh.2
  let Lf : E ≃L[ℝ] EM :=
    (LinearEquiv.ofBijective (fderiv ℝ (κ ∘ f) p).toLinearMap hbh).toContinuousLinearEquiv
  let Lg : E ≃L[ℝ] EM :=
    (LinearEquiv.ofBijective (fderiv ℝ (κ ∘ g) q).toLinearMap hbk).toContinuousLinearEquiv
  have hLf : HasStrictFDerivAt (κ ∘ f) (Lf : E →L[ℝ] EM) p := hh.hasStrictFDerivAt (by simp)
  have hLg : HasFDerivAt (κ ∘ g) (Lg : E →L[ℝ] EM) q :=
    (hk.differentiableAt (by simp)).hasFDerivAt
  set inv := hLf.localInverse (κ ∘ f) Lf p
  have hval : (κ ∘ g) q = (κ ∘ f) p := by simp [hpq]
  have hΦq : inv ((κ ∘ g) q) = p := by
    rw [hval]
    exact hLf.localInverse_apply_image
  refine ⟨inv ∘ (κ ∘ g), Lg.trans Lf.symm, hΦq, ?_, ?_⟩
  · have hi : HasFDerivAt inv (Lf.symm : EM →L[ℝ] E) ((κ ∘ g) q) := by
      rw [hval]
      exact hLf.to_localInverse.hasFDerivAt
    exact hi.comp q hLg
  · have hright : ∀ᶠ z in 𝓝 q, (κ ∘ f) (inv ((κ ∘ g) z)) = (κ ∘ g) z := by
      have h := hLf.eventually_right_inverse
      rw [← hval] at h
      exact hk.continuousAt.eventually h
    have hcont : ContinuousAt (inv ∘ (κ ∘ g)) q := by
      refine ContinuousAt.comp ?_ hk.continuousAt
      rw [hval]
      exact hLf.localInverse_continuousAt
    have hsrc : κ.source ∈ 𝓝 (f p) := extChartAt_source_mem_nhds (f p)
    have h1 : ∀ᶠ z in 𝓝 q, f ((inv ∘ (κ ∘ g)) z) ∈ κ.source := by
      have hq : (inv ∘ (κ ∘ g)) q = p := hΦq
      have hfc : ContinuousAt f ((inv ∘ (κ ∘ g)) q) := hq.symm ▸ hf.continuousAt
      refine (hfc.comp hcont).eventually_mem ?_
      rw [Function.comp_apply, hq]
      exact hsrc
    have h2 : ∀ᶠ z in 𝓝 q, g z ∈ κ.source := hg.continuousAt.eventually_mem (hpq ▸ hsrc)
    have hknear : ∀ᶠ z in 𝓝 q, ContinuousAt (κ ∘ g) z :=
      ((hk.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)).eventually (by simp)).mono
        fun z hz => hz.continuousAt
    have hinv : ∀ᶠ z in 𝓝 q, ContinuousAt inv ((κ ∘ g) z) := by
      set e := hLf.toOpenPartialHomeomorph (κ ∘ f)
      have htarget : e.target ∈ 𝓝 ((κ ∘ g) q) := by
        rw [hval]
        exact e.open_target.mem_nhds hLf.image_mem_toOpenPartialHomeomorph_target
      filter_upwards [hk.continuousAt.eventually_mem htarget] with z hz
      exact e.symm.continuousAt hz
    filter_upwards [hright, h1, h2, hknear, hinv] with z hz h1z h2z hkz hiz
    exact ⟨κ.injOn h1z h2z hz, hiz.comp hkz⟩

/-- The lines halfway between the lattice rows lie in the punctured plane. -/
theorem mem_puncturedPlane_of_im {r : ℝ} (hr : r ≤ 1 / 4) {z : ℂ} (h : z.im = -(1 / 2)) :
    z ∈ puncturedPlane r := fun l hl => by
  obtain ⟨-, k, hk⟩ := mem_gaussLattice.1 hl
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im, h, hk]
  rcases le_or_gt 0 k with h0 | h0
  · have : (0 : ℝ) ≤ k := by exact_mod_cast h0
    rw [abs_of_neg (by linarith)]; linarith
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    rw [abs_of_pos (by linarith)]; linarith

/-- The lines halfway between the lattice columns lie in the punctured plane. -/
theorem mem_puncturedPlane_of_re {r : ℝ} (hr : r ≤ 1 / 4) {z : ℂ} (h : z.re = -(1 / 2)) :
    z ∈ puncturedPlane r := fun l hl => by
  obtain ⟨⟨k, hk⟩, -⟩ := mem_gaussLattice.1 hl
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re, h, hk]
  rcases le_or_gt 0 k with h0 | h0
  · have : (0 : ℝ) ≤ k := by exact_mod_cast h0
    rw [abs_of_neg (by linarith)]; linarith
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    rw [abs_of_pos (by linarith)]; linarith

variable {ι : Type*} {D : PlumbedDiscs J M ι} {X W : Set M}

omit [IsManifold J ∞ M] in
/-- Near a point of an open disc which is no double point and lies in an open set `W`, the
thickening lies in `W` and, off the disc, misses all discs. -/
theorem PlumbedDiscs.exists_box_subset [Finite ι] (hW : IsOpen W) {i : ι} {x : ℂ} (hx : ‖x‖ < 1)
    (hxW : D.toFun i (x, 0) ∈ W) (hsingle : ∀ pq ∈ D.pairs, (i, x) ≠ pq.1 ∧ (i, x) ≠ pq.2) :
    ∃ ε > (0 : ℝ), ε < D.radius ∧ ∀ y v : ℂ, ‖y - x‖ < ε → ‖v‖ < ε →
      ‖y‖ < 1 ∧ D.toFun i (y, v) ∈ W ∧ (D.toFun i (y, v) ∈ D.support → v = 0) := by
  have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
  have hU : IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius) := isOpen_ball.prod isOpen_ball
  have hmem : (x, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
    ⟨mem_ball_zero_iff.2 (hx.trans one_lt_two), mem_ball_self D.radius_pos⟩
  have hXn : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), D.toFun i p ∈ W :=
    ((D.contMDiffOn i).continuousOn.continuousAt (hU.mem_nhds hmem)).eventually_mem
      (hW.mem_nhds hxW)
  have hfin : ({y : ℂ | ∃ pq ∈ D.pairs, (i, y) = pq.1 ∨ (i, y) = pq.2}).Finite := by
    refine ((D.pairs.finite_toSet.image fun pq => pq.1.2).union
      (D.pairs.finite_toSet.image fun pq => pq.2.2)).subset ?_
    rintro y ⟨pq, h, hy | hy⟩
    exacts [Or.inl ⟨pq, h, (congrArg Prod.snd hy).symm⟩, Or.inr ⟨pq, h, (congrArg Prod.snd hy).symm⟩]
  have hnd : ∀ᶠ y in 𝓝 x, ∀ pq ∈ D.pairs, (i, y) ≠ pq.1 ∧ (i, y) ≠ pq.2 := by
    filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds
      (show x ∉ {y : ℂ | ∃ pq ∈ D.pairs, (i, y) = pq.1 ∨ (i, y) = pq.2} from
        fun ⟨pq, h, hy⟩ => hy.elim (hsingle pq h).1 (hsingle pq h).2)] with y hy pq h
    exact ⟨fun e => hy ⟨pq, h, Or.inl e⟩, fun e => hy ⟨pq, h, Or.inr e⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hXn.and
    (continuous_fst.continuousAt.eventually (hnd.and
      (continuous_norm.continuousAt.eventually_lt continuousAt_const hx))))
  refine ⟨min ε (D.radius / 2), lt_min hε (half_pos D.radius_pos),
    (min_le_right _ _).trans_lt (half_lt_self D.radius_pos), fun y v hy hv => ?_⟩
  obtain ⟨hX', hy', hy1⟩ := hball (y := (y, v)) (by
    rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
    exact max_lt (hy.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)))
  refine ⟨hy1, hX', fun hs => ?_⟩
  obtain ⟨j, z, hz, hzy⟩ := mem_iUnion.1 hs
  obtain ⟨-, -, h⟩ | ⟨pq, h, ⟨h1, -, hp, -⟩ | ⟨h1, -, -, hp⟩⟩ :=
    D.eq_cases (mem_closedBall_zero_iff.2 hy1.le) hz
      (hv.trans_le ((min_le_right _ _).trans (half_le_self D.radius_pos.le))) h0 hzy.symm
  · exact h
  · exact absurd (Prod.ext h1.symm (by simpa [sheetFlip_zero] using hp)) (hy' pq h).1
  · exact absurd (Prod.ext h1.symm (by simpa [sheetFlip_zero] using hp)) (hy' pq h).2

omit [IsManifold J ∞ M] in
/-- At some negative real level the point `0` of a torus in `W` is no double point of its disc. -/
theorem PlumbedDiscs.exists_level (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∉ W) {i : ι}
    {R : ℂ × ℂ → M} (hR : IsTube J gaussLattice R) (hRW : ∀ z w, w.re ≤ 0 → R (z, w) ∈ W)
    (hdisc : ∀ w, w.re ≤ 0 → R (0, w) ∈ D.disc i) :
    ∃ (t : ℝ) (x : ℂ), t < 0 ∧ ‖x‖ < 1 ∧ D.toFun i (x, 0) = R (0, (t : ℂ)) ∧
      ∀ pq ∈ D.pairs, (i, x) ≠ pq.1 ∧ (i, x) ≠ pq.2 := by
  have hinj : InjOn (fun t : ℝ => R (0, (t : ℂ))) (Iio 0) := fun s _ t _ h => by
    simpa using ((hR.eq_iff _ _).1 h).1
  obtain ⟨t, ht, htd⟩ : ∃ t ∈ Iio (0 : ℝ), R (0, (t : ℂ)) ∉
      (fun pq : (ι × ℂ) × (ι × ℂ) => D.toFun pq.1.1 (pq.1.2, 0)) '' ↑D.pairs ∪
        (fun pq : (ι × ℂ) × (ι × ℂ) => D.toFun pq.2.1 (pq.2.2, 0)) '' ↑D.pairs := by
    obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := ((Iio_infinite (0 : ℝ)).image hinj).exists_notMem_finset
      (((D.pairs.finite_toSet.image fun pq => D.toFun pq.1.1 (pq.1.2, 0)).union
        (D.pairs.finite_toSet.image fun pq => D.toFun pq.2.1 (pq.2.2, 0))).toFinset)
    exact ⟨t, ht, by simpa using hy⟩
  have ht0 : (t : ℂ).re ≤ 0 := by simpa using (mem_Iio.1 ht).le
  obtain ⟨x, hx, hxt⟩ := hdisc t ht0
  refine ⟨t, x, ht, (mem_closedBall_zero_iff.1 hx).lt_of_ne fun h =>
    hrim i x h ((show D.toFun i (x, 0) = R (0, (t : ℂ)) from hxt).symm ▸ hRW 0 t ht0), hxt, fun pq h => ⟨?_, ?_⟩⟩ <;> intro e
  · exact htd (Or.inl ⟨pq, h,
      (congrArg (fun p : ι × ℂ => D.toFun p.1 (p.2, 0)) e.symm).trans hxt⟩)
  · exact htd (Or.inr ⟨pq, h,
      (congrArg (fun p : ι × ℂ => D.toFun p.1 (p.2, 0)) e.symm).trans hxt⟩)

omit [IsManifold J ∞ M] in
/-- At some negative real level the point `0` of a dual torus is no double point of its disc. -/
theorem DualTori.exists_level (DT : DualTori J X D) (hX : D.AttachedTo X) (i : ι) :
    ∃ (t : ℝ) (x : ℂ), t < 0 ∧ ‖x‖ < 1 ∧ D.toFun i (x, 0) = DT.torus i (0, (t : ℂ)) ∧
      ∀ pq ∈ D.pairs, (i, x) ≠ pq.1 ∧ (i, x) ≠ pq.2 :=
  D.exists_level hX.rim_notMem (DT.isTube i)
    (fun _ _ _ => ⟨(DT.isTube i).mem_interior _, DT.notMem i _⟩) (DT.mem_disc i)

omit [IsManifold J ∞ M] in
/-- **A meridian of a disc with a dual torus lies in the commutator subgroup of the kernel.**  The
open set `W` misses the rims; at levels up to `0` the torus lies in `W` and meets the discs only
over the lattice, in the disc `i`, and both curves are null-homotopic in `W`. -/
theorem PlumbedDiscs.exists_meridian_mem_commutator [Finite ι] (hW : IsOpen W)
    (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∉ W) {i : ι} {R : ℂ × ℂ → M}
    (hR : IsTube J gaussLattice R) (hRW : ∀ z w, w.re ≤ 0 → R (z, w) ∈ W)
    (hmem : ∀ z w, w.re ≤ 0 → R (z, w) ∈ D.support → z ∈ gaussLattice)
    (hdisc : ∀ w, w.re ≤ 0 → R (0, w) ∈ D.disc i) (hfst : IsNullIn W R (Complex.I / 2) 1 0)
    (hsnd : IsNullIn W R (1 / 2) Complex.I 0) (hS : IsPathConnected (W \ D.support))
    (y₀ : ↥(W \ D.support)) :
    ∃ (x : ℂ) (ρ : ℝ) (b : ↥(W \ D.support)) (μ : Path b b),
      D.IsMeridian Wᶜ i x ρ ∧ D.IsMeridianLoop i x ρ μ ∧ ∀ γ : Path b y₀,
        fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk μ)) ∈
          ⁅(FundamentalGroup.map (ContinuousMap.inclusion
              (sdiff_subset : W \ D.support ⊆ W)) y₀).ker,
            (FundamentalGroup.map (ContinuousMap.inclusion
              (sdiff_subset : W \ D.support ⊆ W)) y₀).ker⁆ := by
  classical
  obtain ⟨t, x, ht, hx1, hxt, hsingle⟩ := D.exists_level hrim hR hRW hdisc
  obtain ⟨ε, hε, hεr, hbox⟩ := D.exists_box_subset hW hx1
    (hxt ▸ hRW 0 t (by simpa using ht.le)) hsingle
  let S := W \ D.support
  let Y := W
  let incl : C(S, Y) := ContinuousMap.inclusion (sdiff_subset : S ⊆ Y)
  -- the torus, read in the thickened disc
  have hU : IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius) := isOpen_ball.prod isOpen_ball
  have hxmem : (x, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
    ⟨mem_ball_zero_iff.2 (hx1.trans one_lt_two), mem_ball_self D.radius_pos⟩
  obtain ⟨Φ, L, hΦ0, hL, hΦ⟩ := exists_hasFDerivAt_lift
    ((D.contMDiffOn i).contMDiffAt (hU.mem_nhds hxmem)) hR.contMDiff.contMDiffAt
    (D.bijective_mfderiv i _ hxmem) (hR.bijective_mfderiv (0, (t : ℂ))) hxt
  have hnear : ∀ᶠ p in 𝓝 ((0 : ℂ), (t : ℂ)),
      (D.toFun i (Φ p) = R p ∧ ContinuousAt Φ p) ∧ ‖(Φ p).1 - x‖ < ε ∧
        ‖(Φ p).2‖ < ε := by
    refine hΦ.and ?_
    have := hL.continuousAt.eventually (show ∀ᶠ q in 𝓝 (Φ (0, (t : ℂ))),
        ‖q.1 - x‖ < ε ∧ ‖q.2‖ < ε by
      rw [hΦ0]
      exact ((continuous_fst.sub continuous_const).norm.continuousAt.eventually_lt
        continuousAt_const (by simpa using hε)).and
          (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by simpa using hε)))
    exact this
  -- over the point `0` it stays in the disc, so it is transverse
  have hzero : ∀ᶠ w in 𝓝 (t : ℂ), (Φ (0, w)).2 = 0 := by
    filter_upwards [(Continuous.prodMk_right (0 : ℂ)).continuousAt.eventually hnear,
      continuous_re.continuousAt.eventually_lt continuousAt_const
        (show (t : ℂ).re < 0 by simpa using ht)] with w ⟨⟨he, _⟩, h1, h2⟩ hw
    refine (hbox _ _ h1 h2).2.2 ?_
    rw [Prod.mk.eta, he]
    exact mem_iUnion.2 ⟨i, hdisc w hw.le⟩
  have hL0 : ∀ w : ℂ, (L (0, w)).2 = 0 := fun w => by
    have h1 : HasFDerivAt (fun w : ℂ => (Φ (0, w)).2)
        (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (L : ℂ × ℂ →L[ℝ] ℂ × ℂ)).comp
          (ContinuousLinearMap.inr ℝ ℂ ℂ)) (t : ℂ) :=
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _ hL).comp (t : ℂ)
        (hasFDerivAt_prodMk_right (0 : ℂ) (t : ℂ))
    have h2 : HasFDerivAt (fun w : ℂ => (Φ (0, w)).2) (0 : ℂ →L[ℝ] ℂ) (t : ℂ) :=
      (hasFDerivAt_const (0 : ℂ) (t : ℂ)).congr_of_eventuallyEq hzero
    exact congrArg (fun l : ℂ →L[ℝ] ℂ => l w) (h1.unique h2)
  let A : ℂ →ₗ[ℝ] ℂ := ((LinearMap.fst ℝ ℂ ℂ).comp
    (L : ℂ × ℂ →L[ℝ] ℂ × ℂ).toLinearMap).comp (LinearMap.inr ℝ ℂ ℂ)
  have hA : Function.Surjective A := LinearMap.surjective_of_injective fun a b h => by
    have : L (0, a) = L (0, b) := Prod.ext h ((hL0 a).trans (hL0 b).symm)
    exact (Prod.ext_iff.1 (L.injective this)).2
  let B : ℂ →ₗ[ℝ] ℂ := ((LinearMap.snd ℝ ℂ ℂ).comp
    (L : ℂ × ℂ →L[ℝ] ℂ × ℂ).toLinearMap).comp (LinearMap.inl ℝ ℂ ℂ)
  have hB : Function.Injective B := (injective_iff_map_eq_zero B).2 fun z hz => by
    obtain ⟨w, hw⟩ := hA (L (z, 0)).1
    have : L (0, w) = L (z, 0) := Prod.ext hw ((hL0 w).trans hz.symm)
    exact (Prod.ext_iff.1 (L.injective this)).1.symm
  let LG : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective B
    ⟨hB, LinearMap.surjective_of_injective hB⟩).toContinuousLinearEquiv
  have hG : HasFDerivAt (fun z : ℂ => (Φ (z, (t : ℂ))).2) (LG : ℂ →L[ℝ] ℂ) 0 := by
    refine HasFDerivAt.congr_fderiv ((((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt).comp
      ((0 : ℂ), (t : ℂ)) hL).comp (f := fun z : ℂ => (z, (t : ℂ))) (0 : ℂ)
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℂ) (t : ℂ))) ?_
    ext1 z
    rfl
  -- a small radius
  obtain ⟨δ, hδ, hδnear⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨r, ⟨hGmem, hwind⟩, hr4, hrδ, hr⟩ := ((eventually_homotopic_roundCircle hG
    (show (Φ (0, (t : ℂ))).2 = 0 by rw [hΦ0]) hε).and
    ((eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)).and
        self_mem_nhdsWithin))).exists

  have hrn : ∀ z : Circle, D.toFun i (Φ ((r : ℂ) * z, t)) = R ((r : ℂ) * z, t) ∧
      ‖(Φ ((r : ℂ) * z, t)).1 - x‖ < ε := fun z => by
    have h := hδnear (y := ((r : ℂ) * z, (t : ℂ))) (by
      simpa [Prod.dist_eq, abs_of_pos hr, Circle.norm_coe] using ⟨hrδ, hδ⟩)
    exact ⟨h.1.1, h.2.1⟩
  have hcontΦ : Continuous fun z : Circle => Φ ((r : ℂ) * z, (t : ℂ)) :=
    continuous_iff_continuousAt.2 fun z => (hδnear (y := ((r : ℂ) * z, (t : ℂ))) (by
      simpa [Prod.dist_eq, abs_of_pos hr, Circle.norm_coe] using ⟨hrδ, hδ⟩)).1.2.comp
        (f := fun z : Circle => ((r : ℂ) * z, (t : ℂ))) (by fun_prop)
  -- the box across the disc, in the complement of the discs
  let box : Set (ℂ × ℂ) := {q | ‖q.1 - x‖ < ε ∧ q.2 ∈ puncturedBall ε}
  have hgbox : ∀ q ∈ box, D.toFun i q ∈ S := fun q hq =>
    ⟨(hbox q.1 q.2 hq.1 hq.2.2).2.1, fun h => hq.2.1 ((hbox q.1 q.2 hq.1 hq.2.2).2.2 h)⟩
  have hboxU : box ⊆ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius := fun q hq =>
    ⟨mem_ball_zero_iff.2 ((hbox q.1 q.2 hq.1 hq.2.2).1.trans one_lt_two),
      mem_ball_zero_iff.2 (hq.2.2.trans hεr)⟩
  let g : C(box, S) := ⟨fun q => ⟨D.toFun i q, hgbox q q.2⟩,
    ((D.contMDiffOn i).continuousOn.mono hboxU).domRestrict.subtype_mk _⟩
  let φ : C(puncturedBall ε, S) := g.comp
    ⟨fun v => ⟨(x, v), by simpa using hε, v.2⟩, by fun_prop⟩
  have hρ : (0 : ℝ) < ε / 2 := half_pos hε
  set Φc : C(Circle, S) := φ.comp (roundCircle hρ (half_lt_self hε))
  refine ⟨x, ε / 2, Φc 1, circleLoop Φc, ?_, fun s => ?_, fun γ => ?_⟩
  · exact ⟨hx1, hsingle, ⟨hρ, (half_lt_self hε).trans hεr⟩,
      fun z hz => not_not.2 (hbox x z (by simpa using hε) (hz.trans_lt (half_lt_self hε))).2.1,
      fun z hz h0 h => h0 ((hbox x z (by simpa using hε)
        (hz.trans_lt (half_lt_self hε))).2.2 h)⟩
  · show D.toFun i (x, ((ε / 2 : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * s) : ℂ)) = _
    rw [Circle.coe_exp]
    push_cast
    rfl
  -- the torus at this level, off the discs
  set f : ℂ → S := fun z => if h : R (z, t) ∈ S then ⟨_, h⟩ else y₀
  have hfS : ∀ z ∈ puncturedPlane r, R (z, t) ∈ S := fun z hz =>
    ⟨hRW z t (by simpa using ht.le), fun h => by
      have := hz z (hmem z t (by simpa using ht.le) h)
      rw [sub_self, norm_zero] at this
      linarith⟩
  have hfval : ∀ z ∈ puncturedPlane r, (f z : M) = R (z, t) := fun z hz => by
    simp [f, hfS z hz]
  have hf : ContinuousOn f (puncturedPlane r) := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact (hR.contMDiff.continuous.comp
      (Continuous.prodMk_left (t : ℂ))).continuousOn.congr hfval
  have hper : ∀ z ∈ puncturedPlane r, ∀ l ∈ gaussLattice, f (z + l) = f z := fun z _ l hl => by
    simp only [f, hR.apply_add hl z]
  set c : ℂ := -(1 + Complex.I) / 2 with hc
  have hlineu : ∀ s : ℝ, c + (s : ℂ) ∈ puncturedPlane r := fun s =>
    mem_puncturedPlane_of_im hr4.le (by simp [hc]; norm_num)
  have hlinev : ∀ s : ℝ, c + (s : ℂ) * Complex.I ∈ puncturedPlane r := fun s =>
    mem_puncturedPlane_of_re hr4.le (by simp [hc]; norm_num)
  have hc0 : c ∈ puncturedPlane r := by simpa using hlineu 0
  let u : Path (f c) (f c) :=
    { toFun := fun s => f (c + ((s : ℝ) : ℂ))
      continuous_toFun := hf.comp_continuous (by fun_prop) fun s => hlineu s
      source' := by simp
      target' := by simpa using hper c hc0 1 (AddSubgroup.subset_closure (by simp)) }
  let v : Path (f c) (f c) :=
    { toFun := fun s => f (c + ((s : ℝ) : ℂ) * Complex.I)
      continuous_toFun := hf.comp_continuous (by fun_prop) fun s => hlinev s
      source' := by simp
      target' := by simpa using hper c hc0 Complex.I (AddSubgroup.subset_closure (by simp)) }
  have hcircle : ∀ z : Circle, (r : ℂ) * z ∈ puncturedPlane r := fun z => by
    refine mem_puncturedPlane hr4.le ?_ ?_ <;> simp [abs_of_pos hr, Circle.norm_coe]
    linarith
  let Cc : C(Circle, S) := ⟨fun z => f (r * (z : ℂ)),
    hf.comp_continuous (by fun_prop) hcircle⟩
  have hexp : ∀ s : ℝ, (Circle.exp (2 * Real.pi * s) : ℂ) = circlePoint s := fun s => by
    rw [Circle.coe_exp, circlePoint]
  let circ : Path (f r) (f r) := (circleLoop Cc).cast (by simp [Cc]) (by simp [Cc])
  obtain ⟨w, hw⟩ := exists_whisker_puncture hr hr4.le hf hper hc (u := u) (v := v)
    (fun _ => rfl) (fun _ => rfl) (circ := circ) fun s => by
    show f ((r : ℂ) * (Circle.exp (2 * Real.pi * s) : ℂ)) = _
    rw [hexp]
  -- the puncture loop, moved into the box, is the meridian in the directions of the torus
  have hkey : Cc.Homotopic (Φc.comp (directionHomeomorph LG : C(Circle, Circle))) := by
    let γG : C(Circle, puncturedBall ε) :=
      ⟨fun z => ⟨(Φ ((r : ℂ) * z, t)).2, hGmem z⟩, by
        refine Continuous.subtype_mk ?_ _
        exact continuous_snd.comp hcontΦ⟩
    refine ContinuousMap.Homotopic.trans ⟨
      { toFun := fun q => g ⟨(x + ((1 - (q.1 : ℝ) : ℝ) : ℂ) * ((Φ ((r : ℂ) * q.2, t)).1 - x),
          (Φ ((r : ℂ) * q.2, t)).2), by
            rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [q.1.2.2])]
            exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [q.1.2.1])).trans_lt
              (hrn q.2).2, hGmem q.2⟩
        continuous_toFun := g.continuous.comp (Continuous.subtype_mk (by
          have h : Continuous fun q : I × Circle => Φ ((r : ℂ) * q.2, (t : ℂ)) :=
            hcontΦ.comp continuous_snd
          exact (continuous_const.add ((continuous_ofReal.comp (continuous_const.sub
            (continuous_subtype_val.comp continuous_fst))).mul
              ((continuous_fst.comp h).sub continuous_const))).prodMk (continuous_snd.comp h)) _)
        map_zero_left := fun z => Subtype.ext (by
          show D.toFun i _ = (f ((r : ℂ) * z) : M)
          rw [hfval _ (hcircle z)]
          refine Eq.trans ?_ (hrn z).1
          congr 1
          simp)
        map_one_left := fun z => Subtype.ext (by
          show D.toFun i _ = D.toFun i (x, ((γG z : puncturedBall ε) : ℂ))
          simp [γG]) }⟩ (?_ : (φ.comp γG).Homotopic _)
    have h := (ContinuousMap.Homotopic.refl φ).comp
      (hwind γG (fun _ => rfl) hρ (half_lt_self hε))
    exact h
  have := isPathConnected_iff_pathConnectedSpace.1 hS
  set Q := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (f c) y₀)
  -- the two curves die in `Y`
  have hker : ∀ (p : Path (f c) (f c)) (d z₁ : ℂ), d ∈ gaussLattice →
      (∀ s : I, (p s : M) = R (c + (s : ℝ) * d, t)) →
      IsNullIn Y R z₁ d 0 →
        Q (fromPath (Path.Homotopic.Quotient.mk p)) ∈ (FundamentalGroup.map incl y₀).ker := by
    intro p d z₁ hd hp ⟨β, hβ, hnull⟩
    obtain ⟨Cp, hCp⟩ := FundamentalGroup.exists_circleMap p
    have hrep := (FundamentalGroup.representsLoop_mulEquivOfPath_iff
      (PathConnectedSpace.somePath (f c) y₀)).2 (FundamentalGroup.representsLoop_fromPath p Cp hCp)
    refine (hrep.map incl).eq_one_iff_nullhomotopic.2 ?_
    obtain ⟨y, hy⟩ := hnull
    refine ⟨y, ContinuousMap.Homotopic.trans (FundamentalGroup.homotopic_of_square
      ⟨fun q => ⟨R (((1 - (q.1 : ℝ) : ℝ) : ℂ) * c + ((q.1 : ℝ) : ℂ) * z₁ + (q.2 : ℝ) * d,
          ((1 - (q.1 : ℝ)) * t : ℝ)), hRW _ _ (by
            rw [Complex.ofReal_re]
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith [q.1.2.2]) ht.le)⟩, ?_⟩
      (fun a => Subtype.ext ?_) (fun s => Subtype.ext ?_) (fun s => Subtype.ext ?_)) hy⟩
    · exact (hR.contMDiff.continuous.comp (by fun_prop)).subtype_mk _
    · simpa using (hR.apply_add hd _ _).symm
    · show ((Cp (Circle.exp (2 * Real.pi * s)) : S) : M) = _
      rw [hCp, hp]
      simp
    · rw [hβ]
      simp
  have hU' := hker u 1 (Complex.I / 2) (AddSubgroup.subset_closure (by simp))
    (fun s => by simpa [u] using hfval _ (hlineu s)) hfst
  have hV' := hker v Complex.I (1 / 2) (AddSubgroup.subset_closure (by simp))
    (fun s => hfval _ (hlinev s)) hsnd
  set P := Q (fromPath (Path.Homotopic.Quotient.mk ((u.trans v).trans (u.symm.trans v.symm))))
  have hP : P ∈ ⁅(FundamentalGroup.map incl y₀).ker, (FundamentalGroup.map incl y₀).ker⁆ := by
    have e : P = ⁅(Q (fromPath (Path.Homotopic.Quotient.mk v)))⁻¹,
        (Q (fromPath (Path.Homotopic.Quotient.mk u)))⁻¹⁆ := by
      simp only [P, commutatorElement_def, inv_inv, ← map_inv, ← map_mul]
      refine congrArg Q ?_
      simp [FundamentalGroup.mul_def, FundamentalGroup.inv_def,
        Path.Homotopic.Quotient.trans_assoc]
    rw [e]
    exact Subgroup.commutator_mem_commutator (inv_mem hV') (inv_mem hU')
  -- it is represented by the meridian in these directions
  have hPrep : RepresentsLoop P (Φc.comp (directionHomeomorph LG : C(Circle, Circle))) := by
    obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap (w.trans (circ.trans w.symm))
    refine RepresentsLoop.of_homotopic ?_ ((FundamentalGroup.homotopic_of_conj w circ hℓ
      (γ := Cc) fun _ => rfl).trans hkey)
    refine (FundamentalGroup.representsLoop_mulEquivOfPath_iff _).2 ?_
    rw [show fromPath (Path.Homotopic.Quotient.mk ((u.trans v).trans (u.symm.trans v.symm))) =
      fromPath (Path.Homotopic.Quotient.mk (w.trans (circ.trans w.symm))) from
        Path.Homotopic.Quotient.eq.2 (hw.trans ⟨Path.Homotopy.transAssoc _ _ _⟩)]
    exact FundamentalGroup.representsLoop_fromPath _ ℓ hℓ
  exact (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 hP))
    (mem_normalClosure_of_comp_homeomorph (directionHomeomorph LG) hPrep
      ((FundamentalGroup.representsLoop_mulEquivOfPath_iff γ).2
        (FundamentalGroup.representsLoop_circleClass Φc)))

end DiscEmbedding

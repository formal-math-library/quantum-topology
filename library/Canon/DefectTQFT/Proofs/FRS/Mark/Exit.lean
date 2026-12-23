/-
The exit of a model fragment and radial slides of it.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Contents
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SlitDiscs
import Canon.DefectTQFT.Proofs.FRS.Mark.LineBand
import Canon.DefectTQFT.Proofs.FRS.Mark.SlabFigures
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.RingPart

/-!
# The exit of a model fragment

Between the radii `57 / 20` and `29 / 10` of the disc of an insertion the model shows one ribbon,
up the line `x = 2`.  A slide which moves this line along itself moves its coloured points to
those of the new levels.

## Main results

* `DefectTQFT.FRS.fragmentModel_exit`: the model in the ring.
* `DefectTQFT.FRS.Network.IsInRegion.isLevelIn_of_line`: networks showing the line are level.
* `DefectTQFT.FRS.BulkFrame.image_planarClass_line`: the moved points of the line.
-/

open CategoryTheory Set
open RibbonGraphB (unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS


variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

omit [RightRigidCategory C] in
/-- A ring of the disc in the frame. -/
theorem BulkFrame.mem_openRing_insertionDisc {b : X.Bulk} (G : BulkFrame X b) {q : ℝ × ℝ}
    (hq : q ∈ frameRect) {r R : ℝ} (hr : 0 ≤ r) (hR₀ : 0 ≤ R) (hR : R ≤ 24 / 5) :
    G q ∈ G.insertionDisc.openRing r R ↔ discSq q ∈ Ioo (r ^ 2) (R ^ 2) := by
  constructor
  · intro hx
    have hc : G q ∈ G.insertionDisc.carrier :=
      ⟨hx.1, Metric.mem_closedBall.2 (hx.2.2.le.trans (hR.trans_eq G.insertionDisc_spec.2.1.symm))⟩
    obtain ⟨p, -, hp, -, e, hd, -⟩ := G.exists_of_mem_insertionDisc hc
    obtain rfl := G.injOn (G.rect_subset hp) (G.rect_subset hq) e
    obtain ⟨h1, h2⟩ := hx.2
    rw [hd] at h1 h2
    exact ⟨(Real.lt_sqrt hr).1 h1,
      (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt h2)).1 h2⟩
  · intro hd
    have hle : discSq q ≤ 576 / 25 := by nlinarith [hd.2]
    obtain ⟨p, -, hp, -, e, hdp, -⟩ := G.exists_of_mem_insertionDisc (x := G q)
      (G.insertionDisc_spec.2.2.1 ▸ mem_image_of_mem G hle)
    obtain rfl := G.injOn (G.rect_subset hp) (G.rect_subset hq) e
    refine ⟨((G.mem_insertionDisc (G.rect_subset hp)).1.2 hle).1, ?_⟩
    show dist _ _ ∈ Ioo r R
    rw [hdp]
    exact ⟨(Real.lt_sqrt hr).2 hd.1, (Real.sqrt_lt (discSq_nonneg p) hR₀).2 hd.2⟩

variable {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

/-- **The exit of a model fragment.**  In the ring between the radii `57 / 20` and `29 / 10` there
is no coupon and the figure is that of the line `x = 2`. -/
theorem fragmentModel_exit (h₀ : IsColumnData D F m κ) (b : X.Bulk) :
    (∀ c, Disjoint ((fragmentModel isBend_slitBend h₀).plaque c '' unitSquare)
        ((F b).insertionDisc.openRing (57 / 20) (29 / 10))) ∧
      {z ∈ (fragmentModel isBend_slitBend h₀).strandFigure D.height |
          z.1.1 ∈ (F b).insertionDisc.openRing (57 / 20) (29 / 10)} =
        (F b).lineFigure (57 / 20) (29 / 10) := by
  set W := (F b).insertionDisc
  have heps := chartEps_pos
  have heps' := chartEps_le
  have hring : W.openRing (57 / 20) (29 / 10) ⊆ W.carrier := fun x hx =>
    ⟨hx.1, Metric.mem_closedBall.2 (hx.2.2.le.trans
      (by rw [(F b).insertionDisc_spec.2.1]; norm_num))⟩
  have hcore : W.openRing (57 / 20) (29 / 10) ⊆ F b '' coreRect := fun x hx => by
    obtain ⟨q, -, -, hq, rfl, -⟩ := (F b).exists_of_mem_insertionDisc (hring hx)
    exact mem_image_of_mem _ hq
  refine ⟨fun c => disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ hx
    obtain ⟨b', c, rfl⟩ := exists_fragmentCoupon isBend_slitBend h₀ c
    rw [(fragmentModel_plaque isBend_slitBend h₀ b' c).1] at hx
    obtain ⟨p, hp, he⟩ := hcore hx
    obtain ⟨rfl, rfl⟩ := frame_unique h₀ (coreRect_subset hp) (c.modelSquare_mem_frameRect hq) he
    have hd := ((F b).mem_openRing_insertionDisc (coreRect_subset hp) (by norm_num)
      (by norm_num) (by norm_num)).1 hx
    obtain ⟨v, hv⟩ : ∃ v, c.modelSquare q = v := ⟨_, rfl⟩
    have hmem := c.modelSquare_mem hq
    rw [hv] at hd hmem
    have h1 := c.discSq_rectSet hmem
    obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := hmem
    cases c <;> simp only [ExitCoupon.rect] at hx1 hx2 hy1 hy2 <;> simp only at h1 <;>
      first
        | linarith [h1.1, hd.2]
        | linarith [h1, hd.2]
        | (have h2 := hd.1
           simp only [discSq, lineShift_of_ge (show 1 / 2 ≤ v.2 by linarith)] at h2
           nlinarith)
  · have hmain : {z ∈ (fragmentModel isBend_slitBend h₀).strandFigure D.height |
        z.1.1 ∈ W.openRing (57 / 20) (29 / 10)} = {z | z ∈ (F b).contents D (m b) (κ b)
          (modelPlaces slitBend) ∧ z.1.1 ∈ W.openRing (57 / 20) (29 / 10)} := by
      rw [← frameFigure_fragmentModel isBend_slitBend h₀ b]
      exact Set.ext fun z => ⟨fun h => ⟨⟨h.1, hcore h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [hmain]
    ext z
    constructor
    · rintro ⟨(⟨⟨⟨x, y⟩, w⟩, hp, hz⟩ | ⟨above, s, hs, hz⟩), hx⟩
      · rw [congrArg Prod.fst (fst_of_mem_pointClass hz)] at hx
        have hpf := coreRect_subset (modelPlaces_subset isBend_slitBend hp)
        have hd := ((F b).mem_openRing_insertionDisc hpf (by norm_num) (by norm_num)
          (by norm_num)).1 hx
        obtain ⟨r, ⟨hl, hr⟩, ⟨hy, -⟩, hxe, hwe⟩ := hp
        change x = r.modelPlace slitBend y at hxe
        change w = deriv (r.modelPlace slitBend) y at hwe
        subst hxe hwe
        have hge : y ^ 2 ≤ discSq (r.modelPlace slitBend y, y) :=
          le_add_of_nonneg_left (sq_nonneg _)
        have hexit : r = .exit ∧ y ≤ 29 / 10 := by
          cases r <;> simp only [ExitRibbon.modelSpan, ExitRibbon.levels, mem_Icc] at hy <;>
            first
              | exact ⟨rfl, by nlinarith [hd.2]⟩
              | exact absurd rfl hl
              | exact absurd rfl hr
              | (exfalso; linarith [ExitRibbon.discSq_into y, hd.2,
                  show discSq (ExitRibbon.into.modelPlace slitBend y, y) =
                    discSq (ExitRibbon.into.graphPoint y) from rfl])
              | (exfalso; nlinarith [hd.2])
              | (exfalso
                 have h2 := hd.1
                 simp only [discSq, ExitRibbon.modelPlace, ExitRibbon.place,
                   lineShift_of_ge (show (1 : ℝ) / 2 ≤ y by linarith)] at h2
                 nlinarith)
        obtain ⟨rfl, hy29⟩ := hexit
        have hy2 : 2 ≤ y := hy.1
        have hev : ExitRibbon.exit.modelPlace slitBend =ᶠ[𝓝 y] fun _ => 2 := by
          filter_upwards [Iio_mem_nhds (show y < 59 / 20 by linarith)] with t ht
          exact exitPath_of_le (le_of_lt ht)
        rw [hev.deriv_eq, deriv_const, hev.eq_of_nhds] at hz
        rw [hev.eq_of_nhds] at hd
        simp only [discSq, lineShift_of_ge (show (1 : ℝ) / 2 ≤ y by linarith), sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hd
        exact mem_iUnion₂.2 ⟨y, ⟨by nlinarith [hd.1], by nlinarith [hd.2]⟩, hz⟩
      · exfalso
        rw [congrArg Prod.fst (fst_of_mem_pointClass hz)] at hx
        have hg := columnProfile_mem_Icc (Ioc_subset_Icc_self hs)
        have hd := ((F b).mem_openRing_insertionDisc (q := (columnSlot above * columnProfile s,
          columnProfile s)) ?_ (by norm_num) (by norm_num) (by norm_num)).1 hx
        · obtain ⟨l0, l2⟩ := lineShift_mem (columnProfile s)
          have h2 := hd.1
          simp only [discSq] at h2
          rcases le_or_gt (1 / 2) (columnProfile s) with h | h
          · rw [lineShift_of_ge h] at h2
            cases above <;> simp [columnSlot] at h2 <;> nlinarith [hg.1, hg.2]
          · cases above <;> simp [columnSlot] at h2 <;> nlinarith [hg.1, hg.2]
        · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> cases above <;> simp [columnSlot] <;>
            linarith [hg.1, hg.2]
    · intro hz
      obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 hz
      have hev : ExitRibbon.exit.modelPlace slitBend =ᶠ[𝓝 y] fun _ => 2 := by
        filter_upwards [Iio_mem_nhds (show y < 59 / 20 by linarith [hy.2])] with t ht
        exact exitPath_of_le (le_of_lt ht)
      refine ⟨Or.inl ⟨((2, y), 0), ⟨.exit, ⟨by simp, by simp⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩,
        hev.eq_of_nhds.symm, (hev.deriv_eq.trans (deriv_const _ _)).symm⟩, hz⟩, ?_⟩
      · show (2 : ℝ) ≤ y
        linarith [hy.1]
      · show y ≤ (33 / 10 : ℝ)
        linarith [hy.2]
      · show (-9 : ℝ) < y
        linarith [hy.1]
      · show y < (7 : ℝ)
        linarith [hy.2]
      · rw [congrArg Prod.fst (fst_of_mem_pointClass hz)]
        refine ((F b).mem_openRing_insertionDisc (q := (2, y))
          ⟨⟨by norm_num, by norm_num⟩, by linarith [hy.1], by linarith [hy.2]⟩
          (by norm_num) (by norm_num) (by norm_num)).2 ?_
        simp only [discSq, lineShift_of_ge (show (1 : ℝ) / 2 ≤ y by linarith [hy.1]), sub_self,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mem_Ioo]
        constructor <;> nlinarith [hy.1, hy.2]

/-- **A network which shows the line in a ring** is level there. -/
theorem Network.IsInRegion.isLevelIn_of_line {b : X.Bulk} {G : BulkFrame X b} {N : Network X}
    (hN : N.IsInRegion D) {u₁ u₂ : ℝ}
    (hpos : ∀ x ∈ G.insertionDisc.openRing u₁ u₂, 0 < D.height x)
    (hfig : {z ∈ N.strandFigure D.height | z.1.1 ∈ G.insertionDisc.openRing u₁ u₂} =
      G.lineFigure u₁ u₂) :
    N.IsLevelIn (G.insertionDisc.openRing u₁ u₂) := by
  set W := G.insertionDisc
  have hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ W.openRing u₁ u₂ →
      (N.strand r s).2 = 0 := hN.slice_of_figure (W.isOpen_openRing _ _) fun z hz hx => by
    obtain ⟨y, -, hy⟩ := mem_iUnion₂.1 (hfig.subset ⟨hz, hx⟩)
    rw [fst_of_mem_pointClass hy]
  have key : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ W.openRing u₁ u₂ →
      ∃ y ∈ Ioo u₁ u₂, (⟨N.strand r s, (1 : ℝ) • curveVelocity (N.strand r) s,
        (1 : ℝ) • N.framing r s + (0 : ℝ) • curveVelocity (N.strand r) s,
        N.colouring.ribbon r⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ G.planarClass ((2, y), 0) :=
    fun r s hs hx => by
    have hlt : (N.strand r s).2 ^ 2 < D.height (N.strand r s).1 := by
      rw [hslice r s hs hx, zero_pow two_ne_zero]
      exact hpos _ hx
    exact (mem_iUnion₂.1 (hfig.subset ⟨⟨r, s, hs, hlt, 1, one_pos, 1, one_pos, 0, rfl⟩, hx⟩)).imp
      fun y h => ⟨h.choose, h.choose_spec⟩
  refine ⟨hslice, fun r s hs hx => ?_, fun r s hs hx => ?_⟩
  · obtain ⟨y, -, α, -, β, -, γ, e⟩ := key r s hs hx
    exact congrArg (fun v => v.2.2) (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  · obtain ⟨y, -, α, hα, β, hβ, γ, e⟩ := key r s hs hx
    have hv := eq_of_heq (Sigma.mk.inj_iff.1 e).2
    refine ⟨β, γ / α, hβ, ?_⟩
    have e1 : (curveVelocity (N.strand r) s : EuclideanSpace ℝ (Fin 2) × ℝ) =
        α • ((G.diff (2, y) (0, 1), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) :=
      (one_smul ℝ _).symm.trans (congrArg Prod.fst hv)
    rw [e1, smul_smul, div_mul_cancel₀ _ hα.ne']
    refine Eq.trans ?_ (congrArg (fun v => v.2.1) hv)
    simp

omit [RightRigidCategory C] in
/-- **A slide along the line** moves its coloured points to those of the new levels. -/
theorem BulkFrame.image_planarClass_line {b : X.Bulk} (G : BulkFrame X b)
    (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hab₀ : a₀ < b₀)
    {s : ℝ → ℝ} {y : ℝ} (hs : DifferentiableAt ℝ s y) (hpos : 0 < deriv s y)
    (hy : ((2, y) : ℝ × ℝ) ∈ G.dom) (hsy : ((2, s y) : ℝ × ℝ) ∈ G.dom)
    (hψ : ∀ᶠ t in 𝓝 y, ψ.toFun 1 (G (2, t)) = G (2, s t)) :
    movePoint (slabLift ψ (heightCutoff a₀ b₀) (contDiff_heightCutoff a₀ b₀) 1) ''
        G.planarClass ((2, y), 0) = G.planarClass ((2, s y), 0) := by
  set Φ := slabLift ψ (heightCutoff a₀ b₀) (contDiff_heightCutoff a₀ b₀) 1
  set p : X.carrier × ℝ := (G (2, y), 0)
  have hp : Φ p = (G (2, s y), 0) := by
    show (ψ.toFun (1 * heightCutoff a₀ b₀ 0) (G (2, y)), (0 : ℝ)) = _
    rw [heightCutoff_of_abs_le ha₀.le hab₀ (by simpa using ha₀.le), one_mul, hψ.self_of_nhds]
  have hD : ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ,
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ p v :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
        ((mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ.toFun 1) (G (2, y)) v.1 : EuclideanSpace ℝ (Fin 2)), v.2) :=
    fun v => mfderiv_slabLift_one ψ (contDiff_heightCutoff _ _)
      (heightCutoff_eventuallyEq ha₀.le hab₀ (by simpa [p] using ha₀)) v
  have hline : ∀ {t : ℝ}, ((2, t) : ℝ × ℝ) ∈ G.dom → HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2)
      (fun t => G (2, t)) t ((G.diff (2, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) := fun {t} ht =>
    ((G.contMDiffOn.contMDiffAt (G.isOpen_dom.mem_nhds ht)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp t (hasFDerivAt_prodMk_right (2 : ℝ) t).hasMFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => ψ.toFun 1 (G (2, t))) y _ :=
    ((ψ.contMDiff 1).mdifferentiable (by simp) _).hasMFDerivAt.comp y (hline hy)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => G (2, s t)) y _ :=
    (hline hsy).comp y hs.hasDerivAt.hasFDerivAt.hasMFDerivAt
  have hv : (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ.toFun 1) (G (2, y)) (G.diff (2, y) (0, 1)) :
      EuclideanSpace ℝ (Fin 2)) = deriv s y • G.diff (2, s y) (0, 1) := by
    have e := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
      (hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq hψ))
    refine e.trans ?_
    show G.diff (2, s y) (ContinuousLinearMap.inr ℝ ℝ ℝ
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv s y) 1)) = _
    rw [← map_smul]
    simp
  have hmove : ∀ α β γ : ℝ, movePoint Φ
      ⟨p, α • ((G.diff (2, y) (0, 1), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ),
        β • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) +
          γ • (G.diff (2, y) (0, 1), (0 : ℝ)), A⟩ =
      ⟨(G (2, s y), (0 : ℝ)),
        (α * deriv s y) • ((G.diff (2, s y) (0, 1), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ),
        β • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) +
          (γ * deriv s y) • (G.diff (2, s y) (0, 1), (0 : ℝ)), A⟩ := by
    intro α β γ
    obtain ⟨e1, e2⟩ := map_combination (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ p)
      α β γ (G.diff (2, y) (0, 1), (0 : ℝ)) ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
    have k1 : (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ p
        (G.diff (2, y) (0, 1), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        deriv s y • (G.diff (2, s y) (0, 1), (0 : ℝ)) := by
      rw [hD]
      exact Prod.ext hv (smul_zero (deriv s y)).symm
    have k2 : (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ p
        ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1) := by
      rw [hD]
      exact Prod.ext (ContinuousLinearMap.map_zero _) rfl
    exact Network.figurePoint_ext hp
      (e1.trans ((congrArg (α • ·) k1).trans (smul_smul _ _ _)))
      (e2.trans (congrArg₂ (· + ·) (congrArg (β • ·) k2)
        ((congrArg (γ • ·) k1).trans (smul_smul _ _ _))))
  ext z
  constructor
  · rintro ⟨_, ⟨α, hα, β, hβ, γ, rfl⟩, rfl⟩
    exact ⟨α * deriv s y, mul_pos hα hpos, β, hβ, γ * deriv s y, hmove α β γ⟩
  · rintro ⟨α, hα, β, hβ, γ, rfl⟩
    refine ⟨_, ⟨α / deriv s y, div_pos hα hpos, β, hβ, γ / deriv s y, rfl⟩, ?_⟩
    refine (hmove _ _ _).trans ?_
    rw [div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne']

end DefectTQFT.FRS

end

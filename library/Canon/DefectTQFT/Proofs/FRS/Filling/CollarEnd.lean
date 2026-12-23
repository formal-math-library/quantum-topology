/-
The free ends of networks which agree with a carried one near the double.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carried
import Canon.DefectTQFT.Proofs.FRS.Filling.Figure
import Canon.Lemmas.DefectTQFT.Manifold.VectorLimit
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk

/-!
# Free ends over a carried figure

A free end on the double of a ribbon whose figure agrees nearby with a carried one sits at a mark
and runs on the collar line of the mark, framed on the side of the pushed vector and directed
towards a positive mark.

## Main results

* `DefectTQFT.FRS.exists_collarEnd`.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR Manifold Bundle
open RibbonGraphB (level outward)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ}

omit [RightRigidCategory C] in
/-- The pushed vector is a derivative along a slice of the collar read in `X × ℝ`. -/
theorem pushedVec_eq (he : D.IsConnectingManifold W e) (m : MarkedPoint C D.surface.surface)
    (σ : ℝ) : pushedVec W e m σ =
      mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun z => e (W.outCollar (halfLineMk σ, z))) m.pt m.vec :=
  (congrArg (fun L => L m.vec) (mfderiv_comp m.pt (f := fun z => W.outCollar (halfLineMk σ, z))
    (he.contMDiff.mdifferentiableAt (by simp))
    ((W.isLocalDiffeomorph_outCollar.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)))).symm

omit [RightRigidCategory C] in
/-- The pushed vector of a mark and the velocity of its collar line are independent. -/
theorem linearIndependent_pushedVec_collarVelocity (he : D.IsConnectingManifold W e)
    (m : MarkedPoint C D.surface.surface) (σ : ℝ) :
    LinearIndependent ℝ ![pushedVec W e m σ, collarVelocity W e m.pt σ] := by
  set p : EuclideanHalfSpace 1 × D.surface.surface.carrier := (halfLineMk σ, m.pt)
  set L : EuclideanHalfSpace 1 × D.surface.surface.carrier → X.carrier × ℝ := e ∘ W.outCollar
  have hL : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L p :=
    (he.contMDiff.comp W.isLocalDiffeomorph_outCollar.contMDiff).mdifferentiableAt (by simp)
  let dL : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × ℝ := mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L p
  have hinj : Injective dL := by
    have h := mfderiv_comp p (he.contMDiff.mdifferentiableAt (by simp) (x := W.outCollar p))
      (W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiableAt (by simp))
    intro a b hab
    have hb : ∀ x, (dL x : EuclideanSpace ℝ (Fin 2) × ℝ) =
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (W.outCollar p)
          (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) W.outCollar p x) := fun x =>
      congrArg (fun T => T x) h
    rw [hb, hb] at hab
    exact ((W.isLocalDiffeomorph_outCollar p).mfderivToContinuousLinearEquiv (by simp)).injective
      ((he.bijective_mfderiv _).injective hab)
  have h₁ : pushedVec W e m σ =
      dL ((0 : EuclideanSpace ℝ (Fin 1)), (m.vec : EuclideanSpace ℝ (Fin 2))) := by
    rw [pushedVec_eq he]
    refine ((mfderiv_prod_eq_add_apply hL (v := (((0 : EuclideanSpace ℝ (Fin 1)),
      (m.vec : EuclideanSpace ℝ (Fin 2))) : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p))).trans ?_).symm
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  rw [h₁, show collarVelocity W e m.pt σ = dL ((EuclideanSpace.single 0 1 :
    EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 2))) from rfl]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [← map_smul, ← map_smul, ← map_add] at hab
  have h0 := hinj (hab.trans (map_zero dL).symm)
  have k₁ : b • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = 0 :=
    (zero_add _).symm.trans ((congrArg (· + _) (smul_zero a).symm).trans (congrArg Prod.fst h0))
  have k₂ : a • (m.vec : EuclideanSpace ℝ (Fin 2)) = 0 :=
    (add_zero _).symm.trans ((congrArg (_ + ·) (smul_zero b).symm).trans (congrArg Prod.snd h0))
  exact ⟨(smul_eq_zero.1 k₂).resolve_right m.vec_ne_zero,
    (smul_eq_zero.1 k₁).resolve_right (by simp)⟩

omit [RightRigidCategory C] in
/-- The velocity of a curve on a collar line. -/
theorem curveVelocity_collarLine (he : D.IsConnectingManifold W e) {f : ℝ → X.carrier × ℝ}
    {u : ℝ → ℝ} {y : D.surface.surface.carrier} {t d : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : HasDerivWithinAt u d (Icc 0 1) t) (hu0 : ∀ x, 0 ≤ u x)
    (hfu : ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] t, f x = e (W.outCollar (halfLineMk (u x), y))) :
    curveVelocity f t = d • collarVelocity W e y (u t) := by
  set L : EuclideanHalfSpace 1 × D.surface.surface.carrier → X.carrier × ℝ := e ∘ W.outCollar
  have hL : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L (halfLineMk (u t), y) :=
    (he.contMDiff.comp W.isLocalDiffeomorph_outCollar.contMDiff).mdifferentiableAt (by simp)
  have h1 := (hasMFDerivWithinAt_halfLineMk_prod (I := 𝓡 2) (hu0 t) y).comp t
    (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hu.hasFDerivWithinAt) fun x _ => hu0 x
  have h2' := hL.hasMFDerivAt.comp_hasMFDerivWithinAt t h1
  have h2 := h2'.congr_of_eventuallyEq (f₁ := f) hfu (hfu.self_of_nhdsWithin ht)
  refine (congrArg (fun T => T (1 : ℝ)) (h2.mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht)))).trans ?_
  let dL : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L (halfLineMk (u t), y)
  refine (congrArg dL ?_).trans (dL.map_smul d
    ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), 0))
  show (((1 : ℝ) • d) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
    (0 : EuclideanSpace ℝ (Fin 2))) = _
  simp [Prod.smul_mk]

variable {M : DecoratedCobordism DecoratedSurface.empty D.surface} {N N' : Network X}
  {f : M.toBordismB.carrier → X.carrier × ℝ}

/-- A point of a ribbon in the open region gives a point of the figure. -/
theorem mem_strandFigure_self {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : (N.strand r s).2 ^ 2 < D.height (N.strand r s).1) :
    (⟨N.strand r s, curveVelocity (N.strand r) s, N.framing r s, N.colouring.ribbon r⟩ :
      Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ N.strandFigure D.height :=
  ⟨r, s, hs, ht, 1, one_pos, 1, one_pos, 0, by simp⟩

/-- **A free end on the double over a carried figure** sits at a mark and runs on its collar
line, framed on the side of the pushed vector. -/
theorem exists_collarEnd (he : D.IsConnectingManifold M.toBordismB f) (hf : HasFigureOf M f N)
    {K : Set X.carrier} (hK : IsClosed K)
    (hagree : ∀ z ∈ N'.strandFigure D.height, z.1.1 ∉ K → z ∈ N.strandFigure D.height)
    (hregion : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N'.strand r s).2 ^ 2 ≤ D.height (N'.strand r s).1)
    {b : Fin N'.graph.ribbons × Bool}
    (hinner : ∀ s ∈ Ioo (0 : ℝ) 1, (N'.strand b.1 s).2 ^ 2 < D.height (N'.strand b.1 s).1)
    (hbK : (N'.strand b.1 (level b.2)).1 ∉ K)
    (hsq : (N'.strand b.1 (level b.2)).2 ^ 2 = D.height (N'.strand b.1 (level b.2)).1) :
    ∃ m ∈ D.surface.marks, m.colour = N'.colouring.ribbon b.1 ∧
      m.positive = N'.graph.upward b true ∧
      N'.strand b.1 (level b.2) = D.incl m.pt ∧
      ∃ U ∈ 𝓝 (level b.2), ∃ u : ℝ → ℝ,
        ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun t => halfLineMk (u t)) (U ∩ Icc 0 1) ∧
        ∀ t ∈ U ∩ Icc (0 : ℝ) 1,
          N'.strand b.1 t = f (M.toBordismB.outCollar (halfLineMk (u t), m.pt)) ∧
          ∃ β γ : ℝ, 0 < β ∧ N'.framing b.1 t = β • pushedVec M.toBordismB f m (u t) +
            γ • curveVelocity (N'.strand b.1) t := by
  classical
  set l := level b.2 with hldef
  have hl : l ∈ Icc (0 : ℝ) 1 := by rw [hldef]; cases b.2 <;> simp [level]
  set c := N'.strand b.1
  obtain ⟨y, hy⟩ : c l ∈ range D.incl := D.range_incl ▸ hsq
  obtain ⟨Ω, hΩ, hΩsub, hzone⟩ := exists_endZone he hf
  -- the lift and its collar coordinate
  have hrange : ∀ s, ∃ z, f z = c (projIcc (0 : ℝ) 1 zero_le_one s) := fun s => by
    have := hregion b.1 _ (projIcc (0 : ℝ) 1 zero_le_one s).2
    exact (he.range_eq.symm ▸ this : c (projIcc (0 : ℝ) 1 zero_le_one s) ∈ range f)
  choose T hT' using hrange
  have hfT : ∀ s ∈ Icc (0 : ℝ) 1, f (T s) = c s := fun s hs => by
    rw [hT', projIcc_of_mem _ hs]
  have hTs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ T (Icc 0 1) :=
    contMDiffOn_Icc_of_comp_immersion he.contMDiff (fun z => (he.bijective_mfderiv z).injective)
      ((he.contMDiff.continuous.isClosedEmbedding he.injective).isInducing.continuousOn_iff.2
        ((N'.strand_contMDiffOn b.1).continuousOn.congr hfT))
      ((N'.strand_contMDiffOn b.1).congr hfT)
  set p₀ : EuclideanHalfSpace 1 × D.surface.surface.carrier := (halfLineMk 0, y)
  have hTl : T l = M.toBordismB.outCollar p₀ :=
    he.injective ((hfT l hl).trans (hy.symm.trans (he.outEnd y).symm))
  have hloc := M.toBordismB.isLocalDiffeomorph_outCollar p₀
  set q : ℝ → EuclideanHalfSpace 1 × D.surface.surface.carrier := fun t => hloc.localInverse (T t)
  set u : ℝ → ℝ := fun t => halfLineCoord (q t).1 with hudef
  have hu0 : ∀ t, 0 ≤ u t := fun t => halfLineCoord_nonneg _
  have hqmk : ∀ t, halfLineMk (u t) = (q t).1 := fun t => halfLineMk_coord _
  have hql : q l = p₀ := by
    show hloc.localInverse (T l) = p₀
    rw [hTl]
    exact hloc.localInverse_eventuallyEq_left.self_of_nhds
  have hul : u l = 0 := by simp [hudef, hql, p₀]
  set G : Set ℝ := {t | T t ∈ hloc.localInverse.source}
  have hsrcl : T l ∈ hloc.localInverse.source := hTl ▸ hloc.localInverse_mem_source
  have hqs : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 2)) ∞ q (Icc 0 1 ∩ G) :=
    hloc.localInverse.contMDiffOn_toFun.comp (hTs.mono inter_subset_left) fun t ht => ht.2
  have hG : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] l, t ∈ G :=
    (hTs l hl).continuousWithinAt.eventually_mem
      (hloc.localInverse.open_source.mem_nhds hsrcl)
  -- the points nearby come from the figure of the filling
  have hnear : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] l, t ∈ G ∧ c t ∈ Ω ∧ (c t).1 ∉ K := by
    have hc : ContinuousWithinAt c (Icc 0 1) l := (N'.strand_contMDiffOn b.1).continuousOn l hl
    refine hG.and ((hc.eventually_mem (hΩ.mem_nhds (hΩsub (hy ▸ mem_range_self y)))).and ?_)
    exact (continuous_fst.continuousAt.comp_continuousWithinAt hc).eventually_mem
      (hK.isOpen_compl.mem_nhds hbK)
  have hdata : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] l, ∃ m ∈ D.surface.marks,
      m.colour = N'.colouring.ribbon b.1 ∧ (q t).2 = m.pt ∧ 0 < u t ∧
      c t = f (M.toBordismB.outCollar (halfLineMk (u t), m.pt)) ∧
      ∃ κ β γ : ℝ, 0 < (if m.positive then -κ else κ) ∧ 0 < β ∧
        curveVelocity c t = κ • collarVelocity M.toBordismB f m.pt (u t) ∧
        N'.framing b.1 t =
          β • pushedVec M.toBordismB f m (u t) + γ • collarVelocity M.toBordismB f m.pt (u t) := by
    filter_upwards [nhdsWithin_mono _ Ioo_subset_Icc_self hnear,
      eventually_mem_nhdsWithin] with t ⟨htG, htΩ, htK⟩ ht
    have htI := Ioo_subset_Icc_self ht
    obtain ⟨m, hm, σ, hσ, hcol, hpt, κ, β, γ, hκ, hβ, hv, hn⟩ := hzone _
      (hagree _ (mem_strandFigure_self htI (hinner t ht)) htK) htΩ
    have hq : q t = (halfLineMk σ, m.pt) := M.toBordismB.injective_outCollar
      ((hloc.localInverse_right_inv htG).trans (he.injective ((hfT t htI).trans hpt)))
    have huσ : u t = σ := by simp [hudef, hq, hσ.le]
    rw [huσ]
    exact ⟨m, hm, hcol.symm, by rw [hq], hσ, hpt, κ, β, γ, hκ, hβ, hv, hn⟩
  have : (𝓝[Ioo (0 : ℝ) 1] l).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact hl
  have hyev : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] l, (q t).2 = y := by
    have hS : ((MarkedPoint.pt '' D.surface.marks) \ {y}).Finite :=
      (D.surface.finite_marks.image _).subset sdiff_subset
    have h2 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] l, (q t).2 ∉ (MarkedPoint.pt '' D.surface.marks) \ {y} :=
      (continuous_snd.continuousAt.comp_continuousWithinAt
        (((hqs l ⟨hl, hsrcl⟩).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin hG)).continuousWithinAt)).eventually_mem
        (hS.isClosed.isOpen_compl.mem_nhds (by simp [hql, p₀]))
    filter_upwards [hdata, nhdsWithin_mono _ Ioo_subset_Icc_self h2] with t ⟨m, hm, _, hp, _⟩ hns
    exact not_not.1 fun hne => hns ⟨hp ▸ mem_image_of_mem _ hm, hne⟩
  obtain ⟨t₀, ⟨m, hm, hcol, hp, -⟩, hy₀⟩ := (hdata.and hyev).exists
  have hmy : m.pt = y := hp.symm.trans hy₀
  -- one mark near the end
  have hall : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] l, t ∈ G ∧ (t ∈ Ioo (0 : ℝ) 1 →
      0 < u t ∧ c t = f (M.toBordismB.outCollar (halfLineMk (u t), m.pt)) ∧
      ∃ κ β γ : ℝ, 0 < (if m.positive then -κ else κ) ∧ 0 < β ∧
        curveVelocity c t = κ • collarVelocity M.toBordismB f m.pt (u t) ∧
        N'.framing b.1 t =
          β • pushedVec M.toBordismB f m (u t) + γ • collarVelocity M.toBordismB f m.pt (u t)) := by
    refine hG.and ?_
    have h := (hdata.and hyev).mono fun t h => h
    rw [eventually_nhdsWithin_iff] at h ⊢
    filter_upwards [h] with t ht _ htI
    obtain ⟨⟨m', hm', -, hp', hrest⟩, hy'⟩ := ht htI
    obtain rfl : m' = m := D.surface.injOn_pt hm' hm (hp'.symm.trans (hy'.trans hmy.symm))
    exact hrest
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 hall
  set η' := min η (1 / 2)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  set U := Metric.ball l η'
  have hU : ∀ t ∈ U ∩ Icc (0 : ℝ) 1, t ∈ G ∧ (t = l ∨ t ∈ Ioo (0 : ℝ) 1 ∧
      0 < u t ∧ c t = f (M.toBordismB.outCollar (halfLineMk (u t), m.pt)) ∧
      ∃ κ β γ : ℝ, 0 < (if m.positive then -κ else κ) ∧ 0 < β ∧
        curveVelocity c t = κ • collarVelocity M.toBordismB f m.pt (u t) ∧
        N'.framing b.1 t =
          β • pushedVec M.toBordismB f m (u t) + γ • collarVelocity M.toBordismB f m.pt (u t)) := by
    rintro t ⟨htU, htI⟩
    obtain ⟨hG', himp⟩ := hball ⟨Metric.ball_subset_ball (min_le_left _ _) htU, htI⟩
    refine ⟨hG', or_iff_not_imp_left.2 fun hne => ?_⟩
    have htl : |t - l| < 1 / 2 := (Metric.mem_ball.1 htU).trans_le (min_le_right _ _)
    have ht : t ∈ Ioo (0 : ℝ) 1 := by
      rw [abs_lt] at htl
      refine ⟨htI.1.lt_of_ne fun h => ?_, htI.2.lt_of_ne fun h => ?_⟩ <;>
      · cases hb : b.2 <;> simp only [hldef, hb, level, Bool.false_eq_true, if_false, if_true]
          at htl hne
        all_goals first | exact hne h.symm | exact hne h | linarith
    exact ⟨ht, himp ht⟩
  have hcu : ∀ t ∈ U ∩ Icc (0 : ℝ) 1,
      c t = f (M.toBordismB.outCollar (halfLineMk (u t), m.pt)) := fun t ht =>
    (hU t ht).2.elim (fun h => by rw [h, hul, hmy]; exact hy.symm.trans (he.outEnd y).symm)
      fun h => h.2.2.1
  have hus : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun t => halfLineMk (u t)) (U ∩ Icc 0 1) := by
    simp only [hqmk]
    exact contMDiff_fst.comp_contMDiffOn (hqs.mono fun t ht => ⟨ht.2, (hU t ht).1⟩)
  have hur : ContDiffOn ℝ ∞ u (U ∩ Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_halfLineCoord.comp_contMDiffOn
      (contMDiff_fst.comp_contMDiffOn (hqs.mono fun t ht => ⟨ht.2, (hU t ht).1⟩)))
  have hderiv : ∀ t ∈ U ∩ Icc (0 : ℝ) 1, ∃ d, HasDerivWithinAt u d (Icc 0 1) t ∧
      curveVelocity c t = d • collarVelocity M.toBordismB f m.pt (u t) := fun t ht => by
    have hmem : U ∩ Icc (0 : ℝ) 1 ∈ 𝓝[Icc 0 1] t :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds ht.1)) self_mem_nhdsWithin
    have hd := (((hur.differentiableOn (by simp)) t ht).mono_of_mem_nhdsWithin
      hmem).hasDerivWithinAt
    exact ⟨_, hd, curveVelocity_collarLine he ht.2 hd hu0 (eventually_of_mem hmem hcu)⟩
  have hlU : l ∈ U ∩ Icc (0 : ℝ) 1 := ⟨Metric.mem_ball_self hη', hl⟩
  obtain ⟨d₀, -, hv₀⟩ := hderiv l hlU
  have hd₀ : d₀ ≠ 0 := fun h =>
    (N'.framing_independent b.1 l hl).ne_zero (0 : Fin 2) (hv₀.trans (by rw [h, zero_smul]))
  refine ⟨m, hm, hcol, ?_, by rw [hmy]; exact hy.symm, U, Metric.ball_mem_nhds l hη', u, hus,
    fun t ht => ⟨hcu t ht, ?_⟩⟩
  · -- the direction
    have hup : N'.graph.upward b true = b.2 := by
      simp [RibbonGraphB.upward, N'.dir_eq]
    rw [hup]
    have hmvt : ∀ a a', a < a' → Icc a a' ⊆ U ∩ Icc (0 : ℝ) 1 → l ∉ Ioo a a' →
        ∃ κ, 0 < (if m.positive then -κ else κ) ∧ u a' - u a = κ * (a' - a) :=
        fun a a' haa hsub hl' => by
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u (fun x => derivWithin u (Icc 0 1) x)
        haa ((hur.continuousOn).mono hsub) fun x hx => by
          obtain ⟨d, hd, -⟩ := hderiv x (hsub (Ioo_subset_Icc_self hx))
          have hx' : x ∈ Ioo (0 : ℝ) 1 :=
            ⟨(hsub (left_mem_Icc.2 haa.le)).2.1.trans_lt hx.1,
              hx.2.trans_le (hsub (right_mem_Icc.2 haa.le)).2.2⟩
          exact (hd.differentiableWithinAt.hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx'.1 hx'.2)
      obtain ⟨-, hor⟩ := hU ξ (hsub (Ioo_subset_Icc_self hξ))
      obtain ⟨hξI, -, -, κ, β, γ, hκ, -, hv, -⟩ := hor.resolve_left fun h => hl' (h ▸ hξ)
      obtain ⟨d, hd, hv'⟩ := hderiv ξ (hsub (Ioo_subset_Icc_self hξ))
      refine ⟨κ, hκ, ?_⟩
      have hdκ : d = κ := by
        have hne : collarVelocity M.toBordismB f m.pt (u ξ) ≠ 0 :=
          (linearIndependent_pushedVec_collarVelocity he m (u ξ)).ne_zero (1 : Fin 2)
        exact smul_left_injective ℝ hne (hv'.symm.trans hv)
      rw [← hdκ, ← hd.derivWithin (uniqueDiffOn_Icc zero_lt_one ξ (Ioo_subset_Icc_self hξI)),
        hslope, div_mul_cancel₀ _ (sub_pos.2 haa).ne']
    have hsub : ∀ a a', |a - l| < η' → |a' - l| < η' → a ∈ Icc (0 : ℝ) 1 → a' ∈ Icc (0 : ℝ) 1 →
        Icc a a' ⊆ U ∩ Icc (0 : ℝ) 1 := fun a a' h h' ha ha' x hx =>
      ⟨Metric.mem_ball.2 (show |x - l| < η' from
        abs_lt.2 ⟨by linarith [hx.1, (abs_lt.1 h).1], by linarith [hx.2, (abs_lt.1 h').2]⟩),
        ha.1.trans hx.1, hx.2.trans ha'.2⟩
    have h12 : η' / 2 < 1 := by linarith [min_le_right η (1 / 2)]
    cases hb : b.2
    · have h0 : l = 0 := by simp [hldef, hb, level]
      obtain ⟨κ, hκ, hdiff⟩ := hmvt 0 (η' / 2) (half_pos hη')
        (hsub _ _ (by simpa [h0] using hη')
          (by rw [h0, sub_zero, abs_of_pos (half_pos hη')]; linarith)
          ⟨le_rfl, zero_le_one⟩ ⟨(half_pos hη').le, h12.le⟩) (by simp [h0])
      rw [show u 0 = 0 from h0 ▸ hul, sub_zero, sub_zero] at hdiff
      have : 0 ≤ κ := nonneg_of_mul_nonneg_left (hdiff ▸ hu0 _) (half_pos hη')
      cases hpos : m.positive
      · rfl
      · rw [hpos, if_pos rfl] at hκ; linarith
    · have h1 : l = 1 := by simp [hldef, hb, level]
      obtain ⟨κ, hκ, hdiff⟩ := hmvt (1 - η' / 2) 1 (by linarith)
        (hsub _ _ (by rw [h1, abs_lt]; constructor <;> linarith) (by simpa [h1] using hη')
          ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩) (by simp [h1])
      rw [show u 1 = 0 from h1 ▸ hul] at hdiff
      have : κ ≤ 0 := by nlinarith [hu0 (1 - η' / 2)]
      cases hpos : m.positive
      · rw [hpos, if_neg (by simp)] at hκ; linarith
      · rfl
  · -- the framing
    rcases (hU t ht).2 with rfl | ⟨-, -, -, κ, β, γ, hκ, hβ, hv, hn⟩
    swap
    · have hκ0 : κ ≠ 0 := fun h => by simp [h] at hκ
      exact ⟨β, γ / κ, hβ, by rw [hv, smul_smul, div_mul_cancel₀ _ hκ0]; exact hn⟩
    set S : ℝ → Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2) × ℝ)
        (TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) : X.carrier × ℝ → Type _) := fun t =>
      ⟨c t, pushedVec M.toBordismB f m (u t)⟩
    have hP : ContinuousWithinAt S (Icc 0 1) l := by
      have h := (contMDiffWithinAt_vector_collar
        (he.contMDiff.comp M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff) (hus l hlU)
        m.pt m.vec).continuousWithinAt.mono_of_mem_nhdsWithin
          (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds l hη'))
            self_mem_nhdsWithin)
      refine h.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds l hη'))
          self_mem_nhdsWithin] with t ht
        exact TotalSpace.ext (hcu t ht) (heq_of_eq (pushedVec_eq he m _))
      · exact TotalSpace.ext (hcu l hlU) (heq_of_eq (pushedVec_eq he m _))
    have hsec : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
        (fun t => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (Icc 0 1) :=
      Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2 ⟨contMDiffOn_id, contMDiffOn_const⟩
    have hV : ContinuousWithinAt (fun t => (⟨c t, curveVelocity c t⟩ :
        TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1) l :=
      ((((N'.strand_contMDiffOn b.1).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
        (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one))).comp hsec
          fun t ht => ht) l hl).continuousWithinAt
    have hF := N'.framing_continuousOn b.1 l hl
    refine Manifold.exists_eq_smul_add_of_continuousWithinAt
      (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T := c) (P := fun t => pushedVec M.toBordismB f m (u t))
      (Q := curveVelocity c) (F := N'.framing b.1) (S := Ioo 0 1)
      (hP.mono Ioo_subset_Icc_self) (hV.mono Ioo_subset_Icc_self) (hF.mono Ioo_subset_Icc_self)
      ?_ (N'.framing_independent b.1 l hl) ?_
    · rw [hv₀, LinearIndependent.pair_iff]
      intro a a' h
      have := LinearIndependent.pair_iff.1
        (linearIndependent_pushedVec_collarVelocity he m (u l)) a (a' * d₀)
          (by rw [← h, smul_smul])
      exact ⟨this.1, (mul_eq_zero.1 this.2).resolve_right hd₀⟩
    · filter_upwards [nhdsWithin_mono _ Ioo_subset_Icc_self (mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds l hη')), eventually_mem_nhdsWithin] with t htU htI
      obtain ⟨-, -, -, κ, β, γ, hκ, hβ, hv, hn⟩ :=
        (hU t ⟨htU, Ioo_subset_Icc_self htI⟩).2.resolve_left fun h => by
          rw [h, hldef] at htI
          generalize b.2 = d at htI
          cases d <;> simp [level] at htI
      have hκ0 : κ ≠ 0 := fun h => by simp [h] at hκ
      exact ⟨β, γ / κ, hβ, by rw [hv, smul_smul, div_mul_cancel₀ _ hκ0]; exact hn⟩

end DefectTQFT.FRS

end

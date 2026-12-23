import Canon.Bridge.Proofs.Skein.Ribbon.GluedShift
import Canon.Bridge.Proofs.Skein.Ribbon.StraightWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedUp

/-!
# Moving a graph along the pieces of its strands

Inside a column the strands of a graph are cut into pieces, each a curve with a linear coordinate.
A displacement given on each piece as a function of its coordinate, the same where two pieces meet,
and one of the coupons give a move of the graph: the straight segments to the displaced points have
to keep the points apart, and along its coordinate no piece may be turned back. The framings then
stay on their side of the strands.

## Main definitions

* `RibbonSkein.OtherBridge.PieceMove`: the pieces and their displacements.

## Main results

* `RibbonSkein.OtherBridge.PieceMove.exists_isMovedIn`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation differential extendById
  extendById_of_notMem tangentMap_extendById_of_notMem)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding columnBox openColumn
  IsFramedLeft coord isCompact_columnBox)

universe u v w


/-- The open column lies in the closed one. -/
theorem openColumn_subset_columnBox {a b : ℝ} : openColumn 1 a b ⊆ columnBox a b :=
  fun _ hz => ⟨hz.1.le, hz.2.1.le, Ioo_subset_Icc_self hz.2.2⟩

/-- The open column is open. -/
theorem isOpen_openColumn {a b : ℝ} : IsOpen (openColumn 1 a b) := by
  have hc : ∀ k : Fin 3, Continuous fun z : (EuclideanSpace ℝ (Fin 3)) => z k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  exact (isOpen_lt (hc 0).abs continuous_const).inter
    ((isOpen_lt (hc 2).abs continuous_const).inter (isOpen_Ioo.preimage (hc 1)))

/-- The open column is convex. -/
theorem convex_openColumn {a b : ℝ} : Convex ℝ (openColumn 1 a b) := by
  have h : ∀ (k : Fin 3) (s : Set ℝ), Convex ℝ s →
      Convex ℝ {z : (EuclideanSpace ℝ (Fin 3)) | z k ∈ s} := fun k s hs =>
    hs.linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap
  have he : openColumn 1 a b =
      {z : (EuclideanSpace ℝ (Fin 3)) | z 0 ∈ Ioo (-1 : ℝ) 1} ∩ ({z | z 2 ∈ Ioo (-1 : ℝ) 1} ∩
          {z | z 1 ∈ Ioo a b}) :=
    Set.ext fun z => ⟨fun ⟨h0, h2, h1⟩ => ⟨abs_lt.1 h0, abs_lt.1 h2, h1⟩,
      fun ⟨h0, h2, h1⟩ => ⟨abs_lt.2 h0, abs_lt.2 h2, h1⟩⟩
  rw [he]
  exact (h 0 _ (convex_Ioo _ _)).inter ((h 2 _ (convex_Ioo _ _)).inter (h 1 _ (convex_Ioo _ _)))

/-- A factor above minus one, taken in part, keeps a number positive. -/
theorem one_add_mul_pos {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hw : -1 < w) : 0 < 1 + s * w := by
  rcases le_or_gt 0 w with h | h
  · nlinarith [hs.1]
  · nlinarith [hs.1, hs.2]

/-- Maps of space that agree near a point on an interval of a curve have the same derivative along
the curve there. -/
theorem fderiv_apply_eq_of_agree {δ δ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {lo hi u : ℝ}
    (hδ : ContDiff ℝ ∞ δ) (hδ' : ContDiff ℝ ∞ δ') (hγ : ContDiff ℝ ∞ γ) (hlt : lo < hi)
    (hu : u ∈ Icc lo hi)
    (h : ∀ᶠ p in 𝓝 (γ u), p ∈ γ '' Icc lo hi → δ p = δ' p) :
    fderiv ℝ δ (γ u) (deriv γ u) = fderiv ℝ δ' (γ u) (deriv γ u) := by
  have hd : HasDerivAt γ (deriv γ u) u := (hγ.differentiable (by simp) u).hasDerivAt
  have h1 := ((hδ.differentiable (by simp) (γ u)).hasFDerivAt.comp_hasDerivAt u hd).hasDerivWithinAt
    (s := Icc lo hi)
  have h2 := ((hδ'.differentiable (by simp)
      (γ u)).hasFDerivAt.comp_hasDerivAt u hd).hasDerivWithinAt
    (s := Icc lo hi)
  have he : (δ ∘ γ) =ᶠ[𝓝[Icc lo hi] u] (δ' ∘ γ) :=
    eventually_nhdsWithin_iff.2 ((hγ.continuous.continuousAt.eventually h).mono
      fun t ht htm => ht (mem_image_of_mem γ htm))
  exact (uniqueDiffOn_Icc hlt u hu).eq_deriv _ h1
    (h2.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hu))

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- Where a graph has strands in an embedded space its picture there has ribbons. -/
theorem strandSet_eq_ribbonSet (hφ : IsPositiveEmbedding o φ)
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M) :
    strandSet φ T = (spacePicture φ T).ribbonSet := by
  refine Set.ext fun q => ⟨fun hq => ?_, ?_⟩
  · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 hq
    obtain ⟨w, hw⟩ := (hφ.bijective_mfderiv q).2 (T.1.band e t).2
    obtain ⟨v, hv⟩ := (hφ.bijective_mfderiv q).2 (T.1.velocity e t)
    refine ⟨(⟨q, w⟩, ⟨q, v⟩, T.1.strandColour e), ⟨e, t, ht, 1, one_pos, ?_⟩, rfl⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact Bundle.TotalSpace.ext he.symm (heq_of_eq hw)
    · exact Bundle.TotalSpace.ext he.symm (heq_of_eq (hv.trans (one_smul ℝ _).symm))
  · rintro ⟨d, ⟨e, t, ht, r, -, hd⟩, rfl⟩
    exact mem_iUnion.2 ⟨e, t, ht, (congrArg (fun c : RibbonPoint κ I M => c.framed.proj) hd).symm⟩

variable (φ) in
/-- Pieces of the strands of a graph inside a column, each a curve with a linear coordinate, with
displacements of the pieces and of the coupons. -/
structure PieceMove (T : ClosedEmbeddedRibbonGraph κ Coupon I M) (a b : ℝ) where
  /-- The number of pieces. -/
  count : ℕ
  /-- The first coordinates. -/
  lo : Fin count → ℝ
  /-- The last coordinates. -/
  hi : Fin count → ℝ
  /-- The coordinates. -/
  param : Fin count → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ
  /-- The pieces as curves. -/
  path : Fin count → ℝ → (EuclideanSpace ℝ (Fin 3))
  /-- The displacements along the pieces. -/
  disp : Fin count → ℝ → (EuclideanSpace ℝ (Fin 3))
  /-- The part of the column with coupons. -/
  body : Set (EuclideanSpace ℝ (Fin 3))
  /-- The displacement of the coupons. -/
  bodyDisp : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3))
  /-- The change of the width of a coupon. -/
  widen : ℝ
  /-- The change of the height of a coupon. -/
  heighten : ℝ
  lo_lt_hi : ∀ i, lo i < hi i
  param_vertical : ∀ i,
      param i (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0
  smooth_path : ∀ i, ContDiff ℝ ∞ (path i)
  smooth_disp : ∀ i, ContDiff ℝ ∞ (disp i)
  param_path : ∀ i, ∀ u ∈ Icc (lo i) (hi i), param i (path i u) = u
  stretch : ∀ i u, -1 < param i (deriv (disp i) u)
  covers : (slabPicture φ T a b).ribbonSet = ⋃ i, path i '' Icc (lo i) (hi i)
  tangent : ∀ d ∈ (slabPicture φ T a b).ribbons, ∀ i, ∀ u ∈ Icc (lo i) (hi i),
    d.framed.proj = path i u → ∃ r : ℝ, (d.direction.2 : EuclideanSpace ℝ (Fin 3)) = r • deriv
        (path i) u
  framed_left : ∀ d ∈ (slabPicture φ T a b).ribbons, IsFramedLeft d
  agree_disp : ∀ i j, ∀ v ∈ Icc (lo j) (hi j), path j v ∈ path i '' Icc (lo i) (hi i) →
    ∀ᶠ v' in 𝓝[Icc (lo j) (hi j)] v, disp i (param i (path j v')) = disp j v'
  disp_fixed : ∀ j, ∀ v ∈ Icc (lo j) (hi j), path j v ∉ openColumn 1 a b →
    ∀ᶠ v' in 𝓝 v, disp j v' = 0
  target_mem : ∀ i, ∀ u ∈ Icc (lo i) (hi i), path i u ∈ openColumn 1 a b →
    path i u + disp i u ∈ openColumn 1 a b
  injective : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ u ∈ Icc (lo i) (hi i), ∀ v ∈ Icc (lo j) (hi j),
    path i u + s • disp i u = path j v + s • disp j v → path i u = path j v
  isCompact_body : IsCompact body
  body_subset : body ⊆ openColumn 1 a b
  smooth_bodyDisp : ContDiff ℝ ∞ bodyDisp
  covers_coupons : couponSet φ T ∩ columnBox a b ⊆ body
  bodyDisp_fderiv : ∀ q ∈ body, fderiv ℝ bodyDisp q =
    (widen • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3)
        (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) +
      (heighten • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
  neg_one_lt_widen : -1 < widen
  neg_one_lt_heighten : -1 < heighten
  body_target : ∀ q ∈ body, q + bodyDisp q ∈ openColumn 1 a b
  injOn_body : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun q => q + s • bodyDisp q) body
  apart : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ u ∈ Icc (lo i) (hi i), ∀ q ∈ body,
    path i u + s • disp i u = q + s • bodyDisp q → path i u = q
  port_param : body.Nonempty → ∀ i, param i = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  port_disp : ∀ c (p : (T.1.label c).Port) q, φ q = T.1.coupon c ((T.1.label c).portPoint p) →
    q ∈ columnBox a b → (∀ i, ∀ u ∈ Icc (lo i) (hi i), path i u = q →
      disp i u = bodyDisp q ∧ deriv (disp i)
          u = heighten • (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) ∧
    ∀ w : (EuclideanSpace ℝ (Fin 3)),
      ((mfderiv (𝓡 3) I φ q w : E) = differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c)
          ((T.1.label c).portPoint p) (0, 1) → w 0 = 0 ∧ w 2 = 0) ∧
      ((mfderiv (𝓡 3) I φ q w : E) = differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c)
          ((T.1.label c).portPoint p) (1, 0) → w 1 = 0 ∧ w 2 = 0)

namespace PieceMove

variable {T : ClosedEmbeddedRibbonGraph κ Coupon I M} {a b : ℝ} (m : PieceMove φ T a b)

/-- The displacement of space along the coordinate of a piece. -/
def pieceShift (i : Fin m.count) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  m.disp i (m.param i q)

omit [FiniteDimensional ℝ E] in
/-- The shift of a piece is smooth. -/
theorem smooth_pieceShift (i : Fin m.count) : ContDiff ℝ ∞ (m.pieceShift i) :=
  (m.smooth_disp i).comp (m.param i).contDiff

omit [FiniteDimensional ℝ E] in
/-- The derivative of the shift of a piece. -/
theorem fderiv_pieceShift (i : Fin m.count) (q w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (m.pieceShift i) q w = m.param i w • deriv (m.disp i) (m.param i q) := by
  unfold pieceShift
  rw [fderiv_fun_comp q ((m.smooth_disp i).differentiable (by simp) _)
    (m.param i).differentiableAt, ContinuousLinearMap.fderiv]
  show fderiv ℝ (m.disp i) (m.param i q) (m.param i w) = _
  rw [fderiv_eq_smul_deriv]

omit [FiniteDimensional ℝ E] in
/-- The shift of space that is the shift of a piece on each piece, vanishes outside the open column
and keeps framings on their side. -/
theorem exists_strandShift :
    ∃ D : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ D ∧
        (∀ q, q ∉ openColumn 1 a b → D q = 0) ∧
      (∀ i, ∀ u ∈ Icc (m.lo i) (m.hi i), D (m.path i u) = m.disp i u ∧
        fderiv ℝ D (m.path i u) (deriv (m.path i) u) =
          m.param i (deriv (m.path i) u) • deriv (m.disp i) u ∧
        (m.body.Nonempty → fderiv ℝ D (m.path i u)
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0)) ∧
      ∀ d ∈ (slabPicture φ T a b).ribbons, fderiv ℝ D d.framed.proj (EuclideanSpace.single
          (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          0 < ((show (EuclideanSpace ℝ (Fin 3)) from d.direction.2)
              + s • fderiv ℝ D d.framed.proj d.direction.2) 0 *
              ((show (EuclideanSpace ℝ (Fin 3)) from d.framed.2)
                  + s • fderiv ℝ D d.framed.proj d.framed.2) 1 -
            ((show (EuclideanSpace ℝ (Fin 3)) from d.direction.2)
                + s • fderiv ℝ D d.framed.proj d.direction.2) 1 *
              ((show (EuclideanSpace ℝ (Fin 3)) from d.framed.2)
                  + s • fderiv ℝ D d.framed.proj d.framed.2) 0 := by
  classical
  set K : Option (Fin m.count) → Set (EuclideanSpace ℝ (Fin 3)) := fun o =>
    o.elim (openColumn 1 a b)ᶜ fun i => m.path i '' Icc (m.lo i) (m.hi i)
  set δ : Option (Fin m.count) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ
      (Fin 3) := fun o => o.elim (fun _ => 0) m.pieceShift
  have hK : ∀ o, IsClosed (K o) := by
    rintro (_ | i)
    exacts [isOpen_openColumn.isClosed_compl,
      (isCompact_Icc.image (m.smooth_path i).continuous).isClosed]
  have hδ : ∀ o, ContDiff ℝ ∞ (δ o) := by
    rintro (_ | i)
    exacts [contDiff_const, m.smooth_pieceShift i]
  have back : ∀ (j : Fin m.count) (v : ℝ) (P : ℝ → Prop), v ∈ Icc (m.lo j) (m.hi j) →
      (∀ᶠ v' in 𝓝[Icc (m.lo j) (m.hi j)] v, P v') →
      ∀ᶠ p in 𝓝 (m.path j v), p ∈ m.path j '' Icc (m.lo j) (m.hi j) → P (m.param j p) := by
    intro j v P hv h
    have ht : Tendsto (m.param j) (𝓝 (m.path j v)) (𝓝 v) := by
      simpa [m.param_path j v hv] using (m.param j).continuous.tendsto (m.path j v)
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.1 h)] with p hp
    rintro ⟨v', hv', rfl⟩
    exact hp (by rwa [m.param_path j v' hv'])
  have hagree : ∀ o o', ∀ q ∈ K o, ∀ᶠ p in 𝓝 q, p ∈ K o' → δ o p = δ o' p := by
    intro o o' q hq
    rcases o' with _ | j
    · rcases o with _ | i
      · exact Eventually.of_forall fun p _ => rfl
      · obtain ⟨u, hu, rfl⟩ := hq
        by_cases hU : m.path i u ∈ openColumn 1 a b
        · filter_upwards [isOpen_openColumn.mem_nhds hU] with p hp hpK
          exact absurd hp hpK
        · have ht : Tendsto (m.param i) (𝓝 (m.path i u)) (𝓝 u) := by
            simpa [m.param_path i u hu] using (m.param i).continuous.tendsto (m.path i u)
          exact (ht.eventually (m.disp_fixed i u hu hU)).mono fun p hp _ => hp
    by_cases hqj : q ∈ K (some j)
    · obtain ⟨v, hv, rfl⟩ := hqj
      rcases o with _ | i
      · refine (back j v _ hv ((m.disp_fixed j v hv hq).filter_mono nhdsWithin_le_nhds)).mono
          fun p hp hpK => (hp hpK).symm
      · refine (back j v (fun v' => m.disp i (m.param i (m.path j v')) = m.disp j v') hv
          (m.agree_disp i j v hv hq)).mono fun p hp hpK => ?_
        obtain ⟨v', hv', rfl⟩ := hpK
        have h := hp ⟨v', hv', rfl⟩
        show m.disp i (m.param i (m.path j v')) = m.disp j (m.param j (m.path j v'))
        rw [m.param_path j v' hv'] at h ⊢
        exact h
    · filter_upwards [(hK (some j)).isOpen_compl.mem_nhds hqj] with p hp hpK
      exact absurd hpK hp
  obtain ⟨D, hD, heq, hfd⟩ := exists_glue K hK δ hδ hagree
  have hval : ∀ i, ∀ u ∈ Icc (m.lo i) (m.hi i), D (m.path i u) = m.disp i u := fun i u hu => by
    rw [heq (some i) (mem_image_of_mem _ hu)]
    exact congrArg (m.disp i) (m.param_path i u hu)
  have halong : ∀ o i, ∀ u ∈ Icc (m.lo i) (m.hi i),
      (∀ᶠ p in 𝓝 (m.path i u), p ∈ K (some i) → δ o p = δ (some i) p) →
      fderiv ℝ (δ o) (m.path i u) (deriv (m.path i) u) =
        m.param i (deriv (m.path i) u) • deriv (m.disp i) u := fun o i u hu h => by
    rw [fderiv_apply_eq_of_agree (hδ o) (hδ (some i)) (m.smooth_path i) (m.lo_lt_hi i) hu h]
    show fderiv ℝ (m.pieceShift i) _ _ = _
    rw [fderiv_pieceShift, m.param_path i u hu]
  have hcol : ∀ o q, fderiv ℝ (δ o)
      q (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rintro (_ | i) q
    · simp [δ]
    · show fderiv ℝ (m.pieceShift i) q _ = _
      rw [fderiv_pieceShift, m.param_vertical, zero_smul]
  refine ⟨D, hD, fun q hq => heq none hq, fun i u hu => ⟨hval i u hu,
    hfd (some i) _ (mem_image_of_mem _ hu) {L | L (deriv (m.path i) u) =
      m.param i (deriv (m.path i) u) • deriv (m.disp i) u} ?_ fun o h => halong o i u hu h,
    fun hne => hfd (some i) _ (mem_image_of_mem _ hu) {L | L (EuclideanSpace.single (0 : Fin 3)
        (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0} ?_ ?_⟩, fun d hd => ?_⟩
  · exact (convex_singleton _).linear_preimage
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) (deriv (m.path i) u)).toLinearMap
  · exact (convex_singleton _).linear_preimage (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ
        (Fin 3)) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))).toLinearMap
  · rintro (_ | j) -
    · simp [δ]
    · show fderiv ℝ (m.pieceShift j) _ _ = _
      rw [fderiv_pieceShift, m.port_param hne j]
      simp
  have hq : d.framed.proj ∈ ⋃ i, m.path i '' Icc (m.lo i) (m.hi i) := m.covers ▸ ⟨d, hd, rfl⟩
  obtain ⟨i, u, hu, hiu⟩ := mem_iUnion.1 hq
  obtain ⟨r, hr⟩ := m.tangent d hd i u hu hiu.symm
  rw [← hiu]
  set v : EuclideanSpace ℝ (Fin 3) := d.direction.2
  set w : EuclideanSpace ℝ (Fin 3) := d.framed.2
  set c : EuclideanSpace ℝ (Fin 3) := r • (m.param i (deriv (m.path i) u) • deriv (m.disp i) u)
  have hleft : 0 < v 0 * w 1 - v 1 * w 0 := (m.framed_left d hd).2
  let S : Set ((EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3))) := {L | L
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 ∧ L v = c ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
    0 < (v + s • c) 0 * (w + s • L w) 1 - (v + s • c) 1 * (w + s • L w) 0}
  have hS : Convex ℝ S := by
    intro L hL L' hL' x y hx hy hxy
    refine ⟨by simp [hL.1, hL'.1], by simp [hL.2.1, hL'.2.1, ← add_smul, hxy], fun s hs => ?_⟩
    have h1 := hL.2.2 s hs
    have h2 := hL'.2.2 s hs
    simp only [add_apply, smul_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    have hy' : y = 1 - x := by linarith
    subst hy'
    rcases eq_or_lt_of_le hx with rfl | hx0
    · linarith
    · nlinarith [mul_pos hx0 h1, mul_nonneg hy h2.le]
  have hmem : fderiv ℝ D (m.path i u) ∈ S := by
    refine hfd (some i) _ (mem_image_of_mem _ hu) S hS fun o h => ⟨hcol o _, ?_, fun s hs => ?_⟩
    · rw [hr, map_smul, halong o i u hu h]
    have hc : fderiv ℝ (δ o) (m.path i u) v = c := by rw [hr, map_smul, halong o i u hu h]
    rw [← hc]
    rcases o with _ | j
    · simpa [δ] using hleft
    show 0 < (v + s • fderiv ℝ (m.pieceShift j) _ v) 0 *
        (w + s • fderiv ℝ (m.pieceShift j) _ w) 1 -
      (v + s • fderiv ℝ (m.pieceShift j) _ v) 1 * (w + s • fderiv ℝ (m.pieceShift j) _ w) 0
    rw [fderiv_pieceShift, fderiv_pieceShift]
    set f : EuclideanSpace ℝ (Fin 3) := deriv (m.disp j) (m.param j (m.path i u))
    have hlin : ∀ x : (EuclideanSpace ℝ (Fin 3)), m.param j x = x 0 * m.param j
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) + x 1 * m.param j
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
      intro x
      have hx : x = x 0 • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
          + x 1 • (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
              + x 2 • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
        ext k
        fin_cases k <;> simp
      conv_lhs => rw [hx]
      simp only [map_add, map_smul, m.param_vertical, smul_eq_mul, mul_zero, add_zero]
    have hf : 0 < 1 + s * m.param j f := one_add_mul_pos hs (m.stretch j _)
    have hmul := mul_pos hf hleft
    rw [hlin f] at hmul
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hlin v, hlin w]
    linarith
  refine ⟨hmem.1, fun s hs => ?_⟩
  rw [hmem.2.1]
  exact hmem.2.2 s hs

/-- A linear map of space that fixes vertical vectors and turns one planar frame to a positive one
is injective. -/
theorem injective_id_add_smul {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3))}
    {s : ℝ} {v w : EuclideanSpace ℝ (Fin 3)}
    (hz : L (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0)
    (h : 0 < v 0 * w 1 - v 1 * w 0)
    (h' : 0 < (v + s • L v) 0 * (w + s • L w) 1 - (v + s • L v) 1 * (w + s • L w) 0) :
    Injective (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + s • L) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  set d := v 0 * w 1 - v 1 * w 0
  set α := (x 0 * w 1 - x 1 * w 0) / d
  set β := (v 0 * x 1 - v 1 * x 0) / d
  have hxe : x = α • v + β • w + (x 2 - α * v 2 - β * w 2)
      • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
    have e0 : α * v 0 + β * w 0 = x 0 := by
      simp only [α, β]
      field_simp
      simp only [d]
      ring
    have e1 : α * v 1 + β * w 1 = x 1 := by
      simp only [α, β]
      field_simp
      simp only [d]
      ring
    ext k
    fin_cases k
    · simpa using e0.symm
    · simpa using e1.symm
    · simp
  set γ := x 2 - α * v 2 - β * w 2
  have hA : α • (v + s • L v) + β • (w + s • L w)
      + γ • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have := hx
    rw [hxe] at this
    simp only [add_apply, ContinuousLinearMap.id_apply,
      smul_apply, map_add, map_smul, hz, smul_zero, add_zero] at this
    rw [← this]
  have a0 := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 0) hA
  have a1 := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 1) hA
  have a2 := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 2) hA
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    PiLp.single_apply] at a0 a1 a2
  simp at a0 a1 a2
  have hα : α = 0 := by
    have : α * ((v + s • L v) 0 * (w + s • L w) 1 - (v + s • L v) 1 * (w + s • L w) 0) = 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (w 1 + s * L w 1) * a0 - (w 0 + s * L w 0) * a1
    exact (mul_eq_zero.1 this).resolve_right h'.ne'
  have hβ : β = 0 := by
    have : β * ((v + s • L v) 0 * (w + s • L w) 1 - (v + s • L v) 1 * (w + s • L w) 0) = 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (v 0 + s * L v 0) * a1 - (v 1 + s * L v 1) * a0
    exact (mul_eq_zero.1 this).resolve_right h'.ne'
  have hγ : γ = 0 := by simpa [hα, hβ] using a2
  rw [hxe, hα, hβ, hγ]
  simp

omit [FiniteDimensional ℝ E] in
/-- The shift of space that is the shift of the coupons near them and vanishes outside the open
column. -/
theorem exists_bodyShift :
    ∃ D : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ D ∧
        (∀ q, q ∉ openColumn 1 a b → D q = 0) ∧
      ∀ q ∈ m.body, D q = m.bodyDisp q ∧ fderiv ℝ D q = fderiv ℝ m.bodyDisp q := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between m.isCompact_body isOpen_openColumn
    m.body_subset
  obtain ⟨ψ, h0, h1, -⟩ :=
      exists_contMDiffMap_zero_one_of_isClosed (I := 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3)))) (n := ⊤)
    isOpen_openColumn.isClosed_compl hL.isClosed
    (disjoint_compl_left_iff_subset.2 hLU)
  refine ⟨fun q => ψ q • m.bodyDisp q,
      (contMDiff_iff_contDiff.1 ψ.contMDiff).smul m.smooth_bodyDisp,
    fun q hq => by simp [h0 hq], fun q hq => ?_⟩
  have he : (fun p => ψ p • m.bodyDisp p) =ᶠ[𝓝 q] m.bodyDisp :=
    (mem_interior_iff_mem_nhds.1 (hKL hq) |> Filter.eventually_of_mem <| fun p hp => by
      simp [h1 hp])
  exact ⟨he.eq_of_nhds, he.fderiv_eq⟩

omit [FiniteDimensional ℝ E] in
/-- Along a piece its coordinate grows with speed one. -/
theorem param_deriv_path (i : Fin m.count) {u : ℝ} (hu : u ∈ Icc (m.lo i) (m.hi i)) :
    m.param i (deriv (m.path i) u) = 1 :=
  (uniqueDiffOn_Icc (m.lo_lt_hi i) u hu).eq_deriv _
    ((m.param i).hasFDerivAt.comp_hasDerivAt u
      ((m.smooth_path i).differentiable (by simp) u).hasDerivAt).hasDerivWithinAt
    ((hasDerivAt_id u).hasDerivWithinAt.congr (fun t ht => m.param_path i t ht)
        (m.param_path i u hu))

omit m in
/-- The square is connected. -/
theorem isPreconnected_square : IsPreconnected (Icc (0 : ℝ × ℝ) 1) := by
  rw [← Prod.mk_zero_zero, ← Prod.mk_one_one, ← Icc_prod_Icc]
  exact isPreconnected_Icc.prod isPreconnected_Icc

include m in
/-- A coupon of the graph with one point in the column lies in it. -/
theorem image_coupon_mem [T2Space M] (hφ : IsPositiveEmbedding o φ) (c : Fin T.1.numCoupons)
    {p : ℝ × ℝ} (hpI : p ∈ Icc (0 : ℝ × ℝ) 1) (hp : T.1.coupon c p ∈ φ '' columnBox a b)
    {p' : ℝ × ℝ} (hp' : p' ∈ Icc (0 : ℝ × ℝ) 1) : T.1.coupon c p' ∈ φ '' columnBox a b := by
  by_contra hne
  have hin : ∀ r ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c r ∈ φ '' columnBox a b →
      T.1.coupon c r ∈ φ '' openColumn 1 a b := by
    rintro r hr ⟨q, hq, hqr⟩
    exact hqr ▸ mem_image_of_mem φ
      (m.body_subset (m.covers_coupons ⟨mem_iUnion.2 ⟨c, r, hr, hqr.symm⟩, hq⟩))
  obtain ⟨x, -, hx1, hx2⟩ :=
    isPreconnected_square.image _ (T.1.smooth_coupon c).continuous.continuousOn _ _
      (hφ.1.isOpenMap _ isOpen_openColumn)
      ((isCompact_columnBox a b).image hφ.1.continuous).isClosed.isOpen_compl
      (fun y ⟨r, hr, hry⟩ => by
        by_cases hy : y ∈ φ '' columnBox a b
        · exact Or.inl (hry ▸ hin r hr (hry ▸ hy))
        · exact Or.inr hy)
      ⟨_, mem_image_of_mem _ hpI, hin p hpI hp⟩ ⟨_, mem_image_of_mem _ hp', hne⟩
  exact hx2 (image_mono openColumn_subset_columnBox hx1)

include m in
/-- A coupon of the picture with one point in the column lies in it. -/
theorem coupon_mem [T2Space M] (hφ : IsPositiveEmbedding o φ)
    {c : (Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) × Canon.CouponLabel κ Coupon}
    (hc : c ∈ (spacePicture φ T).coupons) {p : Icc (0 : ℝ × ℝ) 1} (hp : c.1 p ∈ columnBox a b)
    (r : Icc (0 : ℝ × ℝ) 1) : c.1 r ∈ columnBox a b := by
  obtain ⟨k, hk⟩ := hc
  have he : ∀ x : Icc (0 : ℝ × ℝ) 1, T.1.coupon k x = φ (c.1 x) := fun x =>
    congrFun (congrArg Prod.fst hk) x
  obtain ⟨q, hq, hqe⟩ := m.image_coupon_mem hφ k p.2 (he p ▸ mem_image_of_mem φ hp) r.2
  rw [he] at hqe
  exact hφ.1.injective hqe ▸ hq

omit m [FiniteDimensional ℝ E] in
/-- The points of the flattened slab are the points of the picture in the column. -/
theorem ribbonSet_slabPicture :
    (slabPicture φ T a b).ribbonSet = (spacePicture φ T).ribbonSet ∩ columnBox a b := by
  show (fun d => d.framed.proj) '' (flattenPoint '' ((spacePicture φ T).restrict _).ribbons) = _
  rw [image_image]
  exact Canon.Skein.RibbonTangle.restrict_ribbonSet _

/-- **Moving along pieces.** The graph is moved inside the column to one whose slab consists of the
displaced pieces and coupons, framed to the left, with the colours of the graph and the directions
turned by the derivatives of the displacements. -/
theorem exists_isMovedIn [T2Space M] (hφ : IsPositiveEmbedding o φ) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon I M, IsMovedIn φ (columnBox a b) T T' ∧
      (slabPicture φ T' a b).ribbonSet =
        ⋃ i, (fun u => m.path i u + m.disp i u) '' Icc (m.lo i) (m.hi i) ∧
      (slabPicture φ T' a b).coupons =
        (fun c => ((fun q => q + m.bodyDisp q) ∘ c.1, c.2)) '' (slabPicture φ T a b).coupons ∧
      ∀ d' ∈ (slabPicture φ T' a b).ribbons, IsFramedLeft d' ∧
        ∃ d ∈ (slabPicture φ T a b).ribbons, d'.colour = d.colour ∧
          ∀ i, ∀ u ∈ Icc (m.lo i) (m.hi i), d'.framed.proj = m.path i u + m.disp i u →
            d.framed.proj = m.path i u ∧ (d'.direction.2 : EuclideanSpace ℝ (Fin 3)) = (show
                (EuclideanSpace ℝ (Fin 3)) from d.direction.2) +
              m.param i d.direction.2 • deriv (m.disp i) u := by
  obtain ⟨D, hD, hD0, hDi, hDd⟩ := m.exists_strandShift
  obtain ⟨Dc, hDc, hDc0, hDcb⟩ := m.exists_bodyShift
  have hout : ∀ (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      (∀ q, q ∉ openColumn 1 a b → f q = 0) → ∀ q ∉ columnBox a b,
      fderiv ℝ f q = 0 := fun f hf q hq => by
    have : f =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [(isCompact_columnBox a b).isClosed.isOpen_compl.mem_nhds hq] with p hp
      exact hf p fun h => hp (openColumn_subset_columnBox h)
    rw [this.fderiv_eq, fderiv_fun_const]
    rfl
  have hbox : ∀ q, q ∈ strandSet φ T → q ∈ columnBox a b →
      ∃ i u, u ∈ Icc (m.lo i) (m.hi i) ∧ m.path i u = q := fun q hq hb => by
    have hmem : q ∈ (slabPicture φ T a b).ribbonSet :=
      (ribbonSet_slabPicture (φ := φ) (T := T) (a := a) (b := b)).symm ▸
          ⟨strandSet_eq_ribbonSet hφ T ▸ hq, hb⟩
    rw [m.covers] at hmem
    obtain ⟨i, u, hu, h⟩ := mem_iUnion.1 hmem
    exact ⟨i, u, hu, h⟩
  have hstrand : ∀ q ∈ strandSet φ T,
      (q ∉ openColumn 1 a b ∧ D q = 0) ∨ q ∈ openColumn 1 a b ∧ q + D q ∈ openColumn 1 a b :=
    fun q hq => by
      by_cases hU : q ∈ openColumn 1 a b
      · obtain ⟨i, u, hu, rfl⟩ := hbox q hq (openColumn_subset_columnBox hU)
        exact Or.inr ⟨hU, by rw [(hDi i u hu).1]; exact m.target_mem i u hu hU⟩
      · exact Or.inl ⟨hU, hD0 q hU⟩
  have hcoupon : ∀ q ∈ couponSet φ T,
      (q ∉ openColumn 1 a b ∧ Dc q = 0) ∨ q ∈ openColumn 1 a b ∧ q + Dc q ∈ openColumn 1 a b :=
    fun q hq => by
      by_cases hU : q ∈ openColumn 1 a b
      · have hb := m.covers_coupons ⟨hq, openColumn_subset_columnBox hU⟩
        exact Or.inr ⟨hU, by rw [(hDcb q hb).1]; exact m.body_target q hb⟩
      · exact Or.inl ⟨hU, hDc0 q hU⟩
  have hmove : ∀ (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) q s, s ∈ Icc (0 : ℝ) 1 →
      ((q ∉ openColumn 1 a b ∧ f q = 0) ∨ q ∈ openColumn 1 a b ∧ q + f q ∈ openColumn 1 a b) →
      (q ∉ openColumn 1 a b ∧ q + s • f q = q) ∨
        q ∈ openColumn 1 a b ∧ q + s • f q ∈ openColumn 1 a b := fun f q s hs h => by
    rcases h with ⟨h, h0⟩ | ⟨h, h1⟩
    exacts [Or.inl ⟨h, by simp [h0]⟩, Or.inr ⟨h, convex_openColumn.add_smul_mem h h1 hs⟩]
  have hsm : ∀ f : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => p.2 + p.1 • f p.2 := fun f hf =>
    contDiff_snd.add (contDiff_fst.smul (hf.comp contDiff_snd))
  have hfd : ∀ f : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ f → ∀
      (s : ℝ) q,
      fderiv ℝ (fun p => p + s • f p) q = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))
          + s • fderiv ℝ f q :=
    fun f hf s q =>
      ((hasFDerivAt_id q).add ((hf.differentiable (by simp) q).hasFDerivAt.const_smul s)).fderiv
  have hport : ∀ c (p : (T.1.label c).Port) q,
      φ q = T.1.coupon c ((T.1.label c).portPoint p) → q ∈ strandSet φ T := fun c p q hq => by
    rcases hib : T.1.endpoint.symm (Sum.inl ⟨c, p⟩) with ⟨i, e⟩
    obtain ⟨-, -, he, -⟩ := T.1.attached i e c p
      (by rw [← hib, Equiv.apply_symm_apply])
    refine mem_iUnion.2 ⟨Sum.inr i, ((e : ℕ) : ℝ), ?_, he.trans hq.symm⟩
    show ((e : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1
    fin_cases e <;> simp
  let S : SpaceMove φ T :=
    { strandFamily := fun s q => q + s • D q
      couponFamily := fun s q => q + s • Dc q
      supp := columnBox a b
      isCompact_supp := isCompact_columnBox a b
      smooth_strandFamily := hsm D hD
      smooth_couponFamily := hsm Dc hDc
      strandFamily_zero := fun q => by simp
      couponFamily_zero := fun q => by simp
      strandFamily_of_notMem := fun s q hq => by
        simp [hD0 q fun h => hq (openColumn_subset_columnBox h)]
      couponFamily_of_notMem := fun s q hq => by
        simp [hDc0 q fun h => hq (openColumn_subset_columnBox h)]
      immersed_strand := fun s hs q hq => by
        rw [hfd D hD]
        by_cases hb : q ∈ columnBox a b
        · have hmem : q ∈ (slabPicture φ T a b).ribbonSet :=
            (ribbonSet_slabPicture (φ := φ) (T := T) (a := a) (b := b)).symm ▸
                ⟨strandSet_eq_ribbonSet hφ T ▸ hq, hb⟩
          obtain ⟨d, hd, rfl⟩ := hmem
          exact injective_id_add_smul (hDd d hd).1 (m.framed_left d hd).2 ((hDd d hd).2 s hs)
        · rw [hout D hD0 q hb]
          intro x y h
          simpa using h
      immersed_coupon := fun s hs q hq => by
        rw [hfd Dc hDc, injective_iff_map_eq_zero]
        intro x hx
        by_cases hb : q ∈ columnBox a b
        · have hbody := m.covers_coupons ⟨hq, hb⟩
          rw [(hDcb q hbody).2, m.bodyDisp_fderiv q hbody] at hx
          have h0 := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 0) hx
          have h1 := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 1) hx
          have h2 := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 2) hx
          simp at h0 h1 h2
          have hw : 0 < 1 + s * m.widen := by exact one_add_mul_pos hs m.neg_one_lt_widen
          have hh : 0 < 1 + s * m.heighten := by exact one_add_mul_pos hs m.neg_one_lt_heighten
          have e0 : x 0 = 0 := (mul_eq_zero.1
            (show (1 + s * m.widen) * x 0 = 0 by linear_combination h0)).resolve_left hw.ne'
          have e1 : x 1 = 0 := (mul_eq_zero.1
            (show (1 + s * m.heighten) * x 1 = 0 by linear_combination h1)).resolve_left hh.ne'
          ext k
          fin_cases k
          exacts [e0, e1, h2]
        · simpa [hout Dc hDc0 q hb] using hx
      injOn_strand := fun s hs q hq q' hq' h => by
        change q + s • D q = q' + s • D q' at h
        rcases hmove D q s hs (hstrand q hq) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
          rcases hmove D q' s hs (hstrand q' hq') with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
        · rwa [h1', h2'] at h
        · rw [h1'] at h; exact absurd (h ▸ h2') h1
        · rw [h2'] at h; exact absurd (h ▸ h1') h2
        · obtain ⟨i, u, hu, rfl⟩ := hbox q hq (openColumn_subset_columnBox h1)
          obtain ⟨j, v, hv, rfl⟩ := hbox q' hq' (openColumn_subset_columnBox h2)
          rw [(hDi i u hu).1, (hDi j v hv).1] at h
          exact m.injective s hs i j u hu v hv h
      injOn_coupon := fun s hs q hq q' hq' h => by
        change q + s • Dc q = q' + s • Dc q' at h
        rcases hmove Dc q s hs (hcoupon q hq) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
          rcases hmove Dc q' s hs (hcoupon q' hq') with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
        · rwa [h1', h2'] at h
        · rw [h1'] at h; exact absurd (h ▸ h2') h1
        · rw [h2'] at h; exact absurd (h ▸ h1') h2
        · have hb := m.covers_coupons ⟨hq, openColumn_subset_columnBox h1⟩
          have hb' := m.covers_coupons ⟨hq', openColumn_subset_columnBox h2⟩
          rw [(hDcb q hb).1, (hDcb q' hb').1] at h
          exact m.injOn_body s hs hb hb' h
      eq_of_eq := fun s hs q hq q' hq' h => by
        change q + s • D q = q' + s • Dc q' at h
        rcases hmove D q s hs (hstrand q hq) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
          rcases hmove Dc q' s hs (hcoupon q' hq') with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
        · rwa [h1', h2'] at h
        · rw [h1'] at h; exact absurd (h ▸ h2') h1
        · rw [h2'] at h; exact absurd (h ▸ h1') h2
        · obtain ⟨i, u, hu, rfl⟩ := hbox q hq (openColumn_subset_columnBox h1)
          have hb := m.covers_coupons ⟨hq', openColumn_subset_columnBox h2⟩
          rw [(hDi i u hu).1, (hDcb q' hb).1] at h
          exact m.apart s hs i u hu q' hb h
      agree := fun s hs q c p hq => by
        by_cases hb : q ∈ columnBox a b
        · have hbody : q ∈ m.body := m.covers_coupons ⟨mem_iUnion.2 ⟨c, _,
            (T.1.label c).portPoint_mem p, hq.symm⟩, hb⟩
          obtain ⟨hdisp, hflat⟩ := m.port_disp c p q hq hb
          obtain ⟨i, u, hu, rfl⟩ := hbox q (hport c p q hq) hb
          obtain ⟨e, he⟩ := hdisp i u hu rfl
          have hne : m.body.Nonempty := ⟨_, hbody⟩
          have hz : fderiv ℝ D (m.path i u)
              (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 := by
            have hmem : m.path i u ∈ (slabPicture φ T a b).ribbonSet :=
              m.covers ▸ mem_iUnion.2 ⟨i, u, hu, rfl⟩
            obtain ⟨d, hd, hd'⟩ := hmem
            exact hd' ▸ (hDd d hd).1
          have hy : fderiv ℝ D (m.path i u) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :
              EuclideanSpace ℝ (Fin 3)) = m.heighten • (EuclideanSpace.single (1 : Fin 3)
              (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
            have h := (hDi i u hu).2.1
            rw [m.param_deriv_path i hu, one_smul, he] at h
            have hp : m.param i (deriv (m.path i) u) = 1 := m.param_deriv_path i hu
            rw [m.port_param hne i] at hp
            rw [← h]
            have hx : deriv (m.path i) u =
                deriv (m.path i) u 0 • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ
                    (Fin 3)) + (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ
                    (Fin 3)) + deriv (m.path i) u 2 • (EuclideanSpace.single (2 : Fin 3)
                    (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
              ext k
              fin_cases k <;> simp
              simpa using hp
            conv_rhs => rw [hx]
            simp [(hDi i u hu).2.2 hne, hz]
          refine ⟨by show m.path i u + _ = m.path i u + _; rw [(hDi i u hu).1, (hDcb _ hbody).1, e],
            fun w hw => ?_⟩
          rw [hfd D hD, hfd Dc hDc, (hDcb _ hbody).2, m.bodyDisp_fderiv _ hbody]
          rcases hw with hw | hw
          · obtain ⟨h0, h2⟩ := (hflat w).1 hw
            have hwe : w = w 1 • (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :
                EuclideanSpace ℝ (Fin 3)) := by
              ext k
              fin_cases k <;> simp [h0, h2]
            refine ⟨1, one_pos, ?_⟩
            rw [hwe, map_smul, map_smul, one_smul]
            simp [hy]
          · obtain ⟨h1, h2⟩ := (hflat w).2 hw
            have hwe : w = w 0 • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :
                EuclideanSpace ℝ (Fin 3)) := by
              ext k
              fin_cases k <;> simp [h1, h2]
            have hw0 : 0 < 1 + s * m.widen := by exact one_add_mul_pos hs m.neg_one_lt_widen
            refine ⟨(1 + s * m.widen)⁻¹, inv_pos.2 hw0, ?_⟩
            rw [hwe, map_smul, map_smul]
            simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
              (hDi i u hu).2.2 hne, smul_zero, add_zero]
            ext k
            fin_cases k <;> simp
            field_simp
        · have hU : q ∉ openColumn 1 a b := fun h => hb (openColumn_subset_columnBox h)
          refine ⟨by show q + _ = q + _; rw [hD0 q hU, hDc0 q hU], fun w _ => ⟨1, one_pos, ?_⟩⟩
          rw [hfd D hD, hfd Dc hDc, hout D hD0 q hb, hout Dc hDc0 q hb, one_smul] }
  obtain ⟨T', hiso, hspace, hgraph⟩ := S.exists_isIsotopic hφ
  have hfix : ∀ q, q ∈ strandSet φ T → (q + D q ∈ columnBox a b ↔ q ∈ columnBox a b) :=
    fun q hq => by
      rcases hstrand q hq with ⟨-, h0⟩ | ⟨h, h'⟩
      · rw [h0, add_zero]
      · simp [openColumn_subset_columnBox h, openColumn_subset_columnBox h']
  have hfixc : ∀ q, q ∈ couponSet φ T → (q + Dc q ∈ columnBox a b ↔ q ∈ columnBox a b) :=
    fun q hq => by
      rcases hcoupon q hq with ⟨-, h0⟩ | ⟨h, h'⟩
      · rw [h0, add_zero]
      · simp [openColumn_subset_columnBox h, openColumn_subset_columnBox h']
  have hmem : ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj ∈ strandSet φ T := fun d hd =>
    strandSet_eq_ribbonSet hφ T ▸ ⟨d, hd, rfl⟩
  have hrib : ∀ d' : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3)), d' ∈
      (slabPicture φ T' a b).ribbons ↔
      ∃ d ∈ (spacePicture φ T).ribbons, d.framed.proj ∈ columnBox a b ∧
        flattenPoint (movePoint (S.strandFamily 1) d) = d' := by
    intro d'
    show d' ∈ flattenPoint '' ((spacePicture φ T').restrict (columnBox a b)).ribbons ↔ _
    rw [hspace]
    constructor
    · rintro ⟨_, ⟨⟨d, hd, rfl⟩, hb⟩, rfl⟩
      refine ⟨d, hd, (hfix _ (hmem d hd)).1 ?_, rfl⟩
      change d.framed.proj + (1 : ℝ) • D d.framed.proj ∈ _ at hb
      rwa [one_smul] at hb
    · rintro ⟨d, hd, hb, rfl⟩
      refine ⟨_, ⟨⟨d, hd, rfl⟩, ?_⟩, rfl⟩
      show d.framed.proj + (1 : ℝ) • D d.framed.proj ∈ _
      rw [one_smul]
      exact (hfix _ (hmem d hd)).2 hb
  refine ⟨T', ⟨hiso, ?_⟩, ?_, ?_, fun d' hd' => ?_⟩
  · rw [hgraph]
    have hkeep : ∀ x : M, x ∉ φ '' columnBox a b →
        extendById φ (S.strandFamily 1) x = x ∧ extendById φ (S.couponFamily 1) x = x := fun x hx =>
      ⟨extendById_of_notMem hφ.1 S.strandFamily_of_notMem hx,
        extendById_of_notMem hφ.1 S.couponFamily_of_notMem hx⟩
    have htan : ∀ b₀ : TangentBundle I M, b₀.proj ∉ φ '' columnBox a b →
        tangentMap I I (extendById φ (S.strandFamily 1)) b₀ = b₀ := fun b₀ hb₀ =>
      tangentMap_extendById_of_notMem hφ.1 (isCompact_columnBox a b) S.strandFamily_of_notMem hb₀
    have hR : ∀ d ∈ (RibbonPicture.ofGraph T.1).ribbons,
        extendById φ (S.strandFamily 1) d.framed.proj ∉ φ '' columnBox a b →
          d.framed.proj ∉ φ '' columnBox a b := by
      intro d hd h hin
      obtain ⟨q, hq, hqd⟩ := hin
      obtain ⟨e, t, ht, r, -, rfl⟩ := hd
      refine h ⟨q + D q, (hfix q (mem_iUnion.2 ⟨e, t, ht, hqd.symm⟩)).2 hq, ?_⟩
      rw [← hqd, Canon.extendById_apply hφ.1.injective]
      show φ (q + D q) = φ (q + (1 : ℝ) • D q)
      rw [one_smul]
    refine Prod.ext (Set.ext fun d' => ⟨?_, ?_⟩) (Set.ext fun c' => ⟨?_, ?_⟩)
    · rintro ⟨⟨d, hd, rfl⟩, hout'⟩
      have hne : d.framed.proj ∉ φ '' columnBox a b := hR d hd hout'
      have hdir : d.direction.proj = d.framed.proj := RibbonPicture.direction_proj T.1 d hd
      refine (congrArg (· ∈ ((RibbonPicture.ofGraph T.1).restrict (φ '' columnBox a b)ᶜ).ribbons)
        ?_).mpr (show d ∈ _ from ⟨hd, hne⟩)
      exact Prod.ext (htan _ hne) (Prod.ext (htan _ (hdir ▸ hne)) rfl)
    · rintro ⟨hd, hne⟩
      have hdir : d'.direction.proj = d'.framed.proj := RibbonPicture.direction_proj T.1 d' hd
      refine ⟨⟨d', hd, Prod.ext (htan _ hne) (Prod.ext (htan _ (hdir ▸ hne)) rfl)⟩, hne⟩
    · rintro ⟨⟨_, ⟨c, rfl⟩, rfl⟩, p, hp⟩
      have hne : ∀ r : Icc (0 : ℝ × ℝ) 1, T.1.coupon c r ∉ φ '' columnBox a b := by
        intro r hr
        obtain ⟨q, hq, hqe⟩ := m.image_coupon_mem hφ c r.2 hr p.2
        refine hp ⟨q + Dc q, (hfixc q (mem_iUnion.2 ⟨c, p, p.2, hqe.symm⟩)).2 hq, ?_⟩
        show _ = extendById φ (S.couponFamily 1) (T.1.coupon c p)
        rw [← hqe, Canon.extendById_apply hφ.1.injective]
        show φ (q + Dc q) = φ (q + (1 : ℝ) • Dc q)
        rw [one_smul]
      refine ⟨⟨c, ?_⟩, p, ?_⟩
      · exact Prod.ext (funext fun r => ((hkeep _ (hne r)).2).symm) rfl
      · show extendById φ (S.couponFamily 1) (T.1.coupon c p) ∈ _
        rw [(hkeep _ (hne p)).2]
        exact hne p
    · rintro ⟨⟨c, rfl⟩, p, hp⟩
      have hne : ∀ r : Icc (0 : ℝ × ℝ) 1, T.1.coupon c r ∉ φ '' columnBox a b := fun r hr =>
        hp (m.image_coupon_mem hφ c r.2 hr p.2)
      refine ⟨⟨_, ⟨c, rfl⟩, Prod.ext (funext fun r => (hkeep _ (hne r)).2) rfl⟩, p, hne p⟩
  · refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨d', hd', rfl⟩
      obtain ⟨d, hd, hb, rfl⟩ := (hrib d').1 hd'
      obtain ⟨i, u, hu, he⟩ := hbox _ (hmem d hd) hb
      refine mem_iUnion.2 ⟨i, u, hu, ?_⟩
      show _ = d.framed.proj + (1 : ℝ) • D d.framed.proj
      rw [← he, one_smul, (hDi i u hu).1]
    · intro hz
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hz
      have hslab : m.path i u ∈ (slabPicture φ T a b).ribbonSet :=
        m.covers ▸ mem_iUnion.2 ⟨i, u, hu, rfl⟩
      obtain ⟨d₀, ⟨d, ⟨hd, hb⟩, rfl⟩, he⟩ := hslab
      refine ⟨_, (hrib _).2 ⟨d, hd, hb, rfl⟩, ?_⟩
      show d.framed.proj + (1 : ℝ) • D d.framed.proj = _
      change d.framed.proj = _ at he
      rw [he, one_smul, (hDi i u hu).1]
  · show ((spacePicture φ T').restrict (columnBox a b)).coupons =
      _ '' ((spacePicture φ T).restrict (columnBox a b)).coupons
    rw [hspace]
    have key : ∀ c ∈ (spacePicture φ T).coupons, ∀ p,
        c.1 p ∈ couponSet φ T ∧ (c.1 p ∈ columnBox a b → ∀ r, c.1 r ∈ columnBox a b →
          Dc (c.1 r) = m.bodyDisp (c.1 r)) := by
      rintro c ⟨k, hk⟩ p
      have hmemc : ∀ r, c.1 r ∈ couponSet φ T := fun r =>
        mem_iUnion.2 ⟨k, r, r.2, congrFun (congrArg Prod.fst hk) r⟩
      exact ⟨hmemc p, fun _ r hr => (hDcb _ (m.covers_coupons ⟨hmemc r, hr⟩)).1⟩
    have heq : ∀ c ∈ (spacePicture φ T).coupons, ∀ p, c.1 p ∈ columnBox a b →
        (fun q => q + m.bodyDisp q) ∘ c.1 = S.couponFamily 1 ∘ c.1 := fun c hc p hp => by
      funext r
      show _ = c.1 r + (1 : ℝ) • Dc (c.1 r)
      rw [one_smul, (key c hc p).2 hp r (m.coupon_mem hφ hc hp r)]
      rfl
    refine Set.ext fun c' => ⟨?_, ?_⟩
    · rintro ⟨⟨c, hc, rfl⟩, p, hp⟩
      change c.1 p + (1 : ℝ) • Dc (c.1 p) ∈ _ at hp
      rw [one_smul, hfixc _ (key c hc p).1] at hp
      exact ⟨c, ⟨hc, p, hp⟩, Prod.ext (heq c hc p hp) rfl⟩
    · rintro ⟨c, ⟨hc, p, hp⟩, rfl⟩
      refine ⟨⟨c, hc, Prod.ext (heq c hc p hp).symm rfl⟩, p, ?_⟩
      show c.1 p + m.bodyDisp (c.1 p) ∈ _
      rw [← (key c hc p).2 hp p hp, hfixc _ (key c hc p).1]
      exact hp
  · obtain ⟨d, hd, hb, rfl⟩ := (hrib d').1 hd'
    have hdS : flattenPoint d ∈ (slabPicture φ T a b).ribbons := mem_image_of_mem _ ⟨hd, hb⟩
    have hdir : d.direction.proj = d.framed.proj :=
      hφ.1.injective (RibbonPicture.direction_proj T.1 (mapPoint φ d) hd)
    have happly : ∀ w : (EuclideanSpace ℝ (Fin 3)), (mfderiv (𝓡 3) (𝓡 3)
        (S.strandFamily 1) d.framed.proj w : EuclideanSpace ℝ (Fin 3)) =
        w + fderiv ℝ D d.framed.proj w := fun w => by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun p => p + (1 : ℝ) • D p) _ w = _
      rw [hfd D hD]
      simp
    have hdirv : ((movePoint (S.strandFamily 1) d).direction.2 : EuclideanSpace ℝ (Fin 3)) =
        (show (EuclideanSpace ℝ (Fin 3)) from d.direction.2)
        + fderiv ℝ D d.framed.proj d.direction.2 := by
      show (mfderiv (𝓡 3) (𝓡 3) (S.strandFamily 1) d.direction.proj d.direction.2 :
          EuclideanSpace ℝ (Fin 3)) = _
      rw [hdir]
      exact happly _
    refine ⟨isFramedLeft_flattenPoint.2 ?_, flattenPoint d, hdS, rfl, fun i u hu he => ?_⟩
    · obtain ⟨hz, hpos⟩ := hDd _ hdS
      have key : ∀ v w : (EuclideanSpace ℝ (Fin 3)), 0 < (v + (1 : ℝ) • fderiv ℝ D d.framed.proj v)
          0 *
            (!₂[w 0, w 1, 0] + (1 : ℝ) • fderiv ℝ D d.framed.proj !₂[w 0, w 1, 0]) 1 -
          (v + (1 : ℝ) • fderiv ℝ D d.framed.proj v) 1 *
            (!₂[w 0, w 1, 0] + (1 : ℝ) • fderiv ℝ D d.framed.proj !₂[w 0, w 1, 0]) 0 →
          0 < (v + fderiv ℝ D d.framed.proj v) 0 * (w + fderiv ℝ D d.framed.proj w) 1 -
            (v + fderiv ℝ D d.framed.proj v) 1 * (w + fderiv ℝ D d.framed.proj w) 0 := by
        intro v w h
        have hw : w = !₂[w 0, w 1, 0]
            + w 2 • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
          ext k
          fin_cases k <;> simp
        have hL : fderiv ℝ D d.framed.proj w = fderiv ℝ D d.framed.proj !₂[w 0, w 1, 0] := by
          conv_lhs => rw [hw]
          rw [map_add, map_smul, show fderiv ℝ D d.framed.proj (EuclideanSpace.single (2 : Fin 3)
              (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 from hz, smul_zero, add_zero]
        rw [hL]
        simpa using h
      have hfr : ((movePoint (S.strandFamily 1) d).framed.2 : EuclideanSpace ℝ (Fin 3)) =
          (show (EuclideanSpace ℝ (Fin 3)) from d.framed.2) + fderiv ℝ D d.framed.proj d.framed.2 :=
          happly _
      show 0 < (show (EuclideanSpace ℝ (Fin 3)) from (movePoint
          (S.strandFamily 1) d).direction.2) 0 *
          (show (EuclideanSpace ℝ (Fin 3)) from (movePoint (S.strandFamily 1) d).framed.2) 1 -
        (show (EuclideanSpace ℝ (Fin 3)) from (movePoint (S.strandFamily 1) d).direction.2) 1 *
          (show (EuclideanSpace ℝ (Fin 3)) from (movePoint (S.strandFamily 1) d).framed.2) 0
      rw [show (show (EuclideanSpace ℝ (Fin 3)) from (movePoint
          (S.strandFamily 1) d).direction.2) = _ from hdirv,
        show (show (EuclideanSpace ℝ (Fin 3)) from (movePoint
            (S.strandFamily 1) d).framed.2) = _ from hfr]
      exact key _ _ (hpos 1 ⟨zero_le_one, le_rfl⟩)
    · change d.framed.proj + (1 : ℝ) • D d.framed.proj = _ at he
      obtain ⟨j, v, hv, hj⟩ := hbox _ (hmem d hd) hb
      have hpu : d.framed.proj = m.path i u := by
        rw [← hj, (hDi j v hv).1] at he
        rw [← hj]
        exact m.injective 1 ⟨zero_le_one, le_rfl⟩ j i v hv u hu (by simpa using he)
      refine ⟨hpu, ?_⟩
      show ((movePoint (S.strandFamily 1) d).direction.2 : EuclideanSpace ℝ (Fin 3)) = _
      obtain ⟨r, hr⟩ := m.tangent _ hdS i u hu hpu
      have key : ∀ v : (EuclideanSpace ℝ (Fin 3)), v = r • deriv (m.path i) u →
          v + fderiv ℝ D (m.path i u) v = v + m.param i v • deriv (m.disp i) u := by
        rintro v rfl
        rw [map_smul, map_smul, (hDi i u hu).2.1, smul_assoc]
      refine hdirv.trans ?_
      rw [hpu]
      exact key _ hr

end PieceMove

end RibbonSkein.OtherBridge

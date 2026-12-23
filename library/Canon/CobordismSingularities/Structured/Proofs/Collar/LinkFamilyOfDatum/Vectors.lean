import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum.Fibre
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum.Points
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeWalls

/-!
# The vectors of representatives of the links of a datum move continuously

Near a point of a link the vectors along the links are the images of a fixed space under a
continuous family of linear maps, and the components in a moving frame of the images that the
bundle of links gives them depend continuously on point and frame, forming linear isomorphisms.
So the vectors that a representative takes to its frame depend continuously on these, and near
every representative the nearby points have nearby ones.

## Main results

* `CobordismSingularities.Collar.continuous_vec_ofShape`: the vectors move continuously.
-/

open Bundle Set Filter HigherBord Canon.Bordism
open CobordismSingularities.Structured.Excision
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} (X : StructuredSingularityDatum n k) {I : Fin k} {j : Fin ((I : ℕ) + 1)}

/-- A vector of a fibre with any components in the box is the combination of the vectors of a
representative over its point whose value is the combination of the frame. -/
theorem exists_frameComb_eq {f : (ofShape X.toStructuredShape).Frame I.succ} {e : ℕ → ℝ}
    {r : StratumRep (ofShape X.toStructuredShape) (j.castLE (Nat.succ_le_succ I.isLt.le))}
    (hr : (e, r) ∈ (ofShape X.toStructuredShape).link I f j) {u : ℕ → ℝ} (b : ℝ)
    (w : EuclideanSpace ℝ (Fin (n - ((I : ℕ) + 1))))
    (hu : (OrthonormalFrameB.proj f, (e, u)) ∈ X.toStructuredShape.linkVectors I j) :
    ∃ a : Fin (n - (j : ℕ)) → ℝ,
      frameComb (j : ℕ) r.vec a = (u, linkDirection n I b w) ∧
        (((e, u), (b, (⟨(OrthonormalFrameB.proj f), (OrthonormalFrameB.basis f).repr.symm w⟩ :
            (X.bundle I.succ).Total))),
          (⟨(labelOf X.toStructuredShape r).proj,
            ∑ q, a q • (labelOf X.toStructuredShape r).basis q⟩ :
              (X.bundle (j.castLE (Nat.succ_le_succ I.isLt.le))).Total)) ∈ X.link I j := by
  have hin : (I : ℕ) < n := I.isLt.trans_le X.length_le
  have hf := X.isLink I f
  obtain ⟨zE, hE, hzE⟩ := hu
  obtain ⟨hp, he⟩ := Prod.mk.inj hzE
  obtain ⟨R, hR, hU⟩ := exists_span_of_mem_link hf hin hE hp
    (U := (u, linkDirection n I b w)) (congrArg Prod.snd he)
    fun d hd ↦ linkDirection_of_lt _ b w hd
  rw [show zE.1.1.1 = e from congrArg Prod.fst he] at hR
  obtain ⟨g, rfl⟩ := exists_smul_fibreLink hf hr hR
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (span_range_padSMul_le g r.vec hU)
  have hsum : frameComb (j : ℕ) r.vec (fun q ↦ c (q.castLE (Nat.sub_le _ _))) =
      (u, linkDirection n I b w) := by
    rw [← hc]
    exact Fintype.sum_of_injective (Fin.castLE (Nat.sub_le n (j : ℕ))) (Fin.castLE_injective _)
      _ _ (fun d hd ↦ by
        rw [show r.vec d = 0 from hr.1 d (le_of_not_gt fun hlt ↦ hd ⟨⟨d, hlt⟩, rfl⟩),
          smul_zero]) fun _ ↦ rfl
  refine ⟨_, hsum, ?_⟩
  obtain ⟨b', w', hd, hlink⟩ := hr.2.2 fun q ↦ c (q.castLE (Nat.sub_le _ _))
  obtain ⟨rfl, rfl⟩ := linkDirection_inj hin
    ((congrArg Prod.snd hsum).symm.trans hd)
  rw [show u = _ from (congrArg Prod.fst hsum).symm]
  exact hlink

/-- The combinations of the vectors of a representative determine their components. -/
theorem injective_frameComb_of_mem_link {f : (ofShape X.toStructuredShape).Frame I.succ}
    {e : ℕ → ℝ}
    {r : StratumRep (ofShape X.toStructuredShape) (j.castLE (Nat.succ_le_succ I.isLt.le))}
    (hr : (e, r) ∈ (ofShape X.toStructuredShape).link I f j) :
    Function.Injective (frameComb (j : ℕ) r.vec) :=
  ((mem_fibreLink_iff_isRepAt X.isDatumShape (X.isLink I f)).1 hr).injective_frameComb

/-- The points of a link with their frames and those of the representatives over them. -/
def repPoints (X : StructuredSingularityDatum n k) (I : Fin k) (j : Fin ((I : ℕ) + 1)) :
    Set (((ofShape X.toStructuredShape).Frame I.succ × (ℕ → ℝ)) ×
      (ofShape X.toStructuredShape).Frame (j.castLE (Nat.succ_le_succ I.isLt.le))) :=
  {x | ∃ r, (x.1.2, r) ∈ (ofShape X.toStructuredShape).link I x.1.1 j ∧ r.frame = x.2}

open Classical in
/-- The vectors that a representative over a point of a link takes to its frame. -/
def linkVec (X : StructuredSingularityDatum n k) (I : Fin k) (j : Fin ((I : ℕ) + 1))
    (x : ((ofShape X.toStructuredShape).Frame I.succ × (ℕ → ℝ)) ×
      (ofShape X.toStructuredShape).Frame (j.castLE (Nat.succ_le_succ I.isLt.le))) :
    Fin n → Ambient n :=
  if h : x ∈ repPoints X I j then h.choose.vec else 0

/-- A representative has the vectors of its point and frame. -/
theorem vec_eq_linkVec {f : (ofShape X.toStructuredShape).Frame I.succ} {e : ℕ → ℝ}
    {r : StratumRep (ofShape X.toStructuredShape) (j.castLE (Nat.succ_le_succ I.isLt.le))}
    (hr : (e, r) ∈ (ofShape X.toStructuredShape).link I f j) :
    r.vec = linkVec X I j ((f, e), r.frame) := by
  have h : (((f, e), r.frame)) ∈ repPoints X I j := ⟨r, hr, rfl⟩
  rw [linkVec, dif_pos h]
  obtain ⟨ρ, σ, -, hσ⟩ := (X.isLink I f).1 j
  refine IsVecAt.unique (hσ 0).2.2 (isVecAt_of_mem_fibreLink hr) ?_
  exact Eq.subst (motive := fun a ↦ IsVecAt _ _ a _) h.choose_spec.2
    (isVecAt_of_mem_fibreLink h.choose_spec.1)

/-- The vectors move continuously near every point. -/
theorem continuousWithinAt_linkVec {p₀ : ((ofShape X.toStructuredShape).Frame I.succ ×
      (ℕ → ℝ)) × (ofShape X.toStructuredShape).Frame (j.castLE (Nat.succ_le_succ I.isLt.le))}
    (hp₀ : p₀ ∈ repPoints X I j) :
    ContinuousWithinAt (linkVec X I j) (repPoints X I j) p₀ := by
  have hin : (I : ℕ) < n := I.isLt.trans_le X.length_le
  set x₀ := OrthonormalFrameB.proj p₀.1.1
  obtain ⟨U, rr, ε, hsupp, hF⟩ := exists_isFaceFamily X I j x₀
  have hzero : extendZero rr (0 : Fin rr → ℝ) = 0 := funext fun q ↦ by simp [extendZero]
  have hlv₀ : (x₀, (p₀.1.2, (0 : ℕ → ℝ))) ∈ X.toStructuredShape.linkVectors I j :=
    let ⟨r, hr, _⟩ := hp₀
    (exists_link_iff X).1 ⟨r, hr⟩
  obtain ⟨a₀, u₀, ha₀⟩ := hsupp x₀ hF.mem _ hlv₀
  have he₀ : p₀.1.2 = extendZero rr a₀ := congrArg Prod.fst ha₀
  have hL₀ : ((a₀, 0) : (Fin rr → ℝ) × (Fin rr → ℝ)) ∈
      {z : (Fin rr → ℝ) × (Fin rr → ℝ) | (x₀, (extendZero rr z.1, extendZero rr z.2)) ∈
        X.toStructuredShape.linkVectors I j} := by
    show (x₀, (extendZero rr a₀, extendZero rr 0)) ∈ X.toStructuredShape.linkVectors I j
    rw [hzero, ← he₀]
    exact hlv₀
  set T := hF.tangentsAt hF.mem hL₀
  obtain ⟨prj, hprj, -, -⟩ := hF.exists_corner_projection hF.mem hL₀ (I := ∅) (by simp)
  obtain ⟨D, Z, O, -, hD, -, hZ, -, hO, hO₀, -, -, -, -, hsec⟩ :=
    (hF.exists_chart a₀ hL₀).exists_section hF.isOpen hF.mem hL₀ (T := T) (fun _ ↦ Iff.rfl)
      prj hprj
  -- near the point
  let Op : Set (((ofShape X.toStructuredShape).Frame I.succ × (ℕ → ℝ)) ×
      (ofShape X.toStructuredShape).Frame (j.castLE (Nat.succ_le_succ I.isLt.le))) :=
    {p | OrthonormalFrameB.proj p.1.1 ∈ U ∧
      (OrthonormalFrameB.proj p.1.1, takeCoords rr p.1.2) ∈ O}
  have hproj : Continuous fun p : ((ofShape X.toStructuredShape).Frame I.succ × (ℕ → ℝ)) ×
      (ofShape X.toStructuredShape).Frame (j.castLE (Nat.succ_le_succ I.isLt.le)) ↦
        OrthonormalFrameB.proj p.1.1 :=
    OrthonormalFrameB.continuous_proj.comp (continuous_fst.comp continuous_fst)
  have hOp : IsOpen Op := (hF.isOpen.preimage hproj).inter
    (hO.preimage (hproj.prodMk
      ((takeCoords rr).continuous.comp (continuous_snd.comp continuous_fst))))
  have hp₀O : p₀ ∈ Op := ⟨hF.mem, by
    show (x₀, takeCoords rr p₀.1.2) ∈ O
    rw [he₀, takeCoords_extendZero]
    exact hO₀⟩
  refine (continuousWithinAt_inter (hOp.mem_nhds hp₀O)).1 ?_
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousWithinAt ⟨hp₀, hp₀O⟩
  let P := ↥(repPoints X I j ∩ Op)
  choose R hR hRf using fun p : P ↦ p.2.1
  let xp : P → (X.bundle I.succ).Base := fun p ↦ OrthonormalFrameB.proj p.1.1.1
  let ep : P → Fin rr → ℝ := fun p ↦ takeCoords rr p.1.1.2
  have hxp : Continuous xp := hproj.comp continuous_subtype_val
  have hep : Continuous ep := (takeCoords rr).continuous.comp
    ((continuous_snd.comp continuous_fst).comp continuous_subtype_val)
  have hpt : ∀ p : P, p.1.1.2 = extendZero rr (ep p) ∧
      (xp p, (extendZero rr (ep p), extendZero rr 0)) ∈
        X.toStructuredShape.linkVectors I j := fun p ↦ by
    have h := (exists_link_iff X).1 ⟨R p, hR p⟩
    obtain ⟨a, u, hau⟩ := hsupp _ p.2.2.1 _ h
    have he : p.1.1.2 = extendZero rr a := congrArg Prod.fst hau
    have hea : ep p = a := by rw [← takeCoords_extendZero a, ← he]
    refine ⟨hea ▸ he, ?_⟩
    rw [hzero, hea, ← he]
    exact h
  let Λ : P → T →L[ℝ] (Fin rr → ℝ) := fun p ↦ fibreDeriv Z (prj (ep p), xp p)
  have hspec : ∀ p, (prj (ep p), xp p) ∈ D ∧
      ∀ v, (xp p, (extendZero rr (ep p), extendZero rr (Λ p v))) ∈
        X.toStructuredShape.linkVectors I j ∧ prj (Λ p v) = v ∧
        ∀ u, (xp p, (extendZero rr (ep p), extendZero rr u)) ∈
          X.toStructuredShape.linkVectors I j → Λ p (prj u) = u := fun p ↦ by
    obtain ⟨hDp, -, h1, h2⟩ := hsec (xp p, ep p) p.2.2.2 (hpt p).2
    refine ⟨hDp, fun v ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := h2 v
    have hΛ : Λ p (prj u) = u := h1 u hu
    refine ⟨?_, ?_, h1⟩
    · rw [hΛ]
      exact hu
    · rw [hΛ]
  have hΛc : Continuous Λ :=
    (hZ.fibreDeriv hD).continuousOn.comp_continuous
      ((prj.continuous.comp hep).prodMk hxp) fun p ↦ (hspec p).1
  -- the source of a vector
  let V : P → (T × ℝ × EuclideanSpace ℝ (Fin (n - ((I : ℕ) + 1)))) →
      Ambient n := fun p y ↦
    (extendZero rr (Λ p y.1), linkDirection n I y.2.1 y.2.2)
  let fI : P → OrthonormalFrameB (n - ((I : ℕ) + 1)) (X.bundle I.succ).Fiber :=
    fun p ↦ p.1.1.1
  let α : P → OrthonormalFrameB (n - (j : ℕ))
      (X.bundle (j.castLE (Nat.succ_le_succ I.isLt.le))).Fiber := fun p ↦ p.1.2
  have hα : ∀ p, labelOf X.toStructuredShape (R p) = α p := hRf
  choose a ha hlink using fun (p : P)
    (y : T × ℝ × EuclideanSpace ℝ (Fin (n - ((I : ℕ) + 1)))) ↦
    exists_frameComb_eq X (hR p) y.2.1 y.2.2 (u := extendZero rr (Λ p y.1)) (by
      rw [(hpt p).1]
      exact ((hspec p).2 y.1).1)
  have hVadd : ∀ p y y', V p (y + y') = V p y + V p y' := fun p y y' ↦ Prod.ext
    (by show extendCoords rr (Λ p (y.1 + y'.1)) = _; rw [map_add, map_add]; rfl)
    (by show linkDirection n I (y.2.1 + y'.2.1) (y.2.2 + y'.2.2) =
          linkDirection n I y.2.1 y.2.2 + linkDirection n I y'.2.1 y'.2.2
        simpa using Extend.linkDirection_smul_add (n := n) I 1 1 y.2.1 y'.2.1 y.2.2 y'.2.2)
  have hVsmul : ∀ p (c : ℝ) y, V p (c • y) = c • V p y := fun p c y ↦ Prod.ext
    (by show extendCoords rr (Λ p (c • y.1)) = _; rw [map_smul, map_smul]; rfl)
    (by show linkDirection n I (c * y.2.1) (c • y.2.2) = c • linkDirection n I y.2.1 y.2.2
        simpa using Extend.linkDirection_smul_add (n := n) I c 0 y.2.1 y.2.1 y.2.2 y.2.2)
  have hinj : ∀ p, Function.Injective (frameComb (j : ℕ) (R p).vec) := fun p ↦
    injective_frameComb_of_mem_link X (hR p)
  let A : P → (T × ℝ × EuclideanSpace ℝ (Fin (n - ((I : ℕ) + 1)))) →L[ℝ]
      (Fin (n - (j : ℕ)) → ℝ) := fun p ↦ LinearMap.toContinuousLinearMap
    { toFun := a p
      map_add' := fun y y' ↦ hinj p (by rw [map_add, ha, ha, ha]; exact hVadd p y y')
      map_smul' := fun c y ↦ hinj p (by rw [map_smul, ha, ha]; exact hVsmul p c y) }
  have hAinv : ∀ p, (A p).IsInvertible := fun p ↦ by
    have hbij : Function.Bijective (A p) := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun y (hy : a p y = 0) ↦ ?_, fun c ↦ ?_⟩
      · have h := ha p y
        rw [hy, map_zero] at h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hΛ0 : Λ p y.1 = 0 := extendZero_injective rr (h1.symm.trans hzero.symm)
        have hy1 : y.1 = 0 := by rw [← ((hspec p).2 y.1).2.1, hΛ0, map_zero]
        obtain ⟨hb, hw⟩ := linkDirection_inj hin (b' := 0) (v' := 0)
          (h2.symm.trans (funext fun d ↦ by simp [linkDirection]))
        exact Prod.ext hy1 (Prod.ext hb hw)
      · obtain ⟨b, w, hd, hl⟩ := (hR p).2.2 c
        have hlv : (xp p, (p.1.1.2, (frameComb (j : ℕ) (R p).vec c).1)) ∈
            X.toStructuredShape.linkVectors I j := ⟨_, hl, rfl⟩
        obtain ⟨e', u', heu⟩ := hsupp _ p.2.2.1 _ hlv
        obtain ⟨h1, h2⟩ := Prod.mk.inj heu
        obtain rfl : ep p = e' := extendZero_injective rr ((hpt p).1.symm.trans h1)
        rw [h1, h2] at hlv
        refine ⟨(prj u', b, w), hinj p ((ha p _).trans (Prod.ext ?_ hd.symm))⟩
        show extendZero rr (Λ p (prj u')) = _
        rw [((hspec p).2 (prj u')).2.2 u' hlv]
        exact h2.symm
    exact ⟨(LinearEquiv.ofBijective (A p).toLinearMap hbij).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ ↦ rfl⟩
  -- the components in the frame move continuously
  obtain ⟨F, hFc, hFeq⟩ := (X.isLinkBundle I).1 j
  have hcomp : ∀ y : T × ℝ × EuclideanSpace ℝ (Fin (n - ((I : ℕ) + 1))),
      (Continuous fun p ↦ (⟨xp p, (fI p).basis.repr.symm y.2.2⟩ :
      (X.bundle I.succ).Total)) → Continuous fun p ↦ a p y := by
    intro y hy
    let src : P → PointVector × (ℝ × (X.bundle I.succ).Total) := fun p ↦
      ((p.1.1.2, extendZero rr (Λ p y.1)), (y.2.1, ⟨xp p, (fI p).basis.repr.symm y.2.2⟩))
    have hsrc : Continuous src :=
      (((continuous_snd.comp continuous_fst).comp continuous_subtype_val).prodMk
        ((extendCoords rr).continuous.comp ((continuous_clm_apply.1 hΛc) y.1))).prodMk
          (continuous_const.prodMk hy)
    have hmem : ∀ p, src p ∈ Prod.fst '' X.link I j := fun p ↦ ⟨_, hlink p y, rfl⟩
    have hval : ∀ p, F ⟨src p, hmem p⟩ =
        ⟨(α p).proj, ∑ q, a p y q • (α p).basis q⟩ := fun p ↦ by
      have h := hlink p y
      rw [show X.link I j = _ from hFeq] at h
      obtain ⟨q, hq⟩ := h
      obtain ⟨h1, h2⟩ := Prod.mk.inj hq
      rw [← hα p, ← h2]
      exact congrArg F (Subtype.ext h1.symm)
    have hv : Continuous fun p ↦ F ⟨src p, hmem p⟩ := hFc.comp (hsrc.subtype_mk hmem)
    refine continuous_pi fun d ↦ ?_
    refine (OrthonormalFrameB.continuous_inner_basis (f := α)
      (continuous_snd.comp continuous_subtype_val) hv
      (fun p ↦ (congrArg TotalSpace.proj (hval p)).symm) d).congr fun p ↦ ?_
    have key : ∀ (z : (X.bundle (j.castLE (Nat.succ_le_succ I.isLt.le))).Total)
        (hz : z = ⟨(α p).proj, ∑ q, a p y q • (α p).basis q⟩) (h : (α p).proj = z.proj),
        inner ℝ (cast (congrArg _ h) ((α p).basis d)) z.2 = a p y d := by
      rintro _ rfl h
      simp [inner_sum, inner_smul_right, (α p).basis.inner_eq_ite]
    exact key _ (hval p) (congrArg TotalSpace.proj (hval p)).symm
  have hAc : Continuous A := by
    refine continuous_clm_apply.2 fun y ↦ ?_
    have hdec : ∀ p, A p y = A p (y.1, 0, 0) + y.2.1 • A p (0, 1, 0) +
        ∑ q, y.2.2 q • A p (0, 0, EuclideanSpace.single q 1) := fun p ↦ by
      simp only [← map_smul, ← map_sum, ← map_add]
      refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · simp [Prod.fst_sum]
      · simp [Prod.fst_sum, Prod.snd_sum]
      · simp [Prod.snd_sum]
        ext i
        simp [Pi.single_apply]
    have hz : Continuous fun p ↦ (⟨xp p, (fI p).basis.repr.symm 0⟩ :
        (X.bundle I.succ).Total) := by
      simp only [map_zero]
      exact (Trivialization.continuous_zeroSection ℝ
        (F := EuclideanSpace ℝ (Fin (n - (I.succ : ℕ))))
        (E := (X.bundle I.succ).Fiber)).comp hxp
    simp only [hdec]
    refine ((hcomp (y.1, 0, 0) hz).add ((continuous_const (y := y.2.1)).smul
      (hcomp (0, 1, 0) hz))).add
      (continuous_finsetSum _ fun q _ ↦ (continuous_const (y := y.2.2 q)).smul
        (hcomp (0, 0, EuclideanSpace.single q 1) ?_))
    simp only [OrthonormalBasis.repr_symm_single]
    exact ((OrthonormalFrameB.continuous_basis_apply q).comp
      (continuous_fst.comp continuous_fst)).comp continuous_subtype_val
  -- so the inverses do
  have hinv : Continuous fun p ↦ (A p).inverse := continuous_iff_continuousAt.2 fun p ↦ by
    obtain ⟨e, he⟩ := hAinv p
    have h := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e).continuousAt
    rw [he] at h
    exact h.comp hAc.continuousAt
  have hG : ∀ p : P, linkVec X I j p.1 = fun d : Fin n ↦ if h : (d : ℕ) < n - (j : ℕ) then
      V p ((A p).inverse (Pi.single ⟨d, h⟩ 1)) else 0 := fun p ↦ by
    rw [show p.1 = ((p.1.1.1, p.1.1.2), (R p).frame) from Prod.ext rfl (hRf p).symm,
      ← vec_eq_linkVec X (hR p)]
    funext d
    split_ifs with hd
    · have h := ha p ((A p).inverse (Pi.single ⟨d, hd⟩ 1))
      rw [show a p _ = _ from ((hAinv p).inverse_apply_eq.1 rfl).symm] at h
      refine Eq.trans ?_ h
      simp [frameComb, Pi.single_apply]
    · exact (hR p).1 d (not_lt.1 hd)
  refine Continuous.congr ?_ fun p ↦ (hG p).symm
  refine continuous_pi fun d ↦ ?_
  by_cases hd : (d : ℕ) < n - (j : ℕ)
  · simp only [dif_pos hd]
    have hy : Continuous fun p ↦ (A p).inverse (Pi.single ⟨d, hd⟩ 1) :=
      (continuous_clm_apply.1 hinv) _
    refine ((extendCoords rr).continuous.comp (hΛc.clm_apply (continuous_fst.comp hy))).prodMk
      (continuous_pi fun d' ↦ ?_)
    unfold linkDirection
    split_ifs
    · exact (EuclideanSpace.proj _).continuous.comp
        (continuous_snd.comp (continuous_snd.comp hy))
    · exact continuous_fst.comp (continuous_snd.comp hy)
    · exact continuous_const
  · simp only [dif_neg hd]
    exact continuous_const

/-- **The vectors of representatives move continuously** with the point and the frames. -/
theorem continuous_vec_ofShape (I : Fin k) (j : Fin ((I : ℕ) + 1)) :
    ∃ G, ContinuousOn G {x : ((ofShape X.toStructuredShape).Frame I.succ × (ℕ → ℝ)) ×
        (ofShape X.toStructuredShape).Frame (j.castLE (Nat.succ_le_succ I.isLt.le)) |
          ∃ r, (x.1.2, r) ∈ (ofShape X.toStructuredShape).link I x.1.1 j ∧ r.frame = x.2} ∧
      ∀ f e r, (e, r) ∈ (ofShape X.toStructuredShape).link I f j →
        r.vec = G ((f, e), r.frame) :=
  ⟨linkVec X I j, fun _ hp ↦ continuousWithinAt_linkVec X hp,
    fun _ _ _ h ↦ vec_eq_linkVec X h⟩

end CobordismSingularities.Collar

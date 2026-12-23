import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.BandFamilies
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsEdges
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ReverseDiffeomorphic
import Canon.Other.Proofs.TQFT.NonSemisimple.LineFusion

/-!
# Ribbon graphs turned around

A ribbon graph is turned around by running every strand backwards with the opposite framing vector
and turning every coupon by a half turn in itself, so that its bottom row is the old top row read
from the right. The coupon joining two lines of one-dimensional modules becomes the coupon joining
the two lines read from the right; the other coupons get the zero colour.

## Main definitions

* `Canon.turnedLabel`, `Canon.EmbeddedRibbonGraph.turnAround`.

## Main results

* `Canon.turnedLabel_lineFusionLabel`;
* `Canon.EmbeddedRibbonGraph.IsCarriedBy.turnAround`.
-/

noncomputable section

open Set Function Module CategoryTheory
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

section Label

open UnrolledWeightModule

open Classical in
/-- The label of a coupon turned by a half turn: the two lines of one-dimensional modules read
from the right and exchanged, and zero on all other labels. -/
def turnedLabel (L : CouponLabel (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r))) :
    CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  if h : ∃ s t : List ℤ, ∃ e : s.sum = t.sum, L = lineFusionLabel r s t e then
    lineFusionLabel r h.choose_spec.choose.reverse h.choose.reverse
      (by rw [List.sum_reverse, List.sum_reverse]; exact h.choose_spec.choose_spec.choose.symm)
  else ⟨L.top.reverse, L.bottom.reverse, 0⟩

/-- A line of one-dimensional modules determines the indices. -/
lemma lineEnds_injective : Injective (lineEnds r) :=
  List.map_injective_iff.2 fun _ _ h ↦ lineModule_injective (congrArg Prod.fst h)

/-- The turned coupon of two lines joins the two lines read from the right. -/
lemma turnedLabel_lineFusionLabel (s t : List ℤ) (e : s.sum = t.sum) :
    turnedLabel (lineFusionLabel r s t e) = lineFusionLabel r t.reverse s.reverse
      (by rw [List.sum_reverse, List.sum_reverse]; exact e.symm) := by
  have h : ∃ s' t' : List ℤ, ∃ e' : s'.sum = t'.sum,
      lineFusionLabel r s t e = lineFusionLabel r s' t' e' := ⟨s, t, e, rfl⟩
  have hs : h.choose = s :=
    lineEnds_injective (congrArg CouponLabel.bottom h.choose_spec.choose_spec.choose_spec).symm
  have ht : h.choose_spec.choose = t :=
    lineEnds_injective (congrArg CouponLabel.top h.choose_spec.choose_spec.choose_spec).symm
  rw [turnedLabel, dif_pos h]
  have key : ∀ a b : List ℤ, a = s → b = t → ∀ ha : b.reverse.sum = a.reverse.sum,
      lineFusionLabel r b.reverse a.reverse ha = lineFusionLabel r t.reverse s.reverse
        (by rw [List.sum_reverse, List.sum_reverse]; exact e.symm) := by
    rintro a b rfl rfl _
    rfl
  exact key _ _ hs ht _

variable (L : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))

lemma bottom_turnedLabel : (turnedLabel L).bottom = L.top.reverse := by
  by_cases h : ∃ s t : List ℤ, ∃ e : s.sum = t.sum, L = lineFusionLabel r s t e
  · obtain ⟨s, t, e, rfl⟩ := h
    rw [turnedLabel_lineFusionLabel]
    exact List.map_reverse
  · rw [turnedLabel, dif_neg h]

lemma top_turnedLabel : (turnedLabel L).top = L.bottom.reverse := by
  by_cases h : ∃ s t : List ℤ, ∃ e : s.sum = t.sum, L = lineFusionLabel r s t e
  · obtain ⟨s, t, e, rfl⟩ := h
    rw [turnedLabel_lineFusionLabel]
    exact List.map_reverse
  · rw [turnedLabel, dif_neg h]

/-- The places of a coupon on the turned coupon. -/
def turnedPlace : L.Port ≃ (turnedLabel L).Port :=
  ((Fin.revPerm.trans (finCongr (by rw [top_turnedLabel, List.length_reverse]))).sumCongr
    (Fin.revPerm.trans (finCongr (by rw [bottom_turnedLabel, List.length_reverse])))).trans
      (Equiv.sumComm _ _)

end Label

/-- The half turn of the square. -/
def rectTurn (q : ℝ × ℝ) : ℝ × ℝ := (1 - q.1, 1 - q.2)

lemma rectTurn_rectTurn (q : ℝ × ℝ) : rectTurn (rectTurn q) = q := by
  simp [rectTurn]

lemma mapsTo_rectTurn : MapsTo rectTurn (Icc (0 : ℝ × ℝ) 1) (Icc 0 1) := fun _ ⟨h₀, h₁⟩ ↦
  ⟨⟨by simpa [rectTurn] using h₁.1, by simpa [rectTurn] using h₁.2⟩,
    by simpa [rectTurn] using h₀.1, by simpa [rectTurn] using h₀.2⟩

lemma image_rectTurn {M : Type*} (f : ℝ × ℝ → M) :
    (f ∘ rectTurn) '' Icc (0 : ℝ × ℝ) 1 = f '' Icc (0 : ℝ × ℝ) 1 := by
  refine Subset.antisymm ?_ fun x ⟨q, hq, e⟩ ↦
    ⟨rectTurn q, mapsTo_rectTurn hq, by rw [Function.comp_apply, rectTurn_rectTurn, e]⟩
  rintro x ⟨q, hq, rfl⟩
  exact ⟨rectTurn q, mapsTo_rectTurn hq, rfl⟩

lemma contDiff_rectTurn : ContDiff ℝ ∞ rectTurn :=
  (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)

lemma hasMFDerivAt_rectTurn (q : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) rectTurn q
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
  ((hasFDerivAt_fst.const_sub 1).prodMk (hasFDerivAt_snd.const_sub 1)).hasMFDerivAt

/-- A place is turned to its place on the turned coupon, with the same end, the other way. -/
lemma turnedPlace_spec
    (L : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))
    (x : L.Port) :
    (turnedLabel L).portEnd (turnedPlace L x) = L.portEnd x ∧
      rectTurn ((turnedLabel L).portPoint (turnedPlace L x)) = L.portPoint x ∧
      (turnedLabel L).arrives (turnedPlace L x) = !L.arrives x := by
  have hp : ∀ {n m : ℕ} (j : Fin n) (i : ℕ), m = n → i = n - (j + 1) →
      (1 : ℝ) - ((i : ℝ) + 1) / (m + 1) = ((j : ℕ) + 1) / (n + 1) := fun {n m} j i hm hi ↦ by
    subst hm hi
    rw [Nat.cast_sub (Nat.succ_le_of_lt j.isLt)]
    push_cast
    field_simp
    ring
  rcases x with j | j
  · have hl : (turnedLabel L).top.length = L.bottom.length := by
      rw [top_turnedLabel, List.length_reverse]
    have key : (turnedLabel L).top.get (Fin.cast hl.symm j.rev) = L.bottom.get j := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq (top_turnedLabel L),
        List.getElem_reverse]
      congr 1
      simp [Fin.val_rev]
      omega
    refine ⟨key, ?_, congrArg (fun a : TangleEnd (UnrolledWeightModule r) ↦ !a.2) key⟩
    refine Prod.ext ?_ (sub_self 1)
    exact hp j _ hl (by simp [Fin.val_rev])
  · have hl : (turnedLabel L).bottom.length = L.top.length := by
      rw [bottom_turnedLabel, List.length_reverse]
    have key : (turnedLabel L).bottom.get (Fin.cast hl.symm j.rev) = L.top.get j := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq (bottom_turnedLabel L),
        List.getElem_reverse]
      congr 1
      simp [Fin.val_rev]
      omega
    refine ⟨key, ?_, (congrArg Prod.snd key).trans (Bool.not_not _).symm⟩
    refine Prod.ext ?_ (sub_zero 1)
    exact hp j _ hl (by simp [Fin.val_rev])

namespace EmbeddedRibbonGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M)

/-- The differential of a coupon after the half turn. -/
lemma differential_coupon_rectTurn (c : Fin T.numCoupons) (q v : ℝ × ℝ) :
    differential 𝓘(ℝ, ℝ × ℝ) I (T.coupon c ∘ rectTurn) q v =
      differential 𝓘(ℝ, ℝ × ℝ) I (T.coupon c) (rectTurn q) (-v) :=
  DFunLike.congr_fun ((((T.smooth_coupon c).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
    (hasMFDerivAt_rectTurn q)).mfderiv) v

/-- A ribbon graph with every strand running backwards with the opposite framing vector and every
coupon turned by a half turn in itself. -/
@[reducible]
def turnAround :
    EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M :=
  { T with
    loop := fun i t ↦ negVector I (T.loop i (-t))
    edge := fun i t ↦ negVector I (T.edge i (1 - t))
    coupon := fun c ↦ T.coupon c ∘ rectTurn
    label := fun c ↦ turnedLabel (T.label c)
    endpoint := (((Equiv.refl _).prodCongr Fin.revPerm).trans T.endpoint).trans
      ((Equiv.sigmaCongrRight fun c ↦ turnedPlace (T.label c)).sumCongr (Equiv.refl _))
    isFramedLinkBand :=
      { smooth := fun i ↦
          contMDiff_negVector.comp ((T.isFramedLinkBand.smooth i).comp contDiff_neg.contMDiff)
        periodic := fun i t ↦ by
          show negVector I (T.loop i (-(t + 1))) = negVector I (T.loop i (-t))
          rw [neg_add, ← sub_eq_add_neg, (T.isFramedLinkBand.periodic i).sub_eq]
        injective := fun i j s t h ↦ by
          obtain ⟨hij, k, hk⟩ := T.isFramedLinkBand.injective i j _ _ h
          refine ⟨hij, -k, ?_⟩
          push_cast
          linarith
        independent := fun i t ↦ by
          show LinearIndependent ℝ
            ![(curveVelocity I (fun u ↦ (T.loop i (-u)).proj) t : E), -((T.loop i (-t)).2 : E)]
          rw [T.curveVelocity_loop_neg i t]
          exact LinearIndependent.pair_iff.2 fun a b h ↦
            (LinearIndependent.pair_iff.1 (T.isFramedLinkBand.independent i (-t)) (-a) (-b)
              (by rw [← h, neg_smul, neg_smul, smul_neg, smul_neg])).imp neg_eq_zero.1
              neg_eq_zero.1 }
    smooth_edge := fun i ↦ contMDiff_negVector.comp_contMDiffOn ((T.smooth_edge i).comp
      (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn mapsTo_one_sub)
    independent_edge := fun i t ht ↦ by
      show LinearIndependent ℝ
        ![(mfderivWithin 𝓘(ℝ) I (fun u ↦ (T.edge i (1 - u)).proj) (Icc 0 1) t (1 : ℝ) : E),
          -((T.edge i (1 - t)).2 : E)]
      rw [T.mfderivWithin_edge_one_sub i ht]
      exact LinearIndependent.pair_iff.2 fun a b h ↦
        (LinearIndependent.pair_iff.1 (T.independent_edge i _ (mapsTo_one_sub ht)) (-a) (-b)
          (by rw [← h, neg_smul, neg_smul, smul_neg, smul_neg])).imp neg_eq_zero.1 neg_eq_zero.1
    smooth_coupon := fun c ↦ (T.smooth_coupon c).comp contDiff_rectTurn.contMDiff
    immersed_coupon := fun c q hq v w h ↦ by
      rw [T.differential_coupon_rectTurn, T.differential_coupon_rectTurn] at h
      exact neg_injective (T.immersed_coupon c _ (mapsTo_rectTurn hq) h :)
    injOn_edge := fun p hp q hq h ↦ by
      have := @T.injOn_edge (p.1, 1 - p.2) (mapsTo_one_sub hp) (q.1, 1 - q.2)
        (mapsTo_one_sub hq) h
      exact Prod.ext (Prod.ext_iff.1 this).1 (sub_right_inj.1 (Prod.ext_iff.1 this).2)
    injOn_coupon := fun p hp q hq h ↦ by
      have := @T.injOn_coupon (p.1, rectTurn p.2) (mapsTo_rectTurn hp) (q.1, rectTurn q.2)
        (mapsTo_rectTurn hq) h
      refine Prod.ext (Prod.ext_iff.1 this).1 ?_
      rw [← rectTurn_rectTurn p.2, ← rectTurn_rectTurn q.2]
      exact congrArg rectTurn (Prod.ext_iff.1 this).2
    loop_ne_edge := fun i j s t ht ↦ T.loop_ne_edge i j (-s) _ (mapsTo_one_sub ht)
    loop_notMem_coupon := fun i s c ↦ by
      rw [image_rectTurn]; exact T.loop_notMem_coupon i (-s) c
    edge_notMem_coupon := fun i t ht c ↦ by
      rw [image_rectTurn]
      exact T.edge_notMem_coupon i _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ c
    end_notMem_coupon := fun i b e h c ↦ by
      rw [image_rectTurn]
      have hb' : (1 : ℝ) - ((b : ℕ) : ℝ) = ((b.rev : ℕ) : ℝ) := by fin_cases b <;> norm_num
      show (T.edge i (1 - ((b : ℕ) : ℝ))).proj ∉ _
      rw [hb']
      refine T.end_notMem_coupon i b.rev e ?_ c
      cases h' : T.endpoint (i, b.rev) <;> simp_all
    attached := fun i b c p h ↦ by
      cases h' : T.endpoint (i, b.rev) with
      | inr e => simp_all
      | inl x =>
        obtain ⟨d, j⟩ := x
        have hx : (⟨d, turnedPlace (T.label d) j⟩ : Σ c, (turnedLabel (T.label c)).Port) =
            ⟨c, p⟩ := by simp_all
        cases hx
        obtain ⟨h₁, h₂, h₃⟩ := turnedPlace_spec (T.label c) j
        obtain ⟨hcol, harr, hpt, a, e, ha, hae, hv, hn⟩ := T.attached i b.rev c j h'
        have hb' : (1 : ℝ) - ((b : ℕ) : ℝ) = ((b.rev : ℕ) : ℝ) := by fin_cases b <;> norm_num
        have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
        refine ⟨hcol.trans (congrArg Prod.fst h₁).symm, ?_, ?_, a, e, ?_, hae, ?_, ?_⟩
        · rw [h₃, ← harr]
          fin_cases b <;> rfl
        · show (T.edge i (1 - ((b : ℕ) : ℝ))).proj = _
          rw [Function.comp_apply, h₂, hb']
          exact hpt
        · rwa [h₁]
        · show (mfderivWithin 𝓘(ℝ) I (fun u ↦ (T.edge i (1 - u)).proj) (Icc 0 1)
            ((b : ℕ) : ℝ) (1 : ℝ) : E) = _
          rw [T.mfderivWithin_edge_one_sub i hbI, hb', hv, T.differential_coupon_rectTurn, h₂,
            map_neg, smul_neg]
          rfl
        · show -((T.edge i (1 - ((b : ℕ) : ℝ))).2 : E) = _
          rw [T.differential_coupon_rectTurn, h₂, hb', hn, map_neg, smul_neg]
          rfl }

/-- The turned graph fills the same set. -/
lemma image_turnAround : T.turnAround.image = T.image := by
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun e ↦ ?_) (iUnion_congr fun c ↦ ?_)
  · rcases e with i | i
    · show (fun t ↦ (T.loop i (-t)).proj) '' univ = _
      rw [← image_image (fun u ↦ (T.loop i u).proj) fun t : ℝ ↦ -t,
        image_univ_of_surjective neg_surjective]
      rfl
    · show (fun t ↦ (T.edge i (1 - t)).proj) '' Icc (0 : ℝ) 1 = _
      rw [← image_image (fun u ↦ (T.edge i u).proj) fun t : ℝ ↦ 1 - t]
      simp only [image_const_sub_Icc, sub_zero, sub_self]
      rfl
  · exact image_rectTurn (T.coupon c)

/-- A turned strand passes through the points of the strand the other way. -/
lemma exists_curve_turnAround (e : T.Strand) : ∃ c : ℝ,
    (∀ t, T.turnAround.curve e t = T.curve e (c - t)) ∧
      MapsTo (fun t ↦ c - t) (T.domain e) (T.domain e) := by
  rcases e with i | i
  · exact ⟨0, fun t ↦ congrArg (fun u ↦ (T.loop i u).proj) (zero_sub t).symm,
      fun _ _ ↦ trivial⟩
  · exact ⟨1, fun t ↦ rfl, mapsTo_one_sub⟩

variable {T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : M → N}
  {T' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) J N}

omit [IsManifold J ∞ N] in
lemma linearIndependent_neg_pair {v w : E'} (h : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![-v, -w] :=
  LinearIndependent.pair_iff.2 fun a b hab ↦
    (LinearIndependent.pair_iff.1 h (-a) (-b)
      (by rw [← hab, neg_smul, neg_smul, smul_neg, smul_neg])).imp neg_eq_zero.1 neg_eq_zero.1

/-- What carries a graph onto another carries the one turned around onto the other turned
around. -/
theorem IsCarriedBy.turnAround (h : IsCarriedBy f T T') :
    IsCarriedBy f T.turnAround T'.turnAround := by
  obtain ⟨eL, eE, eC, hlc, hec, hlab, hcp, hloop, hedge⟩ := h
  refine ⟨eL, eE, eC, hlc, hec, fun c ↦ congrArg turnedLabel (hlab c), fun c ↦ ?_, fun i ↦ ?_,
    fun i ↦ ?_⟩
  · obtain ⟨ρ, hρ, hbij, hfix, heq⟩ := hcp c
    refine ⟨rectTurn ∘ ρ ∘ rectTurn, contDiff_rectTurn.comp (hρ.comp contDiff_rectTurn), ?_,
      fun q hq ↦ ?_, fun p hp ↦ ?_⟩
    · have ht : BijOn rectTurn (Icc (0 : ℝ × ℝ) 1) (Icc 0 1) :=
        InvOn.bijOn ⟨fun q _ ↦ rectTurn_rectTurn q, fun q _ ↦ rectTurn_rectTurn q⟩
          mapsTo_rectTurn mapsTo_rectTurn
      exact ht.comp (hbij.comp ht)
    · have hq' : rectTurn q ∈
          ({(0, 0), (1, 0), (0, 1), (1, 1)} : Set (ℝ × ℝ)) ∪ range (T.label c).portPoint := by
        rcases hq with hq | ⟨x, rfl⟩
        · left
          rcases hq with rfl | rfl | rfl | rfl <;> simp [rectTurn]
        · right
          refine ⟨(turnedPlace (T.label c)).symm x, ?_⟩
          have := (turnedPlace_spec (T.label c) ((turnedPlace (T.label c)).symm x)).2.1
          rwa [Equiv.apply_symm_apply, eq_comm] at this
      show rectTurn (ρ (rectTurn q)) = q
      rw [hfix hq', id_eq, rectTurn_rectTurn]
    · show f (T.coupon c (rectTurn p)) = T'.coupon (eC c) (rectTurn (rectTurn (ρ (rectTurn p))))
      rw [rectTurn_rectTurn]
      exact heq _ (mapsTo_rectTurn hp)
  · obtain ⟨g, F, ⟨h1, h2, h3, h4, h5⟩, hper⟩ := hloop i
    refine ⟨g.flip, fun q ↦ negVector J (F (q.1, -q.2)), ⟨fun t _ ↦ ?_, ?_,
      fun u hu t _ ↦ ⟨?_, ?_⟩, fun t _ ↦ ⟨?_, ?_⟩, fun u _ t ht ↦ ht.elim⟩, fun u t ↦ ?_⟩
    · show f (T.loop i (-t)).proj = (T'.loop (eL i) (- -g.toFun (-t))).proj
      rw [neg_neg]
      exact h1 (-t) trivial
    · exact contMDiff_negVector.comp_contMDiffOn (h2.comp
        (contDiff_fst.prodMk contDiff_snd.neg).contMDiff.contMDiffOn fun q hq ↦ ⟨hq.1, trivial⟩)
    · show (F (u, -t)).proj = (T'.loop (eL i) (- -g.toFun (-t))).proj
      rw [neg_neg]
      exact (h3 u hu (-t) trivial).1
    · have hv : T'.turnAround.velocity (Sum.inl (eL i)) (g.flip.toFun t) =
          -T'.velocity (Sum.inl (eL i)) (g.toFun (-t)) := by
        show (mfderivWithin 𝓘(ℝ) J (fun u ↦ (T'.loop (eL i) (-u)).proj) univ (-g.toFun (-t))
            (1 : ℝ) : E') =
          -(mfderivWithin 𝓘(ℝ) J (fun u ↦ (T'.loop (eL i) u).proj) univ (g.toFun (-t)) (1 : ℝ) : E')
        rw [mfderivWithin_univ, mfderivWithin_univ]
        refine (T'.curveVelocity_loop_neg (eL i) (-g.toFun (-t))).trans ?_
        rw [neg_neg]
        rfl
      rw [hv]
      exact linearIndependent_neg_pair (h3 u hu (-t) trivial).2
    · show -((F (0, -t)).2 : E') = differential I J f (T.curve (Sum.inl i) (-t))
        (-(T.band (Sum.inl i) (-t)).2)
      exact (congrArg Neg.neg (h4 (-t) trivial).1).trans
        (map_neg (differential I J f (T.curve (Sum.inl i) (-t))) _).symm
    · show -((F (1, -t)).2 : E') = -((T'.loop (eL i) (- -g.toFun (-t))).2 : E')
      rw [neg_neg]
      exact congrArg Neg.neg (h4 (-t) trivial).2
    · show negVector J (F (u, -(t + 1))) = negVector J (F (u, -t))
      rw [← hper u (-(t + 1))]
      congr 3
      ring
  · obtain ⟨g, F, h1, h2, h3, h4, h5⟩ := hedge i
    have hI : ∀ t ∈ Icc (0 : ℝ) 1, g.flip.toFun t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
      have hm := (strictMono_of_deriv_pos g.flip.deriv_pos).monotone
      exact ⟨g.flip.map_zero ▸ hm ht.1, g.flip.map_one ▸ hm ht.2⟩
    refine ⟨g.flip, fun q ↦ negVector J (F (q.1, 1 - q.2)), fun t ht ↦ ?_, ?_,
      fun u hu t ht ↦ ⟨?_, ?_⟩, fun t ht ↦ ⟨?_, ?_⟩, fun u hu t ht ↦ ?_⟩
    · show f (T.edge i (1 - t)).proj = (T'.edge (eE i) (1 - (1 - g.toFun (1 - t)))).proj
      rw [sub_sub_cancel]
      exact h1 _ (mapsTo_one_sub ht)
    · exact contMDiff_negVector.comp_contMDiffOn (h2.comp
        (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contMDiff.contMDiffOn
          fun q hq ↦ ⟨hq.1, mapsTo_one_sub hq.2⟩)
    · show (F (u, 1 - t)).proj = (T'.edge (eE i) (1 - (1 - g.toFun (1 - t)))).proj
      rw [sub_sub_cancel]
      exact (h3 u hu _ (mapsTo_one_sub ht)).1
    · have hv : T'.turnAround.velocity (Sum.inr (eE i)) (g.flip.toFun t) =
          -T'.velocity (Sum.inr (eE i)) (g.toFun (1 - t)) := by
        refine (T'.mfderivWithin_edge_one_sub (eE i) (hI t ht)).trans ?_
        show -(mfderivWithin 𝓘(ℝ) J (fun u ↦ (T'.edge (eE i) u).proj) (Icc 0 1)
          (1 - (1 - g.toFun (1 - t))) (1 : ℝ) : E') = _
        rw [sub_sub_cancel]
        rfl
      rw [hv]
      exact linearIndependent_neg_pair (h3 u hu _ (mapsTo_one_sub ht)).2
    · show -((F (0, 1 - t)).2 : E') = differential I J f (T.curve (Sum.inr i) (1 - t))
        (-(T.band (Sum.inr i) (1 - t)).2)
      exact (congrArg Neg.neg (h4 _ (mapsTo_one_sub ht)).1).trans
        (map_neg (differential I J f (T.curve (Sum.inr i) (1 - t))) _).symm
    · show -((F (1, 1 - t)).2 : E') = -((T'.edge (eE i) (1 - (1 - g.toFun (1 - t)))).2 : E')
      rw [sub_sub_cancel]
      exact congrArg Neg.neg (h4 _ (mapsTo_one_sub ht)).2
    · obtain ⟨a, ha, he⟩ := h5 u hu (1 - t) (by rcases ht with rfl | rfl <;> simp)
      exact ⟨a, ha, (congrArg Neg.neg he).trans (smul_neg a _).symm⟩

end EmbeddedRibbonGraph

end Canon

end

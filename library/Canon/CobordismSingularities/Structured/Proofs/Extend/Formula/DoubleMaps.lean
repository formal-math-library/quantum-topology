import Canon.CobordismSingularities.Structured.Proofs.Extend.FibreDiffeo
import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Member
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Segment
import Canon.CobordismSingularities.Structured.Proofs.Extend.SmoothFamilies

/-!
# Symmetric maps of doubles

A homotopy of a closed submanifold with reflections, commuting with them, which on the points with
non-negative radial coordinates consists of immersions into such points and starts at the
identity, consists of bijections of these points.  For the double of a stratum of a link these are
the points of the link.

## Main results

* `CobordismSingularities.Extend.BandCoords.bijOn_nonneg`: the bijections.
* `CobordismSingularities.Extend.IsLinkRoom.mem_nonneg_iff`,
  `IsLinkRoom.mem_span_iff`: the points and vectors of the link in the double.
-/

open Bundle Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

namespace BandCoords

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {i : ℕ} (B : BandCoords F i)

/-- The points whose radial coordinates from `j` on are non-negative. -/
def nonneg (j : Fin (i + 1)) : Set F := {y | ∀ m : Fin i, j ≤ m.castSucc → 0 ≤ B.radial m y}

variable {B} {e : Fin i → F} {j : Fin (i + 1)}

/-- Reflecting twice does nothing. -/
theorem IsRadialFrame.reflect_reflect (he : B.IsRadialFrame e) (m : Fin i) (x : F) :
    B.reflect e m (B.reflect e m x) = x := by
  have h := he.radial_reflect (m := m) (m' := m) (x := x)
  rw [if_pos rfl] at h
  rw [reflect, h, reflect]
  simp [sub_eq_add_neg]

/-- Folding fixes the points with non-negative radial coordinates. -/
theorem fold_of_mem_nonneg {x : F} (hx : x ∈ B.nonneg j) : B.fold e j x = x :=
  unfoldAt_self.symm.trans (unfoldAt_of_nonneg hx)

/-- Folded points have non-negative radial coordinates. -/
theorem IsRadialFrame.fold_mem_nonneg (he : B.IsRadialFrame e) (x : F) :
    B.fold e j x ∈ B.nonneg j := fun m hm => by
  rw [he.radial_fold, if_pos hm]
  exact abs_nonneg _

/-- **Two smooth maps that agree on the points with non-negative radial coordinates have one
derivative there.** -/
theorem IsRadialFrame.fderiv_eq {Q G : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (he : B.IsRadialFrame e) {f g : F × Q → G} {q : F × Q}
    (hq : q.1 ∈ B.nonneg j) (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q)
    (h : ∀ᶠ q' in 𝓝 q, q'.1 ∈ B.nonneg j → f q' = g q') : fderiv ℝ f q = fderiv ℝ g q := by
  set C : Set (F × Q) := {q | q.1 ∈ B.nonneg j}
  have hC : Convex ℝ C := by
    intro x hx y hy a b ha hb _ m hm
    have hxm := mul_nonneg ha (hx m hm)
    have hym := mul_nonneg hb (hy m hm)
    simp only [Prod.fst_add, Prod.smul_fst, map_add, map_smul, smul_eq_mul]
    linarith
  have hint : (interior C).Nonempty := by
    refine ⟨(∑ m, e m, 0), mem_interior.2
      ⟨{q | ∀ m : Fin i, 0 < B.radial m q.1}, fun q hq m _ => (hq m).le, ?_, fun m => ?_⟩⟩
    · rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun m =>
        isOpen_lt continuous_const ((B.radial m).continuous.comp continuous_fst)
    · simp [map_sum, he.radial]
  have hu : UniqueDiffWithinAt ℝ C q := uniqueDiffWithinAt_convex hC hint (subset_closure hq)
  rw [← hf.fderivWithin hu, ← hg.fderivWithin hu]
  exact Filter.EventuallyEq.fderivWithin_eq
    ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.mono fun x hx => hx.1 hx.2)
    (h.self_of_nhds hq)

variable [FiniteDimensional ℝ F] {S : Set F} {d : ℕ}

/-- **A symmetric homotopy through immersions which starts at the identity consists of bijections
of the points with non-negative radial coordinates.** -/
theorem bijOn_nonneg (he : B.IsRadialFrame e) (hS : Canon.IsSubmanifold d S) (hSc : IsCompact S)
    (hsym : ∀ m : Fin i, j ≤ m.castSucc → ∀ y ∈ S, B.reflect e m y ∈ S)
    {D : Set (F × ℝ)} {g : F × ℝ → F} (hD : IsOpen D) (hg : ContDiffOn ℝ ∞ g D)
    (hequiv : ∀ m : Fin i, j ≤ m.castSucc → ∀ q ∈ D, (B.reflect e m q.1, q.2) ∈ D ∧
      g (B.reflect e m q.1, q.2) = B.reflect e m (g q))
    (horth : ∀ y ∈ S ∩ B.nonneg j, ∀ a : ℝ, (y, a) ∈ D ∧ g (y, a) ∈ S ∩ B.nonneg j ∧
      InjOn (fun u => fderiv ℝ g (y, a) (u, 0)) (Submodule.span ℝ (tangentConeAt ℝ S y)))
    {a₀ : ℝ} (hid : ∀ y ∈ S ∩ B.nonneg j, g (y, a₀) = y) (a : ℝ) :
    BijOn (fun y => g (y, a)) (S ∩ B.nonneg j) (S ∩ B.nonneg j) := by
  classical
  -- what holds on the orthant holds on the whole submanifold
  have key : ∀ (c : ℕ) (y : F), y ∈ S →
      (Finset.univ.filter fun m : Fin i => j ≤ m.castSucc ∧ B.radial m y < 0).card = c →
      B.fold e j y ∈ S ∧ ∀ a : ℝ, (y, a) ∈ D ∧ g (y, a) ∈ S ∧
        InjOn (fun u => fderiv ℝ g (y, a) (u, 0)) (Submodule.span ℝ (tangentConeAt ℝ S y)) ∧
        B.fold e j (g (y, a)) = g (B.fold e j y, a) ∧ g (y, a₀) = y := by
    intro c
    induction c with
    | zero =>
      intro y hy hc
      have hn : y ∈ B.nonneg j := fun m hm => le_of_not_gt fun hlt =>
        Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 hc) m (by simp [hm, hlt])
      rw [fold_of_mem_nonneg hn]
      exact ⟨hy, fun a => ⟨(horth y ⟨hy, hn⟩ a).1, (horth y ⟨hy, hn⟩ a).2.1.1,
        (horth y ⟨hy, hn⟩ a).2.2, fold_of_mem_nonneg (horth y ⟨hy, hn⟩ a).2.1.2,
        hid y ⟨hy, hn⟩⟩⟩
    | succ c ih =>
      intro y hy hc
      obtain ⟨m, hm⟩ := Finset.card_pos.1 (by rw [hc]; exact Nat.succ_pos c :
        0 < (Finset.univ.filter fun m : Fin i => j ≤ m.castSucc ∧ B.radial m y < 0).card)
      obtain ⟨-, hj, hneg⟩ := Finset.mem_filter.1 hm
      set y' := B.reflect e m y with hy'
      have hyy : B.reflect e m y' = y := he.reflect_reflect m y
      have hc' : (Finset.univ.filter fun m' : Fin i =>
          j ≤ m'.castSucc ∧ B.radial m' y' < 0).card = c := by
        rw [show (Finset.univ.filter fun m' : Fin i => j ≤ m'.castSucc ∧ B.radial m' y' < 0) =
          (Finset.univ.filter fun m' : Fin i =>
            j ≤ m'.castSucc ∧ B.radial m' y < 0).erase m from ?_,
          Finset.card_erase_of_mem hm, hc, Nat.add_sub_cancel]
        ext m'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hy',
          he.radial_reflect]
        by_cases h : m' = m
        · subst h
          simp [hneg.le]
        · simp [h]
      obtain ⟨hfold, hQ⟩ := ih y' (hsym m hj y hy) hc'
      have hfy : B.fold e j y' = B.fold e j y := he.fold_reflect hj
      refine ⟨hfy ▸ hfold, fun a => ?_⟩
      obtain ⟨hD', hS', hinj, hfg, hid'⟩ := hQ a
      obtain ⟨hyD, hge⟩ := hequiv m hj _ hD'
      simp only [hyy] at hyD hge
      refine ⟨hyD, hge ▸ hsym m hj _ hS', ?_, by rw [hge, he.fold_reflect hj, hfg, hfy], ?_⟩
      swap
      · have := (hequiv m hj _ (hQ a₀).1).2
        simp only [hyy] at this
        rw [this, hid', hyy]
      -- the derivative commutes with the reflection
      let L : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - ((2 : ℝ) • B.radial m).smulRight (e m)
      have hL : ∀ x, L x = B.reflect e m x := fun x => by simp [L, reflect]
      have hspan : ∀ u ∈ Submodule.span ℝ (tangentConeAt ℝ S y),
          L u ∈ Submodule.span ℝ (tangentConeAt ℝ S y') := by
        refine fun u hu => (Submodule.span_le (p := (Submodule.span ℝ
          (tangentConeAt ℝ S y')).comap L.toLinearMap)).2 (fun v hv => ?_) hu
        refine Submodule.subset_span ?_
        have h1 := (L.hasFDerivAt (x := y)).hasFDerivWithinAt.mapsTo_tangent_cone hv
        rw [hL y] at h1
        exact tangentConeAt_mono (image_subset_iff.2 fun z hz => show L z ∈ S by
          rw [hL]; exact hsym m hj z hz) h1
      have hd : DifferentiableAt ℝ g (y', a) :=
        (hg.contDiffAt (hD.mem_nhds hD')).differentiableAt (by simp)
      let L' : F × ℝ →L[ℝ] F × ℝ := L.prodMap (ContinuousLinearMap.id ℝ ℝ)
      have hL'y : L' (y, a) = (y', a) := Prod.ext (hL y) rfl
      have hev : g =ᶠ[𝓝 (y, a)] fun q => L (g (L' q)) := by
        filter_upwards [hD.mem_nhds hyD] with q hq
        obtain ⟨-, h2⟩ := hequiv m hj q hq
        show g q = L (g (L' q))
        rw [show L' q = (B.reflect e m q.1, q.2) from Prod.ext (hL q.1) rfl, h2, hL,
          he.reflect_reflect]
      have hder : fderiv ℝ g (y, a) = L.comp ((fderiv ℝ g (y', a)).comp L') := by
        rw [hev.fderiv_eq]
        exact (L.hasFDerivAt.comp (y, a)
          ((hL'y.symm ▸ hd.hasFDerivAt).comp (y, a) L'.hasFDerivAt)).fderiv
      intro u hu u' hu' huu
      have hLinj : Function.Injective L := fun p p' h => by
        simpa [hL, he.reflect_reflect] using congrArg (B.reflect e m) ((hL p).symm.trans
          (h.trans (hL p')))
      refine hLinj (hinj (hspan u hu) (hspan u' hu') (hLinj ?_))
      simpa [hder, L'] using huu
  have hall : ∀ y ∈ S, _ := fun y hy => key _ y hy rfl
  let lin : ℝ → ℝ := fun t => (1 - t) * a₀ + t * a
  have hlin : ContDiff ℝ ∞ lin :=
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  have hU : IsOpen {q : F × ℝ | (q.1, lin q.2) ∈ D} :=
    hD.preimage (continuous_fst.prodMk (hlin.continuous.comp continuous_snd))
  have hb : BijOn (fun y => g (y, a)) S S := by
    have h := bijOn_of_homotopy (h := fun q : F × ℝ => g (q.1, lin q.2)) hS hS hSc hSc hU
      (fun q hq => ((hall q.1 hq.1).2 _).1)
      (hg.comp (contDiff_fst.prodMk (hlin.comp contDiff_snd)).contDiffOn fun q hq => hq)
      (fun y hy t _ => ((hall y hy).2 _).2.1) (fun y hy t _ => ?_)
      (?_ : BijOn (fun y => g (y, lin 0)) S S) (t := 1) ⟨zero_le_one, le_rfl⟩
    · simpa [lin] using h
    · obtain ⟨hyD, -, hinj, -⟩ := (hall y hy).2 (lin t)
      intro u hu u' hu' huu
      have hd : HasFDerivAt (fun e => g (e, lin t)) ((fderiv ℝ g (y, lin t)).comp
          (ContinuousLinearMap.inl ℝ F ℝ)) y :=
        ((hg.contDiffAt (hD.mem_nhds hyD)).differentiableAt (by simp)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).prodMk (hasFDerivAt_const _ _))
      refine hinj hu hu' ?_
      simpa [hd.fderiv] using huu
    · exact (bijOn_id S).congr fun y hy => by
        simpa [lin] using (((hall y hy).2 a₀).2.2.2.2).symm
  refine ⟨fun y hy => (horth y hy a).2.1, hb.injOn.mono inter_subset_left, fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hb.surjOn hz.1
  refine ⟨B.fold e j y, ⟨(hall y hy).1, he.fold_mem_nonneg y⟩, ?_⟩
  exact ((hall y hy).2 a).2.2.2.1.symm.trans (fold_of_mem_nonneg hz.2)

end BandCoords

variable {n k : ℕ} {X : SingularityShape n k} {i : Fin k}
  {x : (X.toStructured.bundle i.succ).Base} {M N : ℕ} {j : Fin ((i : ℕ) + 1)} {q : PointVector}

/-- The points and vectors of a link are those of their free coordinates where there is room. -/
theorem IsLinkRoom.extendZero_linkEmb (hroom : IsLinkRoom X.toStructured i x M N)
    (hq : (x, q) ∈ X.toStructured.linkVectors i j) :
    extendZero N (restrictSeq N (linkEmb k i q.1)) = linkEmb k i q.1 ∧
      extendZero N (restrictSeq N (linkEmb k i q.2)) = linkEmb k i q.2 := by
  have h : ∀ v : ℕ → ℝ, (∀ p, M ≤ p → v p = 0) → ∀ c, N ≤ c → linkEmb k i v c = 0 :=
    fun v hv c hc => by
      by_cases hp : ∃ p, linkCoord k i p = c
      · obtain ⟨p, rfl⟩ := hp
        rw [linkEmb_apply_linkCoord i.isLt.le]
        exact hv p (not_lt.1 fun hlt => (hroom.lt p hlt).not_ge hc)
      · exact linkEmb_eq_zero (fun p hp' => hp ⟨p, hp'⟩) _
  exact ⟨extendZero_restrictSeq (h _ fun p hp => (hroom.zero j q hq p hp).1),
    extendZero_restrictSeq (h _ fun p hp => (hroom.zero j q hq p hp).2)⟩

/-- The radial coordinates of a point of a link. -/
theorem IsLinkRoom.radial_linkEmb (hroom : IsLinkRoom X.toStructured i x M N)
    (hq : (x, q) ∈ X.toStructured.linkVectors i j) (m : Fin (i : ℕ)) :
    (linkBandCoords N i.isLt).radial m (restrictSeq N (linkEmb k i q.1)) =
      q.1 (radialCoord i m) := by
  show radialFunctional N k m _ = _
  rw [radialFunctional_apply, (hroom.extendZero_linkEmb hq).1,
    ← Collar.linkCoord_radialCoord m.isLt i.isLt.le]
  exact linkEmb_apply_linkCoord i.isLt.le _ _

variable (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n) (hroom : IsLinkRoom X.toStructured i x M N)

include hX hroom in
/-- **The points of the link** are those of the double with non-negative radial coordinates. -/
theorem IsLinkRoom.mem_nonneg_iff {y : Fin N → ℝ} :
    y ∈ linkDouble X.toStructured i x N j ∩ (linkBandCoords N i.isLt).nonneg j ↔
      ∃ v, (x, (v, (0 : ℕ → ℝ))) ∈ X.toStructured.linkVectors i j ∧
        y = restrictSeq N (linkEmb k i v) := by
  have hXf := SingularityShape.isLinkFibre_toStructured hX i
  constructor
  · rintro ⟨⟨v, hv, hmem⟩, hpos⟩
    have hy : y = restrictSeq N (linkEmb k i v) := by rw [← hv, restrictSeq_extendZero]
    have hp : ∀ p' < (i : ℕ) - (j : ℕ), 0 ≤ v p' := fun p' hp => by
      obtain ⟨m', rfl, hj⟩ : ∃ m' : Fin (i : ℕ), radialCoord i m' = p' ∧ j ≤ m'.castSucc := by
        refine ⟨⟨(i : ℕ) - 1 - p', by omega⟩, by unfold radialCoord; simp only; omega, ?_⟩
        show (j : ℕ) ≤ (i : ℕ) - 1 - p'
        omega
      have h0 : 0 ≤ radialFunctional N k m' y := hpos m' hj
      rw [radialFunctional_apply, hv, ← Collar.linkCoord_radialCoord m'.isLt i.isLt.le,
        linkEmb_apply_linkCoord i.isLt.le] at h0
      exact h0
    rw [StrataSmoothing.foldSeq_of_nonneg hp] at hmem
    exact ⟨v, hmem, hy⟩
  · rintro ⟨v, hv, rfl⟩
    have hp : ∀ p < (i : ℕ) - (j : ℕ), 0 ≤ v p := fun p hp =>
      StrataSmoothing.radial_nonneg_of_mem_linkVectors hXf hv hp
    refine ⟨⟨v, (hroom.extendZero_linkEmb hv).1, by
      rwa [StrataSmoothing.foldSeq_of_nonneg hp]⟩, fun m hm => ?_⟩
    rw [hroom.radial_linkEmb hv]
    exact hp _ (by
      have := m.isLt
      have : (j : ℕ) ≤ m := hm
      unfold radialCoord
      omega)

include hX hk hroom in
/-- **The vectors of the link** are the tangents of the double there. -/
theorem IsLinkRoom.mem_span_iff {v : ℕ → ℝ}
    (hv : (x, (v, (0 : ℕ → ℝ))) ∈ X.toStructured.linkVectors i j) {u : Fin N → ℝ} :
    u ∈ Submodule.span ℝ (tangentConeAt ℝ (linkDouble X.toStructured i x N j)
        (restrictSeq N (linkEmb k i v))) ↔
      ∃ w, (x, (v, w)) ∈ X.toStructured.linkVectors i j ∧ u = restrictSeq N (linkEmb k i w) := by
  have hXf := SingularityShape.isLinkFibre_toStructured hX i
  rw [mem_span_tangentConeAt_linkDouble hXf (i.isLt.trans_le hk) hroom
    (hroom.extendZero_linkEmb hv).1 ((hroom.mem_nonneg_iff hX).2 ⟨v, hv, rfl⟩).1
    fun _ hp => StrataSmoothing.radial_nonneg_of_mem_linkVectors hXf hv hp]
  constructor
  · rintro ⟨w, hw, hmem⟩
    exact ⟨w, hmem, by rw [← hw, restrictSeq_extendZero]⟩
  · rintro ⟨w, hmem, rfl⟩
    exact ⟨w, (hroom.extendZero_linkEmb hmem).2, hmem⟩

end CobordismSingularities.Extend

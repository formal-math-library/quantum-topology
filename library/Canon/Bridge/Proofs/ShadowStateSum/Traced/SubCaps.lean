import Canon.Bridge.Proofs.ShadowStateSum.Traced.SubLegs
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.CapsTraced

/-!
# The meridian and the caps of some strands of a pair traced

Above the last step a link whose points are those of the arches of the strands `S` and of the
meridians round pairs with such a strand traces the word that puts a meridian round these strands
of the left side of a pair and closes them by nested caps with the mirrored strands of the right.

## Main definitions

* `Canon.ShadowRow.subPairCrossings`: the crossings of a pair.

## Main results

* `Canon.ShadowRow.traced_subMeridian`, `Canon.ShadowRow.traced_subPair`;
* `Canon.ShadowRow.exists_mem_subPairCrossings`, `Canon.ShadowRow.subPairCrossings_nodup`.
-/

noncomputable section

namespace Canon.ShadowRow

open Set Real SlicedTangle
open ChainMail (IsStrandPlacement legStrand legPoint archStrand archShadow archHeight archRadius
  archRadius_mem archCentre archStrand_mirror legStrand_eq_archStrand stepStart
  twentyFive_le_stepStart groundPoint_legStrand_final pairMeridian pairMeridian_inj
  pairMeridian_periodic meridianShadow meridianShadow_eq meridianShadow_snd meridianShadow_eq_iff
  archShadow_eq_meridianShadow_iff groundPoint_archStrand groundPoint_meridianPath
  hasDerivAt_meridianShadow hasDerivAt_groundPoint_final depth_lt_pairMeridian_iff joinHeight
  meridianPath meridianPath_periodic meridianHeight meridianHeight_mem crossingAngle
  crossingAngle_props meetingAngle meetingAngle_mem strictAntiOn_meetingAngle
  cos_eq_iff_meetingAngle meridianArchParameter archRise neg_one_le_archRise archRise_of_one_le
  archRise_of_le_neg_one isSimplePoint_archStrand isSimplePoint_leg_high ringedPoint
  pairCrossings pairCrossings_nodup crossBundles meridian nestedCaps traced_nestedCaps)

universe u v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {β : Type u} [DecidableEq β] {n : ℕ} (S : β → List (Fin n)) (D : Fin n → ℝ × ℝ)
  (L L' : List β)

/-- The crossings of a pair: the strands over the meridian below, under it above. -/
def subPairCrossings (x : β) : List (E × E) :=
  braidCrossings true (S x) [()]
      (fun m _ => ringedPoint D L L' x (-crossingAngle D m) m)
      (fun m _ => meridianPath L' x (crossingAngle D m)) ++
    braidCrossings true [()] (S x) (fun _ m => meridianPath L' x (-crossingAngle D m))
      (fun _ m => ringedPoint D L L' x (crossingAngle D m) m)

variable {S D L L'} {K : Link} (hD : IsStrandPlacement D) (hp : L.Perm L') (hn : L'.Nodup)
  (hS : ∀ y, (S y).Pairwise (· < ·))
  (hhigh : ∀ q ∈ K.image, stepStart L'.length ≤ (groundPoint q).2 → ∃ x ∈ L', L'.idxOf x % 2 = 0 ∧
    ((∃ m ∈ S x, ∃ t, q = archStrand D L' x m t) ∨
      (∃ θ, q = pairMeridian L' (L'.idxOf x) θ) ∧ S x ≠ []))

include hp hhigh in
/-- Forgetting which strands the arches carry. -/
theorem forget_high (q : E) (hq : q ∈ K.image) (h : stepStart L'.length ≤ (groundPoint q).2) :
    ∃ x ∈ L, L'.idxOf x % 2 = 0 ∧ ((∃ m t, q = archStrand D L' x m t) ∨
      ∃ θ, q = pairMeridian L' (L'.idxOf x) θ) := by
  obtain ⟨x, hx, hx2, ⟨m, -, t, e⟩ | ⟨e, -⟩⟩ := hhigh q hq h
  exacts [⟨x, hp.mem_iff.2 hx, hx2, .inl ⟨m, t, e⟩⟩, ⟨x, hp.mem_iff.2 hx, hx2, .inr e⟩]

include hD hp hn hS hhigh

omit hp hn hS in
/-- A meridian is simple but at its meetings with the bundle it rings. -/
theorem isSimplePoint_subMeridian {x : β} (hx2 : L'.idxOf x % 2 = 0) {s : ℝ}
    (hxL : x ∈ L') (hne : ∀ m ∈ S x, 3 / 40 * cos s ≠ (D m).1) :
    K.IsSimplePoint (meridianPath L' x s) := by
  refine Link.isSimplePoint_of_forall fun q hq eq => ?_
  have hh : stepStart L'.length ≤ (groundPoint (meridianPath L' x s)).2 := by
    rw [groundPoint_meridianPath, meridianShadow_snd]
    linarith [(meridianHeight_mem (L' := L') (-s)).1]
  obtain ⟨y, hy, hy2, h | h⟩ := hhigh q hq (eq ▸ hh)
  · obtain ⟨m, hm, t, rfl⟩ := h
    rw [groundPoint_meridianPath, groundPoint_archStrand] at eq
    obtain ⟨exy, hc, -⟩ :=
      (archShadow_eq_meridianShadow_iff L' hx2 (hD.abs_fst_le m)).1 eq
    rw [if_pos hy2, cos_neg] at hc
    obtain rfl : x = y := (List.idxOf_inj hxL).1 (by omega)
    exact absurd hc (hne m hm)
  · obtain ⟨⟨θ, rfl⟩, -⟩ := h
    rw [groundPoint_meridianPath, show groundPoint (pairMeridian L' (L'.idxOf y) θ) =
      meridianShadow L' (L'.idxOf y) θ by rw [meridianShadow_eq]; rfl] at eq
    obtain ⟨e, k, hk⟩ := (meridianShadow_eq_iff L').1 eq
    rw [meridianPath, hk, e]
    exact ((pairMeridian_periodic (L'.idxOf x)).int_mul k θ).symm


variable (hfib : ∀ a : β × Fin n, a.1 ∈ L → ∀ h ∈ Icc (25 : ℝ) (stepStart L'.length),
    ∀ q ∈ K.image, groundPoint q = groundPoint (legStrand D L L' a.1 a.2 h) →
      ∃ b : β × Fin n, b.1 ∈ L ∧ b.2 ∈ S b.1 ∧ q = legStrand D L L' b.1 b.2 h)
include hfib

omit hS in
/-- Above the last line a leg is simple but at its meetings with the meridian. -/
theorem isSimplePoint_subLeg_top {z : β} (hz : z ∈ L') {m : Fin n} {h : ℝ}
    (hm : m ∈ S z) (h₀ : subLineHeight S L L' L'.length z < h)
    (h₁ : h ≤ archHeight L' - archRadius (L'.idxOf z) (D m).1)
    (hmate : L'.idxOf z % 2 = 1 → ∃ x ∈ L', L'.idxOf z = L'.idxOf x + 1)
    (hne : L'.idxOf z % 2 = 0 → h ≠ meridianHeight L' (crossingAngle D m) ∧
      h ≠ meridianHeight L' (-crossingAngle D m)) :
    K.IsSimplePoint (legStrand D L L' z m h) := by
  rcases le_or_gt (stepStart L'.length) h with hh | hh
  · exact isSimplePoint_leg_high hD hp (forget_high hp hhigh) hz hh h₁ hmate hne
  · exact isSimplePoint_above_subLine hD hp hn hfib le_rfl (a := (z, m)) (hp.mem_iff.2 hz) hm h₀ hh.le


variable {x y : β} (hx : x ∈ L') (hy : y ∈ L') (hx2 : L'.idxOf x % 2 = 0)
  (hxy : L'.idxOf y = L'.idxOf x + 1) {d d' : Fin n → Bool}
  (hleft : ∀ m ∈ S x, K.Follows (d m) (legStrand D L L' x m)
    (Ico 25 (archHeight L' - archRadius (L'.idxOf x) (D m).1)))
  (hright : ∀ m ∈ S y, K.Follows (d' m) (legStrand D L L' y m)
    (Ico 25 (archHeight L' - archRadius (L'.idxOf y) (D m).1)))
  (hrev : ∀ m, d' m.rev = !d m) (hrevS : ∀ m, m.rev ∈ S y ↔ m ∈ S x)
  (harch : ∀ m ∈ S x, K.Follows (d m) (archStrand D L' x m) (Ioo (-3 / 2) (3 / 2)))
  (hmer : K.Follows true (meridianPath L' x) univ)
include hx hy hx2 hxy hleft hright hrev hrevS harch hmer

omit hmer hS in
/-- The cap over a strand of the left bundle: from above its meridian over the arch down to the
last line of the right bundle. -/
theorem dirLeads_subOver {m : Fin n} (hm : m ∈ S x) :
    K.DirLeads (d m) (legStrand D L L' x m (stepStart L'.length + 3 / 2))
      (subLinePoint S D L L' L'.length (y, m.rev)) := by
  have hy2 : L'.idxOf y % 2 ≠ 0 := by omega
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)
  set r := archRadius (L'.idxOf x) (D m).1 with hr
  have er : archRadius (L'.idxOf y) (D m.rev).1 = r := by
    rw [hr, archRadius, archRadius, if_neg hy2, if_pos hx2, hD.rev m, sub_eq_add_neg]
  have hA := twentyFive_le_stepStart L'.length
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  -- the leg meets the arch at the parameters ±5/4
  have eL : legStrand D L L' x m (archHeight L' - 5 / 4 * r) = archStrand D L' x m (-(5 / 4)) := by
    rw [legStrand_eq_archStrand hD hp x m (by linarith) (by linarith), if_pos hx2, ← hr]
    congr 1
    field_simp
    ring
  have eR : legStrand D L L' y m.rev (archHeight L' - 5 / 4 * r) = archStrand D L' x m (5 / 4) := by
    rw [legStrand_eq_archStrand hD hp y m.rev (by linarith) (by linarith), if_neg hy2, er,
      archStrand_mirror hD hx2 hxy]
    congr 1
    field_simp
    ring
  have sL : K.IsSimplePoint (legStrand D L L' x m (archHeight L' - 5 / 4 * r)) := by
    refine isSimplePoint_leg_high hD hp (forget_high hp hhigh) hx (by linarith) (by linarith) (by omega)
      fun _ => ⟨?_, ?_⟩ <;> intro e
    · linarith [(meridianHeight_mem (L' := L') (crossingAngle D m)).2]
    · linarith [(meridianHeight_mem (L' := L') (-crossingAngle D m)).2]
  have sR : K.IsSimplePoint (legStrand D L L' y m.rev (archHeight L' - 5 / 4 * r)) :=
    isSimplePoint_leg_high hD hp (forget_high hp hhigh) hy (by linarith) (by rw [er]; linarith)
      (fun _ => ⟨x, hx, hxy⟩) fun h => absurd h hy2
  have d₁ := (hleft m hm).dirLeads (a := stepStart L'.length + 3 / 2)
    (b := archHeight L' - 5 / 4 * r) (by linarith)
    (fun s hs => ⟨by linarith [hs.1], by rw [← hr]; linarith [hs.2]⟩) fun s hs => by
      refine isSimplePoint_leg_high hD hp (forget_high hp hhigh) hx (by linarith [hs.1]) (by linarith [hs.2])
        (by omega) fun _ => ⟨?_, ?_⟩ <;> intro e
      · linarith [(meridianHeight_mem (L' := L') (crossingAngle D m)).2, hs.1]
      · linarith [(meridianHeight_mem (L' := L') (-crossingAngle D m)).2, hs.1]
  have d₂ := (harch m hm).dirLeads (a := -(5 / 4)) (b := 5 / 4) (by norm_num)
    (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) fun s hs => by
      have hlow : stepStart L'.length + 3 / 2 < (groundPoint (archStrand D L' x m s)).2 := by
        rw [groundPoint_archStrand]
        show _ < archHeight L' + archRadius (L'.idxOf x) (D m).1 * archRise s
        rw [← hr]
        rcases le_or_gt |s| 1 with h | h
        · nlinarith [neg_one_le_archRise h]
        · rcases lt_abs.1 h with h | h
          · rw [archRise_of_one_le h.le]; nlinarith [hs.2]
          · rw [archRise_of_le_neg_one (by linarith)]; nlinarith [hs.1]
      refine isSimplePoint_archStrand hD (forget_high hp hhigh) hx hx2 m (by linarith) fun θ hc e => ?_
      have := congrArg (fun q => (groundPoint q).2) (rfl : archStrand D L' x m s = _)
      rw [e, groundPoint_archStrand] at hlow
      have := (archShadow_eq_meridianShadow_iff L' hx2 (hD.abs_fst_le m)).2
        ⟨rfl, by rwa [if_pos hx2], rfl⟩
      rw [this, meridianShadow_snd] at hlow
      linarith [(meridianHeight_mem (L' := L') θ).2]
  have hlh := subLineHeight_le (S := S) (L := L) (L' := L') L'.length y
  have d₃ := ((hright m.rev ((hrevS m).2 hm)).dirLeads (a := subLineHeight S L L' L'.length y)
    (b := archHeight L' - 5 / 4 * r) (by linarith)
    (fun s hs => ⟨by linarith [hs.1], by rw [er]; linarith [hs.2]⟩) fun s hs =>
      isSimplePoint_subLeg_top hD hp hn hhigh hfib hy ((hrevS m).2 hm) hs.1 (by rw [er]; linarith [hs.2])
        (fun _ => ⟨x, hx, hxy⟩) fun h => absurd h hy2).symm
  rw [show (!d' m.rev) = d m by rw [hrev, Bool.not_not]] at d₃
  rw [eR] at d₃ sR
  rw [eL] at d₁ sL
  exact (d₁.trans d₂ sL).trans d₃ sR


variable {κ : Type v}

omit hy hxy hright hrev harch hrevS in
/-- The meridian word round the left bundle. -/
theorem traced_subMeridian {s : List (TangleEnd κ)} {e : Fin n → TangleEnd κ}
    (hne₀ : S x ≠ []) (hs : (S x).map e = s) (he : ∀ m ∈ S x, (e m).2 = d m) (δ : κ) :
    Traced K (meridian (Coupon := NoCoupon κ) s δ).slices
      ((S x).map fun m => subLinePoint S D L L' L'.length (x, m))
      ((S x).map fun m => legStrand D L L' x m (stepStart L'.length + 3 / 2))
      (subPairCrossings S D L L' x) := by
  subst hs
  set T := S x with hTdef
  have hT : T ≠ [] := hne₀
  have hTlt : T.Pairwise (· < ·) := hS x
  obtain ⟨hφ, hanti⟩ := crossingAngle_props hD
  have hxL : x ∈ L := hp.mem_iff.2 hx
  set a := meetingAngle (1 / 16) / 2 with ha
  have h16 : meetingAngle (1 / 16) ∈ Ioo 0 π := meetingAngle_mem (by norm_num)
  have ha0 : 0 < a ∧ ∀ m, a < crossingAngle D m := by
    refine ⟨by linarith [h16.1], fun m => ?_⟩
    have hm := abs_le.1 (hD.abs_le m).1
    have : meetingAngle (1 / 16) ≤ crossingAngle D m :=
      strictAntiOn_meetingAngle.antitoneOn hm ⟨by norm_num, le_rfl⟩ hm.2
    linarith [h16.1]
  have haπ : a < π := by linarith [h16.1, h16.2, pi_pos]
  have hfree : ∀ t : ℝ, |t| < π + 1 → (∀ m ∈ T, t ≠ crossingAngle D m ∧ t ≠ -crossingAngle D m) →
      -π < t → t ≤ π → K.IsSimplePoint (meridianPath L' x t) := fun t _ hne h₀ h₁ =>
    isSimplePoint_subMeridian hD hhigh hx2 hx fun m hm hc =>
      ((cos_eq_iff_meetingAngle (hD.abs_le m).1 ⟨h₀, h₁⟩).1 hc).elim (hne m hm).1 (hne m hm).2
  have hsimp : ∀ t, (t = 0 ∨ t = a ∨ t = -a ∨ t = π) →
      K.IsSimplePoint (meridianPath L' x t) := fun t ht => by
    refine hfree t ?_ (fun m _ => ?_) ?_ ?_
    · rcases ht with rfl | rfl | rfl | rfl <;>
        rw [abs_lt] <;> constructor <;> linarith [ha0.1, haπ, pi_pos]
    · have := ha0.2 m
      have := (hφ m).1.2
      rcases ht with rfl | rfl | rfl | rfl <;> constructor <;> intro e <;> linarith [pi_pos]
    all_goals rcases ht with rfl | rfl | rfl | rfl <;> linarith [ha0.1, haπ, pi_pos]
  have hπ : meridianPath L' x (-π) = meridianPath L' x π := by
    rw [← meridianPath_periodic x (-π), show -π + 2 * π = π by ring]
  set low := fun m => legStrand D L L' x m (stepStart L'.length + 1) with hlow
  set up := fun m => legStrand D L L' x m (stepStart L'.length + 3 / 2) with hup
  have hA := twentyFive_le_stepStart L'.length
  have hJ : joinHeight L' = stepStart L'.length + 1 := rfl
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  have mh : ∀ m, meridianHeight L' (-crossingAngle D m) < stepStart L'.length + 1 ∧
      stepStart L'.length + 1 < meridianHeight L' (crossingAngle D m) ∧
      stepStart L'.length < meridianHeight L' (-crossingAngle D m) ∧
      meridianHeight L' (crossingAngle D m) < stepStart L'.length + 3 / 2 := fun m => by
    have h₁ := (meridianHeight_mem (L' := L') (-crossingAngle D m)).1
    have h₂ := (meridianHeight_mem (L' := L') (crossingAngle D m)).2
    simp only [meridianHeight, sin_neg, hJ] at h₁ h₂ ⊢
    exact ⟨by linarith [(hφ m).2.1], by linarith [(hφ m).2.1], by linarith, by linarith⟩
  have hsLow : ∀ m, K.IsSimplePoint (low m) := fun m => by
    have := archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)
    refine isSimplePoint_leg_high hD hp (forget_high hp hhigh) hx (by linarith) (by linarith [this.2]) (by omega)
      fun _ => ⟨?_, ?_⟩ <;> intro e <;> linarith [mh m]
  have hsUp : ∀ m, K.IsSimplePoint (up m) := fun m => by
    have := archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)
    refine isSimplePoint_leg_high hD hp (forget_high hp hhigh) hx (by linarith) (by linarith [this.2]) (by omega)
      fun _ => ⟨?_, ?_⟩ <;> intro e <;> linarith [mh m]
  have hint : ∀ m, Icc (subLineHeight S L L' L'.length x) (stepStart L'.length + 3 / 2) ⊆
      Ico 25 (archHeight L' - archRadius (L'.idxOf x) (D m).1) := fun m t ht => by
    have hr := (archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)).2
    constructor <;> linarith [ht.1, ht.2, (subLineHeight_le (S := S) (L := L) (L' := L') L'.length x).2]
  -- the meridian under the bundle
  have h₁ : Traced K (SlicedTangle.braidWord true (T.map e) [(δ, true)])
      (T.map (fun m => subLinePoint S D L L' L'.length (x, m)) ++ [meridianPath L' x a])
      ([meridianPath L' x π] ++ T.map low)
      (braidCrossings true T [()] (fun m _ => ringedPoint D L L' x (-crossingAngle D m) m)
        (fun m _ => meridianPath L' x (crossingAngle D m))) := by
    refine Traced.braidWord true e (fun _ : Unit => (δ, true)) [()]
      (ps := fun m => subLinePoint S D L L' L'.length (x, m)) (pt := fun _ => meridianPath L' x a)
      (qs := low) T (qt := fun _ => meridianPath L' x π)
      (fun m _ => isSimplePoint_subLinePoint hD hp hn hfib le_rfl (a := (x, m)) hxL)
      (fun _ _ => hsimp a (by simp)) (fun m hm => ?_) (fun _ _ => ?_) fun m hm _ _ => ?_
    · rw [he m hm]
      refine (hleft m (by assumption)).visits (a := subLineHeight S L L' L'.length x) (b := stepStart L'.length + 1)
        (fun t ht => hint m ⟨ht.1, by linarith [ht.2]⟩)
        (ts := [meridianHeight L' (-crossingAngle D m)]) (by simp) ?_ (fun t ht hne => ?_) (hsLow m)
      · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff,
          implies_true, List.Pairwise.nil, and_true]
        have := mh m
        have := (subLineHeight_le (S := S) (L := L) (L' := L') L'.length x).1
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
      · refine isSimplePoint_subLeg_top hD hp hn hhigh hfib hx (by assumption) ht.1 ?_ (by omega) fun _ => ⟨?_, ?_⟩
        · linarith [ht.2, (archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)).2]
        · linarith [ht.2, mh m]
        · exact fun e => hne (by simp [e])
    · show K.Visits true (meridianPath L' x a)
        (T.reverse.map fun m => meridianPath L' x (crossingAngle D m))
        (meridianPath L' x π)
      rw [show (fun m => meridianPath L' x (crossingAngle D m)) =
        meridianPath L' x ∘ crossingAngle D from rfl, ← List.map_map]
      refine hmer.visits (fun _ _ => mem_univ _) (by simpa using hT) ?_ (fun t ht hne => ?_)
        (hsimp π (by simp))
      · simp only [List.pairwise_cons, List.pairwise_append, List.pairwise_map,
          List.pairwise_reverse, List.mem_append, List.mem_map, List.mem_reverse,
          List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          List.Pairwise.nil, and_true, true_and]
        refine ⟨?_, hTlt.imp fun {i j} h => hanti h, ?_⟩
        · rintro t (⟨m, -, rfl⟩ | rfl)
          exacts [ha0.2 m, haπ]
        · rintro t ⟨m, -, rfl⟩ _ rfl
          exact (hφ m).1.2
      · refine hfree t (abs_lt.2 ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩)
          (fun m hm => ⟨fun e => hne ?_, by linarith [ht.1, (hφ m).1.1]⟩)
          (by linarith [ht.1, pi_pos]) ht.2.le
        subst e
        exact List.mem_map_of_mem (List.mem_reverse.2 hm)
    · refine ⟨?_, ?_, ?_⟩
      · rw [groundPoint_meridianPath, ringedPoint,
          (groundPoint_legStrand_final hp x m (mh m).2.2.1.le).1]
        simp only [meridianShadow, meridianHeight, cos_neg, sin_neg, (hφ m).2.2]
      · rw [if_pos rfl, ringedPoint, (groundPoint_legStrand_final hp x m (mh m).2.2.1.le).2,
          meridianPath]
        exact (depth_lt_pairMeridian_iff L' (hD.neg m)
          (hD.sq_add_sq_le m) (by rw [cos_neg]; exact (hφ m).2.2)).2.2
            (by rw [sin_neg]; linarith [(hφ m).2.1])
      · rw [he m hm]
        refine Link.Follows.turnsLeft (hleft m (by assumption)) hmer
          (hint m ⟨((subLineHeight_le L'.length x).1.trans_lt (mh m).2.2.1).le,
            by linarith [mh m]⟩) (mem_univ _)
          (hasDerivAt_groundPoint_final hp x m (mh m).2.2.1)
          (by
            simp only [groundPoint_meridianPath]
            exact (hasDerivAt_meridianShadow L' _ _).scomp _ (hasDerivAt_neg _)) ?_
        simp only [Link.planeCross, sin_neg, cos_neg, Prod.smul_mk, smul_eq_mul]
        linarith [(hφ m).2.1]
  -- the meridian over the bundle
  have h₂ : Traced K (SlicedTangle.braidWord true [(δ, true)] (T.map e))
      ([meridianPath L' x π] ++ T.map low) (T.map up ++ [meridianPath L' x (-a)])
      (braidCrossings true [()] T (fun _ m => meridianPath L' x (-crossingAngle D m))
        (fun _ m => ringedPoint D L L' x (crossingAngle D m) m)) := by
    refine Traced.braidWord true (fun _ : Unit => (δ, true)) e T
      (ps := fun _ => meridianPath L' x π) (pt := low) (qs := fun _ => meridianPath L' x (-a))
      [()] (qt := up) (fun _ _ => hsimp π (by simp)) (fun m _ => hsLow m) (fun _ _ => ?_)
      (fun m hm => ?_) fun _ _ m hm => ?_
    · rw [← hπ]
      show K.Visits true (meridianPath L' x (-π))
        (T.map fun m => meridianPath L' x (-crossingAngle D m))
        (meridianPath L' x (-a))
      rw [show (fun m => meridianPath L' x (-crossingAngle D m)) =
        meridianPath L' x ∘ fun m => -crossingAngle D m from rfl, ← List.map_map]
      refine hmer.visits (fun _ _ => mem_univ _) (by simpa using hT) ?_ (fun t ht hne => ?_)
        (hsimp (-a) (by simp))
      · simp only [List.pairwise_cons, List.pairwise_append, List.pairwise_map,
          List.mem_append, List.mem_map, List.mem_singleton, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, true_and]
        refine ⟨?_, hTlt.imp fun {i j} h => neg_lt_neg (hanti h), ?_⟩
        · rintro t (⟨m, -, rfl⟩ | rfl)
          exacts [neg_lt_neg (hφ m).1.2, neg_lt_neg haπ]
        · rintro t ⟨m, -, rfl⟩ _ rfl
          exact neg_lt_neg (ha0.2 m)
      · refine hfree t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2, pi_pos, ha0.1]⟩)
          (fun m hm => ⟨by linarith [ht.2, (hφ m).1.1, ha0.1], fun e => hne ?_⟩)
          (by linarith [ht.1]) (by linarith [ht.2, pi_pos, ha0.1])
        subst e
        exact List.mem_map.2 ⟨m, by assumption, rfl⟩
    · rw [he m hm]
      refine (hleft m (by assumption)).visits (a := stepStart L'.length + 1) (b := stepStart L'.length + 3 / 2)
        (fun t ht => hint m ⟨by linarith [ht.1, (subLineHeight_le (S := S) (L := L) (L' := L') L'.length x).1],
          ht.2⟩) (ts := [meridianHeight L' (crossingAngle D m)]) (by simp) ?_ (fun t ht hne => ?_)
        (hsUp m)
      · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff,
          implies_true, List.Pairwise.nil, and_true]
        have := mh m
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
      · refine isSimplePoint_leg_high hD hp (forget_high hp hhigh) hx (by linarith [ht.1]) ?_ (by omega)
          fun _ => ⟨fun e => hne (by simp [e]), by linarith [ht.1, mh m]⟩
        linarith [ht.2, (archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)).2]
    · have hh : stepStart L'.length < meridianHeight L' (crossingAngle D m) := by linarith [mh m]
      refine ⟨?_, ?_, ?_⟩
      · rw [groundPoint_meridianPath, neg_neg, ringedPoint,
          (groundPoint_legStrand_final hp x m hh.le).1]
        simp only [meridianShadow, meridianHeight, (hφ m).2.2]
      · rw [if_pos rfl, ringedPoint, (groundPoint_legStrand_final hp x m hh.le).2, meridianPath,
          neg_neg]
        exact (depth_lt_pairMeridian_iff L' (hD.neg m)
          (hD.sq_add_sq_le m) (hφ m).2.2).1.2 (hφ m).2.1
      · rw [he m hm]
        refine Link.Follows.turnsLeft hmer (hleft m (by assumption)) (mem_univ _)
          (hint m ⟨((subLineHeight_le L'.length x).1.trans_lt hh).le, by linarith [mh m]⟩)
          (by
            simp only [groundPoint_meridianPath]
            exact (hasDerivAt_meridianShadow L' _ _).scomp _ (hasDerivAt_neg _))
          (hasDerivAt_groundPoint_final hp x m hh) ?_
        simp only [Link.planeCross, neg_neg, Prod.smul_mk, smul_eq_mul]
        linarith [(hφ m).2.1]
  have hline : ∀ p ∈ T.map (fun m => subLinePoint S D L L' L'.length (x, m)), K.IsSimplePoint p := by
    simp only [List.mem_map]
    rintro p ⟨m, -, rfl⟩
    exact isSimplePoint_subLinePoint hD hp hn hfib le_rfl (a := (x, m)) hxL
  have hUp : ∀ p ∈ T.map up, K.IsSimplePoint p := by
    simp only [List.mem_map]
    rintro p ⟨m, -, rfl⟩
    exact hsUp m
  have hlead : ∀ b c, b < c → (-a ≤ b ∧ c ≤ a) →
      K.DirLeads true (meridianPath L' x b) (meridianPath L' x c) := fun b c hbc h =>
    hmer.dirLeads hbc (fun _ _ => mem_univ _) fun t ht => by
      refine hfree t (abs_lt.2 ⟨?_, ?_⟩) (fun m _ => ⟨?_, ?_⟩) ?_ ?_ <;>
        first
          | linarith [ht.1, ht.2, h.1, h.2, ha0.1, haπ, pi_pos]
          | (intro e; linarith [ht.1, ht.2, h.1, h.2, ha0.2 m])
  have hne : ∀ b c, b ≠ c → (-a ≤ b ∧ b ≤ a ∧ -a ≤ c ∧ c ≤ a) →
      meridianPath L' x b ≠ meridianPath L' x c := fun b c hbc h e => by
    obtain ⟨-, k, hk⟩ := pairMeridian_inj e
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      linarith [mul_le_mul_of_nonneg_right hk1 (by linarith [pi_pos] : (0 : ℝ) ≤ 2 * π),
        h.1, h.2.1, h.2.2.1, h.2.2.2, haπ]
    · simp at hk
      exact hbc (by linarith)
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith [mul_le_mul_of_nonneg_right hk1 (by linarith [pi_pos] : (0 : ℝ) ≤ 2 * π),
        h.1, h.2.1, h.2.2.1, h.2.2.2, haπ]
  -- the minimum and the maximum
  have c₁ : TracedSlice K ⟨T.map e, .cup (δ, true), []⟩
      (T.map fun m => subLinePoint S D L L' L'.length (x, m))
      (T.map (fun m => subLinePoint S D L L' L'.length (x, m)) ++
        [meridianPath L' x a, meridianPath L' x 0]) [] := by
    refine ⟨fun p hp' => ?_, T.map (fun m => subLinePoint S D L L' L'.length (x, m)), [], [],
      T.map (fun m => subLinePoint S D L L' L'.length (x, m)),
      [meridianPath L' x a, meridianPath L' x 0], [], by simp, by simp,
      TracedStrands.refl (by simp), .nil, _, _, rfl, rfl, rfl, hne _ _ ha0.1.ne' (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [ha0.1]), ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with hp' | hp' | rfl | rfl
      exacts [hline p hp', hline p hp', hsimp a (by simp), hsimp 0 (by simp)]
    · exact hlead 0 a ha0.1 ⟨by linarith [ha0.1], le_rfl⟩
  have c₂ : TracedSlice K ⟨T.map e, .cap (δ, true), []⟩
      (T.map up ++ [meridianPath L' x (-a), meridianPath L' x 0]) (T.map up) [] := by
    refine ⟨fun p hp' => ?_, T.map up, [meridianPath L' x (-a), meridianPath L' x 0], [],
      T.map up, [], [], by simp, by simp, TracedStrands.refl (by simp), .nil, _, _, rfl, rfl, rfl,
      hne _ _ (by linarith [ha0.1]) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [ha0.1]), ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with (hp' | rfl | rfl) | hp'
      exacts [hUp p hp', hsimp (-a) (by simp), hsimp 0 (by simp), hUp p hp']
    · exact hlead (-a) 0 (by linarith [ha0.1]) ⟨le_rfl, ha0.1.le⟩
  have hw := fun {w P Q X} (h : Traced K (κ := κ) w P Q X) =>
    h.whisker (l := []) (r := [(δ, false)]) (Pl := []) (Pr := [meridianPath L' x 0]) rfl rfl
      (by simp) (by simpa using hsimp 0 (by simp))
  have hm₁ := hw h₁
  have hm₂ := hw h₂
  simp only [List.nil_append, List.append_assoc, List.singleton_append] at hm₁ hm₂
  have key := Traced.cons (X := []) c₁ (hm₁.append (hm₂.append
    (Traced.cons (X := []) c₂ (.nil _))))
  simp only [List.nil_append, List.append_nil] at key
  simpa [meridian, subPairCrossings, hTdef, slices_comp, ofGenerator, Slice.whisker, crossBundles] using key


omit hmer hD hp hhigh hn hfib hx hy hx2 hxy hleft hright hrev harch [DecidableEq β] in
/-- The strands of the right side mirror those of the left. -/
theorem map_rev_reverse : (S x).reverse.map Fin.rev = S y := by
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => absurd h' h.asymm) ?_ (hS y) ?_
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact (hS x).imp fun h => Fin.rev_lt_rev.2 h
  · refine (List.perm_ext_iff_of_nodup ((List.nodup_reverse.2 (hS x).nodup).map Fin.rev_injective)
      (hS y).nodup).2 fun m => ?_
    simp only [List.mem_map, List.mem_reverse]
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ (hrevS a).2 ha,
      fun hm => ⟨m.rev, (hrevS m.rev).1 (by rwa [Fin.rev_rev]), Fin.rev_rev m⟩⟩

/-- **The meridian and the caps of the strands of a pair are traced.** -/
theorem traced_subPair (hne₀ : S x ≠ []) {e : Fin n → TangleEnd κ}
    (he : ∀ m ∈ S x, (e m).2 = d m) (δ : κ) :
    Traced K ((meridian (Coupon := NoCoupon κ) ((S x).map e) δ).slices.map
          (Slice.whisker · [] (((S x).map e).reverse.map TangleEnd.flip)) ++
        nestedCaps ((S x).map e).reverse)
      ((subRow S [x, y]).map (subLinePoint S D L L' L'.length)) [] (subPairCrossings S D L L' x) := by
  have hm := traced_subMeridian hD hp hn hS hhigh hfib hx hx2 hleft hmer (e := e)
    (s := (S x).map e) hne₀ rfl he δ
  have hyL : y ∈ L := hp.mem_iff.2 hy
  set P := fun m => subLinePoint S D L L' L'.length (y, m) with hP
  set U := fun m => legStrand D L L' x m (stepStart L'.length + 3 / 2)
  have hPs : ∀ m, K.IsSimplePoint (P m) := fun m =>
    isSimplePoint_subLinePoint hD hp hn hfib le_rfl (a := (y, m)) hyL
  have hA := twentyFive_le_stepStart L'.length
  have hUs : ∀ m, K.IsSimplePoint (U m) := fun m => by
    have := archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)
    have h₁ := (meridianHeight_mem (L' := L') (crossingAngle D m)).2
    have h₂ := (meridianHeight_mem (L' := L') (-crossingAngle D m)).2
    refine isSimplePoint_leg_high hD hp (forget_high hp hhigh) hx (by linarith) ?_ (by omega)
      fun _ => ⟨?_, ?_⟩
    · simp only [archHeight]; linarith [this.2]
    all_goals intro e; linarith
  have hd := fun m (hm : m ∈ S x) =>
    dirLeads_subOver hD hp hn hhigh hfib hx hy hx2 hxy hleft hright hrev hrevS harch hm
  have hne : ∀ m, U m ≠ P m.rev := fun m e => by
    have := congrArg (fun q => q 1) e
    simp [U, P, subLinePoint, legStrand, legPoint] at this
    linarith [(subLineHeight_le (S := S) (L := L) (L' := L') L'.length y).1]
  have hc := traced_nestedCaps (K := K) (e := e) (U := U) (P := fun m => P m.rev)
    (S x).reverse fun m hm => ⟨hUs m, hPs _, hne m, by
      rw [he m (List.mem_reverse.1 hm)]; exact hd m (List.mem_reverse.1 hm)⟩
  have hSy : (S x).reverse.map (fun m => P m.rev) = (S y).map P := by
    rw [← map_rev_reverse hS hrevS, List.map_map]
    rfl
  rw [List.map_reverse (f := U), List.reverse_reverse, hSy, List.map_reverse] at hc
  have hlen : (S y).length = (S x).length := by
    simpa using (congrArg List.length (map_rev_reverse hS hrevS)).symm
  have hm' := hm.whisker (l := []) (r := ((S x).map e).reverse.map TangleEnd.flip) (Pl := [])
    (Pr := (S y).map P) rfl (by simp [hlen]) (by simp) (by simp [hPs])
  have := hm'.append (R := []) hc
  simpa [subRow, P, U, Function.comp_def] using this

omit hx hy hx2 hxy hleft hright hrev hrevS harch hmer hfib hn

omit hS in
/-- Above the last step every double point is a crossing of a pair. -/
theorem exists_mem_subPairCrossings {q : E} (hq : q ∈ K.image)
    (hh : stepStart L'.length ≤ (groundPoint q).2) (hd : ¬K.IsSimplePoint q) :
    ∃ x ∈ L', L'.idxOf x % 2 = 0 ∧ S x ≠ [] ∧
      ∃ z ∈ subPairCrossings S D L L' x, q = z.1 ∨ q = z.2 := by
  obtain ⟨hφ, -⟩ := crossingAngle_props hD
  obtain ⟨x, hx, hx2, h⟩ := hhigh q hq hh
  have hne : S x ≠ [] := h.elim (fun ⟨m, hm, _⟩ => List.ne_nil_of_mem hm) (·.2)
  refine ⟨x, hx, hx2, hne, ?_⟩
  have mem : ∀ m ∈ S x, ((ringedPoint D L L' x (-crossingAngle D m) m,
      meridianPath L' x (crossingAngle D m)) ∈ subPairCrossings S D L L' x) ∧
      ((meridianPath L' x (-crossingAngle D m), ringedPoint D L L' x (crossingAngle D m) m) ∈
        subPairCrossings S D L L' x) := fun m hm => by
    constructor
    · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, List.mem_reverse.2 hm, by simp⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.2
        ⟨(), by simp, List.mem_map.2 ⟨m, hm, rfl⟩⟩)
  rcases h with ⟨m, hm, t, rfl⟩ | ⟨⟨θ, rfl⟩, -⟩
  · by_contra hno
    refine hd (isSimplePoint_archStrand hD (forget_high hp hhigh) hx hx2 m hh
      fun θ hc ht => hno ?_)
    obtain ⟨θ', hθ', hsame⟩ := ((pairMeridian_periodic (L' := L') (L'.idxOf x))).exists_mem_Ioc
      (by linarith [pi_pos] : (0 : ℝ) < 2 * π) θ (-π)
    have hval : meridianShadow L' (L'.idxOf x) θ = meridianShadow L' (L'.idxOf x) θ' := by
      rw [meridianShadow_eq, meridianShadow_eq, hsame]
    have hsin : meridianHeight L' θ = meridianHeight L' θ' := congrArg Prod.snd hval
    have hcos : 3 / 40 * cos θ' = (D m).1 := by
      have := congrArg Prod.fst hval
      simp only [meridianShadow] at this
      linarith
    obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)
    have hM := meridianHeight_mem (L' := L') θ
    have e : archStrand D L' x m t = ringedPoint D L L' x θ' m := by
      rw [ringedPoint, ← hsin, legStrand_eq_archStrand hD hp x m (by linarith [hM.1])
        (by simp only [archHeight]; linarith [hM.2]), if_pos hx2, ht, meridianArchParameter]
      congr 1
      simp only [meridianHeight]
      field_simp
      ring
    rcases (cos_eq_iff_meetingAngle (hD.abs_le m).1
      ⟨hθ'.1, by linarith [hθ'.2]⟩).1 hcos with rfl | rfl
    · exact ⟨_, (mem m hm).2, .inr e⟩
    · exact ⟨_, (mem m hm).1, .inl e⟩
  · obtain ⟨θ', hθ', hsame⟩ := ((pairMeridian_periodic (L' := L') (L'.idxOf x))).exists_mem_Ioc
      (by linarith [pi_pos] : (0 : ℝ) < 2 * π) θ (-π)
    by_contra hno
    rw [hsame, show pairMeridian L' (L'.idxOf x) θ' = meridianPath L' x (-θ') by
      simp [meridianPath]] at hd hno
    refine hd (isSimplePoint_subMeridian hD hhigh hx2 hx fun m hm hc => hno ?_)
    rw [cos_neg] at hc
    rcases (cos_eq_iff_meetingAngle (hD.abs_le m).1
      ⟨hθ'.1, by linarith [hθ'.2]⟩).1 hc with rfl | rfl
    · exact ⟨_, (mem m hm).2, .inl rfl⟩
    · exact ⟨_, (mem m hm).1, .inr (by rw [neg_neg]; rfl)⟩

omit hhigh

/-- The crossings of the pairs lie over different points, above the last step. -/
theorem subPairCrossings_nodup {xs : List β} (hxs : xs.Nodup) (hmem : ∀ x ∈ xs, x ∈ L') :
    ((xs.flatMap (subPairCrossings S D L L')).map fun z => groundPoint z.1).Nodup ∧
      ∀ z ∈ xs.flatMap (subPairCrossings S D L L'),
        stepStart L'.length < (groundPoint z.1).2 := by
  obtain ⟨h₁, h₂⟩ := pairCrossings_nodup hD hp hxs hmem
  have hsub : (xs.flatMap (subPairCrossings S D L L')).Sublist
      (xs.flatMap (pairCrossings D L L')) := List.Sublist.flatMap_right _ fun x _ => by
    have hs : (S x).Sublist (List.finRange n) := List.sublist_of_subperm_of_pairwise
      ((hS x).nodup.subperm fun m _ => List.mem_finRange m) (hS x) (List.pairwise_lt_finRange n)
    refine List.Sublist.append (hs.reverse.flatMap _) ?_
    exact List.Sublist.flatMap_right _ fun a _ => hs.map _
  exact ⟨h₁.sublist (hsub.map _), fun z hz => h₂ z (hsub.subset hz)⟩

end Canon.ShadowRow

end

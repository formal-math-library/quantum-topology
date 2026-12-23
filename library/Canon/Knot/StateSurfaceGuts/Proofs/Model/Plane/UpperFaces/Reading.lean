/-
A node reading from the nodes of the faces at the circles.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Edges
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.UpperFaces.Seen

/-!
# A node reading from the faces and the circles

Beside a wall of a band the plane is in one face outside and, on either side of the strip, in the
faces of the two collars inside.  So next to the state curves, off the diamonds, every point is in
a face and close to one circle.  Reading the value of that face at that circle gives a node reading,
if the values agree at each corner of a collar and at the free side of each wall.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.exists_isNodeReading`
-/

open Set Filter Topology Metric

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- Beyond a wall and inside the square the plane is off the state curves. -/
theorem boxPlane_notMem_stateCurves_outside (x : D.crossings) {p q : ℝ} (hp : 1 < |p|)
    (hp' : |p| ≤ 2) (hq : |q| ≤ 1) : X.boxPlane x (p, q) ∉ X.stateCurves := by
  intro h
  obtain ⟨p1, p2⟩ := abs_le.1 hp'
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have hw : ((p + q) / 2, (q - p) / 2) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 :=
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have key : ∀ σ, (σ = 1 ∨ σ = -1) → ∀ τ ∈ Ioo (-1 : ℝ) 2,
      X.box x (cornerPath σ τ) ≠ X.boxPlane x (p, q) := by
    intro σ hσ τ hτ e
    have e' := X.injOn_box x (cornerPath_mem_wide hσ (Ioo_subset_Icc_self hτ))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hw) e
    simp only [cornerPath, Prod.mk.injEq] at e'
    obtain ⟨e1, e2⟩ := e'
    rcases lt_abs.1 hp with c | c <;> rcases le_total τ 0 with a | a <;>
      rcases le_total τ 1 with b | b <;>
      simp only [max_eq_left, max_eq_right, a, b, sub_nonneg, sub_nonpos] at e1 e2 <;>
      rcases hσ with rfl | rfl <;> linarith
  rcases X.stateCurves_subset x h with (⟨τ, hτ, e⟩ | ⟨τ, hτ, e⟩) | ho
  · exact key 1 (Or.inl rfl) τ hτ e
  · exact key (-1) (Or.inr rfl) τ hτ e
  · exact X.disjoint_otherPart hw ho

/-- A point of a box that is on a strip is on the strip of that box. -/
theorem exists_stripPos_eq {x : D.crossings} {p q : ℝ} (hp : |p| ≤ 2) (hq : |q| ≤ 2)
    (h : X.boxPlane x (p, q) ∈ ⋃ y, X.strip y) :
    |p| ≤ 1 ∧ ∃ t, |t| ≤ 3 / 2 ∧ stripPos bandProfile p t = q := by
  obtain ⟨y, ⟨a, b⟩, ⟨ha, hb⟩, e⟩ := mem_iUnion.1 h
  obtain ⟨-, e'⟩ := X.boxPlane_inj (a := (a, stripPos bandProfile a b)) (b := (p, q))
    ⟨(abs_le.2 ha).trans one_le_two, abs_stripPos_le_two ((abs_le.2 ha).trans (by norm_num))⟩
    ⟨hp, hq⟩ e
  simp only [Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  exact ⟨abs_le.2 ha, b, abs_le.2 hb, rfl⟩

/-- Beyond a wall, inside the square, there is no graph. -/
theorem boxPlane_notMem_faceGraph_outside (x : D.crossings) {p q : ℝ} (hp : 1 < |p|)
    (hp' : |p| ≤ 2) (hq : |q| ≤ 1) : X.boxPlane x (p, q) ∉ X.faceGraph := by
  rintro (h | h)
  · exact X.boxPlane_notMem_stateCurves_outside x hp hp' hq h
  · exact hp.not_ge (X.exists_stripPos_eq hp' (hq.trans one_le_two) h).1

/-- Beyond an end of a strip between its walls there is no graph. -/
theorem boxPlane_notMem_faceGraph_beside (x : D.crossings) (e : Bool) {p q : ℝ} (hp : |p| < 1)
    (hq : |q| ≤ 2)
    (h : StripFigure.sign e * stripPos bandProfile p (StripFigure.sign e * (3 / 2)) <
      StripFigure.sign e * q) : X.boxPlane x (p, q) ∉ X.faceGraph := by
  rintro (hc | hc)
  · exact boxPlane_notMem_stateCurves X x hp hq hc
  obtain ⟨-, t, ht, rfl⟩ := X.exists_stripPos_eq (hp.le.trans one_le_two) hq hc
  have hp6 : |p| ≤ 6 / 5 := hp.le.trans (by norm_num)
  have ht7 : |t| ≤ 7 / 2 := ht.trans (by norm_num)
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  cases e <;> simp only [StripFigure.sign, if_true, Bool.false_eq_true, if_false, one_mul,
    neg_one_mul, neg_lt_neg_iff] at h
  · rcases t1.eq_or_lt with e' | e'
    · rw [← e'] at h
      exact lt_irrefl _ h
    · exact h.not_gt (stripPos_lt isHeight_bandProfile hp6 (by norm_num) ht7 e')
  · rcases t2.eq_or_lt with e' | e'
    · rw [e'] at h
      exact lt_irrefl _ h
    · exact h.not_gt (stripPos_lt isHeight_bandProfile hp6 ht7 (by norm_num) e')

variable {X} {K : Set (EuclideanSpace ℝ (Fin 2))}

/-- The plane beyond an end of a strip, between its walls, is in the face of the collar there. -/
theorem IsFace.boxPlane_mem_of_beside (hK : X.IsFace K) {x : D.crossings} {e : Bool}
    (hk : (x, e) ∈ X.sideSet K) {p q : ℝ} (hp : |p| < 1) (hq : |q| ≤ 2)
    (h : StripFigure.sign e * stripPos bandProfile p (StripFigure.sign e * (3 / 2)) <
      StripFigure.sign e * q) : X.boxPlane x (p, q) ∈ K := by
  set v := stripPos bandProfile p (StripFigure.sign e * 2) with hv
  have hp6 : |p| ≤ 6 / 5 := hp.le.trans (by norm_num)
  have hv2 : |v| ≤ 2 := abs_stripPos_le_two hp6
  have hvK : X.boxPlane x (p, v) ∈ K := hk ⟨(p, StripFigure.sign e * 2), by
    refine ⟨⟨abs_lt.1 (hp.trans (by norm_num)), ?_⟩, hp, ?_⟩
    · cases e <;> norm_num [StripFigure.sign]
    · show 3 / 2 < StripFigure.sign e * (StripFigure.sign e * 2)
      rw [← mul_assoc, StripFigure.sign_mul_sign]
      norm_num, rfl⟩
  have hvs : StripFigure.sign e * stripPos bandProfile p (StripFigure.sign e * (3 / 2)) <
      StripFigure.sign e * v := by
    cases e <;> simp only [v, StripFigure.sign, if_true, Bool.false_eq_true, if_false, one_mul,
      neg_one_mul, neg_lt_neg_iff] <;>
      exact stripPos_lt isHeight_bandProfile hp6 (by norm_num) (by norm_num) (by norm_num)
  refine hK.subset_of_meets ((isPreconnected_uIcc (a := v) (b := q)).image
    (fun u => X.boxPlane x (p, u)) ((X.continuous_boxPlane x).comp (by fun_prop)).continuousOn)
    ?_ ⟨_, mem_image_of_mem _ left_mem_uIcc, hvK⟩ (mem_image_of_mem _ right_mem_uIcc)
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v1, v2⟩ := abs_le.1 hv2
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  refine X.boxPlane_notMem_faceGraph_beside x e hp (abs_le.2 ?_) ?_
  · rcases mem_uIcc.1 hu with hu | hu <;> constructor <;> linarith [hu.1, hu.2]
  · cases e <;> simp only [StripFigure.sign, if_true, Bool.false_eq_true, if_false, one_mul,
      neg_one_mul] at h hvs ⊢ <;>
      rcases mem_uIcc.1 hu with hu | hu <;> linarith [hu.1, hu.2]

/-- Outside a wall the plane of the box is in one face. -/
theorem IsFace.boxPlane_mem_of_outside (hK : X.IsFace K) {x : D.crossings} {σ : ℝ}
    (hσ : |σ| = 1) {p q : ℝ} (hp : 1 < σ * p) (hp' : σ * p ≤ 2) (hq : |q| ≤ 1)
    (h : X.boxPlane x (p, q) ∈ K) : X.boxPlane x (2 * σ, 0) ∈ K := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ]; norm_num
  set f : ℝ → EuclideanSpace ℝ (Fin 2) := fun u =>
    X.boxPlane x (σ * ((1 - u) * 2 + u * (σ * p)), u * q) with hf
  have h1 : f 1 = X.boxPlane x (p, q) := by
    simp only [f, sub_self, zero_mul, zero_add, one_mul, ← mul_assoc, hσ2]
  have h0 : f 0 = X.boxPlane x (2 * σ, 0) := by simp [f, mul_comm]
  rw [← h0]
  refine hK.subset_of_meets ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image f
    ((X.continuous_boxPlane x).comp (by fun_prop)).continuousOn) ?_
    ⟨_, mem_image_of_mem f (right_mem_Icc.2 zero_le_one), h1.symm ▸ h⟩
    (mem_image_of_mem f (left_mem_Icc.2 zero_le_one))
  rintro _ ⟨u, ⟨u0, u1⟩, rfl⟩
  have hab : 1 < (1 - u) * 2 + u * (σ * p) ∧ (1 - u) * 2 + u * (σ * p) ≤ 2 := by
    constructor <;> nlinarith
  refine X.boxPlane_notMem_faceGraph_outside x ?_ ?_ ?_
  · rw [abs_mul, hσ, one_mul, abs_of_pos (by linarith [hab.1])]
    exact hab.1
  · rw [abs_mul, hσ, one_mul, abs_of_pos (by linarith [hab.1])]
    exact hab.2
  · rw [abs_mul, abs_of_nonneg u0]
    exact mul_le_one₀ u1 (abs_nonneg q) hq

namespace StateDiscs

variable (S : X.StateDiscs)

/-- A connected piece of the state curves that meets a circle is on it. -/
theorem subset_circle_of_meets {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPreconnected C)
    (hsub : C ⊆ X.stateCurves) {j : Fin S.count} {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ C)
    (hqj : q ∈ S.circle j) : C ⊆ S.circle j := by
  have hcl : ∀ k, IsClosed (S.circle k) := fun k =>
    ((isCompact_sphere 0 1).image (S.param k).continuous).isClosed
  intro a ha
  by_contra haj
  have hcov : C ⊆ S.circle j ∪ ⋃ k ∈ {k | k ≠ j}, S.circle k := fun u hu => by
    have h := hsub hu
    rw [← S.iUnion_eq] at h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    rcases eq_or_ne k j with rfl | hkj
    · exact Or.inl hk
    · exact Or.inr (mem_biUnion (show k ∈ {k | k ≠ j} from hkj) hk)
  obtain ⟨u, -, hu, hu'⟩ := isPreconnected_closed_iff.1 hC _ _ (hcl j)
    ((Set.toFinite _).isClosed_biUnion fun k _ => hcl k) hcov ⟨q, hq, hqj⟩
    ⟨a, ha, (hcov ha).resolve_left haj⟩
  obtain ⟨k, hk, huk⟩ := mem_iUnion₂.1 hu'
  exact disjoint_left.1 (S.disjoint hk) huk hu

/-- The wall from the end of a collar up to the corner is on one circle. -/
theorem endPoint_mem_circle_iff {x : D.crossings} {e : Bool} {σ : ℝ} (hσ : |σ| = 1)
    (j : Fin S.count) :
    X.endPoint (x, e) σ ∈ S.circle j ↔ X.boxPlane x (σ, StripFigure.sign e) ∈ S.circle j := by
  set se := StripFigure.sign e with hse
  set q₀ := stripPos bandProfile σ (se * (3 / 2))
  have hse1 : |se| = 1 := by rw [hse]; cases e <;> simp [StripFigure.sign]
  have hq₀ : |q₀| < 1 := abs_stripPos_lt_one isHeight_bandProfile (abs_le.1 hσ.le)
    (by rw [abs_mul, hse1]; norm_num)
  set C := (fun u => X.boxPlane x (σ, u)) '' uIcc q₀ se with hCdef
  have hC : IsPreconnected C := isPreconnected_uIcc.image _
    ((X.continuous_boxPlane x).comp (by fun_prop)).continuousOn
  have hsub : C ⊆ X.stateCurves := by
    rintro _ ⟨u, hu, rfl⟩
    refine X.boxPlane_mem_stateCurves x hσ (abs_le.2 ?_)
    obtain ⟨a1, a2⟩ := abs_lt.1 hq₀
    obtain ⟨b1, b2⟩ := abs_le.1 hse1.le
    rcases mem_uIcc.1 hu with hu | hu <;> constructor <;> linarith [hu.1, hu.2]
  have h1 : X.endPoint (x, e) σ ∈ C := mem_image_of_mem _ left_mem_uIcc
  have h2 : X.boxPlane x (σ, se) ∈ C := mem_image_of_mem _ right_mem_uIcc
  exact ⟨fun h => S.subset_circle_of_meets hC hsub h1 h h2,
    fun h => S.subset_circle_of_meets hC hsub h2 h h1⟩

variable {Q : Type*} {ν : Set (EuclideanSpace ℝ (Fin 2)) → Fin S.count → Q}
  {wN wF : D.crossings × Bool → Q}

/-- **Node readings from the faces at the circles.**  Values of the faces at the circles give a node
reading, if at the corners of each collar they are its near and far values and on the free side of
each wall the near value of the collar that starts at the other wall. -/
theorem exists_isNodeReading [Nonempty Q]
    (hnear : ∀ K, X.IsFace K → ∀ k ∈ X.sideSet K, ∀ j,
      X.nearCorner k ∈ S.circle j → ν K j = wN k)
    (hfar : ∀ K, X.IsFace K → ∀ k ∈ X.sideSet K, ∀ j, X.farCorner k ∈ S.circle j → ν K j = wF k)
    (hwall : ∀ K, X.IsFace K → ∀ x b j, X.boxPlane x (2 * StripFigure.sign b, 0) ∈ K →
      X.boxPlane x (StripFigure.sign b, 0) ∈ S.circle j → ν K j = wN (x, !b)) :
    ∃ Φ val N, X.IsNodeReading Φ val N ∧ ∀ x b, val x (b, b) = wN (x, b) := by
  classical
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ j k, j ≠ k →
      Disjoint (thickening δ (S.circle j)) (thickening δ (S.circle k)) := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j k, j ≠ k →
        Disjoint (thickening δ (S.circle j)) (thickening δ (S.circle k)) := by
      refine eventually_all.2 fun j => eventually_all.2 fun k => ?_
      by_cases hjk : j = k
      · exact Eventually.of_forall fun ε h => absurd hjk h
      obtain ⟨δ, hδ, hd⟩ := (S.disjoint hjk).exists_thickenings
        ((isCompact_sphere 0 1).image (S.param j).continuous)
        ((isCompact_sphere 0 1).image (S.param k).continuous).isClosed
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε _
      exact hd.mono (thickening_mono hε.2.le _) (thickening_mono hε.2.le _)
    obtain ⟨δ, h2, h1⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨δ, h1, h2⟩
  set P : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) → Fin S.count → Prop :=
    fun q K j => X.IsFace K ∧ q ∈ K ∧ q ∈ thickening δ (S.circle j)
  set Φ : EuclideanSpace ℝ (Fin 2) → Q := fun q =>
    if h : ∃ A : Set (EuclideanSpace ℝ (Fin 2)) × Fin S.count, P q A.1 A.2
    then ν h.choose.1 h.choose.2 else Classical.arbitrary Q
  have hΦ : ∀ {q K j}, P q K j → Φ q = ν K j := fun {q K j} hq => by
    have h : ∃ A : Set (EuclideanSpace ℝ (Fin 2)) × Fin S.count, P q A.1 A.2 := ⟨(K, j), hq⟩
    obtain ⟨a1, a2, a3⟩ := h.choose_spec
    simp only [Φ, dif_pos h]
    rw [a1.eq_of_mem hq.1 a2 hq.2.1]
    congr 1
    by_contra hne
    exact disjoint_left.1 (hδ' _ _ hne) a3 hq.2.2
  have hcirc : ∀ c ∈ X.stateCurves, ∃ j, c ∈ S.circle j := fun c hc => by
    rw [← S.iUnion_eq] at hc
    exact mem_iUnion.1 hc
  have hnear' : ∀ {j c}, c ∈ S.circle j → thickening δ (S.circle j) ∈ 𝓝 c := fun {j c} h =>
    isOpen_thickening.mem_nhds (self_subset_thickening hδ _ h)
  set G : Set (EuclideanSpace ℝ (Fin 2)) := {q | q ∈ X.stateCurves ∨
    (∃ x p t, |p| ≤ 1 ∧ |t| < 1 ∧ X.boxPlane x (p, t) = q) ∨ ∃ K j, P q K j}
  refine ⟨Φ, fun x ab => if ab.1 = ab.2 then wN (x, ab.1) else wF (x, ab.1), interior G,
    ⟨isOpen_interior, fun c hc => ?_, fun q hq hqc hqd => ?_, fun x σ q hσ hq => ?_,
      fun x σ τ hσ hτ => ?_⟩, fun x b => by simp⟩
  · rw [mem_interior_iff_mem_nhds]
    obtain ⟨j, hj⟩ := hcirc c hc
    filter_upwards [hnear' hj] with q hq
    by_cases h1 : q ∈ X.stateCurves
    · exact Or.inl h1
    by_cases h2 : ∃ x p t, |p| ≤ 1 ∧ |t| < 1 ∧ X.boxPlane x (p, t) = q
    · exact Or.inr (Or.inl h2)
    have hng : q ∉ X.faceGraph := by
      rintro (h | h)
      · exact h1 h
      · obtain ⟨x, ⟨p, t⟩, ⟨hp, ht⟩, rfl⟩ := mem_iUnion.1 h
        exact h2 ⟨x, p, stripPos bandProfile p t, abs_le.2 hp, abs_stripPos_lt_one
          isHeight_bandProfile hp ((abs_le.2 ht).trans (by norm_num)), rfl⟩
    exact Or.inr (Or.inr ⟨_, j, ⟨q, hng, rfl⟩,
      mem_connectedComponentIn (show q ∈ X.faceGraphᶜ from hng), hq⟩)
  · rcases interior_subset hq with h | ⟨x, p, t, hp, ht, e⟩ | ⟨K, j, hK, hqK, hqj⟩
    · exact absurd h hqc
    · exact absurd e (hqd x p t hp ht)
    · filter_upwards [(hK.isOpen.inter isOpen_thickening).mem_nhds ⟨hqK, hqj⟩] with q' hq'
      rw [hΦ ⟨hK, hq'⟩, hΦ ⟨hK, hqK, hqj⟩]
  · -- the free side of a wall
    obtain ⟨b, rfl⟩ : ∃ b, StripFigure.sign b = σ := by
      rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    obtain ⟨j, hj⟩ := hcirc _ (X.boxPlane_mem_stateCurves x hσ (q := 0) (by norm_num))
    have hqj : X.boxPlane x (StripFigure.sign b, q) ∈ S.circle j := by
      refine S.subset_circle_of_meets (isPreconnected_uIcc.image (fun u => X.boxPlane x
        (StripFigure.sign b, u)) ((X.continuous_boxPlane x).comp (by fun_prop)).continuousOn)
        ?_ (mem_image_of_mem _ left_mem_uIcc) hj (mem_image_of_mem _ right_mem_uIcc)
      rintro _ ⟨u, hu, rfl⟩
      refine X.boxPlane_mem_stateCurves x hσ ?_
      have := abs_sub_left_of_mem_uIcc hu
      rw [sub_zero, sub_zero] at this
      exact this.trans hq.le
    have h1 : ∀ᶠ a : ℝ × ℝ in 𝓝 (StripFigure.sign b, q),
        StripFigure.sign b * a.1 < 3 / 2 ∧ 0 < StripFigure.sign b * a.1 ∧ |a.2| < 1 :=
      ((show Continuous fun a : ℝ × ℝ => StripFigure.sign b * a.1 by fun_prop).tendsto _
          |>.eventually (eventually_lt_nhds (by norm_num [StripFigure.sign_mul_sign]))).and
        (((show Continuous fun a : ℝ × ℝ => StripFigure.sign b * a.1 by fun_prop).tendsto _
            |>.eventually (eventually_gt_nhds (by norm_num [StripFigure.sign_mul_sign]))).and
          ((continuous_snd.abs.tendsto _).eventually (eventually_lt_nhds hq)))
    filter_upwards [h1, (X.continuous_boxPlane x).continuousAt.preimage_mem_nhds (hnear' hqj)]
      with a ⟨ha1, ha0, ha2⟩ haT hgt
    have hgt' : 1 < StripFigure.sign b * a.1 := by
      rwa [← abs_of_pos ha0, abs_mul, hσ, one_mul]
    have hb : decide (StripFigure.sign b < 0) = !b := by cases b <;> norm_num [StripFigure.sign]
    have hng : X.boxPlane x a ∉ X.faceGraph := X.boxPlane_notMem_faceGraph_outside x hgt
      (by rw [← one_mul |a.1|, ← hσ, ← abs_mul, abs_of_pos ha0]; linarith) ha2.le
    have hK : X.IsFace (connectedComponentIn X.faceGraphᶜ (X.boxPlane x a)) := ⟨_, hng, rfl⟩
    have haK := mem_connectedComponentIn (show X.boxPlane x a ∈ X.faceGraphᶜ from hng)
    rw [hΦ ⟨hK, haK, haT⟩, hb]
    simp only [if_true]
    exact hwall _ hK x b j (hK.boxPlane_mem_of_outside hσ hgt' (by linarith) ha2.le haK) hj
  · -- a corner
    obtain ⟨e, rfl⟩ : ∃ e, StripFigure.sign e = τ := by
      rcases eq_or_eq_neg_of_abs_eq hτ with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    obtain ⟨b, rfl⟩ : ∃ b, StripFigure.sign b = σ := by
      rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    have hb : ∀ b, decide (0 < StripFigure.sign b) = b := fun b => by
      cases b <;> norm_num [StripFigure.sign]
    obtain ⟨K, hK, hk⟩ := X.exists_face_sideSet (x, e)
    obtain ⟨j, hj⟩ := hcirc _ (X.boxPlane_mem_stateCurves x hσ (q := StripFigure.sign e) hτ.le)
    have hend := (S.endPoint_mem_circle_iff hσ j).2 hj
    have hval : ν K j = if e = b then wN (x, e) else wF (x, e) := by
      by_cases he : e = b
      · subst he
        rw [if_pos rfl]
        exact hnear K hK _ hk j hend
      · rw [if_neg he]
        refine hfar K hK _ hk j ?_
        rwa [farCorner, show -StripFigure.sign e = StripFigure.sign b by
          cases e <;> cases b <;> simp_all [StripFigure.sign]]
    have h1 : ∀ᶠ a : ℝ × ℝ in 𝓝 (StripFigure.sign b, StripFigure.sign e),
        |a.2| < 2 ∧ 0 < StripFigure.sign e * a.2 :=
      ((continuous_snd.abs.tendsto _).eventually (eventually_lt_nhds (by rw [hτ]; norm_num))).and
        ((show Continuous fun a : ℝ × ℝ => StripFigure.sign e * a.2 by fun_prop).tendsto _
          |>.eventually (eventually_gt_nhds (by norm_num [StripFigure.sign_mul_sign])))
    filter_upwards [h1, (X.continuous_boxPlane x).continuousAt.preimage_mem_nhds (hnear' hj)]
      with a ⟨ha2, ha0⟩ haT hp hge
    rw [hb, hb]
    refine (hΦ ⟨hK, hK.boxPlane_mem_of_beside hk hp ha2.le ?_, haT⟩).trans hval
    have hq := abs_lt.1 (abs_stripPos_lt_one isHeight_bandProfile (abs_le.1 hp.le)
      (show |StripFigure.sign e * (3 / 2)| ≤ 7 / 2 by rw [abs_mul, hτ]; norm_num))
    rw [← abs_of_pos ha0, abs_mul, hτ, one_mul]
    cases e <;> simp only [StripFigure.sign, if_true, Bool.false_eq_true, if_false, one_mul,
      neg_one_mul] at hq ⊢ <;> linarith [hge]

end StateDiscs

end SkeinStructure.StateSurface.BoxSystem

end

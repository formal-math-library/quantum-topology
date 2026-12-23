/-
The triangles of a refinement round a point on the side of a triangle.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Subdivision.Pieces

/-!
# Fans

The triangles of a refinement at a point of a side, inside one triangle, follow one another round
the point, so they are in one corner.  As the pieces of an edge that is not singular are not
singular, the corners of a complex lie in corners of a refinement.

## Main results

* `Geometry.SimplicialComplex.IsSurfaceRefinement.sameCorner_fan`
* `Geometry.SimplicialComplex.IsSurfaceRefinement.sameCorner_lift`
-/

open Set Filter Topology Canon HandleCalculus.Shadow

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T' T : SimplicialComplex ℝ E}

section Triangle

variable {p : Fin 3 → E} (hp : T.IsOrderedFace p) {x : E}
  (hx : x ∈ convexHull ℝ (Set.range p))

include hp hx

/-- The coordinates in a triangle. -/
theorem bary_triangle : (∀ v, 0 ≤ bary T v x) ∧
    bary T (p 0) x + bary T (p 1) x + bary T (p 2) x = 1 ∧
      bary T (p 0) x • p 0 + bary T (p 1) x • p 1 + bary T (p 2) x • p 2 = x := by
  obtain ⟨h₀, -, h₁, h₂⟩ := bary_spec (x := x) hp.2 (by simpa using hx)
  rw [Finset.sum_image fun a _ b _ e => hp.1 e, Fin.sum_univ_three] at h₁ h₂
  exact ⟨h₀, h₁, h₂⟩

end Triangle

/-- Two coordinates of a point at `w` in a triangle, from the side `p 0 p 1`. -/
def fanSlope (T : SimplicialComplex ℝ E) (p : Fin 3 → E) (w a : E) : ℝ :=
  (bary T (p 1) a - bary T (p 1) w) /
    (|bary T (p 1) a - bary T (p 1) w| + bary T (p 2) a)

section Slope

variable {p : Fin 3 → E} (hp : T.IsOrderedFace p) {w a b : E}
  (hw : w ∈ convexHull ℝ (Set.range p)) (hw2 : bary T (p 2) w = 0)
  (ha : a ∈ convexHull ℝ (Set.range p)) (hb : b ∈ convexHull ℝ (Set.range p))

include hp hw hw2 ha hb

/-- A positive triangle turns to smaller slope. -/
theorem fanSlope_lt (hd : 0 < baryDet T p ![w, a, b]) :
    fanSlope T p w b < fanSlope T p w a := by
  obtain ⟨-, hsa, -⟩ := bary_triangle hp ha
  obtain ⟨-, hsb, -⟩ := bary_triangle hp hb
  obtain ⟨-, hsw, -⟩ := bary_triangle hp hw
  have hha := (bary_triangle hp ha).1 (p 2)
  have hhb := (bary_triangle hp hb).1 (p 2)
  have hdet : baryDet T p ![w, a, b] =
      (bary T (p 1) a - bary T (p 1) w) * bary T (p 2) b -
        (bary T (p 1) b - bary T (p 1) w) * bary T (p 2) a := by
    simp [baryDet, Matrix.det_fin_three, hw2]
    rw [show bary T (p 0) w = 1 - bary T (p 1) w by linarith,
      show bary T (p 0) a = 1 - bary T (p 1) a - bary T (p 2) a by linarith,
      show bary T (p 0) b = 1 - bary T (p 1) b - bary T (p 2) b by linarith]
    ring
  rw [hdet] at hd
  unfold fanSlope
  generalize bary T (p 1) a - bary T (p 1) w = s at hd ⊢
  generalize bary T (p 1) b - bary T (p 1) w = r at hd ⊢
  generalize bary T (p 2) a = h at hd hha ⊢
  generalize bary T (p 2) b = g at hd hhb ⊢
  have h₁ : 0 < |s| + h := by
    refine lt_of_le_of_ne (add_nonneg (abs_nonneg _) hha) fun e => ?_
    obtain ⟨e₁, e₂⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg s) hha).1 e.symm
    rw [abs_eq_zero.1 e₁, e₂] at hd
    simp at hd
  have h₂ : 0 < |r| + g := by
    refine lt_of_le_of_ne (add_nonneg (abs_nonneg _) hhb) fun e => ?_
    obtain ⟨e₁, e₂⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg r) hhb).1 e.symm
    rw [abs_eq_zero.1 e₁, e₂] at hd
    simp at hd
  rw [div_lt_div_iff₀ h₂ h₁]
  rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hs, abs_of_nonneg hr]; nlinarith
  · rw [abs_of_nonneg hs, abs_of_neg hr]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hs hr.le]
  · exfalso; nlinarith [mul_nonpos_of_nonpos_of_nonneg hs.le hhb, mul_nonneg hr hha]
  · rw [abs_of_neg hs, abs_of_neg hr]; nlinarith

omit ha in
/-- A last edge turning round a point runs along a side. -/
theorem eq_or_eq_of_baryDet_nonpos (hbw : b ≠ w)
    (hd : ∀ i, baryDet T p ![p i, w, b] ≤ 0) :
    (0 < bary T (p 1) w ∧ bary T (p 2) b = 0 ∧ bary T (p 1) b < bary T (p 1) w) ∨
      (bary T (p 1) w = 0 ∧ bary T (p 1) b = 0 ∧ 0 < bary T (p 2) b) := by
  obtain ⟨h0b, hsb, heb⟩ := bary_triangle hp hb
  obtain ⟨h0w, hsw, hew⟩ := bary_triangle hp hw
  have hs : ∀ i, ({p i} : Finset E) ∈ T.faces := fun i => T.down_closed hp.2
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem p (Finset.mem_univ i)))
    (Finset.singleton_nonempty _)
  have hv : ∀ i j, bary T (p i) (p j) = if i = j then 1 else 0 := fun i j => by
    split_ifs with h
    · exact h ▸ bary_self (hs i)
    · exact bary_vertex (hs j) fun e => h (hp.1 e)
  have e0 := hd 0
  have e2 := hd 2
  simp [baryDet, Matrix.det_fin_three, hv, hw2] at e0 e2
  have hhb := h0b (p 2)
  have hβ := h0w (p 1)
  rcases hβ.eq_or_lt with hβ0 | hβ0
  · right
    have hu : bary T (p 1) b = 0 := le_antisymm (by
      rw [show bary T (p 0) w = 1 by linarith, ← hβ0] at e2
      linarith) (h0b _)
    refine ⟨hβ0.symm, hu, hhb.lt_of_ne fun h0 => hbw ?_⟩
    rw [← heb, ← hew, hu, ← h0, hw2, ← hβ0, show bary T (p 0) b = 1 by linarith,
      show bary T (p 0) w = 1 by linarith]
  · left
    have hh : bary T (p 2) b = 0 := le_antisymm (by nlinarith) hhb
    refine ⟨hβ0, hh, ?_⟩
    rw [show bary T (p 0) w = 1 - bary T (p 1) w by linarith,
      show bary T (p 0) b = 1 - bary T (p 1) b by linarith] at e2
    refine lt_of_le_of_ne (by nlinarith) fun e => hbw ?_
    rw [← heb, ← hew, hh, hw2, e, show bary T (p 0) b = 1 - bary T (p 1) b by linarith,
      show bary T (p 0) w = 1 - bary T (p 1) w by linarith, e]

end Slope

omit [DecidableEq E] in
/-- Over a side the determinants with any third point have one sign. -/
theorem mul_baryDet_nonneg {p : Fin 3 → E} {x y z z' : E} (i : Fin 3)
    (hx : bary T (p i) x = 0) (hy : bary T (p i) y = 0)
    (hz : 0 ≤ bary T (p i) z) (hz' : 0 ≤ bary T (p i) z') :
    0 ≤ baryDet T p ![z, x, y] * baryDet T p ![z', x, y] := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ z, baryDet T p ![z, x, y] = bary T (p i) z * m := by
    fin_cases i
    · exact ⟨bary T (p 1) x * bary T (p 2) y - bary T (p 2) x * bary T (p 1) y, fun z => by
        simp only [Fin.zero_eta] at hx hy
        simp [baryDet, Matrix.det_fin_three, hx, hy]; ring⟩
    · exact ⟨bary T (p 2) x * bary T (p 0) y - bary T (p 0) x * bary T (p 2) y, fun z => by
        simp only [Fin.mk_one] at hx hy
        simp [baryDet, Matrix.det_fin_three, hx, hy]; ring⟩
    · exact ⟨bary T (p 0) x * bary T (p 1) y - bary T (p 1) x * bary T (p 0) y, fun z => by
        simp only [Fin.reduceFinMk] at hx hy
        simp [baryDet, Matrix.det_fin_three, hx, hy]; ring⟩
  rw [hm, hm, show bary T (p i) z * m * (bary T (p i) z' * m) =
    bary T (p i) z * bary T (p i) z' * (m * m) by ring]
  exact mul_nonneg (mul_nonneg hz hz') (mul_self_nonneg m)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A triangle with three distinct points has three. -/
theorem card_triple {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset E).card = 3 := by
  simp [Finset.card_insert_of_notMem, hab, hac, hbc]

namespace IsSurfaceRefinement

variable (h : IsSurfaceRefinement T' T)

include h

/-- **The triangles at a point of a side inside one triangle are in one corner.** -/
theorem sameCorner_fan {p : Fin 3 → E} (hp : T.IsOrderedFace p) {w : E}
    (hw : w ∈ convexHull ℝ ({p 0, p 1} : Set E)) {r r' : Finset E}
    (hr : r ∈ T'.faces) (hr3 : r.card = 3) (hwr : w ∈ r)
    (hrp : (r : Set E) ⊆ convexHull ℝ (Set.range p))
    (hr' : r' ∈ T'.faces) (hr3' : r'.card = 3) (hwr' : w ∈ r')
    (hrp' : (r' : Set E) ⊆ convexHull ℝ (Set.range p)) : T'.SameCorner w r r' := by
  classical
  have himg : ((Finset.univ.image p : Finset E) : Set E) = Set.range p := by simp
  have hsub : ({p 0, p 1} : Set E) ⊆ Set.range p := by simp [Set.insert_subset_iff]
  have hwp : w ∈ convexHull ℝ (Set.range p) := convexHull_mono hsub hw
  have hside : ∀ i j, i ≠ j → ({p i, p j} : Finset E) ∈ T.faces := fun i j _ =>
    T.down_closed hp.2 (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)
  have hw2 : bary T (p 2) w = 0 :=
    (bary_spec (hside 0 1 (by decide)) (x := w) (by simpa using hw)).2.1 _
      (by simp [hp.1.eq_iff])
  -- a triangle at `w` in the triangle, listed positively
  have hpos : ∀ r : Finset E, r ∈ T'.faces → r.card = 3 → w ∈ r →
      (r : Set E) ⊆ convexHull ℝ (Set.range p) → ∃ a b, T'.IsOrderedFace ![a, w, b] ∧
        r = {w, a, b} ∧ 0 < baryDet T p ![w, a, b] := by
    intro r hr hr3 hwr hrp
    obtain ⟨b, hb, hbw⟩ := Finset.exists_mem_ne (show 1 < r.card by omega) w
    obtain ⟨a, ha, rfl⟩ := exists_listing_of_mem hr hr3 hwr hb hbw.symm
    obtain ⟨haw, hab, hwb, hf⟩ := isOrderedFace_triple.1 ha
    have hv : ∀ j, ![w, a, b] j ∈ convexHull ℝ (Set.range p) := fun j => by
      fin_cases j <;> exact hrp (by simp)
    have hwab : T'.IsOrderedFace ![w, a, b] :=
      isOrderedFace_triple.2 ⟨haw.symm, hwb, hab, Finset.insert_comm a w {b} ▸ hf⟩
    rcases lt_or_gt_of_ne (baryDet_ne hp hwab hv) with hd | hd
    · refine ⟨b, a, isOrderedFace_triple.2 ⟨hwb.symm, hab.symm, haw.symm, ?_⟩,
        Finset.ext fun z => ?_, ?_⟩
      · convert hf using 1
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · have e : baryDet T p ![w, b, a] = -baryDet T p ![w, a, b] := by
          simp [baryDet, Matrix.det_fin_three]; ring
        linarith
    · exact ⟨a, b, ha, Finset.insert_comm a w {b}, hd⟩
  -- the last triangle of a corner
  have hend : ∀ r : Finset E, r ∈ T'.faces → r.card = 3 → w ∈ r →
      (r : Set E) ⊆ convexHull ℝ (Set.range p) → ∃ a b, T'.IsOrderedFace ![a, w, b] ∧
        ({w, a, b} : Set E) ⊆ convexHull ℝ (Set.range p) ∧ 0 < baryDet T p ![w, a, b] ∧
          T'.SameCorner w r {w, a, b} ∧ ∀ i, baryDet T p ![p i, w, b] ≤ 0 := by
    intro r hr hr3 hwr hrp
    obtain ⟨a₀, b₀, hab₀, e₀, hd₀⟩ := hpos r hr hr3 hwr hrp
    let S : Set (E × E) := {q | T'.IsOrderedFace ![q.1, w, q.2] ∧
      ({w, q.1, q.2} : Set E) ⊆ convexHull ℝ (Set.range p) ∧ 0 < baryDet T p ![w, q.1, q.2] ∧
        T'.SameCorner w r {w, q.1, q.2}}
    have hS : S.Finite := (finite_vertices h.finite').prod (finite_vertices h.finite') |>.subset
      fun q hq => by
        have hf := (isOrderedFace_triple.1 hq.1).2.2.2
        exact ⟨⟨_, hf, by simp⟩, ⟨_, hf, by simp⟩⟩
    obtain ⟨⟨a, b⟩, ⟨hab, habp, hd, hsame⟩, hmin⟩ := hS.exists_minimalFor
      (fun q => fanSlope T p w q.2) S ⟨(a₀, b₀), hab₀, by
        rw [e₀] at hrp; simpa using hrp, hd₀, e₀ ▸ Relation.ReflTransGen.refl⟩
    refine ⟨a, b, hab, habp, hd, hsame, ?_⟩
    by_contra! hcon
    obtain ⟨i, hi⟩ := hcon
    obtain ⟨haw, hab', hwb, hf⟩ := isOrderedFace_triple.1 hab
    have hap : a ∈ convexHull ℝ (Set.range p) := habp (by simp)
    have hbp : b ∈ convexHull ℝ (Set.range p) := habp (by simp)
    have hwbT : ({w, b} : Finset E) ∈ T'.faces :=
      T'.down_closed hf (by simp) (Finset.insert_nonempty _ _)
    obtain ⟨c, ⟨hc, hcp, hcd⟩, -⟩ := exists_side_triangle h.finite' h.space_eq h.exists_face hp.2
      hp.1 rfl hwb hwbT (by
        rw [himg]
        exact convexHull_min (by simp [Set.insert_subset_iff, hwp, hbp]) (convex_convexHull ℝ _))
      i (c := (1 : ℝ)) (by rwa [one_mul])
    rw [himg] at hcp
    rw [one_mul] at hcd
    obtain ⟨hcw, hcb, -, hfc⟩ := isOrderedFace_triple.1 hc
    have eflip : baryDet T p ![a, w, b] = -baryDet T p ![w, a, b] := by
      simp [baryDet, Matrix.det_fin_three]; ring
    have hns : ¬T'.IsSingularEdge w b := by
      intro hs
      obtain ⟨u, v, huv, hpc⟩ := h.isSingularEdge_iff_piece.1 hs
      obtain ⟨j, hju, hjv⟩ : ∃ j, p j ≠ u ∧ p j ≠ v := by
        by_contra! hall
        have hsub' : Finset.univ.image p ⊆ {u, v} := fun z hz => by
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
          simpa [or_iff_not_imp_left] using hall j
        have := Finset.card_le_card hsub'
        rw [Finset.card_image_of_injective _ hp.1, Finset.card_pair huv.1] at this
        simp at this
      have hj : p j ∉ ({u, v} : Finset E) := by simp [hju, hjv]
      have := mul_baryDet_nonneg (T := T) (p := p) (z := a) (z' := c) j
        ((bary_spec hpc.edge_mem (x := w) (by simpa using hpc.left_mem)).2.1 _ hj)
        ((bary_spec hpc.edge_mem (x := b) (by simpa using hpc.right_mem)).2.1 _ hj)
        ((bary_triangle hp hap).1 _) ((bary_triangle hp hcp).1 _)
      rw [eflip] at this
      nlinarith [mul_pos hd hcd]
    have hca : c ≠ a := fun e => by rw [e, eflip] at hcd; linarith
    have hd' : 0 < baryDet T p ![w, b, c] := by
      have e : baryDet T p ![w, b, c] = baryDet T p ![c, w, b] := by
        simp [baryDet, Matrix.det_fin_three]; ring
      linarith
    have hstep : ({w, a, b} : Finset E) ∩ {w, b, c} = {w, b} := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩ <;> simp_all
      · tauto
    have hfa : ({w, a, b} : Finset E) ∈ T'.faces := Finset.insert_comm a w {b} ▸ hf
    have hfc' : ({w, b, c} : Finset E) ∈ T'.faces := by
      convert hfc using 1
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hnew : (b, c) ∈ S := by
      refine ⟨isOrderedFace_triple.2 ⟨hwb.symm, hcb.symm, hcw.symm, ?_⟩, ?_, hd',
        hsame.tail ⟨hfa, hfc', card_triple haw.symm hwb hab', card_triple hwb hcw.symm hcb.symm,
          b, hstep, hwb, hns⟩⟩
      · exact Finset.insert_comm b w {c} ▸ hfc'
      · simp [Set.insert_subset_iff, hwp, hbp, hcp]
    have hlt := fanSlope_lt hp hwp hw2 hbp hcp hd'
    exact absurd (hmin hnew hlt.le) hlt.not_ge
  obtain ⟨a, b, hab, habp, hd, hsame, hlast⟩ := hend r hr hr3 hwr hrp
  obtain ⟨a', b', hab', habp', hd', hsame', hlast'⟩ := hend r' hr' hr3' hwr' hrp'
  obtain ⟨haw, -, hwb, hf⟩ := isOrderedFace_triple.1 hab
  obtain ⟨-, -, hwb', hf'⟩ := isOrderedFace_triple.1 hab'
  have hwT : ({w} : Finset E) ∈ T'.faces :=
    T'.down_closed hf (by simp) (Finset.singleton_nonempty w)
  have hedge : ∀ {a b}, T'.IsOrderedFace ![a, w, b] → b ∈ convexHull ℝ (Set.range p) → w ≠ b →
      (∀ i, baryDet T p ![p i, w, b] ≤ 0) → ({w, b} : Finset E) ∈ T'.faces ∧
        ((bary T (p 1) w ≠ 0 ∧ IsPiece T' T w b (p 1) (p 0)) ∨
          (bary T (p 1) w = 0 ∧ IsPiece T' T w b (p 0) (p 2))) := by
    intro a b hab hbp hwb hlast
    have hwbT : ({w, b} : Finset E) ∈ T'.faces := T'.down_closed (isOrderedFace_triple.1 hab).2.2.2
      (by simp) (Finset.insert_nonempty _ _)
    obtain ⟨-, hsb, heb⟩ := bary_triangle hp hbp
    obtain ⟨-, hsw, hew⟩ := bary_triangle hp hwp
    have hmem : ∀ {x} {i j k : Fin 3}, bary T (p k) x = 0 →
        0 ≤ bary T (p i) x → 0 ≤ bary T (p j) x → bary T (p i) x + bary T (p j) x = 1 →
        bary T (p i) x • p i + bary T (p j) x • p j = x →
          x ∈ convexHull ℝ ({p i, p j} : Set E) :=
      fun {x i j k} _ hi hj h₁ h₂ => h₂ ▸ (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hi hj h₁
    refine ⟨hwbT, ?_⟩
    have h0b := (bary_triangle hp hbp).1
    have h0w := (bary_triangle hp hwp).1
    rcases eq_or_eq_of_baryDet_nonpos hp hwp hw2 hbp hwb.symm hlast with
      ⟨hβ, hh, hlt⟩ | ⟨hβ, hu, hh⟩
    · refine .inl ⟨hβ.ne', hwbT, hside 1 0 (by decide), ?_, ?_, by linarith⟩
      · exact Set.pair_comm (p 0) (p 1) ▸ hw
      · rw [hh, zero_smul, add_zero] at heb
        exact Set.pair_comm (p 0) (p 1) ▸ hmem hh (h0b _) (h0b _) (by linarith) heb
    · refine .inr ⟨hβ, hwbT, hside 0 2 (by decide), ?_, ?_, hw2 ▸ hh⟩
      · rw [hβ, hw2, zero_smul, zero_smul, add_zero, add_zero] at hew
        rw [← hew, show bary T (p 0) w = 1 by linarith, one_smul]
        exact subset_convexHull ℝ _ (by simp)
      · rw [hu, zero_smul, add_zero] at heb
        exact hmem hu (h0b _) (h0b _) (by linarith) heb
  obtain ⟨hwbT, hP⟩ := hedge hab (habp (by simp)) hwb hlast
  obtain ⟨-, hP'⟩ := hedge hab' (habp' (by simp)) hwb' hlast'
  obtain rfl : b = b' := by
    rcases hP with ⟨hβ, hP⟩ | ⟨hβ, hP⟩ <;> rcases hP' with ⟨hβ', hP'⟩ | ⟨hβ', hP'⟩
    · rw [h.eq_nextPoint hP, h.eq_nextPoint hP']
    · exact absurd hβ' hβ
    · exact absurd hβ hβ'
    · rw [h.eq_nextPoint hP, h.eq_nextPoint hP']
  have eflip : ∀ z, baryDet T p ![z, w, b] = -baryDet T p ![w, z, b] := fun z => by
    simp [baryDet, Matrix.det_fin_three]; ring
  obtain rfl : a = a' := h.eq_of_side hp hab hab' (fun j => by
      fin_cases j <;> exact habp (by simp)) (habp' (by simp))
    (by rw [eflip, eflip]; nlinarith [mul_pos hd hd'])
  exact Relation.ReflTransGen.trans hsame (SameCorner.symm hsame')

/-- **Corners lie in corners.** -/
theorem sameCorner_lift {w : E} (hw : ({w} : Finset E) ∈ T.faces) {s t : Finset E}
    (hst : T.SameCorner w s t) {r r' : Finset E} (hs : s ∈ T.faces) (hs3 : s.card = 3)
    (hws : w ∈ s) (hr : r ∈ T'.faces) (hr3 : r.card = 3) (hwr : w ∈ r)
    (hrs : (r : Set E) ⊆ convexHull ℝ (s : Set E))
    (hr' : r' ∈ T'.faces) (hr3' : r'.card = 3) (hwr' : w ∈ r')
    (hrt : (r' : Set E) ⊆ convexHull ℝ (t : Set E)) : T'.SameCorner w r r' := by
  have fan : ∀ {s r r' : Finset E}, s ∈ T.faces → s.card = 3 → w ∈ s → r ∈ T'.faces →
      r.card = 3 → w ∈ r → (r : Set E) ⊆ convexHull ℝ (s : Set E) → r' ∈ T'.faces →
      r'.card = 3 → w ∈ r' → (r' : Set E) ⊆ convexHull ℝ (s : Set E) → T'.SameCorner w r r' := by
    intro s r r' hs hs3 hws hr hr3 hwr hrs hr' hr3' hwr' hrs'
    obtain ⟨z, hz, hzw⟩ := Finset.exists_mem_ne (show 1 < s.card by omega) w
    obtain ⟨q, hqw, hqz, rfl⟩ := exists_third hs3 hws hz hzw.symm
    have e : Set.range ![w, z, q] = (({w, z, q} : Finset E) : Set E) := by
      ext x; simp [eq_comm]; tauto
    exact h.sameCorner_fan (isOrderedFace_triple.2 ⟨hzw.symm, hqw.symm, hqz.symm, hs⟩)
      (subset_convexHull ℝ _ (by simp)) hr hr3 hwr (e ▸ hrs) hr' hr3' hwr' (e ▸ hrs')
  induction hst generalizing r' with
  | refl => exact fan hs hs3 hws hr hr3 hwr hrs hr' hr3' hwr' hrt
  | @tail s₁ t₁ _ hst ih =>
    obtain ⟨hs₁, ht₁, hc₁, hc₂, z, hz, hwz, hns⟩ := hst
    have hmem : w ∈ s₁ ∧ w ∈ t₁ := Finset.mem_inter.1 (hz ▸ by simp)
    have hmem' : z ∈ s₁ ∧ z ∈ t₁ := Finset.mem_inter.1 (hz ▸ by simp)
    obtain ⟨q, hqw, hqz, hq⟩ := exists_third hc₁ hmem.1 hmem'.1 hwz
    obtain ⟨q', hqw', hqz', hq'⟩ := exists_third hc₂ hmem.2 hmem'.2 hwz
    have hwzT : ({w, z} : Finset E) ∈ T.faces :=
      T.down_closed hs₁ (hz ▸ Finset.inter_subset_left) (Finset.insert_nonempty _ _)
    have hp := h.nextPoint_spec hwzT (h.singleton_mem hw)
      (subset_convexHull ℝ _ (by simp)) hwz
    set y := nextPoint T' T w z w
    have tri : ∀ {t : Finset E} {q : E}, t ∈ T.faces → q ≠ w → q ≠ z → t = {w, z, q} →
        ∃ a, T'.IsOrderedFace ![a, w, y] ∧
          (({a, w, y} : Finset E) : Set E) ⊆ convexHull ℝ (t : Set E) := by
      intro t q ht h₁ h₂ e
      subst e
      obtain ⟨a, ⟨ha, hat⟩, -⟩ := h.existsUnique_third hp.ne hp.mem_faces
        (isOrderedFace_triple.2 ⟨hwz, h₁.symm, h₂.symm, ht⟩) hp.left_mem hp.right_mem
      refine ⟨a, ha, ?_⟩
      have hm : convexHull ℝ ({w, z} : Set E) ⊆ convexHull ℝ ({w, z, q} : Set E) :=
        convexHull_mono (by simp [Set.insert_subset_iff])
      simp [Set.insert_subset_iff, hat, hm hp.left_mem, hm hp.right_mem]
    obtain ⟨a, ha, has⟩ := tri hs₁ hqw hqz hq
    obtain ⟨b, hb, hbt⟩ := tri ht₁ hqw' hqz' hq'
    obtain ⟨haw, hay, hwy, hfa⟩ := isOrderedFace_triple.1 ha
    obtain ⟨hbw, hby, -, hfb⟩ := isOrderedFace_triple.1 hb
    have hca := card_triple haw hay hwy
    have hcb := card_triple hbw hby hwy
    have hns' : ¬T'.IsSingularEdge w y := by
      intro hsing
      obtain ⟨u, v, huv, hp'⟩ := h.isSingularEdge_iff_piece.1 hsing
      obtain ⟨rfl, rfl⟩ := hp.ends_eq hp'
      exact hns huv
    have hab : a ≠ b := by
      rintro rfl
      have := (h.existsUnique_triangle hfa hca).unique ⟨hs₁, has⟩ ⟨ht₁, hbt⟩
      rw [this, Finset.inter_self] at hz
      rw [hz, Finset.card_pair hwz] at hc₂
      omega
    refine ((ih hfa hca (by simp) has).tail ⟨hfa, hfb, hca, hcb, y, ?_, hwy, hns'⟩).trans
      (fan ht₁ hc₂ hmem.2 hfb hcb (by simp) hbt hr' hr3' hwr' hrt)
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hx, hx'⟩
      · simp_all
      · exact hx
    · tauto

end IsSurfaceRefinement

end Geometry.SimplicialComplex

end

/-
The cyclic order of the intervals of a region on the rim of a face.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.FaceArcs

/-!
# Adjacent ends on the rim of a face

The intervals of the members of a region lie in a cycle on the rim of a face.  So every end has
exactly one adjacent end, of another member, and the part of the rim between two adjacent ends
has no point of the intervals.  When the intervals shrink the same ends stay adjacent and the
part of the rim between them grows.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_memberCycle`: the cycle.
* `SkeinStructure.Guts.DiscSystem.existsUnique_adjacent`: one adjacent end.
* `SkeinStructure.Guts.DiscSystem.adjacent_scale`: adjacency does not depend on the width.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
variable {φ : ℂ → X} {F : Set X} {Φ : Set (Set X)} {t t' : ℝ}

/-- **The intervals of a region lie in a cycle on the rim.** -/
theorem exists_memberCycle (hX : IsPared P) (hD : D.IsPrime) (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) (ht : |t| ≤ 1) :
    ∃ (lo hi nx : D.Member Φ → ℝ) (π₁ : Equiv.Perm (D.Member Φ)),
      (∀ p, D.memberArc φ p t = Circle.exp '' Icc (lo p) (hi p) ∧ lo p < hi p ∧ hi p < nx p ∧
        nx p < lo p + 2 * π ∧ Circle.exp (nx p) = Circle.exp (lo (π₁ p)) ∧ π₁ p ≠ p ∧
        ∀ p' : D.Member Φ, Disjoint (Circle.exp '' Ioo (hi p) (nx p)) (D.memberArc φ p' t)) ∧
      (∀ p u, D.IsMemberEnd φ p t u ↔ u = Circle.exp (lo p) ∨ u = Circle.exp (hi p)) ∧
      (⋃ p, D.memberArc φ p t ∪ Circle.exp '' Icc (hi p) (nx p)) = univ ∧
      (∀ a b, D.Adjacent φ Φ t a b ↔
        ∃ p, ({a, b} : Set Circle) = {Circle.exp (hi p), Circle.exp (nx p)}) ∧
      ∀ p (S : Set Circle), IsPreconnected S → Circle.exp (hi p) ∈ S → Circle.exp (nx p) ∈ S →
        (∀ p' : D.Member Φ,
          S ∩ D.memberArc φ p' t ⊆ {Circle.exp (hi p), Circle.exp (nx p)}) →
        S = Circle.exp '' Icc (hi p) (nx p) := by
  have : Nontrivial (D.Member Φ) := by
    obtain ⟨w, V, hV, hVΦ⟩ := id hΦ
    obtain ⟨w', V', hne, hV', he⟩ := exists_member_ne hD (w := w) hV
    exact ⟨⟨⟨(w', V'), hV', he.trans hVΦ⟩, ⟨(w, V), hV, hVΦ⟩,
      fun h => hne (congrArg (fun p : D.Member Φ => p.1.1) h)⟩⟩
  choose γ hγ hA hend using fun p : D.Member Φ => exists_memberPath hX hD hφ hF p ht
  obtain ⟨lo, hi, nx, π₁, hc, hcover, hS⟩ := exists_arcs_cycle _ γ hγ hA
    fun p p' hne => disjoint_memberArc hD hne
  have hpair : ∀ p, ({γ p 0, γ p 1} : Set Circle) = {Circle.exp (lo p), Circle.exp (hi p)} :=
    fun p => pair_eq_of_range_eq (hγ p) (hc p).2.1
      (by linarith [(hc p).2.2.1, (hc p).2.2.2.1]) ((hA p).symm.trans (hc p).1)
  have hend' : ∀ p u, D.IsMemberEnd φ p t u ↔
      u = Circle.exp (lo p) ∨ u = Circle.exp (hi p) := fun p u => by
    have h := Set.ext_iff.1 (hpair p) u
    simp only [mem_insert_iff, mem_singleton_iff] at h
    exact (hend p u).trans h
  have hne : ∀ p, Circle.exp (hi p) ≠ Circle.exp (nx p) := fun p e => by
    obtain ⟨-, h1, h2, h3, -⟩ := hc p
    have := circleExp_inj e (abs_lt.2 ⟨by linarith, by linarith [Real.pi_pos]⟩)
    linarith
  refine ⟨lo, hi, nx, π₁, hc, hend', hcover, fun a b => ⟨?_, ?_⟩, fun p S hSc h1 h2 hsub => ?_⟩
  · rintro ⟨hab, ⟨pa, ha⟩, ⟨pb, hb⟩, S, hSc, haS, hbS, hsub⟩
    obtain ⟨p, hp, -⟩ := hS S hSc a haS b hbS hab ⟨pa, (hend' pa a).1 ha⟩
      ⟨pb, (hend' pb b).1 hb⟩ hsub
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    have key : D.Adjacent φ Φ t (Circle.exp (hi p)) (Circle.exp (nx p)) := by
      refine ⟨hne p, ⟨p, (hend' p _).2 (Or.inr rfl)⟩,
        ⟨π₁ p, (hend' _ _).2 (Or.inl (hc p).2.2.2.2.1)⟩, _,
        isPreconnected_Icc.image _ Circle.exp.continuous.continuousOn,
        mem_image_of_mem _ (left_mem_Icc.2 (hc p).2.2.1.le),
        mem_image_of_mem _ (right_mem_Icc.2 (hc p).2.2.1.le), fun p' => ?_⟩
      rintro _ ⟨⟨c, ⟨h1, h2⟩, rfl⟩, hcA⟩
      rcases h1.eq_or_lt with rfl | h1
      · exact Or.inl rfl
      rcases h2.eq_or_lt with rfl | h2
      · exact Or.inr rfl
      exact absurd hcA (disjoint_left.1 ((hc p).2.2.2.2.2.2 p') ⟨c, ⟨h1, h2⟩, rfl⟩)
    rcases pair_eq_pair_iff.1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [key, key.symm]
  -- a connected set between two adjacent ends is the part of the rim between them
  obtain ⟨k, hk, hkS⟩ := hS S hSc _ h1 _ h2 (hne p) ⟨p, Or.inr rfl⟩
    ⟨π₁ p, Or.inl (hc p).2.2.2.2.1⟩ hsub
  have hkp : k = p := by
    by_contra hkp
    have hd := disjoint_gaps (π₁ := π₁) (fun l => ⟨(hc l).2.1, (hc l).2.2.1, (hc l).2.2.2.1,
      (hc l).2.2.2.2.1⟩) (fun l l' => (hc l').1 ▸ (hc l).2.2.2.2.2.2 l')
      (fun l l' hll => by dsimp only; rw [← (hc l).1, ← (hc l').1]; exact disjoint_memberArc hD hll) hkp
    rcases pair_eq_pair_iff.1 hk with ⟨e, -⟩ | ⟨e, -⟩
    · exact disjoint_left.1 hd ⟨_, left_mem_Icc.2 (hc k).2.2.1.le, e.symm⟩
        ⟨_, left_mem_Icc.2 (hc p).2.2.1.le, rfl⟩
    · exact disjoint_left.1 hd ⟨_, right_mem_Icc.2 (hc k).2.2.1.le, e.symm⟩
        ⟨_, left_mem_Icc.2 (hc p).2.2.1.le, rfl⟩
  subst hkp
  refine Subset.antisymm (fun u hu => ?_) hkS
  by_contra hout
  -- the middles of the two arcs are not in the set
  obtain ⟨hAk, h12, h23, h34, hnk, hπk, -⟩ := hc k
  obtain ⟨hAn, n12, n23, n34, -⟩ := hc (π₁ k)
  set d := (hi (π₁ k) - lo (π₁ k)) / 2 with hd
  have hd0 : 0 < d := by linarith
  have hm : Circle.exp ((lo k + hi k) / 2) ∉ S := fun h => by
    rcases hsub k ⟨h, hAk.ge ⟨_, ⟨by linarith, by linarith⟩, rfl⟩⟩ with e | e <;>
      have := circleExp_inj e (abs_lt.2 ⟨by linarith, by linarith [Real.pi_pos]⟩) <;> linarith
  have hm' : Circle.exp (nx k + d) ∉ S := fun h => by
    have e' : Circle.exp (nx k + d) = Circle.exp (lo (π₁ k) + d) :=
      circleExp_eq_of_sub_eq hnk (by ring)
    have hin : Circle.exp (nx k + d) ∈ D.memberArc φ (π₁ k) t :=
      hAn.ge ⟨lo (π₁ k) + d, ⟨by linarith, by linarith⟩, e'.symm⟩
    rcases hsub _ ⟨h, hin⟩ with e | e
    · exact hπk (by
        by_contra hne'
        exact disjoint_left.1 (disjoint_memberArc hD hne') hin
          (hAk.ge ⟨_, right_mem_Icc.2 h12.le, (e : _ = Circle.exp (hi k)).symm⟩))
    · rw [mem_singleton_iff, e', hnk] at e
      have := circleExp_inj e (abs_lt.2 ⟨by linarith [Real.pi_pos], by linarith [n23, n34]⟩)
      linarith
  obtain ⟨c, ⟨hc1, hc2⟩, rfl⟩ := exists_exp_eq_mem_Ioc u ((lo k + hi k) / 2)
  have hc2' : c < (lo k + hi k) / 2 + 2 * π := hc2.lt_of_ne fun e => hm (by
    rwa [e, Circle.exp_add_two_pi] at hu)
  have hcn : nx k < c := by
    by_contra! hle
    refine hout ⟨c, ⟨?_, hle⟩, rfl⟩
    by_contra! hlt
    rcases hsub k ⟨hu, hAk.ge ⟨c, ⟨by linarith, hlt.le⟩, rfl⟩⟩ with e | e <;>
      exact hout (by rw [e]; exact mem_image_of_mem _ (by simp [h23.le]))
  have hcd : nx k + d < c := by
    by_contra! hle
    have hin : Circle.exp c ∈ D.memberArc φ (π₁ k) t := hAn.ge
      ⟨lo (π₁ k) + (c - nx k), ⟨by linarith, by linarith⟩,
        (circleExp_eq_of_sub_eq hnk (by ring)).symm⟩
    rcases hsub _ ⟨hu, hin⟩ with e | e <;>
      exact hout (by rw [e]; exact mem_image_of_mem _ (by simp [h23.le]))
  exact hm' (exp_Icc_subset_of_isPreconnected hSc hm (by linarith) hc2' (by linarith) h1 hu
    ⟨_, ⟨by linarith, hcd.le⟩, rfl⟩)

/-- **An end has one adjacent end.** -/
theorem existsUnique_adjacent (hX : IsPared P) (hD : D.IsPrime) (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) (ht : |t| ≤ 1) {p : D.Member Φ} {a : Circle}
    (ha : D.IsMemberEnd φ p t a) :
    ∃! b, D.Adjacent φ Φ t a b := by
  obtain ⟨lo, hi, nx, π₁, hc, hend, -, hadj, -⟩ := exists_memberCycle hX hD hΦ hF hφ ht
  have hmem : ∀ p c, c = lo p ∨ c = hi p → Circle.exp c ∈ D.memberArc φ p t := by
    rintro p c (rfl | rfl)
    exacts [((hend p _).2 (Or.inl rfl)).mem, ((hend p _).2 (Or.inr rfl)).mem]
  have hsame : ∀ {p p' : D.Member Φ} {u : Circle}, u ∈ D.memberArc φ p t → u ∈ D.memberArc φ p' t → p = p' :=
    fun {p p' u} h h' => by_contra fun hne => disjoint_left.1 (disjoint_memberArc hD hne) h h'
  have hsep : ∀ p p', Circle.exp (lo p) ≠ Circle.exp (hi p') := fun p p' e => by
    obtain rfl : p = p' := hsame (hmem p _ (Or.inl rfl)) (e ▸ hmem p' _ (Or.inr rfl))
    have := circleExp_inj e (abs_lt.2
      ⟨by linarith [(hc p).2.2.1, (hc p).2.2.2.1], by linarith [(hc p).2.1, Real.pi_pos]⟩)
    linarith [(hc p).2.1]
  have hnx : ∀ k, Circle.exp (nx k) = Circle.exp (lo (π₁ k)) := fun k => (hc k).2.2.2.2.1
  rcases (hend p a).1 ha with rfl | rfl
  · have hk : Circle.exp (nx (π₁.symm p)) = Circle.exp (lo p) := by rw [hnx, π₁.apply_symm_apply]
    refine ⟨_, (hadj _ (Circle.exp (hi (π₁.symm p)))).2 ⟨π₁.symm p, by rw [hk, pair_comm]⟩,
      fun b hb => ?_⟩
    obtain ⟨k, hk'⟩ := (hadj _ _).1 hb
    rcases pair_eq_pair_iff.1 hk' with ⟨e, -⟩ | ⟨e, rfl⟩
    · exact absurd e (hsep p k)
    · rw [show k = π₁.symm p from π₁.injective (by
        rw [π₁.apply_symm_apply]
        exact (hsame (hmem p _ (Or.inl rfl)) ((e.trans (hnx k)) ▸ hmem _ _ (Or.inl rfl))).symm)]
  · refine ⟨_, (hadj _ (Circle.exp (nx p))).2 ⟨p, rfl⟩, fun b hb => ?_⟩
    obtain ⟨k, hk'⟩ := (hadj _ _).1 hb
    rcases pair_eq_pair_iff.1 hk' with ⟨e, rfl⟩ | ⟨e, -⟩
    · rw [hsame (hmem p _ (Or.inr rfl)) (e ▸ hmem k _ (Or.inr rfl))]
    · exact absurd (e.trans (hnx k)).symm (hsep _ p)

/-- Adjacent ends are ends of two members. -/
theorem ne_of_adjacent (hX : IsPared P) (hD : D.IsPrime) (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) (ht : |t| ≤ 1) {p p' : D.Member Φ} {a b : Circle}
    (ha : D.IsMemberEnd φ p t a) (hb : D.IsMemberEnd φ p' t b) (h : D.Adjacent φ Φ t a b) :
    p' ≠ p := by
  obtain ⟨lo, hi, nx, π₁, hc, hend, -, hadj, -⟩ := exists_memberCycle hX hD hΦ hF hφ ht
  have hsame : ∀ {p p' : D.Member Φ} {u : Circle}, D.IsMemberEnd φ p t u → D.IsMemberEnd φ p' t u → p = p' :=
    fun {p p' u} h h' =>
      by_contra fun hne => disjoint_left.1 (disjoint_memberArc hD hne) h.mem h'.mem
  obtain ⟨k, hk⟩ := (hadj a b).1 h
  have hn : D.IsMemberEnd φ (π₁ k) t (Circle.exp (nx k)) :=
    (hend _ _).2 (Or.inl (hc k).2.2.2.2.1)
  have hh : D.IsMemberEnd φ k t (Circle.exp (hi k)) := (hend _ _).2 (Or.inr rfl)
  rintro rfl
  rcases pair_eq_pair_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hc k).2.2.2.2.2.1 ((hsame hn hb).trans (hsame ha hh))
  · exact (hc k).2.2.2.2.2.1 ((hsame hn ha).trans (hsame hb hh))

/-- **The part of the rim between adjacent ends.** -/
theorem exists_gapArc (hX : IsPared P) (hD : D.IsPrime) (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) (ht : |t| ≤ 1) {a b : Circle} (h : D.Adjacent φ Φ t a b) :
    ∃ α β : ℝ, α < β ∧ β < α + 2 * π ∧ ({Circle.exp α, Circle.exp β} : Set Circle) = {a, b} ∧
      ∀ p : D.Member Φ, Disjoint (Circle.exp '' Ioo α β) (D.memberArc φ p t) := by
  obtain ⟨lo, hi, nx, π₁, hc, -, -, hadj, -⟩ := exists_memberCycle hX hD hΦ hF hφ ht
  obtain ⟨k, hk⟩ := (hadj a b).1 h
  obtain ⟨-, h1, h2, h3, -, -, h4⟩ := hc k
  exact ⟨hi k, nx k, h2, by linarith, hk.symm, h4⟩

/-- The width of the intervals grows with the parameter. -/
theorem cellWidth_mono (i : Fin m) (h : t' ≤ t) : D.cellWidth i t' ≤ D.cellWidth i t :=
  div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- A point of a narrower interval is a point of a wider one. -/
theorem cellPoint_rescale (V : Set (Σ i, Fin (D.sides i))) (x : Σ i, Fin (D.sides i))
    (ht : |t| ≤ 1) (r : ℝ) :
    D.cellPoint V x t' r =
      D.cellPoint V x t (r * D.cellWidth x.1 t' / D.cellWidth x.1 t) := by
  have := (cellWidth_bounds (D := D) (t := t) x.1 x.2.pos ht).1.ne'
  refine Subtype.ext ?_
  simp only [cellPoint]
  congr 2
  field_simp

/-- Narrower intervals lie in wider ones. -/
theorem memberArc_mono (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (h : t' ≤ t) (p : D.Member Φ) :
    D.memberArc φ p t' ⊆ D.memberArc φ p t := by
  rintro u ⟨x, hx, r, hr, hu⟩
  refine ⟨x, hx, _, ?_, hu.trans (congrArg _ (cellPoint_rescale _ x ht r))⟩
  obtain ⟨w', -⟩ := cellWidth_bounds (D := D) (t := t') x.1 x.2.pos ht'
  obtain ⟨w, -⟩ := cellWidth_bounds (D := D) (t := t) x.1 x.2.pos ht
  rw [abs_div, abs_mul, abs_of_pos w', abs_of_pos w, div_le_one w]
  calc |r| * D.cellWidth x.1 t' ≤ 1 * D.cellWidth x.1 t' :=
        mul_le_mul_of_nonneg_right hr w'.le
    _ ≤ D.cellWidth x.1 t := by rw [one_mul]; exact cellWidth_mono x.1 h

/-- An end of an interval is on a narrower one only when the width is the same. -/
theorem eq_of_end_mem_narrower (hD : D.IsPrime) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (h : t' ≤ t)
    {p p' : D.Member Φ} {x : Σ i, Fin (D.sides i)} (hx : x ∈ p.1.2) {r : ℝ}
    (hr : r = 1 ∨ r = -1) {u : Circle}
    (hu : φ u = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x t r)) (hu' : u ∈ D.memberArc φ p' t') :
    p' = p ∧ t' = t := by
  have hr' : |r| ≤ 1 := by rcases hr with rfl | rfl <;> simp
  obtain rfl : p' = p := by_contra fun hne => disjoint_left.1 (disjoint_memberArc hD hne)
    (memberArc_mono ht ht' h p' hu') ⟨x, hx, r, hr', hu⟩
  obtain ⟨y, hy, s, hs, hsu⟩ := hu'
  obtain ⟨w', -⟩ := cellWidth_bounds (D := D) (t := t') y.1 y.2.pos ht'
  obtain ⟨w, -⟩ := cellWidth_bounds (D := D) (t := t) y.1 y.2.pos ht
  have hle := cellWidth_mono (D := D) y.1 h
  have hs' : |s * D.cellWidth y.1 t' / D.cellWidth y.1 t| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos w', abs_of_pos w, div_le_one w]
    nlinarith [abs_nonneg s]
  obtain ⟨rfl, he⟩ := cellPoint_inj hD p'.2.1.1 hy hx ht hs' hr'
    ((cellPoint_rescale _ y ht s).symm.trans (side_inj (hsu.symm.trans hu)).2)
  refine ⟨rfl, le_antisymm h (not_lt.1 fun hlt => ?_)⟩
  have hlt' : D.cellWidth y.1 t' < D.cellWidth y.1 t := by
    have : (0 : ℝ) < 16 * D.sides y.1 := by have := y.2.pos; positivity
    exact div_lt_div_of_pos_right (by linarith) this
  rw [div_eq_iff w.ne'] at he
  have := congrArg abs he
  rw [abs_mul, abs_mul, abs_of_pos w', abs_of_pos w] at this
  rcases hr with rfl | rfl <;> simp at this <;> nlinarith [abs_nonneg s]

/-- **The chord of two adjacent ends has the intervals, also the narrower ones, on one side.** -/
theorem chordMap_pos_of_memberArc (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (hle : t' ≤ t) {α β : ℝ}
    (hαβ : α < β) (hβ : β < α + 2 * π)
    (hd : ∀ p : D.Member Φ, Disjoint (Circle.exp '' Ioo α β) (D.memberArc φ p t))
    {p : D.Member Φ} {u : Circle} (hu : u ∈ D.memberArc φ p t') (hua : u ≠ Circle.exp α)
    (hub : u ≠ Circle.exp β) :
    0 < chordMap (Circle.exp α) (Circle.exp β) u := by
  refine (chordMap_exp_pos_iff hαβ hβ).2 ?_
  rintro ⟨c, ⟨h1, h2⟩, rfl⟩
  rcases h1.eq_or_lt with rfl | h1
  · exact hua rfl
  rcases h2.eq_or_lt with rfl | h2
  · exact hub rfl
  exact disjoint_left.1 (hd p) ⟨c, ⟨h1, h2⟩, rfl⟩ (memberArc_mono ht ht' hle p hu)

/-- An end moves continuously on the rim with the width. -/
theorem exists_endPath (hX : IsPared P) (hD : D.IsPrime) (hF : F ∈ Φ) (hφ : D.IsFaceChart φ F)
    {p : D.Member Φ} (ht : |t| ≤ 1) {x : Σ i, Fin (D.sides i)} (hx : x ∈ p.1.2) {r : ℝ}
    (hr : |r| ≤ 1) {a : Circle} (ha : φ a = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x t r)) :
    ∃ γ : ℝ → Circle, ContinuousOn γ (Icc (-1) 1) ∧
      ∀ τ, |τ| ≤ 1 → φ (γ τ) = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x τ r) := by
  have hxF := edgeFace_eq_of_chart_eq hD hφ hF p ht hx hr ha
  have hex : ∀ τ : ℝ, ∃ u : Circle,
      |τ| ≤ 1 → φ u = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x τ r) := fun τ => by
    by_cases hτ : |τ| ≤ 1
    · obtain ⟨u, hu⟩ := exists_chart_eq hD hφ p hτ hx hxF hr
      exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun h => absurd h hτ⟩
  choose γ hγ using hex
  have := hX.t2Space
  have hc : Continuous fun u : Circle => φ u := hφ.continuousOn.comp_continuous
    continuous_subtype_val fun u => mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
  refine ⟨γ, continuousOn_iff_continuous_domRestrict.2 ?_, hγ⟩
  refine (hc.isClosedEmbedding fun u v => hφ.eq_of_eq).isEmbedding.isInducing.continuous_iff.2 ?_
  rw [show (fun u : Circle => φ u) ∘ (Icc (-1 : ℝ) 1).domRestrict γ =
      fun τ : Icc (-1 : ℝ) 1 => D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x (τ : ℝ) r) from
    funext fun τ => hγ τ (abs_le.2 τ.2)]
  refine (continuous_side _ _).comp (Continuous.subtype_mk ?_ _)
  simp only [rimAt, cellWidth]
  fun_prop

/-- **Adjacency does not depend on the width of the intervals.** -/
theorem adjacent_scale (hX : IsPared P) (hD : D.IsPrime) (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ)
    (hφ : D.IsFaceChart φ F) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) {p p' : D.Member Φ}
    {x x' : Σ i, Fin (D.sides i)} (hx : x ∈ p.1.2) (hx' : x' ∈ p'.1.2) {r r' : ℝ}
    (hr : r = 1 ∨ r = -1) (hr' : r' = 1 ∨ r' = -1) {a b a' b' : Circle}
    (ha : φ a = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x t r))
    (hb : φ b = D.side x'.1 p'.1.1.2 (D.cellPoint p'.1.2 x' t r'))
    (ha' : φ a' = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x t' r))
    (hb' : φ b' = D.side x'.1 p'.1.1.2 (D.cellPoint p'.1.2 x' t' r'))
    (h : D.Adjacent φ Φ t a b) :
    D.Adjacent φ Φ t' a' b' ∧ ∀ α β : ℝ, α < β → β < α + 2 * π →
      ({Circle.exp α, Circle.exp β} : Set Circle) = {a', b'} →
      (∀ p : D.Member Φ, Disjoint (Circle.exp '' Ioo α β) (D.memberArc φ p t')) → t' < t →
      a ∈ Circle.exp '' Ioo α β ∧ b ∈ Circle.exp '' Ioo α β := by
  have habs : ∀ {r : ℝ}, r = 1 ∨ r = -1 → |r| ≤ 1 := by rintro r (rfl | rfl) <;> simp
  have down : ∀ {t t' : ℝ}, |t| ≤ 1 → |t'| ≤ 1 → t' ≤ t → ∀ {p p' : D.Member Φ}
      {x x' : Σ i, Fin (D.sides i)}, x ∈ p.1.2 → x' ∈ p'.1.2 → ∀ {r r' : ℝ}, r = 1 ∨ r = -1 →
      r' = 1 ∨ r' = -1 → ∀ {a b a' b' : Circle},
      φ a = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x t r) →
      φ b = D.side x'.1 p'.1.1.2 (D.cellPoint p'.1.2 x' t r') →
      φ a' = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x t' r) →
      φ b' = D.side x'.1 p'.1.1.2 (D.cellPoint p'.1.2 x' t' r') →
      D.Adjacent φ Φ t a b →
      D.Adjacent φ Φ t' a' b' ∧ ∃ S : Set Circle, IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧ a' ∈ S ∧
        b' ∈ S ∧ ∀ q : D.Member Φ, S ∩ D.memberArc φ q t' ⊆ {a', b'} := by
    intro t t' ht ht' hle p p' x x' hx hx' r r' hr hr' a b a' b' ha hb ha' hb' h
    have hpp := ne_of_adjacent hX hD hΦ hF hφ ht ⟨x, hx, r, hr, ha⟩ ⟨x', hx', r', hr', hb⟩ h
    obtain ⟨-, -, -, S, hS, haS, hbS, hsub⟩ := h
    obtain ⟨γ, hγc, hγ⟩ := exists_endPath hX hD hF hφ ht hx (habs hr) ha
    obtain ⟨δ, hδc, hδ⟩ := exists_endPath hX hD hF hφ ht hx' (habs hr') hb
    have hIcc : Icc t' t ⊆ Icc (-1) 1 := Icc_subset_Icc (abs_le.1 ht').1 (abs_le.1 ht).2
    have eγ : γ t = a := hφ.eq_of_eq ((hγ t ht).trans ha.symm)
    have eδ : δ t = b := hφ.eq_of_eq ((hδ t ht).trans hb.symm)
    have eγ' : γ t' = a' := hφ.eq_of_eq ((hγ t' ht').trans ha'.symm)
    have eδ' : δ t' = b' := hφ.eq_of_eq ((hδ t' ht').trans hb'.symm)
    have hS' : IsPreconnected (S ∪ γ '' Icc t' t ∪ δ '' Icc t' t) := by
      refine IsPreconnected.union b (Or.inl hbS) ⟨t, right_mem_Icc.2 hle, eδ⟩ ?_
        (isPreconnected_Icc.image _ (hδc.mono hIcc))
      exact IsPreconnected.union a haS ⟨t, right_mem_Icc.2 hle, eγ⟩ hS
        (isPreconnected_Icc.image _ (hγc.mono hIcc))
    have haS' : a' ∈ S ∪ γ '' Icc t' t ∪ δ '' Icc t' t :=
      Or.inl (Or.inr ⟨t', left_mem_Icc.2 hle, eγ'⟩)
    have hbS' : b' ∈ S ∪ γ '' Icc t' t ∪ δ '' Icc t' t := Or.inr ⟨t', left_mem_Icc.2 hle, eδ'⟩
    have hsub' : ∀ q : D.Member Φ,
        (S ∪ γ '' Icc t' t ∪ δ '' Icc t' t) ∩ D.memberArc φ q t' ⊆ {a', b'} := by
      rintro q u ⟨(hu | ⟨τ, hτ, rfl⟩) | ⟨τ, hτ, rfl⟩, huq⟩
      · rcases hsub q ⟨hu, memberArc_mono ht ht' hle q huq⟩ with rfl | rfl
        · obtain ⟨-, rfl⟩ := eq_of_end_mem_narrower hD ht ht' hle hx hr ha huq
          exact Or.inl (eγ.symm.trans eγ')
        · obtain ⟨-, rfl⟩ := eq_of_end_mem_narrower hD ht ht' hle hx' hr' hb huq
          exact Or.inr (eδ.symm.trans eδ')
      · have hτ' : |τ| ≤ 1 := abs_le.2 (hIcc hτ)
        obtain ⟨-, rfl⟩ := eq_of_end_mem_narrower hD hτ' ht' hτ.1 hx hr (hγ τ hτ') huq
        exact Or.inl eγ'
      · have hτ' : |τ| ≤ 1 := abs_le.2 (hIcc hτ)
        obtain ⟨-, rfl⟩ := eq_of_end_mem_narrower hD hτ' ht' hτ.1 hx' hr' (hδ τ hτ') huq
        exact Or.inr eδ'
    refine ⟨⟨fun e => hpp ?_, ⟨p, x, hx, r, hr, ha'⟩, ⟨p', x', hx', r', hr', hb'⟩, _, hS', haS',
      hbS', hsub'⟩, _, hS', Or.inl (Or.inl haS), Or.inl (Or.inl hbS), haS', hbS', hsub'⟩
    by_contra hne
    exact disjoint_left.1 (disjoint_memberArc hD hne) ⟨x', hx', r', habs hr', hb'⟩
      (show b' ∈ D.memberArc φ p t' from e ▸ ⟨x, hx, r, habs hr, ha'⟩)
  rcases le_or_gt t' t with hle | hlt
  · obtain ⟨hadj, S, hS, haS, hbS, haS', hbS', hsub⟩ :=
      down ht ht' hle hx hx' hr hr' ha hb ha' hb' h
    refine ⟨hadj, fun α β hαβ hβ hpair hd hlt => ?_⟩
    obtain ⟨lo, hi, nx, π₁, -, -, -, hcyc, huniq⟩ := exists_memberCycle hX hD hΦ hF hφ ht'
    obtain ⟨k, hk⟩ := (hcyc a' b').1 hadj
    have hab : ∀ {T : Set Circle}, a' ∈ T → b' ∈ T →
        Circle.exp (hi k) ∈ T ∧ Circle.exp (nx k) ∈ T := fun {T} ha₁ hb₁ => by
      have hT : ({a', b'} : Set Circle) ⊆ T := pair_subset ha₁ hb₁
      rw [hk] at hT
      exact pair_subset_iff.1 hT
    have hIcc : ({a', b'} : Set Circle) ⊆ Circle.exp '' Icc α β := hpair ▸ pair_subset
      (mem_image_of_mem _ (left_mem_Icc.2 hαβ.le)) (mem_image_of_mem _ (right_mem_Icc.2 hαβ.le))
    have hgap : Circle.exp '' Icc α β = Circle.exp '' Icc (hi k) (nx k) := by
      obtain ⟨h1, h2⟩ := hab (hIcc (Or.inl rfl)) (hIcc (Or.inr rfl))
      refine huniq k _ (isPreconnected_Icc.image _ Circle.exp.continuous.continuousOn) h1 h2
        fun q => ?_
      rw [← hk, ← hpair]
      rintro _ ⟨⟨c, ⟨c1, c2⟩, rfl⟩, hcA⟩
      rcases c1.eq_or_lt with rfl | c1
      · exact Or.inl rfl
      rcases c2.eq_or_lt with rfl | c2
      · exact Or.inr rfl
      exact absurd hcA (disjoint_left.1 (hd q) ⟨c, ⟨c1, c2⟩, rfl⟩)
    obtain ⟨h1, h2⟩ := hab haS' hbS'
    have hSeq := huniq k S hS h1 h2 fun q => hk ▸ hsub q
    have hin : ∀ u ∈ S, u ≠ a' → u ≠ b' → u ∈ Circle.exp '' Ioo α β := fun u hu hua hub => by
      obtain ⟨c, ⟨c1, c2⟩, rfl⟩ := (hgap.trans hSeq.symm).ge hu
      have hends : ∀ d, d = α ∨ d = β → Circle.exp d = a' ∨ Circle.exp d = b' := fun d hd' =>
        hpair.le (by rcases hd' with rfl | rfl <;> simp)
      exact ⟨c, ⟨c1.lt_of_ne fun e => (hends c (Or.inl e.symm)).elim hua hub,
        c2.lt_of_ne fun e => (hends c (Or.inr e)).elim hua hub⟩, rfl⟩
    have hpp := ne_of_adjacent hX hD hΦ hF hφ ht ⟨x, hx, r, hr, ha⟩ ⟨x', hx', r', hr', hb⟩ h
    have hma : a' ∈ D.memberArc φ p t' := ⟨x, hx, r, habs hr, ha'⟩
    have hmb : b' ∈ D.memberArc φ p' t' := ⟨x', hx', r', habs hr', hb'⟩
    exact ⟨hin a haS (fun e => hlt.ne (eq_of_end_mem_narrower hD ht ht' hle hx hr ha (e ▸ hma)).2)
        fun e => hlt.ne (eq_of_end_mem_narrower hD ht ht' hle hx hr ha (e ▸ hmb)).2,
      hin b hbS (fun e => hlt.ne (eq_of_end_mem_narrower hD ht ht' hle hx' hr' hb (e ▸ hma)).2)
        fun e => hlt.ne (eq_of_end_mem_narrower hD ht ht' hle hx' hr' hb (e ▸ hmb)).2⟩
  · refine ⟨?_, fun _ _ _ _ _ _ hlt' => absurd hlt' hlt.not_gt⟩
    obtain ⟨c', hc', -⟩ := existsUnique_adjacent hX hD hΦ hF hφ ht'
      (p := p) ⟨x, hx, r, hr, ha'⟩
    obtain ⟨-, -, ⟨q, y, hy, s, hs, hc⟩, -⟩ := id hc'
    obtain ⟨γ, -, hγ⟩ := exists_endPath hX hD hF hφ ht' hy (habs hs) hc
    have := (down ht' ht hlt.le hx hy hr hs ha' hc ha (hγ t ht) hc').1
    have e : γ t = b :=
      (existsUnique_adjacent hX hD hΦ hF hφ ht (p := p) ⟨x, hx, r, hr, ha⟩).unique this h
    have hbt := hγ t ht
    rw [e] at hbt
    obtain rfl : q = p' := by_contra fun hne => disjoint_left.1 (disjoint_memberArc hD hne)
      ⟨y, hy, s, habs hs, hbt⟩ ⟨x', hx', r', habs hr', hb⟩
    obtain ⟨rfl, rfl⟩ := cellPoint_inj hD q.2.1.1 hy hx' ht (habs hs) (habs hr')
      (side_inj (hbt.symm.trans hb)).2
    exact (hφ.eq_of_eq (hc.trans hb'.symm)) ▸ hc'

end SkeinStructure.Guts.DiscSystem

end

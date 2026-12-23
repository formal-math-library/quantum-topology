import Canon.CategoryTheory.Omega.Cell.StrictRealization
import Canon.Lemmas.ComplementaryLemmas.OmegaCat.CubeComplex
import Canon.Lemmas.ComplementaryLemmas.OmegaCat.Triangle

/-!
# The realization of the oriented triangle

The triangle in the plane with the vertices `(-1, 0)`, `(0, 1)` and `(1, 0)` is a strict realization
of the oriented triangle.

## Main definitions

* `ComplementaryLemmas.OmegaCat.triangleRealization`
-/

open Metric Set Topology CategoryTheory

namespace ComplementaryLemmas.OmegaCat

/-- The closed triangle with the vertices `(-1, 0)`, `(0, 1)` and `(1, 0)`. -/
abbrev planeTriangle : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ 1}

/-- The cells of the triangle in the plane, with parameters in `[-1, 1]`. -/
noncomputable def triPoint : TriCell.{0} → ℝ → ℝ → ℝ × ℝ
  | .v0, _, _ => (-1, 0)
  | .v1, _, _ => (0, 1)
  | .v2, _, _ => (1, 0)
  | .fst, s, _ => ((s - 1) / 2, (1 + s) / 2)
  | .snd, s, _ => ((1 + s) / 2, (1 - s) / 2)
  | .long, s, _ => (s, 0)
  | .path, s, _ => (s, 1 - |s|)
  | .face, s, t => (s, (1 + t) / 2 * (1 - |s|))

/-- The cells lie in the triangle. -/
theorem triPoint_mem (a : TriCell.{0}) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    triPoint a s t ∈ planeTriangle := by
  have hs' := abs_le.1 hs
  have ht' := abs_le.1 ht
  cases a
  · exact ⟨le_rfl, by norm_num [triPoint]⟩
  · exact ⟨by norm_num [triPoint], by norm_num [triPoint]⟩
  · exact ⟨le_rfl, by norm_num [triPoint]⟩
  · refine ⟨by simp only [triPoint]; linarith, ?_⟩
    simp only [triPoint]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · refine ⟨by simp only [triPoint]; linarith, ?_⟩
    simp only [triPoint]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · exact ⟨le_rfl, by simpa [triPoint] using hs⟩
  · exact ⟨by simpa [triPoint] using hs, by simp [triPoint]⟩
  · refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
    simp only [triPoint]
    nlinarith

/-- The cells depend continuously on the parameters. -/
theorem continuous_triPoint (a : TriCell.{0}) :
    Continuous fun p : ℝ × ℝ => triPoint a p.1 p.2 := by
  cases a <;> simp only [triPoint] <;> fun_prop

/-- The cell of the triangle that contains a given point inside. -/
noncomputable def triLocate (p : ℝ × ℝ) : TriCell.{0} :=
  if p.2 = 0 then (if p.1 = -1 then .v0 else if p.1 = 1 then .v2 else .long)
  else if |p.1| + p.2 = 1 then (if p.1 = 0 then .v1 else if p.1 < 0 then .fst else .snd)
  else .face

/-- An inner point of a cell lies in no other cell. -/
theorem triLocate_triPoint (a : TriCell.{0}) (ha : a ≠ .path) {s t : ℝ} (hs : |s| < 1)
    (ht : |t| < 1) : triLocate (triPoint a s t) = a := by
  have hs' := abs_lt.1 hs
  have ht' := abs_lt.1 ht
  cases a
  · simp [triLocate, triPoint]
  · simp [triLocate, triPoint]
  · simp [triLocate, triPoint]; norm_num
  · have h₁ : (1 + s) / 2 ≠ 0 := by linarith
    have h₂ : |(s - 1) / 2| + (1 + s) / 2 = 1 := by rw [abs_of_neg (by linarith)]; ring
    have h₃ : (s - 1) / 2 ≠ 0 := by linarith
    have h₄ : (s - 1) / 2 < 0 := by linarith
    simp [triLocate, triPoint, h₁, h₂, h₃, h₄]
  · have h₁ : (1 - s) / 2 ≠ 0 := by linarith
    have h₂ : |(1 + s) / 2| + (1 - s) / 2 = 1 := by rw [abs_of_pos (by linarith)]; ring
    have h₃ : (1 + s) / 2 ≠ 0 := by linarith
    have h₄ : ¬ (1 + s) / 2 < 0 := by linarith
    simp [triLocate, triPoint, h₁, h₂, h₃, h₄]
  · have h₁ : s ≠ -1 := by linarith
    have h₂ : s ≠ 1 := by linarith
    simp [triLocate, triPoint, h₁, h₂]
  · exact absurd rfl ha
  · have h₁ : (1 + t) / 2 * (1 - |s|) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
    have h₂ : |s| + (1 + t) / 2 * (1 - |s|) ≠ 1 := by nlinarith
    simp only [triLocate, triPoint, h₁, h₂, if_false]

/-- The parameters of an inner point of an edge are determined by the point. -/
theorem triPoint_eq_left {a : TriCell.{0}} (ha : a.dim ≠ 0) {s t s' t' : ℝ}
    (h : triPoint a s t = triPoint a s' t') : s = s' := by
  have h₁ := congrArg Prod.fst h
  cases a <;> simp only [triPoint] at h₁ <;> first | exact absurd rfl ha | linarith

/-- The parameters of an inner point of the face are determined by the point. -/
theorem triPoint_eq_right {s t t' : ℝ} (hs : |s| < 1)
    (h : triPoint .face s t = triPoint .face s t') : t = t' := by
  have h₂ := mul_right_cancel₀ (sub_pos.2 hs).ne' (congrArg Prod.snd h)
  linarith

/-- The characteristic maps of the triangle in the plane. -/
noncomputable def triMap (n : ℕ) (e : TriGen.{0} n) (x : Fin n → ℝ) : planeTriangle :=
  ⟨triPoint e.1 (coord x 0) (coord x 1), triPoint_mem _ (abs_coord_le x 0) (abs_coord_le x 1)⟩

/-- The boundary of a cell of the triangle in the plane consists of cells of lower dimension. -/
theorem triPoint_boundary {a : TriCell.{0}} (ha : a ≠ .path) {s t : ℝ} (hs : |s| ≤ 1)
    (h : (|s| = 1 ∧ 0 < a.dim) ∨ (|t| = 1 ∧ 1 < a.dim)) :
    ∃ b : TriCell.{0}, b ≠ .path ∧ b.dim < a.dim ∧
      ∃ s' t', |s'| ≤ 1 ∧ |t'| ≤ 1 ∧ triPoint a s t = triPoint b s' t' := by
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have key (b : TriCell.{0}) (hb : b ≠ .path ∧ b.dim < a.dim) {s' : ℝ} (hs' : |s'| ≤ 1)
      (e : triPoint a s t = triPoint b s' 0) : ∃ b : TriCell.{0}, b ≠ .path ∧ b.dim < a.dim ∧
        ∃ s' t', |s'| ≤ 1 ∧ |t'| ≤ 1 ∧ triPoint a s t = triPoint b s' t' :=
    ⟨b, hb.1, hb.2, s', 0, hs', h0, e⟩
  cases a
  · obtain ⟨-, h⟩ | ⟨-, h⟩ := h <;> exact absurd h (by decide)
  · obtain ⟨-, h⟩ | ⟨-, h⟩ := h <;> exact absurd h (by decide)
  · obtain ⟨-, h⟩ | ⟨-, h⟩ := h <;> exact absurd h (by decide)
  · obtain ⟨h, -⟩ | ⟨-, h⟩ := h
    · obtain rfl | rfl := eq_or_eq_neg_of_abs_eq h
      · exact key .v1 ⟨nofun, by decide⟩ h0 (by norm_num [triPoint])
      · exact key .v0 ⟨nofun, by decide⟩ h0 (by norm_num [triPoint])
    · exact absurd h (by decide)
  · obtain ⟨h, -⟩ | ⟨-, h⟩ := h
    · obtain rfl | rfl := eq_or_eq_neg_of_abs_eq h
      · exact key .v2 ⟨nofun, by decide⟩ h0 (by norm_num [triPoint])
      · exact key .v1 ⟨nofun, by decide⟩ h0 (by norm_num [triPoint])
    · exact absurd h (by decide)
  · obtain ⟨h, -⟩ | ⟨-, h⟩ := h
    · obtain rfl | rfl := eq_or_eq_neg_of_abs_eq h
      · exact key .v2 ⟨nofun, by decide⟩ h0 rfl
      · exact key .v0 ⟨nofun, by decide⟩ h0 rfl
    · exact absurd h (by decide)
  · exact absurd rfl ha
  · obtain ⟨h, -⟩ | ⟨h, -⟩ := h
    · obtain rfl | rfl := eq_or_eq_neg_of_abs_eq h
      · exact key .v2 ⟨nofun, by decide⟩ h0 (by simp [triPoint])
      · exact key .v0 ⟨nofun, by decide⟩ h0 (by simp [triPoint])
    · have hs' := abs_le.1 hs
      obtain rfl | rfl := eq_or_eq_neg_of_abs_eq h
      · obtain h | h := le_total s 0
        · refine key .fst ⟨nofun, by decide⟩ (s' := 2 * s + 1) (abs_le.2 ⟨?_, ?_⟩) ?_
          · linarith
          · linarith
          · simp only [triPoint, abs_of_nonpos h]
            exact Prod.ext (by ring) (by ring)
        · refine key .snd ⟨nofun, by decide⟩ (s' := 2 * s - 1) (abs_le.2 ⟨?_, ?_⟩) ?_
          · linarith
          · linarith
          · simp only [triPoint, abs_of_nonneg h]
            exact Prod.ext (by ring) (by ring)
      · exact key .long ⟨nofun, by decide⟩ hs (by simp [triPoint])

/-- The points of the closed cells of the triangle in the plane. -/
theorem mem_image_triMap {n : ℕ} (e : TriGen.{0} n) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    {p : planeTriangle} (hp : p.1 = triPoint e.1 s t) : p ∈ triMap n e '' closedBall 0 1 := by
  have hx : (fun i : Fin n => if i.1 = 0 then s else t) ∈ closedBall 0 1 := by
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
    split_ifs
    exacts [hs, ht]
  refine ⟨_, hx, Subtype.ext (Eq.trans ?_ hp.symm)⟩
  obtain ⟨a, ha, rfl⟩ := e
  cases a
  · rfl
  · rfl
  · rfl
  · exact congrArg (fun r => triPoint .fst r 0) (coord_of_mem hx ⟨0, Nat.one_pos⟩)
  · exact congrArg (fun r => triPoint .snd r 0) (coord_of_mem hx ⟨0, Nat.one_pos⟩)
  · exact congrArg (fun r => triPoint .long r 0) (coord_of_mem hx ⟨0, Nat.one_pos⟩)
  · exact absurd rfl ha
  · exact congrArg₂ (triPoint .face) (coord_of_mem hx ⟨0, Nat.two_pos⟩)
      (coord_of_mem hx ⟨1, Nat.one_lt_two⟩)

/-- The triangle in the plane is made of cubes. -/
theorem isCubeComplex_triMap : IsCubeComplex triMap where
  eventually_isEmpty := Filter.eventually_atTop.2 ⟨3, fun n hn => ⟨fun e => by
    have := (by decide : ∀ a : TriCell.{0}, a.dim ≤ 2) e.1
    have := e.2.2
    omega⟩⟩
  finite _ := Subtype.finite
  continuousOn n e := (Continuous.subtype_mk ((continuous_triPoint e.1).comp
    ((continuous_coord 0).prodMk (continuous_coord 1))) _).continuousOn
  eq_of_eq {n m} e e' s hs t ht h := by
    have h' : triPoint e.1 (coord s 0) (coord s 1) = triPoint e'.1 (coord t 0) (coord t 1) :=
      congrArg Subtype.val h
    have he : e.1 = e'.1 := by
      rw [← triLocate_triPoint e.1 e.2.1 (abs_coord_lt hs 0) (abs_coord_lt hs 1), h',
        triLocate_triPoint e'.1 e'.2.1 (abs_coord_lt ht 0) (abs_coord_lt ht 1)]
    obtain rfl : n = m := by rw [← e.2.2, he, e'.2.2]
    obtain rfl : e = e' := Subtype.ext he
    have hst : s = t := by
      have hs' := ball_subset_closedBall hs
      have ht' := ball_subset_closedBall ht
      funext i
      obtain ⟨i, hi⟩ := i
      have hn := e.2.2
      have h₀ (h0 : 0 < n) : coord s 0 = coord t 0 := triPoint_eq_left (by omega) h'
      obtain _ | _ | i := i
      · rw [← coord_of_mem hs' ⟨0, hi⟩, ← coord_of_mem ht' ⟨0, hi⟩, h₀ hi]
      · have hf := (by decide : ∀ a : TriCell.{0}, 1 < a.dim → a = .face) e.1 (by omega)
        rw [hf, h₀ (Nat.zero_lt_of_lt hi)] at h'
        rw [← coord_of_mem hs' ⟨1, hi⟩, ← coord_of_mem ht' ⟨1, hi⟩]
        exact triPoint_eq_right (abs_coord_lt ht 0) h'
      · have := (by decide : ∀ a : TriCell.{0}, a.dim ≤ 2) e.1
        omega
    rw [hst]
  boundary n e s hs := by
    have hs' := sphere_subset_closedBall hs
    obtain ⟨⟨i, hi⟩, h⟩ := exists_abs_eq_one hs
    rw [← coord_of_mem hs' ⟨i, hi⟩] at h
    have hd := e.2.2
    have hn := (by decide : ∀ a : TriCell.{0}, a.dim ≤ 2) e.1
    obtain ⟨b, hb, hbd, s', t', hs₁, ht₁, hq⟩ := triPoint_boundary (t := coord s 1) e.2.1
      (abs_coord_le s 0) (by
        obtain _ | _ | i := i
        · exact .inl ⟨h, by omega⟩
        · exact .inr ⟨h, by omega⟩
        · omega)
    exact ⟨b.dim, hd ▸ hbd, ⟨b, hb, rfl⟩, mem_image_triMap _ hs₁ ht₁ hq⟩
  cover p := by
    obtain ⟨⟨s, h⟩, h₀, h₁⟩ := p
    simp only at h₀ h₁
    have hs : |s| ≤ 1 := by linarith
    obtain hs' | hs' := hs.lt_or_eq
    · have hpos : 0 < 1 - |s| := by linarith
      refine ⟨2, ⟨.face, nofun, rfl⟩, mem_image_triMap _ hs (t := 2 * h / (1 - |s|) - 1)
        (abs_le.2 ⟨?_, ?_⟩) ?_⟩
      · have := div_nonneg (mul_nonneg zero_le_two h₀) hpos.le
        linarith
      · have : 2 * h / (1 - |s|) ≤ 2 := (div_le_iff₀ hpos).2 (by linarith)
        linarith
      · refine Prod.ext rfl ?_
        simp only [triPoint]
        field_simp
        ring
    · exact ⟨1, ⟨.long, nofun, rfl⟩, mem_image_triMap _ hs (t := 0) (by norm_num)
        (Prod.ext rfl (by simp only [triPoint]; linarith))⟩

/-- The maps of cubes to the triangle in the plane are globes. -/
theorem isGlobe_triMap (n : ℕ) (e : TriGen.{0} n) : IsGlobe (triMap n e) := by
  rintro ⟨i, hi⟩ s hs t ht h hst
  refine Subtype.ext ?_
  change triPoint e.1 (coord s 0) (coord s 1) = triPoint e.1 (coord t 0) (coord t 1)
  have h0 : coord s 0 = coord t 0 := by
    have := hst ⟨0, Nat.zero_lt_of_lt hi⟩ (Nat.zero_le _)
    rwa [← coord_of_mem hs, ← coord_of_mem ht] at this
  rw [← h0]
  have hd := e.2.2
  have hn := (by decide : ∀ a : TriCell.{0}, a.dim ≤ 2) e.1
  obtain _ | _ | i := i
  · rw [← coord_of_mem hs] at h
    generalize e.1 = a at hd
    cases a <;> simp [triPoint, show |coord s 0| = 1 from h]
  · have := hst ⟨1, hi⟩ le_rfl
    rw [← coord_of_mem hs, ← coord_of_mem ht] at this
    rw [show coord s 1 = coord t 1 from this]
  · omega

/-- A map that agrees with a chosen map follows the chosen cell. -/
theorem follows_of_eq {n : ℕ} (b : TriGen.{0} n) {f : (Fin n → ℝ) → planeTriangle}
    (hf : ∀ t, (f t).1 = triPoint b.1 (coord t 0) (coord t 1)) :
    Follows triangle.str triangleCell triMap f b.1 := by
  have : f = triMap n b := funext fun t => Subtype.ext (hf t)
  rw [this]
  exact Follows.atom b

/-- An edge of the triangle in the plane ends in its vertices. -/
theorem follows_vertex {a b : TriCell.{0}} (ha : a ≠ .path ∧ a.dim = 0 + 1)
    (hb : b ≠ .path ∧ b.dim = 0) {r : ℝ} (hr : |r| = 1) (h : ∀ s, triPoint a r s = triPoint b 0 0) :
    Follows triangle.str triangleCell triMap
      (fun t : Fin 0 → ℝ => triMap (0 + 1) ⟨a, ha⟩ (Fin.snoc t r)) b := by
  refine follows_of_eq ⟨b, hb⟩ fun t => ?_
  have hr' := abs_le.1 hr.le
  change triPoint a (coord _ 0) _ = triPoint b 0 0
  rw [(coord_snoc t r).2, min_eq_left hr'.2, max_eq_right hr'.1, h]

/-- The hemispheres of the cells of the triangle in the plane follow their sources and targets. -/
theorem follows_triMap (n : ℕ) (e : TriGen.{0} (n + 1)) :
    Follows triangle.str triangleCell triMap
        (fun t => triMap (n + 1) e (Fin.snoc t (-1))) (triangle.str.src n e.1) ∧
      Follows triangle.str triangleCell triMap
        (fun t => triMap (n + 1) e (Fin.snoc t 1)) (triangle.str.tgt n e.1) := by
  obtain ⟨a, ha, hn⟩ := e
  have h₁ : |(-1 : ℝ)| = 1 := by norm_num
  cases a
  · exact absurd hn (Nat.succ_ne_zero n).symm
  · exact absurd hn (Nat.succ_ne_zero n).symm
  · exact absurd hn (Nat.succ_ne_zero n).symm
  · obtain rfl : n = 0 := (Nat.succ.inj hn).symm
    exact ⟨follows_vertex (b := .v0) _ ⟨nofun, rfl⟩ h₁ fun _ => by norm_num [triPoint],
      follows_vertex (b := .v1) _ ⟨nofun, rfl⟩ abs_one fun _ => by norm_num [triPoint]⟩
  · obtain rfl : n = 0 := (Nat.succ.inj hn).symm
    exact ⟨follows_vertex (b := .v1) _ ⟨nofun, rfl⟩ h₁ fun _ => by norm_num [triPoint],
      follows_vertex (b := .v2) _ ⟨nofun, rfl⟩ abs_one fun _ => by norm_num [triPoint]⟩
  · obtain rfl : n = 0 := (Nat.succ.inj hn).symm
    exact ⟨follows_vertex (b := .v0) _ ⟨nofun, rfl⟩ h₁ fun _ => by norm_num [triPoint],
      follows_vertex (b := .v2) _ ⟨nofun, rfl⟩ abs_one fun _ => by norm_num [triPoint]⟩
  · exact absurd rfl ha
  · obtain rfl : n = 1 := (Nat.succ.inj hn).symm
    refine ⟨follows_of_eq (n := 1) ⟨.long, nofun, rfl⟩ fun t => ?_, ?_⟩
    · change triPoint .face (coord _ 0) (coord _ 1) = triPoint .long (coord t 0) (coord t 1)
      rw [(coord_snoc t (-1)).2, (coord_snoc t (-1)).1 0 Nat.one_pos]
      norm_num [triPoint]
    · have hu (t : Fin 1 → ℝ) (r : ℝ) :
          coord (Function.update t 0 r) 0 = max (-1) (min r 1) := by
        rw [coord, dif_pos Nat.one_pos]
        exact congrArg (fun r => max (-1) (min r 1)) (Function.update_self 0 r t)
      have := Follows.comp (S := triangle.str) (cell := triangleCell) (glob := triMap) (0 : Fin 1)
        (Follows.atom (⟨.fst, nofun, rfl⟩ : TriGen 1))
        (Follows.atom (⟨.snd, nofun, rfl⟩ : TriGen 1)) rfl fun t _ => Subtype.ext (by
          change triPoint .fst (coord (Function.update t 0 1) 0) 0 =
            triPoint .snd (coord (Function.update t 0 (-1)) 0) 0
          rw [hu, hu]
          norm_num [triPoint])
      convert this using 1
      swap
      · rfl
      funext t
      refine Subtype.ext ?_
      rw [apply_ite Subtype.val]
      change triPoint .face (coord _ 0) (coord _ 1) =
        if t 0 ≤ 0 then triPoint .fst (coord (Function.update t 0 (2 * t 0 + 1)) 0) 0
        else triPoint .snd (coord (Function.update t 0 (2 * t 0 - 1)) 0) 0
      rw [hu, hu, (coord_snoc t 1).2, (coord_snoc t 1).1 0 Nat.one_pos, coord, dif_pos Nat.one_pos]
      change triPoint .face (max (-1) (min (t 0) 1)) (max (-1) (min 1 1)) = _
      have h₁ : max (-1 : ℝ) (min 1 1) = 1 := by norm_num
      rw [h₁]
      split_ifs with h
      · have h₂ : max (-1) (min (2 * t 0 + 1) 1) = 2 * max (-1) (min (t 0) 1) + 1 := by
          rw [min_eq_left (by linarith), min_eq_left (by linarith)]
          obtain h' | h' := le_total (-1) (t 0)
          · rw [max_eq_right h', max_eq_right (by linarith)]
          · rw [max_eq_left h', max_eq_left (by linarith)]
            norm_num
        rw [h₂]
        have h₃ : max (-1) (min (t 0) 1) ≤ 0 := max_le (by norm_num) ((min_le_left _ _).trans h)
        simp only [triPoint, abs_of_nonpos h₃]
        exact Prod.ext (by ring) (by ring)
      · rw [not_le] at h
        have h₂ : max (-1) (min (2 * t 0 - 1) 1) = 2 * max (-1) (min (t 0) 1) - 1 := by
          obtain h' | h' := le_total (t 0) 1
          · rw [min_eq_left h', min_eq_left (by linarith), max_eq_right (by linarith),
              max_eq_right (by linarith)]
          · rw [min_eq_right h', min_eq_right (by linarith)]
            norm_num
        rw [h₂]
        have h₃ : 0 ≤ max (-1) (min (t 0) 1) := le_max_of_le_right (le_min h.le zero_le_one)
        simp only [triPoint, abs_of_nonneg h₃]
        exact Prod.ext (by ring) (by ring)

/-- **The triangle in the plane is a strict realization of the oriented triangle.** -/
noncomputable def triangleRealization :
    CategoryTheory.Polygraph.StrictRealization isFreeOn_triangle.{0}.cellComplex where
  space := TopCat.of planeTriangle
  t2Space := inferInstanceAs (T2Space planeTriangle)
  cwComplex := isCubeComplex_triMap.cwComplex
  atomEquiv n := Equiv.refl (TriGen n)
  isGlobe := isGlobe_triMap
  follows_src n e := by
    have h : CategoryTheory.Polygraph.atomCell isFreeOn_triangle.{0}.cellComplex = triangleCell :=
      funext₂ isFreeOn_triangle.atomCell_cellComplex
    rw [h]
    exact (follows_triMap n e).1
  follows_tgt n e := by
    have h : CategoryTheory.Polygraph.atomCell isFreeOn_triangle.{0}.cellComplex = triangleCell :=
      funext₂ isFreeOn_triangle.atomCell_cellComplex
    rw [h]
    exact (follows_triMap n e).2

end ComplementaryLemmas.OmegaCat

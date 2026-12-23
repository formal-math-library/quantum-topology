/-
Paths on the sphere without some points of the real line.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Paths on the sphere without marked points

A path from the upper half plane to a point off the real line is given by the interval in which it
crosses the real line, if it does so at most once.

## Main results

* `DefectTQFT.RTDefect.IsThrough.eq`: such paths with the same ends are homotopic.
* `DefectTQFT.RTDefect.IsTurned.trans_eq`: paths along a piece of wall.
-/

open CategoryTheory
open scoped OnePoint

noncomputable section

namespace DefectTQFT.RTDefect

variable {N : ℕ}

/-- The plane, cut along the real line but between the marked points `i - 1` and `i`. -/
def gapPlane (N i : ℕ) : Set ℂ :=
  {w | w.im = 0 → (0 < i → (i : ℝ) - 1 < w.re) ∧ (i < N → w.re < i)}

theorem starConvex_gapPlane (i : ℕ) : StarConvex ℝ ((i : ℂ) - 1 / 2) (gapPlane N i) := by
  intro w hw a b ha hb hab h
  have h1 : (a • ((i : ℂ) - 1 / 2) + b • w).im = b * w.im := by simp
  have h2 : (a • ((i : ℂ) - 1 / 2) + b • w).re = a * (i - 1 / 2) + b * w.re := by simp
  rw [h1] at h
  rw [h2]
  rcases hb.eq_or_lt with rfl | hb
  · obtain rfl : a = 1 := by linarith
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · obtain ⟨h3, h4⟩ := hw ((mul_eq_zero.1 h).resolve_left hb.ne')
    obtain rfl : a = 1 - b := by linarith
    exact ⟨fun hi => by nlinarith [mul_pos hb (sub_pos.2 (h3 hi))],
      fun hi => by nlinarith [mul_pos hb (sub_pos.2 (h4 hi))]⟩

instance (i : ℕ) : ContractibleSpace (gapPlane N i) :=
  (starConvex_gapPlane i).contractibleSpace ⟨Complex.I, fun h => by simp at h⟩

theorem natCast_notMem_gapPlane (i : ℕ) (j : Fin N) : (j : ℂ) ∉ gapPlane N i := by
  intro h
  obtain ⟨h₁, h₂⟩ := h (Complex.natCast_im _)
  rw [Complex.natCast_re] at h₁ h₂
  have h₃ (hi : i < N) : (j : ℕ) < i := by exact_mod_cast h₂ hi
  have h₄ (hi : 0 < i) : i < (j : ℕ) + 1 := by exact_mod_cast sub_lt_iff_lt_add.1 (h₁ hi)
  have := j.2
  omega

variable (N) in
/-- The cut plane in the sphere without the marked points. -/
def ofGap (i : ℕ) : C(gapPlane N i, Unmarked N) where
  toFun w := ⟨(w : ℂ), fun j hj => natCast_notMem_gapPlane i j (OnePoint.coe_injective hj ▸ w.2)⟩
  continuous_toFun := (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _

/-- In the cut plane all paths with the same ends are homotopic. -/
theorem mk_eq_of_gapPlane {i : ℕ} {a b : Unmarked N} {p p' : Path a b}
    (hp : ∀ t, ∃ w ∈ gapPlane N i, (p t : OnePoint ℂ) = (w : ℂ))
    (hp' : ∀ t, ∃ w ∈ gapPlane N i, (p' t : OnePoint ℂ) = (w : ℂ)) :
    Path.Homotopic.Quotient.mk p = .mk p' := by
  have key (q : Path a b) (hq : ∀ t, ∃ w ∈ gapPlane N i, (q t : OnePoint ℂ) = (w : ℂ)) :
      ∃ u v : gapPlane N i, ∃ (hu : a = ofGap N i u) (hv : b = ofGap N i v) (r : Path u v),
        q = (r.map (ofGap N i).continuous).cast hu hv := by
    choose w hw hw' using hq
    have hc : Continuous w := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuous_iff.2
      ((continuous_subtype_val.comp q.continuous).congr hw')
    let r : C(unitInterval, gapPlane N i) := ⟨fun t => ⟨w t, hw t⟩, hc.subtype_mk _⟩
    have hr (t) : ofGap N i (r t) = q t := Subtype.ext (hw' t).symm
    exact ⟨r 0, r 1, q.source.symm.trans (hr 0).symm, q.target.symm.trans (hr 1).symm,
      ⟨r, rfl, rfl⟩, Path.ext (funext fun t => (hr t).symm)⟩
  obtain ⟨u, v, hu, hv, r, rfl⟩ := key p hp
  obtain ⟨u', v', hu', hv', r', rfl⟩ := key p' hp'
  have hinj : Function.Injective (ofGap N i) := fun x y h =>
    Subtype.ext (OnePoint.coe_injective (congrArg Subtype.val h))
  obtain rfl := hinj (hu.symm.trans hu')
  obtain rfl := hinj (hv.symm.trans hv')
  subst hu hv
  exact Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic r r').map (ofGap N i))

theorem mem_gapPlane_of_mem_slit {i : ℕ} {x : OnePoint ℂ} (hx : x ∈ slit i) :
    ∃ w ∈ gapPlane N i, x = (w : ℂ) :=
  let ⟨w, hw, hw'⟩ := hx
  ⟨w, fun h => ⟨fun _ => (hw' h).1, fun _ => (hw' h).2⟩, hw⟩

/-- Paths through the same interval with the same ends are homotopic. -/
theorem IsThrough.eq {i : ℕ} {a b : Unmarked N} {γ γ' : Path.Homotopic.Quotient a b}
    (h : IsThrough i γ) (h' : IsThrough i γ') : γ = γ' := by
  obtain ⟨p, rfl, hp⟩ := h
  obtain ⟨p', rfl, hp'⟩ := h'
  exact mk_eq_of_gapPlane (fun t => mem_gapPlane_of_mem_slit (hp t))
    fun t => mem_gapPlane_of_mem_slit (hp' t)

/-- Paths through the same interval can be joined. -/
theorem IsThrough.trans {i : ℕ} {a b e : Unmarked N} {γ : Path.Homotopic.Quotient a b}
    {δ : Path.Homotopic.Quotient b e} (h : IsThrough i γ) (h' : IsThrough i δ) :
    IsThrough i (γ.trans δ) := by
  obtain ⟨p, rfl, hp⟩ := h
  obtain ⟨q, rfl, hq⟩ := h'
  refine ⟨p.trans q, Path.Homotopic.Quotient.mk_trans p q, fun t => ?_⟩
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- The path that crosses the real line at `i - 1 / 2`. -/
theorem isThrough_crossing (i : ℕ) : IsThrough i (.mk (crossing N i)) :=
  ⟨_, rfl, fun t => ⟨_, rfl, fun h => by
    have ht : (t : ℝ) = 1 / 2 := by
      simp only at h
      linarith
    simp only [ht]
    constructor <;> linarith⟩⟩

/-- A path off the real line. -/
def IsOff {a b : Unmarked N} (γ : Path.Homotopic.Quotient a b) : Prop :=
  ∃ p : Path a b, .mk p = γ ∧ ∀ t, ∃ w : ℂ, (p t : OnePoint ℂ) = w ∧ w.im ≠ 0

theorem IsOff.isThrough {a b : Unmarked N} {γ : Path.Homotopic.Quotient a b} (h : IsOff γ)
    (i : ℕ) : IsThrough i γ := by
  obtain ⟨p, rfl, hp⟩ := h
  exact ⟨p, rfl, fun t => let ⟨w, hw, hw'⟩ := hp t; ⟨w, hw, fun h => (hw' h).elim⟩⟩

/-- Two points on the same side of the real line are joined off the real line. -/
theorem exists_isOff {a b : Unmarked N} {z w : ℂ} (ha : (a : OnePoint ℂ) = z)
    (hb : (b : OnePoint ℂ) = w) (h : 0 < z.im * w.im) :
    ∃ γ : Path.Homotopic.Quotient a b, IsOff γ := by
  have him (t : unitInterval) : ((AffineMap.lineMap z w (t : ℝ) : ℂ)).im ≠ 0 := by
    have e : ((AffineMap.lineMap z w (t : ℝ) : ℂ)).im = (1 - t) * z.im + t * w.im := by
      simp [AffineMap.lineMap_apply]
      ring
    have h0 := t.2.1
    have h1 := t.2.2
    rw [e]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hz, hw⟩ | ⟨hz, hw⟩
    · rcases h0.eq_or_lt with h0 | h0
      · rw [← h0]; simp [hz.ne']
      · exact (add_pos_of_nonneg_of_pos (by nlinarith) (by positivity)).ne'
    · rcases h0.eq_or_lt with h0 | h0
      · rw [← h0]; simp [hz.ne]
      · exact (add_neg_of_nonpos_of_neg (by nlinarith) (by nlinarith)).ne
  refine ⟨_, ⟨⟨fun t => ⟨((AffineMap.lineMap z w (t : ℝ) : ℂ) : OnePoint ℂ),
    ne_of_mem_slit N (i := 0) ⟨_, rfl, fun h => (him t h).elim⟩⟩, ?_⟩, ?_, ?_⟩, rfl,
    fun t => ⟨_, rfl, him t⟩⟩
  · refine Continuous.subtype_mk (OnePoint.continuous_coe.comp ?_) _
    exact AffineMap.lineMap_continuous.comp continuous_subtype_val
  · exact Subtype.ext (by simp [ha])
  · exact Subtype.ext (by simp [hb])

/-- Every point off the real line can be reached through every interval. -/
theorem exists_isThrough (i : ℕ) {a : Unmarked N} {z : ℂ} (ha : (a : OnePoint ℂ) = z)
    (hz : z.im ≠ 0) : ∃ γ : Path.Homotopic.Quotient (above N) a, IsThrough i γ := by
  rcases hz.lt_or_gt with hz | hz
  · obtain ⟨δ, hδ⟩ := exists_isOff (a := below N) (z := -Complex.I) rfl ha (by simpa using hz)
    exact ⟨_, (isThrough_crossing i).trans (hδ.isThrough i)⟩
  · obtain ⟨δ, hδ⟩ := exists_isOff (a := above N) (z := Complex.I) rfl ha (by simpa using hz)
    exact ⟨δ, hδ.isThrough i⟩

/-! ### The loops around the marked points -/

theorem wordPath_mul (v w : FreeGroup (Fin N)) :
    wordPath N (v * w) = (wordPath N v).trans (wordPath N w) := by
  simp only [wordPath, map_mul]
  rfl

theorem wordPath_one : wordPath N 1 = .refl _ := by
  simp only [wordPath, map_one]
  rfl

theorem wordPath_of (j : Fin N) : wordPath N (FreeGroup.of j) =
    (Path.Homotopic.Quotient.mk (crossing N j)).trans
      (Path.Homotopic.Quotient.mk (crossing N (j + 1))).symm := by
  simp only [wordPath, FreeGroup.lift_apply_of]
  rfl

theorem wordPath_inv (w : FreeGroup (Fin N)) : wordPath N w⁻¹ = (wordPath N w).symm := by
  simp only [wordPath, map_inv]
  rfl

/-- The loop around the first `i` points. -/
theorem wordPath_take (i : ℕ) (hi : i ≤ N) :
    wordPath N (((List.finRange N).take i).map FreeGroup.of).prod =
      (Path.Homotopic.Quotient.mk (crossing N 0)).trans
        (Path.Homotopic.Quotient.mk (crossing N i)).symm := by
  induction i with
  | zero =>
    rw [List.take_zero, List.map_nil, List.prod_nil, wordPath_one,
      Path.Homotopic.Quotient.trans_symm]
  | succ i ih =>
    have e : (List.finRange N).take (i + 1) = (List.finRange N).take i ++ [⟨i, hi⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi)]
      simp
    rw [e, List.map_append, List.prod_append, wordPath_mul, ih (by omega), List.map_singleton,
      List.prod_singleton, wordPath_of, Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The path to a point off the real line that crosses the line in a given interval, after a loop
around the points before this interval if the point lies below. -/
theorem IsThrough.wordPath_take {i : ℕ} (hi : i ≤ N) {a : Unmarked N} {z : ℂ}
    (ha : (a : OnePoint ℂ) = z) (hz : z.im < 0) {γ : Path.Homotopic.Quotient (above N) a}
    (h : IsThrough i γ) :
    IsThrough 0 ((wordPath N (((List.finRange N).take i).map FreeGroup.of).prod).trans γ) := by
  obtain ⟨δ, hδ⟩ := exists_isOff (a := below N) (b := a) (z := -Complex.I) rfl ha
    (by simpa using hz)
  rw [h.eq ((isThrough_crossing i).trans (hδ.isThrough i)), DefectTQFT.RTDefect.wordPath_take i hi,
    Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.symm _), Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]
  exact (isThrough_crossing 0).trans (hδ.isThrough 0)

/-- A path to a point above the real line that crosses the line in one interval at most does not
depend on this interval. -/
theorem IsThrough.of_above {i : ℕ} {a : Unmarked N} {z : ℂ} (ha : (a : OnePoint ℂ) = z)
    (hz : 0 < z.im) {γ : Path.Homotopic.Quotient (above N) a} (h : IsThrough i γ) (j : ℕ) :
    IsThrough j γ := by
  obtain ⟨δ, hδ⟩ := exists_isOff (a := above N) (b := a) (z := Complex.I) rfl ha (by simpa using hz)
  exact h.eq (hδ.isThrough i) ▸ hδ.isThrough j

universe v

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {back : ∀ b, Fin (d.marks b).length → ℕ} {q q' : Puncture d.marks}
  {m m' : ℤ} {a b : Unmarked (size d.marks)}

/-- The path to a wall that turns at a puncture, after the way to this wall, crosses the real line
only on the left of all punctures. -/
theorem IsTurned.isThrough {γ : Path.Homotopic.Quotient (above _) a} (h : IsTurned q m γ) {z : ℂ}
    (ha : (a : OnePoint ℂ) = z)
    (hz : if m % (d.around q.1 q.2).length < back q.1 q.2 then 0 < z.im else z.im < 0) :
    IsThrough 0 ((wordPath _ (way d.around back q m)).trans γ) := by
  obtain ⟨δ, hδ, rfl⟩ := h
  have hc (c : ℤ) (x : FreeGroup (Fin (size d.marks))) :
      x ^ (if q.1 then -c else c) * x ^ (if q.1 then c else -c) = 1 := by
    split_ifs <;> simp
  rw [← Path.Homotopic.Quotient.trans_assoc, ← wordPath_mul, way, mul_assoc, hc, mul_one]
  by_cases h₁ : m % (d.around q.1 q.2).length < back q.1 q.2
  · rw [if_pos h₁] at hz ⊢
    rw [wordPath_one, Path.Homotopic.Quotient.refl_trans]
    exact hδ.of_above ha hz 0
  · rw [if_neg h₁] at hz ⊢
    refine hδ.wordPath_take ?_ ha hz
    have := (place q).isLt
    split_ifs <;> omega

/-- **Pieces of walls.**  The path to one end of a piece of wall that turns there, then along the
piece, is the path to the other end that turns there, after the ways to both ends. -/
theorem IsTurned.trans_eq {γ : Path.Homotopic.Quotient (above _) a}
    {γ' : Path.Homotopic.Quotient (above _) b} {σ : Path.Homotopic.Quotient a b}
    (h : IsTurned q m γ) (h' : IsTurned q' m' γ') (hσ : IsOff σ) {z w : ℂ}
    (ha : (a : OnePoint ℂ) = z) (hb : (b : OnePoint ℂ) = w)
    (hz : if m % (d.around q.1 q.2).length < back q.1 q.2 then 0 < z.im else z.im < 0)
    (hw : if m' % (d.around q'.1 q'.2).length < back q'.1 q'.2 then 0 < w.im else w.im < 0) :
    γ.trans σ = (wordPath _ ((way d.around back q m)⁻¹ * way d.around back q' m')).trans γ' := by
  have e := ((h.isThrough ha hz).trans (hσ.isThrough 0)).eq (h'.isThrough hb hw)
  rw [wordPath_mul, wordPath_inv, Path.Homotopic.Quotient.trans_assoc, ← e,
    Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end DefectTQFT.RTDefect

end

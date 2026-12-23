/-
The two arcs of a drawing over an affine square in which it is a profile curve.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.ArcsIn
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Arcs of a profile over a square

In coordinates `(p, q)` of an affine square, positively oriented, let a drawing be the curve
`p² = γ q`, without crossings.  If `γ` is positive it has two arcs from the lower to the upper
side; if `γ` is negative between two zeros and positive elsewhere, two arcs that turn back.

## Main results

* `Diagram.RawPD.ComplexDrawing.IsProfileDrawing.exists_arcsIn_through`;
* `Diagram.RawPD.ComplexDrawing.IsProfileDrawing.exists_arcsIn_cut`.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

/-- The coordinates of an affine copy of the plane. -/
def squareMap (c : ℂ) (L : (ℝ × ℝ) ≃L[ℝ] ℂ) : (ℝ × ℝ) ≃ₜ ℂ :=
  L.toHomeomorph.trans (Homeomorph.addLeft c)

/-- The square of the coordinates. -/
def unitBox : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

theorem interior_unitBox : interior unitBox = Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  rw [unitBox, interior_prod_eq, interior_Icc]

/-- The affine image of the square. -/
def squareImage (c : ℂ) (L : (ℝ × ℝ) ≃L[ℝ] ℂ) : Set ℂ := squareMap c L '' unitBox

/-- The four points of a profile on the sides `q = -1` and `q = 1`, counterclockwise. -/
def squarePort (c : ℂ) (L : (ℝ × ℝ) ≃L[ℝ] ℂ) (γ : ℝ → ℝ) (q : Fin 4) : ℂ :=
  squareMap c L (![(-Real.sqrt (γ (-1)), -1), (Real.sqrt (γ (-1)), -1), (Real.sqrt (γ 1), 1),
    (-Real.sqrt (γ 1), 1)] q)

/-- The middles of the sides of the square, counterclockwise. -/
def squareMid (c : ℂ) (L : (ℝ × ℝ) ≃L[ℝ] ℂ) (q : Fin 4) : ℂ :=
  squareMap c L (![(0, -1), (1, 0), (0, 1), (-1, 0)] q)

/-- The sign of the first coordinate of a port. -/
def sideSign : Fin 4 → ℝ := ![-1, 1, 1, -1]

/-- The sign of the second coordinate of a port. -/
def levelSign : Fin 4 → ℝ := ![-1, -1, 1, 1]

theorem sideSign_cases (q : Fin 4) : sideSign q = 1 ∨ sideSign q = -1 := by
  fin_cases q <;> simp [sideSign]

theorem levelSign_cases (q : Fin 4) : levelSign q = 1 ∨ levelSign q = -1 := by
  fin_cases q <;> simp [levelSign]

theorem levelSign_mem (q : Fin 4) : levelSign q ∈ Icc (-1 : ℝ) 1 := by
  rcases levelSign_cases q with h | h <;> rw [h] <;> norm_num

theorem squarePort_eq (c : ℂ) (L : (ℝ × ℝ) ≃L[ℝ] ℂ) (γ : ℝ → ℝ) (q : Fin 4) :
    squarePort c L γ q =
      squareMap c L (sideSign q * Real.sqrt (γ (levelSign q)), levelSign q) := by
  fin_cases q <;> simp [squarePort, sideSign, levelSign]

theorem squareMap_add (c : ℂ) (L : (ℝ × ℝ) ≃L[ℝ] ℂ) (z v : ℝ × ℝ) (ε : ℝ) :
    squareMap c L z + ε * L v = squareMap c L (z + ε • v) := by
  simp [squareMap, Complex.real_smul, add_assoc]

theorem cross_linearEquiv (L : (ℝ × ℝ) ≃L[ℝ] ℂ) (u v : ℝ × ℝ) :
    cross (L u) (L v) = cross (L (1, 0)) (L (0, 1)) * (u.1 * v.2 - u.2 * v.1) := by
  have h : ∀ z : ℝ × ℝ, L z = (z.1 : ℂ) * L (1, 0) + (z.2 : ℂ) * L (0, 1) := fun z => by
    conv_lhs => rw [show z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) by simp]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [h u, h v]
  simp only [cross_add_left, cross_add_right, cross_real_mul_left, cross_real_mul_right,
    cross_self, cross_swap (L (1, 0)) (L (0, 1))]
  ring

variable {P : RawPD} {o : P.Orientation} {k : ℕ}

theorem isCompact_support (A : P.ComplexDrawing o k) : IsCompact A.support := by
  have h : A.support = ⋃ i, range (A.curve i) := by
    ext x
    simp [support]
  rw [h]
  exact isCompact_iUnion fun i => (A.periodic i).compact_of_continuous
    Real.two_pi_pos.ne' (A.continuous_curve i)

/-- Over the affine square the drawing is the curve `p² = γ q`, without crossings, and every curve
leaves the square. -/
structure IsProfileDrawing (A : P.ComplexDrawing o k) (c : ℂ) (L : (ℝ × ℝ) ≃L[ℝ] ℂ)
    (γ : ℝ → ℝ) : Prop where
  mem_iff : ∀ z ∈ unitBox, squareMap c L z ∈ A.support ↔ z.1 ^ 2 = γ z.2
  lt_one : ∀ q ∈ Icc (-1 : ℝ) 1, γ q < 1
  isSimple : ∀ i t, A.curve i t ∈ squareImage c L → A.IsSimple i t
  leaves : ∀ i, ∃ t, A.curve i t ∉ squareImage c L

namespace IsProfileDrawing

variable {A : P.ComplexDrawing o k} {c : ℂ} {L : (ℝ × ℝ) ≃L[ℝ] ℂ} {γ : ℝ → ℝ}
  (h : A.IsProfileDrawing c L γ)

include h

theorem notMem_support {z : ℝ × ℝ} (hz : z ∈ unitBox) (hne : z.1 ^ 2 ≠ γ z.2) :
    squareMap c L z ∈ A.supportᶜ :=
  fun hm => hne ((h.mem_iff z hz).1 hm)

theorem sqrt_lt_one {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) : Real.sqrt (γ q) < 1 :=
  (Real.sqrt_lt' one_pos).2 (by simpa using h.lt_one q hq)

/-- The middle line of the square is off the drawing where `γ` is positive. -/
theorem middle_line {a b : ℝ} (hab : uIcc a b ⊆ Icc (-1) 1) (hpos : ∀ s ∈ uIcc a b, 0 < γ s) :
    squareMap c L '' ((fun s => (0, s)) '' uIcc a b) ⊆ A.supportᶜ := by
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  exact h.notMem_support ⟨by norm_num, hab hs⟩ (by simpa using (hpos s hs).ne)

/-- Two points of the middle line with `γ` positive between them are joined off the drawing. -/
theorem exists_middle {a b : ℝ} (hab : uIcc a b ⊆ Icc (-1) 1) (hpos : ∀ s ∈ uIcc a b, 0 < γ s) :
    ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ A.supportᶜ ∧ squareMap c L (0, a) ∈ S ∧
      squareMap c L (0, b) ∈ S :=
  ⟨_, (isPreconnected_uIcc.image _ (by fun_prop : Continuous fun s : ℝ => ((0 : ℝ), s)).continuousOn
      ).image _ (squareMap c L).continuous.continuousOn, h.middle_line hab hpos,
    ⟨_, ⟨a, left_mem_uIcc, rfl⟩, rfl⟩, ⟨_, ⟨b, right_mem_uIcc, rfl⟩, rfl⟩⟩

/-- Beside a point of the drawing, towards the middle line, the point of that line at the height
`e` is reached off the drawing when `γ` is positive between the two heights. -/
theorem eventually_inner {s y e : ℝ} (hs : s = 1 ∨ s = -1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (he : e ∈ Icc (-1 : ℝ) 1) (hpos : ∀ r ∈ uIcc y e, 0 < γ r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ A.supportᶜ ∧
      squareMap c L (s * Real.sqrt (γ y), y) + ε * L (-s, 0) ∈ S ∧ squareMap c L (0, e) ∈ S := by
  have hr : 0 < Real.sqrt (γ y) := Real.sqrt_pos.2 (hpos y left_mem_uIcc)
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  set r := Real.sqrt (γ y) with hr'
  set H : Set (ℝ × ℝ) := (fun p => (s * p, y)) '' Ico 0 r
  have hH : squareMap c L '' H ⊆ A.supportᶜ := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp1 : p < 1 := hp.2.trans (h.sqrt_lt_one hy)
    refine h.notMem_support ⟨?_, hy⟩ ?_
    · rcases hs with rfl | rfl <;> constructor <;> linarith [hp.1]
    · intro e'
      have : (p : ℝ) ^ 2 = γ y := by rcases hs with rfl | rfl <;> simpa using e'
      exact hp.2.ne (by rw [hr', ← this, Real.sqrt_sq hp.1])
  refine ⟨squareMap c L '' (H ∪ (fun q => (0, q)) '' uIcc y e), ?_, ?_, ?_, ?_⟩
  · refine IsPreconnected.image ?_ _ (squareMap c L).continuous.continuousOn
    exact IsPreconnected.union (0, y) ⟨0, ⟨le_rfl, hr⟩, by simp⟩ ⟨y, left_mem_uIcc, rfl⟩
      (isPreconnected_Ico.image _ (by fun_prop : Continuous fun p => (s * p, y)).continuousOn)
      (isPreconnected_uIcc.image _
        (by fun_prop : Continuous fun q : ℝ => ((0 : ℝ), q)).continuousOn)
  · rw [image_union]
    exact union_subset hH (h.middle_line (uIcc_subset_Icc hy he) hpos)
  · rw [squareMap_add]
    refine ⟨_, .inl ⟨r - ε, ⟨by linarith [hε.2], by linarith [hε.1]⟩, ?_⟩, rfl⟩
    simp
    ring
  · exact ⟨_, .inr ⟨e, right_mem_uIcc, rfl⟩, rfl⟩

/-- Beside a point of the drawing, away from the middle line, the middle of the side is reached
off the drawing. -/
theorem eventually_outer {s y : ℝ} (hs : s = 1 ∨ s = -1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ A.supportᶜ ∧
      squareMap c L (s * Real.sqrt (γ y), y) + ε * L (s, 0) ∈ S ∧ squareMap c L (s, 0) ∈ S := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (h.sqrt_lt_one hy))] with ε hε
  set r := Real.sqrt (γ y) with hr'
  set H : Set (ℝ × ℝ) := (fun p => (s * p, y)) '' Ioc r 1
  set V : Set (ℝ × ℝ) := (fun q => (s, q)) '' Icc (-1) 1
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨squareMap c L '' (H ∪ V), ?_, ?_, ?_, ?_⟩
  · refine IsPreconnected.image ?_ _ (squareMap c L).continuous.continuousOn
    exact IsPreconnected.union (s, y) ⟨1, ⟨h.sqrt_lt_one hy, le_rfl⟩, by simp⟩ ⟨y, hy, rfl⟩
      (isPreconnected_Ioc.image _ (by fun_prop : Continuous fun p => (s * p, y)).continuousOn)
      (isPreconnected_Icc.image _ (by fun_prop : Continuous fun q : ℝ => (s, q)).continuousOn)
  · rintro _ ⟨_, ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩
    · refine h.notMem_support ⟨?_, hy⟩ ?_
      · rcases hs with rfl | rfl <;> constructor <;> linarith [hp.1, hp.2]
      · intro e'
        have : (p : ℝ) ^ 2 = γ y := by rcases hs with rfl | rfl <;> simpa using e'
        exact hp.1.ne' (by rw [hr', ← this, Real.sqrt_sq (hr0.trans hp.1.le)])
    · refine h.notMem_support ⟨?_, hq⟩ ?_
      · rcases hs with rfl | rfl <;> norm_num
      · intro e'
        have := h.lt_one q hq
        rcases hs with rfl | rfl <;> norm_num at e' <;> linarith
  · rw [squareMap_add]
    refine ⟨_, .inl ⟨r + ε, ⟨by linarith [hε.1], by linarith [hε.2]⟩, ?_⟩, rfl⟩
    simp
    ring
  · exact ⟨_, .inr ⟨0, by norm_num, rfl⟩, rfl⟩

/-- The right of a stretch through a point of the square that runs away from the level of a port,
on the side of this port, is joined to the point between this port and the next. -/
theorem eventually_right (q : Fin 4) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1)
    (hpos : sideSign q * levelSign q = 1 → ∀ r ∈ uIcc y (levelSign q), 0 < γ r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ A.supportᶜ ∧
      squareMap c L (sideSign q * Real.sqrt (γ y), y) + ε * L (-levelSign q, 0) ∈ S ∧
        squareMid c L q ∈ S := by
  fin_cases q
  all_goals simp only [sideSign, levelSign] at hpos ⊢
  · simpa [squareMid] using h.eventually_inner (.inr rfl) hy (by norm_num) (hpos (by norm_num))
  · simpa [squareMid] using h.eventually_outer (.inl rfl) hy
  · simpa [squareMid] using h.eventually_inner (.inl rfl) hy (by norm_num) (hpos (by norm_num))
  · simpa [squareMid] using h.eventually_outer (.inr rfl) hy

omit h in
/-- The points of the drawing over a closed part of the square form a closed set. -/
theorem isClosed_part (Q : Set (ℝ × ℝ)) (hQ : IsClosed Q) :
    IsClosed (A.support ∩ squareMap c L '' (unitBox ∩ Q)) :=
  (isCompact_support A).isClosed.inter
    ((squareMap c L).isClosed_image.2 ((isClosed_Icc.prod isClosed_Icc).inter hQ))

/-- The points of the drawing over the square on its frontier are those on the lower and the
upper side. -/
theorem mem_frontier_iff {z : ℝ × ℝ} (hz : z ∈ unitBox) (hA : z.1 ^ 2 = γ z.2) :
    squareMap c L z ∈ frontier (squareImage c L) ↔ z.2 = -1 ∨ z.2 = 1 := by
  rw [squareImage, ← (squareMap c L).image_frontier, (squareMap c L).injective.mem_set_image]
  rw [frontier, Set.mem_sdiff, interior_unitBox]
  have h1 : z.1 ∈ Ioo (-1 : ℝ) 1 := by
    have := h.lt_one z.2 hz.2
    constructor <;> nlinarith
  constructor
  · rintro ⟨-, hn⟩
    by_contra hc
    push Not at hc
    exact hn ⟨h1, lt_of_le_of_ne hz.2.1 hc.1.symm, lt_of_le_of_ne hz.2.2 hc.2⟩
  · rintro he
    refine ⟨subset_closure hz, fun hn => ?_⟩
    rcases he with he | he <;> linarith [hn.2.1, hn.2.2]

/-- A point of the profile in the square, from its signs. -/
theorem mem_of_sqrt {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) (h0 : 0 ≤ γ q) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : (s * Real.sqrt (γ q), q) ∈ unitBox ∧
      squareMap c L (s * Real.sqrt (γ q), q) ∈ A.support := by
  have hz : (s * Real.sqrt (γ q), q) ∈ unitBox := by
    refine ⟨?_, hq⟩
    have := Real.sqrt_nonneg (γ q)
    have := h.sqrt_lt_one hq
    rcases hs with rfl | rfl <;> constructor <;> linarith
  refine ⟨hz, (h.mem_iff _ hz).2 ?_⟩
  rcases hs with rfl | rfl <;> simp [Real.sq_sqrt h0]

omit h in
/-- A point of the profile is given by its second coordinate and the sign of its first. -/
theorem fst_eq {z : ℝ × ℝ} (hA : z.1 ^ 2 = γ z.2) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hz : 0 ≤ s * z.1) : z.1 = s * Real.sqrt (γ z.2) := by
  rw [← hA, Real.sqrt_sq_eq_abs]
  rcases hs with rfl | rfl
  · rw [abs_of_nonneg (by linarith)]
    ring
  · rw [abs_of_nonpos (by linarith)]
    ring

/-- If the profile is positive, the drawing has two arcs from the lower to the upper side. -/
theorem exists_arcsIn_through (hd : 0 < cross (L (1, 0)) (L (0, 1)))
    (hpos : ∀ q ∈ Icc (-1 : ℝ) 1, 0 < γ q) :
    ∃ (out : Fin 4 → Bool) (h : A.ArcsIn (squareImage c L) (squarePort c L γ) (squareMid c L) out
      ![3, 2, 1, 0]), h.LeavesAtEnds := by
  set Ψ := squareMap c L with hΨ
  let C : Fin 4 → Set ℂ := fun q => A.support ∩ Ψ '' (unitBox ∩ {z | 0 ≤ sideSign q * z.1})
  have hside : ∀ q : Fin 4, sideSign (![3, 2, 1, 0] q) = sideSign q ∧
      levelSign (![3, 2, 1, 0] q) = -levelSign q := fun q => by
    fin_cases q <;> simp [sideSign, levelSign]
  have hmemC : ∀ {q x}, x ∈ C q → ∃ z ∈ unitBox, Ψ z = x ∧ z.1 ^ 2 = γ z.2 ∧
      0 ≤ sideSign q * z.1 ∧ z.1 = sideSign q * Real.sqrt (γ z.2) := by
    rintro q x ⟨hx, z, ⟨hz, hs⟩, rfl⟩
    have hA := (h.mem_iff z hz).1 hx
    exact ⟨z, hz, rfl, hA, hs, fst_eq hA (sideSign_cases q) hs⟩
  have hin : ∀ q : Fin 4, ∀ y ∈ Icc (-1 : ℝ) 1,
      Ψ (sideSign q * Real.sqrt (γ y), y) ∈ C q := fun q y hy => by
    obtain ⟨hz, hs⟩ := h.mem_of_sqrt hy (hpos y hy).le (sideSign_cases q)
    refine ⟨hs, _, ⟨hz, ?_⟩, rfl⟩
    show 0 ≤ sideSign q * (sideSign q * Real.sqrt (γ y))
    rcases sideSign_cases q with e | e <;> rw [e] <;> linarith [Real.sqrt_nonneg (γ y)]
  have hpC : ∀ q, squarePort c L γ q ∈ C q := fun q => by
    rw [squarePort_eq]
    exact hin q _ (levelSign_mem q)
  refine exists_arcsIn A C (fun _ x => (Ψ.symm x).2) (by decide) (by decide) (fun q => ?_)
    (fun q q' => ?_) ((squareMap c L).isClosed_image.2 (isClosed_Icc.prod isClosed_Icc))
    (fun q => isClosed_part _ (isClosed_le continuous_const (by fun_prop))) ?_ ?_ h.isSimple
    (fun q => (continuous_snd.comp Ψ.symm.continuous).continuousOn) ?_ ?_ hpC ?_ ?_ ?_ h.leaves
    ?_ ?_
  · simp only [C, (hside q).1]
  · by_cases e : sideSign q' = sideSign q
    · exact .inl (by simp only [C, e])
    · refine .inr (disjoint_left.2 fun x hx hx' => ?_)
      obtain ⟨z, hz, rfl, hA, hs, -⟩ := hmemC hx
      obtain ⟨z', -, he, -, hs', -⟩ := hmemC hx'
      cases Ψ.injective he
      have h0 : z.1 = 0 := by
        rcases sideSign_cases q with e₁ | e₁ <;> rcases sideSign_cases q' with e₂ | e₂ <;>
          rw [e₁, e₂] at e <;> rw [e₁] at hs <;> rw [e₂] at hs' <;>
          first | exact absurd rfl e | linarith
      exact (hpos z.2 hz.2).ne (by rw [← hA, h0]; ring)
  · rintro x ⟨hx, z, hz, rfl⟩
    rcases le_total 0 z.1 with hs | hs
    · exact mem_iUnion.2 ⟨1, hx, z, ⟨hz, by simpa [sideSign] using hs⟩, rfl⟩
    · exact mem_iUnion.2 ⟨0, hx, z, ⟨hz, by simpa [sideSign] using hs⟩, rfl⟩
  · rintro q x ⟨hx, z, ⟨hz, -⟩, rfl⟩
    exact ⟨hx, z, hz, rfl⟩
  · intro q x hx x' hx' he
    obtain ⟨z, -, rfl, -, -, e₁⟩ := hmemC hx
    obtain ⟨z', -, rfl, -, -, e₂⟩ := hmemC hx'
    simp only [Homeomorph.symm_apply_apply] at he
    exact congrArg Ψ (Prod.ext (by rw [e₁, e₂, he]) he)
  · intro q x hx
    obtain ⟨z, hz, rfl, -⟩ := hmemC hx
    simp only [squarePort_eq, ← hΨ, Homeomorph.symm_apply_apply, (hside q).2]
    rcases levelSign_cases q with e | e <;> rw [e]
    · rw [uIcc_of_ge (by norm_num)]; exact hz.2
    · rw [neg_neg, uIcc_of_le (by norm_num)]; exact hz.2
  · intro a b he
    rw [squarePort_eq, squarePort_eq] at he
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Ψ.injective he)
    rw [e₂] at e₁
    have := mul_right_cancel₀ (Real.sqrt_pos.2 (hpos _ (levelSign_mem b))).ne' e₁
    fin_cases a <;> fin_cases b <;> simp [sideSign, levelSign] at e₂ this ⊢ <;>
      first | (norm_num at e₂; done) | norm_num at this
  · intro q x hx
    obtain ⟨z, hz, rfl, hA, hs, e₁⟩ := hmemC hx
    rw [h.mem_frontier_iff hz hA, squarePort_eq, squarePort_eq, (hside q).1, (hside q).2,
      Ψ.injective.eq_iff, Ψ.injective.eq_iff]
    constructor
    · intro e
      by_cases el : z.2 = levelSign q
      · exact .inl (Prod.ext (by rw [e₁, el]) el)
      · have el' : z.2 = -levelSign q := by
          rcases levelSign_cases q with l | l <;> rw [l] at el ⊢ <;> rcases e with e | e <;>
            first | exact absurd e el | linarith
        exact .inr (Prod.ext (by rw [e₁, el']) el')
    · rintro (rfl | rfl) <;> rcases levelSign_cases q with l | l <;> rw [l] <;> norm_num
  · exact fun q => ⟨_, hin q 0 (by norm_num), by
      obtain ⟨hz, -⟩ := h.mem_of_sqrt (q := 0) (by norm_num) (hpos 0 (by norm_num)).le
        (sideSign_cases q)
      rw [squareImage, ← (squareMap c L).image_interior, interior_unitBox]
      refine ⟨_, ⟨?_, by norm_num⟩, rfl⟩
      have := h.sqrt_lt_one (q := 0) (by norm_num)
      have := Real.sqrt_nonneg (γ 0)
      rcases sideSign_cases q with e | e <;> rw [e] <;> constructor <;> linarith⟩
  · intro q
    refine ⟨(-levelSign q) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L.symm : ℂ →L[ℝ] ℝ × ℝ)),
      L (-levelSign q, 0), _, hin q (-levelSign q) ?_, ?_, ?_, ?_⟩
    · rw [← (hside q).2]; exact levelSign_mem _
    · rw [squarePort_eq]
      simp [hΨ, squareMap]
      rcases levelSign_cases q with e | e <;> rw [e] <;> norm_num
    · intro z hz
      obtain ⟨v, rfl⟩ := L.surjective z
      simp at hz
      rw [cross_linearEquiv]
      exact mul_neg_of_pos_of_neg hd (by simp; linarith)
    · intro y hy _ _ _
      obtain ⟨z, hz, rfl, -, -, e₁⟩ := hmemC hy
      rw [show z = (sideSign q * Real.sqrt (γ z.2), z.2) from Prod.ext e₁ rfl]
      exact h.eventually_right q hz.2 fun _ r hr =>
        hpos r (uIcc_subset_Icc hz.2 (levelSign_mem q) hr)
  · intro q q' hq hq'
    obtain ⟨S, hS, hsub, h0, h2⟩ := h.exists_middle (a := -1) (b := 1)
      (by rw [uIcc_of_le (by norm_num)])
      (fun s hs => hpos s (by rwa [uIcc_of_le (by norm_num)] at hs))
    refine ⟨S, hS, hsub, ?_, ?_⟩
    · fin_cases q <;> first | exact h0 | exact h2 | exact absurd rfl hq
    · fin_cases q' <;> first | exact h0 | exact h2 | exact absurd rfl hq'

omit h in
/-- On the side of the level of each port the profile has one zero, with the profile nonnegative
from there on. -/
theorem exists_fold {q₁ q₂ : ℝ} (h1 : -1 < q₁) (h12 : q₁ < q₂) (h2 : q₂ < 1)
    (hγ : ∀ q ∈ Icc (-1 : ℝ) 1, (γ q < 0 ↔ q₁ < q ∧ q < q₂) ∧ (γ q = 0 ↔ q = q₁ ∨ q = q₂))
    (q : Fin 4) : ∃ f ∈ Ioo (-1 : ℝ) 1, γ f = 0 ∧ 0 < levelSign q * (levelSign q - f) ∧
      ∀ y ∈ Icc (-1 : ℝ) 1, (0 ≤ γ y ∧ 0 ≤ levelSign q * (y - (q₁ + q₂) / 2) ↔
        0 ≤ levelSign q * (y - f)) ∧ (γ y = 0 ∧ 0 ≤ levelSign q * (y - (q₁ + q₂) / 2) ↔ y = f) := by
  have hsign : ∀ y ∈ Icc (-1 : ℝ) 1, (0 ≤ γ y ↔ y ≤ q₁ ∨ q₂ ≤ y) := fun y hy => by
    rw [← not_lt, (hγ y hy).1]
    simp only [not_and_or, not_lt]
  rcases levelSign_cases q with e | e <;> rw [e]
  · refine ⟨q₂, ⟨by linarith, h2⟩, (hγ q₂ ⟨by linarith, h2.le⟩).2.2 (.inr rfl), by linarith,
      fun y hy => ⟨?_, ?_⟩⟩
    · rw [hsign y hy]
      constructor
      · rintro ⟨hc | hc, hm⟩ <;> linarith
      · intro hc; exact ⟨.inr (by linarith), by linarith⟩
    · rw [(hγ y hy).2]
      constructor
      · rintro ⟨hc | hc, hm⟩ <;> linarith
      · intro hc; exact ⟨.inr hc, by linarith⟩
  · refine ⟨q₁, ⟨h1, by linarith⟩, (hγ q₁ ⟨h1.le, by linarith⟩).2.2 (.inl rfl), by linarith,
      fun y hy => ⟨?_, ?_⟩⟩
    · rw [hsign y hy]
      constructor
      · rintro ⟨hc | hc, hm⟩ <;> linarith
      · intro hc; exact ⟨.inl (by linarith), by linarith⟩
    · rw [(hγ y hy).2]
      constructor
      · rintro ⟨hc | hc, hm⟩ <;> linarith
      · intro hc; exact ⟨.inl hc, by linarith⟩

/-- If the profile is negative between two zeros, the drawing has two arcs that turn back. -/
theorem exists_arcsIn_cut (hd : 0 < cross (L (1, 0)) (L (0, 1))) {q₁ q₂ : ℝ} (h1 : -1 < q₁)
    (h12 : q₁ < q₂) (h2 : q₂ < 1)
    (hγ : ∀ q ∈ Icc (-1 : ℝ) 1, (γ q < 0 ↔ q₁ < q ∧ q < q₂) ∧ (γ q = 0 ↔ q = q₁ ∨ q = q₂)) :
    ∃ (out : Fin 4 → Bool) (h : A.ArcsIn (squareImage c L) (squarePort c L γ) (squareMid c L) out
      ![1, 0, 3, 2]), h.LeavesAtEnds := by
  choose f hfI hf0 hfe hff using exists_fold h1 h12 h2 hγ
  set Ψ := squareMap c L with hΨ
  let m := (q₁ + q₂) / 2
  let C : Fin 4 → Set ℂ := fun q =>
    A.support ∩ Ψ '' (unitBox ∩ {z | 0 ≤ levelSign q * (z.2 - m)})
  have hside : ∀ q : Fin 4, sideSign (![1, 0, 3, 2] q) = -sideSign q ∧
      levelSign (![1, 0, 3, 2] q) = levelSign q := fun q => by
    fin_cases q <;> simp [sideSign, levelSign]
  have hmemC : ∀ {q x}, x ∈ C q → ∃ z ∈ unitBox, Ψ z = x ∧ z.1 ^ 2 = γ z.2 ∧
      0 ≤ levelSign q * (z.2 - m) ∧ 0 ≤ levelSign q * (z.2 - f q) ∧ (z.1 = 0 ↔ z.2 = f q) := by
    rintro q x ⟨hx, z, ⟨hz, hs⟩, rfl⟩
    have hA := (h.mem_iff z hz).1 hx
    refine ⟨z, hz, rfl, hA, hs, (hff q z.2 hz.2).1.1 ⟨hA ▸ sq_nonneg _, hs⟩, ?_⟩
    rw [← (hff q z.2 hz.2).2, ← hA, sq_eq_zero_iff]
    exact (and_iff_left hs).symm
  have hin : ∀ (q : Fin 4) (s : ℝ), (s = 1 ∨ s = -1) → ∀ y ∈ Icc (-1 : ℝ) 1,
      0 ≤ levelSign q * (y - f q) → Ψ (s * Real.sqrt (γ y), y) ∈ C q := fun q s hs y hy hl => by
    obtain ⟨h0, hm⟩ := (hff q y hy).1.2 hl
    obtain ⟨hz, hm'⟩ := h.mem_of_sqrt hy h0 hs
    exact ⟨hm', _, ⟨hz, hm⟩, rfl⟩
  have hpC : ∀ q, squarePort c L γ q ∈ C q := fun q => by
    rw [squarePort_eq]
    exact hin q _ (sideSign_cases q) _ (levelSign_mem q) (hfe q).le
  -- the signed distance to the fold
  let u : Fin 4 → ℂ → ℝ := fun q x =>
    if 0 ≤ (Ψ.symm x).1 then levelSign q * ((Ψ.symm x).2 - f q)
    else -(levelSign q * ((Ψ.symm x).2 - f q))
  have hfτ : ∀ q, f (![1, 0, 3, 2] q) = f q := fun q => by
    have hτ := hff (![1, 0, 3, 2] q) (f q) ⟨(hfI q).1.le, (hfI q).2.le⟩
    rw [(hside q).2] at hτ
    exact (hτ.2.1 ((hff q (f q) ⟨(hfI q).1.le, (hfI q).2.le⟩).2.2 rfl)).symm
  have hu : ∀ q, ∀ z : ℝ × ℝ, u q (Ψ z) = if 0 ≤ z.1 then levelSign q * (z.2 - f q)
      else -(levelSign q * (z.2 - f q)) := fun q z => by simp [u]
  have hport : ∀ q, u q (squarePort c L γ q) = sideSign q * (levelSign q * (levelSign q - f q)) :=
    fun q => by
    have hγ0 : 0 < γ (levelSign q) := by
      obtain ⟨h0, hm⟩ := (hff q _ (levelSign_mem q)).1.2 (hfe q).le
      refine lt_of_le_of_ne h0 fun e => ?_
      have := (hff q _ (levelSign_mem q)).2.1 ⟨e.symm, hm⟩
      have h' := hfe q
      rw [this, sub_self, mul_zero] at h'
      exact h'.false
    have := Real.sqrt_pos.2 hγ0
    rw [squarePort_eq, ← hΨ, hu]
    rcases sideSign_cases q with e | e <;> rw [e]
    · rw [if_pos (by linarith)]; ring
    · rw [if_neg (by linarith)]; ring
  have hport' : ∀ q, u q (squarePort c L γ (![1, 0, 3, 2] q)) =
      -(sideSign q * (levelSign q * (levelSign q - f q))) := fun q => by
    have e := hport (![1, 0, 3, 2] q)
    rw [(hside q).1, (hside q).2, hfτ] at e
    simp only [u, (hside q).2, hfτ] at e ⊢
    rw [e]; ring
  refine exists_arcsIn A C u (by decide) (by decide) (fun q => ?_) (fun q q' => ?_)
    ((squareMap c L).isClosed_image.2 (isClosed_Icc.prod isClosed_Icc))
    (fun q => isClosed_part _ (isClosed_le continuous_const (by fun_prop))) ?_ ?_ h.isSimple
    ?_ ?_ ?_ hpC ?_ ?_ ?_ h.leaves ?_ ?_
  · simp only [C, (hside q).2]
  · by_cases e : levelSign q' = levelSign q
    · exact .inl (by simp only [C, e])
    · refine .inr (disjoint_left.2 fun x hx hx' => ?_)
      obtain ⟨z, hz, rfl, hA, hs, -⟩ := hmemC hx
      obtain ⟨z', -, he, -, hs', -⟩ := hmemC hx'
      cases Ψ.injective he
      have h0 : z.2 = m := by
        rcases levelSign_cases q with e₁ | e₁ <;> rcases levelSign_cases q' with e₂ | e₂ <;>
          rw [e₁, e₂] at e <;> rw [e₁] at hs <;> rw [e₂] at hs' <;>
          first | exact absurd rfl e | linarith
      have hneg : γ m < 0 := (hγ m (h0 ▸ hz.2)).1.2
        ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
      rw [h0] at hA
      linarith [sq_nonneg z.1]
  · rintro x ⟨hx, z, hz, rfl⟩
    rcases le_total m z.2 with hs | hs
    · exact mem_iUnion.2 ⟨2, hx, z, ⟨hz, by simpa [levelSign] using hs⟩, rfl⟩
    · exact mem_iUnion.2 ⟨0, hx, z, ⟨hz, by simpa [levelSign] using hs⟩, rfl⟩
  · rintro q x ⟨hx, z, ⟨hz, -⟩, rfl⟩
    exact ⟨hx, z, hz, rfl⟩
  · intro q
    have hc : Continuous fun x => levelSign q * ((Ψ.symm x).2 - f q) := by fun_prop
    refine ContinuousOn.if (fun x hx => ?_) hc.continuousOn hc.neg.continuousOn
    obtain ⟨z, -, rfl, -, -, -, hzero⟩ := hmemC hx.1
    have hz0 : z.1 = 0 := by
      simpa using (frontier_le_subset_eq continuous_const
        (continuous_fst.comp Ψ.symm.continuous) hx.2).symm
    simp [hzero.1 hz0]
  · intro q x hx x' hx' he
    obtain ⟨z, -, rfl, hA, -, hl, hzero⟩ := hmemC hx
    obtain ⟨z', -, rfl, hA', -, hl', hzero'⟩ := hmemC hx'
    rw [hu, hu] at he
    have key : z.2 = z'.2 ∧ z.1 = z'.1 := by
      have hℓ : levelSign q ≠ 0 := by rcases levelSign_cases q with e | e <;> simp [e]
      split_ifs at he with p p' p'
      · have e : z.2 = z'.2 := by linarith [mul_left_cancel₀ hℓ he]
        exact ⟨e, by rw [← Real.sqrt_sq p, ← Real.sqrt_sq p', hA, hA', e]⟩
      · have e₀ : levelSign q * (z.2 - f q) = 0 := by linarith
        have e₀' : levelSign q * (z'.2 - f q) = 0 := by linarith
        have e₁ : z.2 = f q := by linarith [(mul_eq_zero.1 e₀).resolve_left hℓ]
        have e₁' : z'.2 = f q := by linarith [(mul_eq_zero.1 e₀').resolve_left hℓ]
        exact absurd (hzero'.2 e₁').ge p'
      · have e₀ : levelSign q * (z.2 - f q) = 0 := by linarith
        have e₁ : z.2 = f q := by linarith [(mul_eq_zero.1 e₀).resolve_left hℓ]
        exact absurd (hzero.2 e₁).ge p
      · have e : z.2 = z'.2 := by linarith [mul_left_cancel₀ hℓ (neg_injective he)]
        refine ⟨e, ?_⟩
        have hsq : z.1 ^ 2 = z'.1 ^ 2 := by rw [hA, hA', e]
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with r | r
        · exact r
        · linarith
    rw [Prod.ext key.2 key.1]
  · intro q x hx
    obtain ⟨z, hz, rfl, -, -, hl, -⟩ := hmemC hx
    rw [hport, hport', hu]
    have hle : levelSign q * (z.2 - f q) ≤ levelSign q * (levelSign q - f q) := by
      rcases levelSign_cases q with e | e <;> rw [e] <;> linarith [hz.2.1, hz.2.2]
    rw [mem_uIcc]
    rcases sideSign_cases q with e | e <;> rw [e] <;> split_ifs <;>
      first | (left; constructor <;> linarith) | (right; constructor <;> linarith)
  · intro a b he
    have e₁ := congrArg (u a) he
    rw [squarePort_eq, squarePort_eq] at he
    have e₂ := (Prod.mk.inj (Ψ.injective he)).2
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (simp [levelSign] at e₂; norm_num at e₂; done)
      | (have k := hport' 0; simp [sideSign, levelSign] at k; rw [hport] at e₁
         simp [sideSign, levelSign] at e₁; rw [k] at e₁
         have := hfe 0; simp [levelSign] at this; linarith)
      | (have k := hport' 1; simp [sideSign, levelSign] at k; rw [hport] at e₁
         simp [sideSign, levelSign] at e₁; rw [k] at e₁
         have := hfe 1; simp [levelSign] at this; linarith)
      | (have k := hport' 2; simp [sideSign, levelSign] at k; rw [hport] at e₁
         simp [sideSign, levelSign] at e₁; rw [k] at e₁
         have := hfe 2; simp [levelSign] at this; linarith)
      | (have k := hport' 3; simp [sideSign, levelSign] at k; rw [hport] at e₁
         simp [sideSign, levelSign] at e₁; rw [k] at e₁
         have := hfe 3; simp [levelSign] at this; linarith)
  · intro q x hx
    obtain ⟨z, hz, rfl, hA, hs, hl, -⟩ := hmemC hx
    rw [h.mem_frontier_iff hz hA, squarePort_eq, squarePort_eq, (hside q).1, (hside q).2,
      Ψ.injective.eq_iff, Ψ.injective.eq_iff]
    constructor
    · intro e
      have e' : z.2 = levelSign q := by
        rcases levelSign_cases q with l | l <;> rw [l] at hs ⊢ <;> rcases e with e | e <;>
          first | exact e | (exfalso; rw [e] at hs; simp only [m] at hs; linarith)
      rcases le_total 0 (sideSign q * z.1) with p | p
      · exact .inl (Prod.ext (by rw [fst_eq hA (sideSign_cases q) p, e']) e')
      · refine .inr (Prod.ext ?_ e')
        rw [fst_eq hA (s := -sideSign q)
          ((sideSign_cases q).symm.imp (by rintro e₁; rw [e₁]; norm_num)
            (by rintro e₁; rw [e₁])) (by linarith), e']
    · rintro (rfl | rfl) <;> exact (levelSign_cases q).symm
  · intro q
    set y := (levelSign q + f q) / 2 with hy'
    have := levelSign_mem q
    have := hfI q
    have hy : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [this.1, (levelSign_mem q).1],
      by linarith [this.2, (levelSign_mem q).2]⟩
    refine ⟨_, hin q (sideSign q) (sideSign_cases q) y hy ?_, ?_⟩
    · rw [hy', show (levelSign q + f q) / 2 - f q = (levelSign q - f q) / 2 by ring]
      linarith [hfe q]
    · rw [squareImage, ← (squareMap c L).image_interior, interior_unitBox]
      refine ⟨_, ⟨?_, ⟨by linarith [this.1, (levelSign_mem q).1],
        by linarith [this.2, (levelSign_mem q).2]⟩⟩, rfl⟩
      have := h.sqrt_lt_one hy
      have := Real.sqrt_nonneg (γ y)
      rcases sideSign_cases q with e | e <;> rw [e] <;> constructor <;> linarith
  · intro q
    have hℓ : levelSign q * levelSign q = 1 := by
      rcases levelSign_cases q with e | e <;> rw [e] <;> norm_num
    have hfC : Ψ (0, f q) ∈ C q := by
      have := hin q 1 (.inl rfl) (f q) ⟨(hfI q).1.le, (hfI q).2.le⟩ (by simp)
      rwa [hf0, Real.sqrt_zero, mul_zero] at this
    refine ⟨(-levelSign q) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L.symm : ℂ →L[ℝ] ℝ × ℝ)),
      L (-levelSign q, 0), _, hfC, ?_, ?_, ?_⟩
    · rw [squarePort_eq]
      simp [hΨ, squareMap]
      linarith [hfe q, show levelSign q * (levelSign q - f q) = 1 - levelSign q * f q by
        rw [mul_sub, hℓ]]
    · intro z hz
      obtain ⟨v, rfl⟩ := L.surjective z
      simp at hz
      rw [cross_linearEquiv]
      exact mul_neg_of_pos_of_neg hd (by simp; linarith)
    · intro y hy _ hbetween hne
      obtain ⟨z, hz, rfl, hA, -, hl, hzero⟩ := hmemC hy
      have hzne : z.1 ≠ 0 := fun e => hne (congrArg Ψ (Prod.ext e (hzero.1 e)))
      have hsgn : 0 ≤ sideSign q * z.1 := by
        rw [hport, hu, hu] at hbetween
        simp only [le_refl, if_true, sub_self, mul_zero] at hbetween
        have hpos : 0 < levelSign q * (z.2 - f q) := lt_of_le_of_ne hl fun e => hzne (hzero.2 (by
          have : levelSign q ≠ 0 := by rcases levelSign_cases q with e' | e' <;> simp [e']
          linarith [(mul_eq_zero.1 e.symm).resolve_left this]))
        have := hfe q
        rw [mem_uIcc] at hbetween
        rcases sideSign_cases q with e | e <;> rw [e] at hbetween ⊢ <;>
          split_ifs at hbetween <;>
          rcases hbetween with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;> linarith
      rw [show z = (sideSign q * Real.sqrt (γ z.2), z.2) from
        Prod.ext (fst_eq hA (sideSign_cases q) hsgn) rfl]
      refine h.eventually_right q hz.2 fun _ r hr => ?_
      have hrI : r ∈ Icc (-1 : ℝ) 1 := uIcc_subset_Icc hz.2 (levelSign_mem q) hr
      have hstrict : 0 < levelSign q * (r - f q) := by
        have hpos : 0 < levelSign q * (z.2 - f q) := lt_of_le_of_ne hl fun e => hzne (hzero.2 (by
          have : levelSign q ≠ 0 := by rcases levelSign_cases q with e' | e' <;> simp [e']
          linarith [(mul_eq_zero.1 e.symm).resolve_left this]))
        have := hfe q
        rw [mem_uIcc] at hr
        rcases levelSign_cases q with e | e <;> rw [e] at hpos this hr ⊢ <;>
          rcases hr with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;> linarith
      refine lt_of_le_of_ne ((hff q r hrI).1.2 hstrict.le).1 fun e => ?_
      have := (hff q r hrI).2.1 ⟨e.symm, ((hff q r hrI).1.2 hstrict.le).2⟩
      rw [this] at hstrict
      simp at hstrict
  · intro q q' hq hq'
    set T : Set (ℝ × ℝ) := (fun r => (1, r)) '' Icc (-1) 1 ∪ (fun p => (p, m)) '' Icc (-1) 1 ∪
      (fun r => (-1, r)) '' Icc (-1) 1
    have hm : m ∈ Icc (-1 : ℝ) 1 := by constructor <;> simp only [m] <;> linarith
    refine ⟨Ψ '' T, ?_, ?_, ?_, ?_⟩
    · refine IsPreconnected.image ?_ _ Ψ.continuous.continuousOn
      refine IsPreconnected.union (-1, m) (.inr ⟨-1, by norm_num, rfl⟩) ⟨m, hm, rfl⟩
        (IsPreconnected.union (1, m) ⟨m, hm, rfl⟩ ⟨1, by norm_num, rfl⟩ ?_ ?_) ?_ <;>
        exact isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop))
    · rintro _ ⟨_, (⟨r, hr, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨r, hr, rfl⟩, rfl⟩
      · exact h.notMem_support ⟨by norm_num, hr⟩ (by simpa using (h.lt_one r hr).ne')
      · refine h.notMem_support ⟨hp, hm⟩ fun e => ?_
        have : γ m < 0 := (hγ m hm).1.2 ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
        linarith [sq_nonneg p, show p ^ 2 = γ m from e]
      · exact h.notMem_support ⟨by norm_num, hr⟩ (by simpa using (h.lt_one r hr).ne')
    · fin_cases q <;> first
        | exact absurd rfl hq
        | exact ⟨_, .inl (.inl ⟨0, by norm_num, rfl⟩), rfl⟩
        | exact ⟨_, .inr ⟨0, by norm_num, rfl⟩, rfl⟩
    · fin_cases q' <;> first
        | exact absurd rfl hq'
        | exact ⟨_, .inl (.inl ⟨0, by norm_num, rfl⟩), rfl⟩
        | exact ⟨_, .inr ⟨0, by norm_num, rfl⟩, rfl⟩

end IsProfileDrawing

end Diagram.RawPD.ComplexDrawing

end

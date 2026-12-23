import Canon.Lemmas.Jordan.DiscChords
import Canon.Lemmas.Skein.StripGraph.Chords
import Canon.Lemmas.TemperleyLieb.Ops
import Canon.Lemmas.Topology.AlexanderStar
import Canon.TemperleyLieb.Diagram
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Temperley–Lieb diagrams as drawings

The sources draw a Temperley–Lieb diagram: marked points on two parallel lines are joined in pairs
by arcs which run between the lines and do not meet, and drawings that differ by an isotopy count as
equal (Ridout and Saint-Aubin, p.4; Khovanov, p.10). `TemperleyLiebB.Diagram` keeps only which
marked points are joined. The two notions agree, for arbitrary continuous arcs:

* `IsDrawing.existsUnique_diagram`: every drawing is described by exactly one diagram;
* `exists_isDrawing`: every diagram describes a drawing;
* `isIsotopic_iff`: two drawings are isotopic if and only if they are described by one diagram.
-/

open Set Metric Complex Jordan TemperleyLiebB
open scoped ComplexConjugate

noncomputable section

namespace Checks.TemperleyLieb

variable {m n : ℕ} {s t : ℝ} {a : Fin m → ℝ} {b : Fin n → ℝ}

/-- The marked points of a strip: the points `a 0, a 1, …` of its lower border, the line of height
`s`, and the points `b 0, b 1, …` of its upper border, the line of height `t`. -/
def markedPoint (s t : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) : Fin m ⊕ Fin n → ℂ :=
  Sum.elim (fun i => ⟨a i, s⟩) fun j => ⟨b j, t⟩

/-- A drawing of an `(m, n)`-diagram between the lines of height `s` and `t`: a set of pairwise
disjoint arcs, the links, which join marked points in pairs and otherwise run between the two
lines. -/
structure IsDrawing (s t : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) (L : Set (Set ℂ)) : Prop where
  isArc : ∀ A ∈ L, ∃ x y, IsArc A (markedPoint s t a b x) (markedPoint s t a b y) ∧
    ∀ z ∈ A, z = markedPoint s t a b x ∨ z = markedPoint s t a b y ∨ z.im ∈ Ioo s t
  disjoint : L.PairwiseDisjoint id
  exists_mem : ∀ x, ∃ A ∈ L, markedPoint s t a b x ∈ A

/-- The diagram `d` describes a drawing: the two ends of every link are paired by `d`. -/
def Describes (s t : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) (L : Set (Set ℂ)) (d : Diagram m n) :
    Prop :=
  ∀ x, ∃ A ∈ L, markedPoint s t a b x ∈ A ∧ markedPoint s t a b (d.1 x) ∈ A

/-- Two drawings are isotopic: an isotopy of the plane which moves no point off the open strip
carries the links of the first to those of the second. -/
def IsIsotopic (s t : ℝ) (L L' : Set (Set ℂ)) : Prop :=
  ∃ F : C(unitInterval × ℂ, ℂ), (∀ z, F (0, z) = z) ∧ (∀ r, IsHomeomorph fun z => F (r, z)) ∧
    (∀ r z, z.im ∉ Ioo s t → F (r, z) = z) ∧ (fun A => (fun z => F (1, z)) '' A) '' L = L'

/-! ### The links at the marked points -/

/-- A marked point lies on one of the two lines. -/
theorem im_markedPoint (x : Fin m ⊕ Fin n) :
    (markedPoint s t a b x).im = s ∨ (markedPoint s t a b x).im = t := by
  rcases x with i | j
  exacts [Or.inl rfl, Or.inr rfl]

/-- A marked point lies in the closed strip between the two lines, and not in the open one. -/
theorem im_markedPoint_mem (hst : s < t) (x : Fin m ⊕ Fin n) :
    (markedPoint s t a b x).im ∈ Icc s t ∧ (markedPoint s t a b x).im ∉ Ioo s t := by
  rcases im_markedPoint (s := s) (t := t) (a := a) (b := b) x with e | e <;> rw [e]
  exacts [⟨left_mem_Icc.2 hst.le, fun h => lt_irrefl _ h.1⟩,
    ⟨right_mem_Icc.2 hst.le, fun h => lt_irrefl _ h.2⟩]

/-- Different boundary points of a diagram have different marked points. -/
theorem injective_markedPoint (hst : s < t) (ha : StrictMono a) (hb : StrictMono b) :
    Function.Injective (markedPoint s t a b) := by
  rintro (i | j) (i' | j') h
  · exact congrArg _ (ha.injective (congrArg re h))
  · exact absurd (congrArg im h) hst.ne
  · exact absurd (congrArg im h) hst.ne'
  · exact congrArg _ (hb.injective (congrArg re h))

/-- The links of a drawing, each listed at both of its ends. -/
structure IsFamily (s t : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (A : Fin m ⊕ Fin n → Set ℂ) : Prop where
  isArc : ∀ x, IsArc (A x) (markedPoint s t a b x) (markedPoint s t a b (f x))
  between : ∀ x, ∀ z ∈ A x,
    z = markedPoint s t a b x ∨ z = markedPoint s t a b (f x) ∨ z.im ∈ Ioo s t
  involutive : ∀ x, f (f x) = x
  ne : ∀ x, f x ≠ x
  partner : ∀ x, A (f x) = A x
  disjoint : ∀ x y, y ≠ x → y ≠ f x → Disjoint (A x) (A y)

/-- The links of a drawing form a family in which each of them is listed at both of its ends. -/
theorem IsDrawing.exists_isFamily (hst : s < t) (ha : StrictMono a) (hb : StrictMono b)
    {L : Set (Set ℂ)} (h : IsDrawing s t a b L) :
    ∃ f A, IsFamily s t a b f A ∧ range A = L := by
  have hinj := injective_markedPoint hst ha hb
  have key : ∀ x, ∃ y, ∃ A ∈ L, IsArc A (markedPoint s t a b x) (markedPoint s t a b y) ∧
      ∀ z ∈ A, z = markedPoint s t a b x ∨ z = markedPoint s t a b y ∨ z.im ∈ Ioo s t := by
    intro x
    obtain ⟨A, hA, hxA⟩ := h.exists_mem x
    obtain ⟨u, v, huv, hbet⟩ := h.isArc A hA
    rcases hbet _ hxA with h1 | h1 | h1
    · obtain rfl := hinj h1
      exact ⟨v, A, hA, huv, hbet⟩
    · obtain rfl := hinj h1
      exact ⟨u, A, hA, huv.symm, fun z hz => (or_left_comm).1 (hbet z hz)⟩
    · exact absurd h1 (im_markedPoint_mem hst x).2
  choose f A hAL hA hbet using key
  have hmem : ∀ x y, markedPoint s t a b y ∈ A x → y = x ∨ y = f x := by
    intro x y hy
    rcases hbet x _ hy with h1 | h1 | h1
    · exact Or.inl (hinj h1)
    · exact Or.inr (hinj h1)
    · exact absurd h1 (im_markedPoint_mem hst y).2
  have heq : ∀ x, ∀ B ∈ L, markedPoint s t a b x ∈ B → A x = B := fun x B hB hx => by
    by_contra hne
    exact disjoint_left.1 (h.disjoint (hAL x) hB hne) (hA x).left_mem hx
  have hne : ∀ x, f x ≠ x := fun x hx => (hA x).ne (by rw [hx])
  have hpart : ∀ x, A (f x) = A x := fun x => heq _ _ (hAL x) (hA x).right_mem
  have hinv : ∀ x, f (f x) = x := fun x =>
    ((hmem (f x) x (hpart x ▸ (hA x).left_mem)).resolve_left (hne x).symm).symm
  refine ⟨f, A, ⟨hA, hbet, hinv, hne, hpart, fun x y hyx hyf => ?_⟩, ?_⟩
  · refine h.disjoint (hAL x) (hAL y) fun he => ?_
    exact (hmem x y (he ▸ (hA y).left_mem)).elim hyx hyf
  · refine Subset.antisymm (range_subset_iff.2 hAL) fun B hB => ?_
    obtain ⟨u, v, huv, -⟩ := h.isArc B hB
    exact ⟨u, heq u B hB huv.left_mem⟩

/-- The pairing of a drawing is read off its links. -/
theorem IsFamily.mem_iff {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} {A : Fin m ⊕ Fin n → Set ℂ}
    (h : IsFamily s t a b f A) {x y : Fin m ⊕ Fin n} :
    markedPoint s t a b y ∈ A x ↔ y = x ∨ y = f x := by
  refine ⟨fun hy => ?_, ?_⟩
  · by_contra hne
    rw [not_or] at hne
    exact disjoint_left.1 (h.disjoint x y hne.1 hne.2) hy (h.isArc y).left_mem
  · rintro (rfl | rfl)
    exacts [(h.isArc _).left_mem, (h.isArc _).right_mem]

/-- The links of a drawing lie between the two lines. -/
theorem IsFamily.im_mem {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} {A : Fin m ⊕ Fin n → Set ℂ}
    (h : IsFamily s t a b f A) (hst : s < t) {x : Fin m ⊕ Fin n} {z : ℂ} (hz : z ∈ A x) :
    z.im ∈ Icc s t := by
  rcases h.between x z hz with rfl | rfl | h'
  exacts [(im_markedPoint_mem hst _).1, (im_markedPoint_mem hst _).1, Ioo_subset_Icc_self h']

/-- The pairing of the links is the one of the diagram which describes the drawing. -/
theorem IsFamily.eq_of_describes {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} {A : Fin m ⊕ Fin n → Set ℂ}
    (h : IsFamily s t a b f A) {d : Diagram m n} (hd : Describes s t a b (range A) d) :
    f = d.1 := by
  funext x
  obtain ⟨_, ⟨y, rfl⟩, hx, hdx⟩ := hd x
  rcases h.mem_iff.1 hx with rfl | rfl
  · exact ((h.mem_iff.1 hdx).resolve_left (d.2.2.1 x)).symm
  · rw [h.involutive]
    exact ((h.mem_iff.1 hdx).resolve_right (d.2.2.1 _)).symm

/-! ### The order of the marked points around the strip -/

/-- The order of two arguments that differ by less than half a turn. -/
theorem arg_lt_arg {z w : ℂ} (h : 0 < (conj z * w).im) (hd : |w.arg - z.arg| < Real.pi) :
    z.arg < w.arg := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have hw : w ≠ 0 := by rintro rfl; simp at h
  have hz' := norm_pos_iff.2 hz
  have hw' := norm_pos_iff.2 hw
  have hsin : 0 < Real.sin (w.arg - z.arg) := by
    rw [Real.sin_sub, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hz, Complex.cos_arg hw]
    have : w.im / ‖w‖ * (z.re / ‖z‖) - w.re / ‖w‖ * (z.im / ‖z‖) =
        (conj z * w).im / (‖w‖ * ‖z‖) := by
      simp only [mul_im, conj_re, conj_im]
      field_simp
      ring
    rw [this]
    positivity
  rw [abs_lt] at hd
  by_contra hle
  exact hsin.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) hd.1.le)

/-- The direction of a marked point seen from the middle line. -/
def key (s t : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) (x : Fin m ⊕ Fin n) : ℝ :=
  (markedPoint s t a b x - ⟨0, (s + t) / 2⟩).arg

/-- Seen from the middle line, the directions of the marked points increase in the order in which
the boundary of the strip is read. -/
theorem key_lt_key (hst : s < t) (ha : StrictMono a) (hb : StrictMono b) {x y : Fin m ⊕ Fin n}
    (h : boundaryPos x < boundaryPos y) : key s t a b x < key s t a b y := by
  have hlow : ∀ i : Fin m, (markedPoint s t a b (Sum.inl i) - ⟨0, (s + t) / 2⟩).im < 0 :=
    fun i => by
    show s - (s + t) / 2 < 0
    linarith
  have hup : ∀ j : Fin n, 0 < (markedPoint s t a b (Sum.inr j) - ⟨0, (s + t) / 2⟩).im := fun j => by
    show 0 < t - (s + t) / 2
    linarith
  rcases x with i | j <;> rcases y with i' | j'
  · refine arg_lt_arg ?_ ?_
    · show 0 < (a i - 0) * (s - (s + t) / 2) + -(s - (s + t) / 2) * (a i' - 0)
      have := ha (show i < i' from h)
      nlinarith
    · have h1 := Complex.arg_neg_iff.2 (hlow i)
      have h2 := Complex.arg_neg_iff.2 (hlow i')
      rw [abs_lt]
      constructor <;> linarith [
        Complex.neg_pi_lt_arg (markedPoint s t a b (Sum.inl i) - ⟨0, (s + t) / 2⟩),
        Complex.neg_pi_lt_arg (markedPoint s t a b (Sum.inl i') - ⟨0, (s + t) / 2⟩)]
  · exact (Complex.arg_neg_iff.2 (hlow i)).trans_le (Complex.arg_nonneg_iff.2 (hup j').le)
  · exact absurd h (by simp only [boundaryPos]; omega)
  · refine arg_lt_arg ?_ ?_
    · show 0 < (b j - 0) * (t - (s + t) / 2) + -(t - (s + t) / 2) * (b j' - 0)
      have h' : j' < j := by simp only [boundaryPos] at h; omega
      have := hb h'
      nlinarith
    · have h1 := Complex.arg_nonneg_iff.2 (hup j).le
      have h2 := Complex.arg_nonneg_iff.2 (hup j').le
      have h3 : (markedPoint s t a b (Sum.inr j) - ⟨0, (s + t) / 2⟩).arg < Real.pi :=
        Complex.arg_lt_pi_iff.2 (Or.inr (hup j).ne')
      have h4 : (markedPoint s t a b (Sum.inr j') - ⟨0, (s + t) / 2⟩).arg < Real.pi :=
        Complex.arg_lt_pi_iff.2 (Or.inr (hup j').ne')
      rw [abs_lt]
      constructor <;> linarith

/-! ### From the strip to the disc -/

/-- A homeomorphism of the plane carries the rectangle of half width `W` between the two lines onto
the unit disc and keeps the directions seen from the middle line. -/
theorem exists_rectangle_disc (hst : s < t) {W : ℝ} (hW : 0 < W) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ z, φ z ∈ ball (0 : ℂ) 1 ↔ |z.re| < W ∧ z.im ∈ Ioo s t) ∧
      (∀ z, φ z ∈ closedBall (0 : ℂ) 1 ↔ |z.re| ≤ W ∧ z.im ∈ Icc s t) ∧
      ∀ z, (φ z).arg = (z - ⟨0, (s + t) / 2⟩).arg := by
  set h := (t - s) / 2 with hh
  have hpos : 0 < h := by rw [hh]; linarith
  set Q : Set ℂ := Icc (-W) W ×ℂ Icc (-h) h with hQ
  have hQc : Convex ℝ Q := ((convex_Icc (-W) W).linear_preimage Complex.reLm).inter
    ((convex_Icc (-h) h).linear_preimage Complex.imLm)
  have hQi : interior Q = Ioo (-W) W ×ℂ Ioo (-h) h := by
    rw [hQ, interior_reProdIm, interior_Icc, interior_Icc]
  have hQ0 : Q ∈ nhds (0 : ℂ) := mem_interior_iff_mem_nhds.1 <| by
    rw [hQi]
    exact ⟨⟨by simpa using hW, by simpa using hW⟩, by simpa using hpos, by simpa using hpos⟩
  have hQcl : IsClosed Q := isClosed_Icc.reProdIm isClosed_Icc
  have hQb : Bornology.IsVonNBounded ℝ Q :=
    NormedSpace.isVonNBounded_of_isBounded ℝ
      ((isCompact_Icc.reProdIm isCompact_Icc).isBounded)
  have hBb : Bornology.IsVonNBounded ℝ (closedBall (0 : ℂ) 1) :=
    NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall
  have hB0 : closedBall (0 : ℂ) 1 ∈ nhds (0 : ℂ) := closedBall_mem_nhds _ one_pos
  let g := gaugeRescaleHomeomorph Q (closedBall (0 : ℂ) 1) hQc hQ0 hQb (convex_closedBall _ _)
    hB0 hBb
  let c : ℂ := ⟨0, (s + t) / 2⟩
  refine ⟨(Homeomorph.subRight c).trans g, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have h1 : g (z - c) ∈ ball (0 : ℂ) 1 ↔ z - c ∈ interior Q := by
      rw [← interior_closedBall (0 : ℂ) one_ne_zero,
        ← image_gaugeRescaleHomeomorph_interior hQc hQ0 hQb (convex_closedBall _ _) hB0 hBb]
      exact g.injective.mem_set_image
    refine h1.trans ?_
    rw [hQi]
    show (-W < z.re - 0 ∧ z.re - 0 < W) ∧ (-h < z.im - (s + t) / 2 ∧ z.im - (s + t) / 2 < h) ↔ _
    rw [abs_lt, sub_zero]
    refine and_congr_right fun _ => ⟨fun h' => ⟨by linarith [h'.1], by linarith [h'.2]⟩,
      fun h' => ⟨by linarith [h'.1], by linarith [h'.2]⟩⟩
  · have h1 : g (z - c) ∈ closedBall (0 : ℂ) 1 ↔ z - c ∈ closure Q := by
      rw [← isClosed_closedBall.closure_eq (X := ℂ),
        ← image_gaugeRescaleHomeomorph_closure hQc hQ0 hQb (convex_closedBall _ _) hB0 hBb]
      exact g.injective.mem_set_image
    refine h1.trans ?_
    rw [hQcl.closure_eq]
    show (-W ≤ z.re - 0 ∧ z.re - 0 ≤ W) ∧ (-h ≤ z.im - (s + t) / 2 ∧ z.im - (s + t) / 2 ≤ h) ↔ _
    rw [abs_le, sub_zero]
    refine and_congr_right fun _ => ⟨fun h' => ⟨by linarith [h'.1], by linarith [h'.2]⟩,
      fun h' => ⟨by linarith [h'.1], by linarith [h'.2]⟩⟩
  · show ((gauge Q (z - c) / gauge (closedBall (0 : ℂ) 1) (z - c)) • (z - c)).arg = _
    rcases eq_or_ne (z - c) 0 with h0 | h0
    · rw [h0, smul_zero]
    · rw [Complex.real_smul, Complex.arg_real_mul _ (div_pos
        ((gauge_pos (absorbent_nhds_zero hQ0) hQb).2 h0)
        ((gauge_pos (absorbent_nhds_zero hB0) hBb).2 h0))]

/-- The links of a drawing lie in a rectangle. -/
theorem IsFamily.exists_width {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} {A : Fin m ⊕ Fin n → Set ℂ}
    (h : IsFamily s t a b f A) : ∃ W > 0, ∀ x, ∀ z ∈ A x, |z.re| < W := by
  obtain ⟨R, hR⟩ := (isCompact_iUnion fun x => (h.isArc x).isCompact).isBounded.exists_norm_le
  refine ⟨|R| + 1, by positivity, fun x z hz => ?_⟩
  calc |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    _ ≤ R := hR z (mem_iUnion_of_mem x hz)
    _ < |R| + 1 := by linarith [le_abs_self R]

/-- The links of a drawing do not cross, so the pairing of the marked points is crossingless. -/
theorem IsFamily.isDiagram (hst : s < t) (ha : StrictMono a) (hb : StrictMono b)
    {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} {A : Fin m ⊕ Fin n → Set ℂ} (h : IsFamily s t a b f A) :
    IsDiagram f := by
  refine ⟨h.involutive, h.ne, fun x y h1 h2 h3 => ?_⟩
  obtain ⟨W, hW, hAW⟩ := h.exists_width
  obtain ⟨φ, hφb, hφc, hφa⟩ := exists_rectangle_disc hst hW
  have hcl : ∀ x, φ '' A x ⊆ closedBall 0 1 := by
    rintro x _ ⟨z, hz, rfl⟩
    exact (hφc z).2 ⟨(hAW x z hz).le, h.im_mem hst hz⟩
  have hnorm : ∀ x, ‖φ (markedPoint s t a b x)‖ = 1 := by
    intro x
    refine le_antisymm (mem_closedBall_zero_iff.1 (hcl x (mem_image_of_mem φ (h.isArc x).left_mem)))
      (not_lt.1 fun hlt => ?_)
    exact (im_markedPoint_mem hst x).2 ((hφb _).1 (mem_ball_zero_iff.2 hlt)).2
  have hpc : ∀ x, IsPathConnected (φ '' A x) := by
    intro x
    obtain ⟨γ, hγ, -, he, -⟩ := h.isArc x
    rw [← he]
    exact (((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one)).image' hγ).image
      φ.continuous
  have hk : ∀ x, (1 * φ (markedPoint s t a b x)).arg = key s t a b x := fun x => by
    rw [one_mul, hφa]
    rfl
  have k1 := key_lt_key hst ha hb h1
  have k2 := key_lt_key hst ha hb h2
  have k3 := key_lt_key hst ha hb h3
  obtain ⟨z, hzx, hzy⟩ := Skein.inter_nonempty_of_linked norm_one (hnorm x) (hnorm (f x)) (hnorm y)
    (hnorm (f y)) (by
      rw [hk, hk, hk, hk]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (mul_pos (by linarith) (by linarith))) (hpc x) (hpc y) (hcl x) (hcl y)
    (mem_image_of_mem φ (h.isArc x).left_mem) (mem_image_of_mem φ (h.isArc x).right_mem)
    (mem_image_of_mem φ (h.isArc y).left_mem) (mem_image_of_mem φ (h.isArc y).right_mem)
  refine disjoint_left.1 ((disjoint_image_iff φ.injective).2 (h.disjoint x y ?_ ?_)) hzx hzy
  · rintro rfl
    exact lt_irrefl _ h1
  · rintro rfl
    exact lt_irrefl _ h2

/-- Every drawing is described by exactly one diagram. -/
theorem IsDrawing.existsUnique_diagram (hst : s < t) (ha : StrictMono a) (hb : StrictMono b)
    {L : Set (Set ℂ)} (h : IsDrawing s t a b L) : ∃! d : Diagram m n, Describes s t a b L d := by
  obtain ⟨f, A, hA, rfl⟩ := h.exists_isFamily hst ha hb
  refine ⟨⟨f, hA.isDiagram hst ha hb⟩, fun x =>
    ⟨A x, mem_range_self x, (hA.isArc x).left_mem, (hA.isArc x).right_mem⟩, fun d hd => ?_⟩
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨_, ⟨y, rfl⟩, hx, hdx⟩ := hd x
  have h1 := hA.mem_iff.1 hx
  have h2 := hA.mem_iff.1 hdx
  have hne := d.2.2.1 x
  show d.1 x = f x
  rcases h1 with rfl | rfl
  · exact h2.resolve_left hne
  · rw [hA.involutive]
    exact h2.resolve_right hne

/-! ### Every diagram has a drawing -/

/-- The directions of the ends of two arcs of a diagram are not linked. -/
theorem unlinked (hst : s < t) (ha : StrictMono a) (hb : StrictMono b) (d : Diagram m n)
    {x y : Fin m ⊕ Fin n} (hyx : y ≠ x) (hyd : y ≠ d.1 x) :
    0 < (key s t a b y - key s t a b x) * (key s t a b y - key s t a b (d.1 x)) *
      ((key s t a b (d.1 y) - key s t a b x) * (key s t a b (d.1 y) - key s t a b (d.1 x))) := by
  obtain ⟨hinv, hne, hcross⟩ := d.2
  have hdyx : d.1 y ≠ x := fun h => hyd (by rw [← h, hinv])
  have hdyd : d.1 y ≠ d.1 x := fun h => hyx (by rw [← hinv y, h, hinv])
  wlog hx : boundaryPos x < boundaryPos (d.1 x) generalizing x
  · have := this (x := d.1 x) hyd (by rwa [hinv]) hdyd (by rwa [hinv])
      (by
        rw [hinv]
        exact lt_of_le_of_ne (not_lt.1 hx) fun h => hne x (boundaryPos_injective h))
    rw [hinv] at this
    linarith
  wlog hy : boundaryPos y < boundaryPos (d.1 y) generalizing y
  · have := this (y := d.1 y) hdyx hdyd (by rwa [hinv]) (by rwa [hinv])
      (by
        rw [hinv]
        exact lt_of_le_of_ne (not_lt.1 hy) fun h => hne y (boundaryPos_injective h))
    rw [hinv] at this
    linarith
  have hlt : ∀ {u v : Fin m ⊕ Fin n}, u ≠ v → ¬ boundaryPos u < boundaryPos v →
      boundaryPos v < boundaryPos u := fun h h' =>
    lt_of_le_of_ne (not_lt.1 h') fun e => h (boundaryPos_injective e).symm
  have hk := @key_lt_key m n s t a b hst ha hb
  by_cases h1 : boundaryPos y < boundaryPos x
  · by_cases h2 : boundaryPos (d.1 y) < boundaryPos x
    · have k1 := hk h1
      have k2 := hk h2
      have k3 := hk hx
      exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    · have h3 : boundaryPos (d.1 x) < boundaryPos (d.1 y) :=
        hlt hdyd fun h3 => hcross y x h1 (hlt hdyx h2) h3
      have k1 := hk h1
      have k2 := hk h3
      have k3 := hk hx
      exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        (mul_pos (by linarith) (by linarith))
  · have h1' := hlt hyx h1
    by_cases h2 : boundaryPos y < boundaryPos (d.1 x)
    · have h3 : boundaryPos (d.1 y) < boundaryPos (d.1 x) :=
        hlt hdyd.symm fun h3 => hcross x y h1' h2 h3
      have k1 := hk h1'
      have k2 := hk h2
      have k3 := hk h3
      have k4 := hk hy
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    · have k1 := hk h1'
      have k2 := hk (hlt hyd h2)
      have k3 := hk hy
      exact mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

/-- Every diagram describes a drawing. -/
theorem exists_isDrawing (hst : s < t) (ha : StrictMono a) (hb : StrictMono b) (d : Diagram m n) :
    ∃ L, IsDrawing s t a b L ∧ Describes s t a b L d := by
  obtain ⟨R, hR⟩ := (finite_range (markedPoint s t a b)).isBounded.exists_norm_le
  have hre : ∀ x, |(markedPoint s t a b x).re| ≤ |R| + 1 := fun x =>
    (Complex.abs_re_le_norm _).trans ((hR _ (mem_range_self x)).trans (by linarith [le_abs_self R]))
  obtain ⟨φ, hφb, hφc, hφa⟩ := exists_rectangle_disc hst (W := |R| + 1) (by positivity)
  have hnorm : ∀ x, ‖φ (markedPoint s t a b x)‖ = 1 := by
    intro x
    obtain ⟨h1, h2⟩ := im_markedPoint_mem (a := a) (b := b) hst x
    exact le_antisymm (mem_closedBall_zero_iff.1 ((hφc _).2 ⟨hre x, h1⟩))
      (not_lt.1 fun hlt => h2 ((hφb _).1 (mem_ball_zero_iff.2 hlt)).2)
  have hinj := injective_markedPoint hst ha hb
  have hne : ∀ x, φ (markedPoint s t a b x) ≠ φ (markedPoint s t a b (d.1 x)) := fun x h =>
    d.2.2.1 x (hinj (φ.injective h)).symm
  let A : Fin m ⊕ Fin n → Set ℂ := fun x =>
    φ.symm '' segment ℝ (φ (markedPoint s t a b x)) (φ (markedPoint s t a b (d.1 x)))
  have harc : ∀ x, IsArc (A x) (markedPoint s t a b x) (markedPoint s t a b (d.1 x)) := fun x => by
    have := (isArc_segment (hne x)).image φ.symm.continuous.continuousOn φ.symm.injective.injOn
    rwa [φ.symm_apply_apply, φ.symm_apply_apply] at this
  have hsymm : ∀ x, A (d.1 x) = A x := fun x => by
    show φ.symm '' segment ℝ _ (φ (markedPoint s t a b (d.1 (d.1 x)))) = _
    rw [d.2.1, segment_symm]
  refine ⟨range A, ⟨?_, ?_, fun x => ⟨A x, mem_range_self x, (harc x).left_mem⟩⟩, fun x =>
    ⟨A x, mem_range_self x, (harc x).left_mem, (harc x).right_mem⟩⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨x, d.1 x, harc x, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [← insert_endpoints_openSegment] at hw
    rcases hw with rfl | rfl | hw
    · exact Or.inl (φ.symm_apply_apply _)
    · exact Or.inr (Or.inl (φ.symm_apply_apply _))
    · refine Or.inr (Or.inr ((hφb _).1 ?_).2)
      rw [φ.apply_symm_apply]
      exact openSegment_subset_unit_ball (hnorm x) (hnorm _) (hne x) hw
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    have hyx : y ≠ x := fun h => hxy (by rw [h])
    have hyd : y ≠ d.1 x := fun h => hxy (by rw [h, hsymm])
    refine (disjoint_image_iff φ.symm.injective).2 ?_
    refine Skein.disjoint_segment_of_unlinked norm_one (hnorm _) (hnorm _) (hnorm _) (hnorm _)
      (hne x) ?_
    have hk : ∀ x, (1 * φ (markedPoint s t a b x)).arg = key s t a b x := fun x => by
      rw [one_mul, hφa]
      rfl
    rw [hk, hk, hk, hk]
    exact unlinked hst ha hb d hyx hyd

/-! ### Drawings of one diagram are isotopic -/

/-- The links of a drawing are straightened in the disc. -/
theorem IsFamily.exists_straighten (hst : s < t) {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    {A : Fin m ⊕ Fin n → Set ℂ} (h : IsFamily s t a b f A) {W : ℝ}
    (hAW : ∀ x, ∀ z ∈ A x, |z.re| < W) {φ : ℂ ≃ₜ ℂ}
    (hφb : ∀ z, φ z ∈ ball (0 : ℂ) 1 ↔ |z.re| < W ∧ z.im ∈ Ioo s t)
    (hφc : ∀ z, φ z ∈ closedBall (0 : ℂ) 1 ↔ |z.re| ≤ W ∧ z.im ∈ Icc s t) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball (0 : ℂ) 1 → g z = z) ∧
      ∀ x, g '' segment ℝ (φ (markedPoint s t a b x)) (φ (markedPoint s t a b (f x))) =
        φ '' A x := by
  have hint : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  have him := im_markedPoint_mem (a := a) (b := b) hst
  have hcl : ∀ x, φ (markedPoint s t a b x) ∈ closedBall (0 : ℂ) 1 := fun x =>
    (hφc _).2 ⟨(hAW x _ (h.isArc x).left_mem).le, (him x).1⟩
  have hnb : ∀ x, φ (markedPoint s t a b x) ∉ ball (0 : ℂ) 1 := fun x hx =>
    (him x).2 ((hφb _).1 hx).2
  have hnorm : ∀ x, ‖φ (markedPoint s t a b x)‖ = 1 := fun x =>
    le_antisymm (mem_closedBall_zero_iff.1 (hcl x))
      (not_lt.1 fun hx => hnb x (mem_ball_zero_iff.2 hx))
  have harc : ∀ x, IsArc (φ '' A x) (φ (markedPoint s t a b x)) (φ (markedPoint s t a b (f x))) :=
    fun x => (h.isArc x).image φ.continuous.continuousOn φ.injective.injOn
  have hsub : ∀ x, φ '' A x ⊆
      ball 0 1 ∪ {φ (markedPoint s t a b x), φ (markedPoint s t a b (f x))} := by
    rintro x _ ⟨z, hz, rfl⟩
    rcases h.between x z hz with rfl | rfl | hz'
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl ((hφb z).2 ⟨hAW x z hz, hz'⟩)]
  have hdisj : ∀ x, boundaryPos x < boundaryPos (f x) → ∀ y, boundaryPos y < boundaryPos (f y) →
      x ≠ y → Disjoint (φ '' A x) (φ '' A y) := fun x hx y hy hxy =>
    (disjoint_image_iff φ.injective).2 <| h.disjoint x y hxy.symm fun e => by
      rw [e, h.involutive] at hy
      exact hx.not_gt hy
  obtain ⟨g, hg, hgA⟩ := exists_homeomorph_straighten_chords
    (Finset.univ.filter fun x => boundaryPos x < boundaryPos (f x))
    (fun x => φ (markedPoint s t a b x)) (fun x => φ (markedPoint s t a b (f x)))
    (fun x => φ '' A x) (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall _ _)
    (fun x _ => ⟨harc x, hcl x, hcl (f x), hint.symm ▸ hnb x, hint.symm ▸ hnb (f x),
      hint.symm ▸ hsub x, hint.symm ▸ openSegment_subset_unit_ball (hnorm x) (hnorm (f x))
        (harc x).ne⟩)
    (fun x hx y hy hxy z _ hz hz' => disjoint_left.1 (hdisj x (Finset.mem_filter.1 hx).2 y
      (Finset.mem_filter.1 hy).2 hxy) hz hz')
    fun x hx y hy hxy e => by
      have hmem : φ (markedPoint s t a b x) ∈ φ '' A y := by
        rcases (e ▸ mem_insert _ _ : φ (markedPoint s t a b x) ∈
          ({φ (markedPoint s t a b y), φ (markedPoint s t a b (f y))} : Set ℂ)) with h' | h'
        exacts [h' ▸ (harc y).left_mem, h' ▸ (harc y).right_mem]
      exact disjoint_left.1 (hdisj x (Finset.mem_filter.1 hx).2 y (Finset.mem_filter.1 hy).2 hxy)
        (harc x).left_mem hmem
  refine ⟨g, fun z hz => hg z (hint ▸ hz), fun x => ?_⟩
  by_cases hx : boundaryPos x < boundaryPos (f x)
  · exact hgA x (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩)
  · have hx' : boundaryPos (f x) < boundaryPos (f (f x)) := by
      rw [h.involutive]
      exact lt_of_le_of_ne (not_lt.1 hx) fun e => h.ne x (boundaryPos_injective e)
    have := hgA (f x) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx'⟩)
    rwa [h.involutive, h.partner, segment_symm] at this

/-- Two drawings are isotopic if and only if they are described by the same diagram. -/
theorem isIsotopic_iff (hst : s < t) (ha : StrictMono a) (hb : StrictMono b) {L L' : Set (Set ℂ)}
    (hL : IsDrawing s t a b L) (hL' : IsDrawing s t a b L') {d d' : Diagram m n}
    (hd : Describes s t a b L d) (hd' : Describes s t a b L' d') :
    IsIsotopic s t L L' ↔ d = d' := by
  constructor
  · rintro ⟨F, -, hhom, hfix, hF⟩
    refine (hL'.existsUnique_diagram hst ha hb).unique (fun x => ?_) hd'
    have hp : ∀ x, F (1, markedPoint s t a b x) = markedPoint s t a b x := fun x =>
      hfix 1 _ (im_markedPoint_mem hst x).2
    obtain ⟨A, hA, h1, h2⟩ := hd x
    exact ⟨(fun z => F (1, z)) '' A, hF ▸ mem_image_of_mem _ hA, ⟨_, h1, hp x⟩, ⟨_, h2, hp _⟩⟩
  · rintro rfl
    obtain ⟨f, A, hA, rfl⟩ := hL.exists_isFamily hst ha hb
    obtain ⟨f', A', hA', rfl⟩ := hL'.exists_isFamily hst ha hb
    obtain rfl := hA.eq_of_describes hd
    obtain rfl := hA'.eq_of_describes hd'
    obtain ⟨W₁, hW₁, h1⟩ := hA.exists_width
    obtain ⟨W₂, -, h2⟩ := hA'.exists_width
    have hW : 0 < max W₁ W₂ := lt_max_of_lt_left hW₁
    obtain ⟨φ, hφb, hφc, -⟩ := exists_rectangle_disc hst hW
    obtain ⟨g, hg, hgA⟩ := hA.exists_straighten hst (fun x z hz => (h1 x z hz).trans_le
      (le_max_left _ _)) hφb hφc
    obtain ⟨g', hg', hgA'⟩ := hA'.exists_straighten hst (fun x z hz => (h2 x z hz).trans_le
      (le_max_right _ _)) hφb hφc
    let Φ : ℂ ≃ₜ ℂ := φ.trans (g.symm.trans (g'.trans φ.symm))
    let R : Set ℂ := {z | |z.re| < max W₁ W₂ ∧ z.im ∈ Ioo s t}
    have hΦ : ∀ z, z ∉ R → Φ z = z := fun z hz => by
      have hz' : φ z ∉ ball (0 : ℂ) 1 := fun h => hz ((hφb z).1 h)
      have : g.symm (φ z) = φ z := g.injective (by rw [g.apply_symm_apply, hg _ hz'])
      show φ.symm (g' (g.symm (φ z))) = z
      rw [this, hg' _ hz', φ.symm_apply_apply]
    have hΦA : ∀ x, Φ '' A x = A' x := fun x => by
      have h3 : Φ '' A x = φ.symm '' (g' '' (g.symm '' (φ '' A x))) := by
        simp only [image_image]
        rfl
      rw [h3, ← hgA x, image_image g.symm]
      simp only [g.symm_apply_apply, image_id']
      rw [hgA' x, image_image]
      simp only [φ.symm_apply_apply, image_id']
    have hRc : Convex ℝ R := by
      have : R = Complex.reLm ⁻¹' Ioo (-max W₁ W₂) (max W₁ W₂) ∩ Complex.imLm ⁻¹' Ioo s t := by
        ext z
        exact and_congr_left fun _ => abs_lt
      rw [this]
      exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)
    have hRb : Bornology.IsBounded R :=
      (isCompact_Icc.reProdIm isCompact_Icc).isBounded.subset fun z hz =>
        (⟨⟨(abs_lt.1 hz.1).1.le, (abs_lt.1 hz.1).2.le⟩, hz.2.1.le, hz.2.2.le⟩ :
          z ∈ Icc (-max W₁ W₂) (max W₁ W₂) ×ℂ Icc s t)
    have hc : (⟨0, (s + t) / 2⟩ : ℂ) ∈ R :=
      ⟨by simpa using hW, by show s < (s + t) / 2; linarith, by show (s + t) / 2 < t; linarith⟩
    obtain ⟨F, hF0, hF1, hFh, hFfix⟩ :=
      Homeomorph.exists_isotopy_of_starConvex (hRc.starConvex hc) hRb Φ hΦ
    refine ⟨F, hF0, hFh, fun r z hz => hFfix r z fun h => hz h.2, ?_⟩
    rw [← range_comp]
    refine congrArg range (funext fun x => ?_)
    show (fun z => F (1, z)) '' A x = A' x
    rw [← hΦA x]
    exact image_congr fun z _ => hF1 z

end Checks.TemperleyLieb

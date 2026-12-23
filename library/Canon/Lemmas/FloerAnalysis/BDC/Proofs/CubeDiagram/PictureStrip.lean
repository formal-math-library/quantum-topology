/-
The strip of one crossing of a picture.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.FibreStretch
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.StripCore
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.PicturePath

/-!
# The strip of a crossing in a picture

Let `slope` be such that the shear `p ↦ p.1 + slope * p.2` separates the middles of the crossings
from the other points of a picture.  A thin vertical strip of the sheared picture about the middle
of a crossing meets the picture in the two diagonals there and in finitely many steps right
across it.  Stretched along itself, it is a standard strip whose levels are the steps above.

## Main definitions

* `FloerAnalysis.BDC.shearCoord`, `FloerAnalysis.BDC.IsGenericSlope`.

## Main results

* `FloerAnalysis.BDC.eventually_exists_chart`.
-/

open Set Filter Topology Diagram Diagram.PD

noncomputable section

namespace FloerAnalysis.BDC

open StripModel

/-- The plane as the complex numbers. -/
def toPlane : ℝ × ℝ ≃ₜ ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.symm

/-- The first coordinate after a shear. -/
def shearCoord (slope : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 + slope * p.2

theorem shearCoord_segPoint (slope : ℝ) (P Q : ℝ × ℝ) (σ : ℝ) :
    shearCoord slope (segPoint P Q σ) =
      shearCoord slope P + σ * (shearCoord slope Q - shearCoord slope P) := by
  simp only [shearCoord, segPoint]
  ring

/-- A small enough positive number times a given one is less than a given positive one. -/
theorem eventually_mul_lt (K : ℝ) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ * K < L :=
  nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt
    continuousAt_const (by simpa using hL))

variable (D : PD) (path : D.Dart → List (ℝ × ℝ))

/-- The shear puts only a middle itself over that middle. -/
def IsGenericSlope (slope : ℝ) : Prop :=
  ∀ (c : D.Crossing) (d : D.Dart), ∀ k ≤ routeLen D path d,
    shearCoord slope (routePoint D path d k) = shearCoord slope (D.centre path c) →
      routePoint D path d k = D.centre path c

variable {D} {path}

/-- A point of a path equal to a middle is one of its ends. -/
theorem routePoint_eq_centre (h : D.IsPicture path []) {d : D.Dart} {c : D.Crossing} {k : ℕ}
    (hk : k ≤ routeLen D path d) (he : routePoint D path d k = D.centre path c) :
    k = 0 ∧ d.1 = c ∨ k = routeLen D path d ∧ (D.edge d).1 = c := by
  have hinj : ∀ a b : D.Crossing, D.centre path a = D.centre path b → a = b := fun a b e => by
    by_contra hne
    exact Set.disjoint_left.1 (h.boxes a b hne) ⟨(0, 0), by norm_num, PD.frame_zero a⟩
      ⟨(0, 0), by norm_num, (PD.frame_zero b).trans e.symm⟩
  rcases k with _ | r
  · exact Or.inl ⟨rfl, hinj _ _ he⟩
  by_cases hr : r < (path d).length
  · rw [Nat.cast_succ, routePoint_succ _ hr] at he
    exact absurd he.symm (centre_ne_getElem h c d hr)
  · have e : r + 1 = routeLen D path d := by
      simp only [routeLen] at hk ⊢
      omega
    rw [e, routePoint_last] at he
    exact Or.inr ⟨e, hinj _ _ he⟩

/-- For small `ρ` the crossing `c` has a strip of width `20 * ρ` in the sheared picture with the
standard coordinates. -/
theorem eventually_exists_chart (h : D.IsPicture path []) {slope : ℝ}
    (hgen : IsGenericSlope D path slope) (c : D.Crossing) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ (e : ℤˣ) (n : ℕ) (place : ℂ ≃ₜ ℂ) (q : ℝ × ℝ),
      (0 < q.1 ∧ 0 < q.2 ∧ 10 * q.1 < 1 ∧ 10 * q.2 < 1) ∧
      (∀ z, along e z ≤ 20 →
        place z = toPlane (D.frame path c (q.1 * z.re, q.2 * z.im))) ∧
      (∀ z, |shearCoord slope (toPlane.symm (place z)) - shearCoord slope (D.centre path c)| =
        ρ * |across e z|) ∧
      (∀ j : Fin n, ∃ d u κ, κ ≠ 0 ∧ ∀ t ∈ Icc (-10 : ℝ) 10,
        u + κ * t ∈ Ioo 0 (routeLen D path d : ℝ) ∧
          place (linePoint e (.level j) t) = toPlane (routePath D path d (u + κ * t))) ∧
      place ⁻¹' (⋃ d, (fun τ => toPlane (routePath D path d τ)) '' Icc 0 (routeLen D path d : ℝ)) ∩
        strip e n ⊆ drawn e n 10 := by
  classical
  set C := D.centre path c with hC
  set U := (path (c, D.overIndex c + 2)).headI - C
  set W := (path (c, D.overIndex c + 3)).headI - C
  have hframe : ∀ v, D.frame path c v = C + (v.1 • U + v.2 • W) := fun v => rfl
  set a := shearCoord slope U
  set b := shearCoord slope W
  have hne : ∀ i : ZMod 4,
      shearCoord slope ((path (c, D.overIndex c + i)).headI - C) ≠ 0 := fun i e => by
    have h3 := h.three_le (c, D.overIndex c + i)
    have := hgen c (c, D.overIndex c + i) 1 (by simp [routeLen]) (by
      rw [Nat.cast_one, routePoint_one h]
      simp only [shearCoord, Prod.fst_sub, Prod.snd_sub] at e ⊢
      linarith)
    rcases routePoint_eq_centre h (by simp [routeLen]) this with ⟨e', -⟩ | ⟨e', -⟩
    · exact one_ne_zero e'
    · simp only [routeLen] at e'
      omega
  have ha : a ≠ 0 := hne 2
  have hb : b ≠ 0 := hne 3
  obtain ⟨s, hs, has⟩ : ∃ s : ℝ, s * s = 1 ∧ a / |a| = s := by
    rcases ha.lt_or_gt with e | e
    · exact ⟨-1, by norm_num, by rw [abs_of_neg e, div_neg, div_self ha]⟩
    · exact ⟨1, by norm_num, by rw [abs_of_pos e, div_self ha]⟩
  obtain ⟨e, hbs⟩ : ∃ e : ℤˣ, b / |b| = s * ((e : ℤ) : ℝ) := by
    have hb' : b / |b| = 1 ∨ b / |b| = -1 := by
      rcases hb.lt_or_gt with e' | e'
      · exact Or.inr (by rw [abs_of_neg e', div_neg, div_self hb])
      · exact Or.inl (by rw [abs_of_pos e', div_self hb])
    rcases hb' with e' | e' <;> rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> rw [e']
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩, ⟨-1, by simp⟩, ⟨1, by simp⟩]
  set ε : ℝ := ((e : ℤ) : ℝ)
  set A : ℝ × ℝ := (-(1 / (2 * |a|))) • U + (ε / (2 * |b|)) • W with hA
  set B : ℝ × ℝ := (1 / (2 * |a|)) • U + (ε / (2 * |b|)) • W with hB
  have hlin : ∀ x y : ℝ, shearCoord slope (x • U + y • W) = x * a + y * b := fun x y => by
    simp only [a, b, shearCoord, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hA1 : A.1 + slope * A.2 = 0 := by
    show shearCoord slope A = 0
    rw [hA, hlin]
    calc -(1 / (2 * |a|)) * a + ε / (2 * |b|) * b = -(a / |a|) / 2 + ε * (b / |b|) / 2 := by ring
      _ = 0 := by rw [has, hbs, mul_left_comm, unit_mul_self]; ring
  have hB1 : B.1 + slope * B.2 = s := by
    show shearCoord slope B = s
    rw [hB, hlin]
    calc 1 / (2 * |a|) * a + ε / (2 * |b|) * b = a / |a| / 2 + ε * (b / |b|) / 2 := by ring
      _ = s := by rw [has, hbs, mul_left_comm, unit_mul_self]; ring
  have hA2 : A.2 ≠ 0 := fun h0 => by
    have h1 : A = 0 := Prod.ext (by simpa [h0] using hA1) h0
    have := h.frame_injective c (a₁ := (-(1 / (2 * |a|)), ε / (2 * |b|))) (a₂ := (0, 0))
      (by rw [hframe, hframe]; dsimp only; rw [← hA, h1]; simp)
    exact (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (abs_ne_zero.2 ha)))
      (neg_eq_zero.1 (congrArg Prod.fst this))
  -- the coordinates of the sheared picture about the crossing
  set co₁ : ℝ × ℝ → ℝ := fun p => s * (shearCoord slope p - shearCoord slope C)
  set co₂ : ℝ × ℝ → ℝ := fun p => ((p - C).2 - co₁ p * B.2) / A.2
  have hco : ∀ x y : ℝ, co₁ (C + (x • B + y • A)) = x ∧ co₂ (C + (x • B + y • A)) = y := by
    intro x y
    have e1 : co₁ (C + (x • B + y • A)) = x := by
      calc s * (shearCoord slope (C + (x • B + y • A)) - shearCoord slope C)
          = s * (x * (B.1 + slope * B.2) + y * (A.1 + slope * A.2)) := by
            simp only [shearCoord, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
        _ = x := by rw [hA1, hB1, mul_zero, add_zero, mul_left_comm, hs, mul_one]
    refine ⟨e1, ?_⟩
    simp only [co₂, e1, add_sub_cancel_left, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
  have hinv : ∀ p, C + (co₁ p • B + co₂ p • A) = p := by
    intro p
    have e2 : C.2 + (co₁ p * B.2 + co₂ p * A.2) = p.2 := by
      simp only [co₂, Prod.snd_sub]
      field_simp
      ring
    refine Prod.ext ?_ e2
    have e1 : s * co₁ p = shearCoord slope p - shearCoord slope C := by
      simp only [co₁, ← mul_assoc, hs, one_mul]
    simp only [shearCoord] at e1
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination co₁ p * hB1 + co₂ p * hA1 + e1 - slope * e2
  have hcoseg : ∀ P Q σ, co₁ (segPoint P Q σ) = co₁ P + σ * (co₁ Q - co₁ P) ∧
      co₂ (segPoint P Q σ) = co₂ P + σ * (co₂ Q - co₂ P) := by
    intro P Q σ
    have e1 : co₁ (segPoint P Q σ) = co₁ P + σ * (co₁ Q - co₁ P) := by
      simp only [co₁, shearCoord_segPoint]
      ring
    refine ⟨e1, ?_⟩
    simp only [co₂, Prod.snd_sub]
    rw [e1, show (segPoint P Q σ).2 = P.2 + σ * (Q.2 - P.2) from rfl]
    field_simp
    ring
  have hcoC : co₁ C = 0 ∧ co₂ C = 0 := by simp [co₁, co₂]
  -- the steps right across the line above and below the crossing
  let lft : (Σ d : D.Dart, Fin (routeLen D path d)) → ℝ × ℝ :=
    fun g => routePoint D path g.1 (g.2 : ℕ)
  let rgt : (Σ d : D.Dart, Fin (routeLen D path d)) → ℝ × ℝ :=
    fun g => routePoint D path g.1 ((g.2 : ℕ) + 1)
  let G := {g : Σ d : D.Dart, Fin (routeLen D path d) // co₁ (lft g) * co₁ (rgt g) < 0}
  let den : G → ℝ := fun g => co₁ (rgt g.1) - co₁ (lft g.1)
  have hden : ∀ g : G, den g ≠ 0 := fun g e' => by
    have := g.2
    rw [show co₁ (rgt g.1) = co₁ (lft g.1) from sub_eq_zero.1 e'] at this
    exact absurd this (not_lt.2 (mul_self_nonneg _))
  let σ₀ : G → ℝ := fun g => -co₁ (lft g.1) / den g
  let m : G → ℝ := fun g => (co₂ (rgt g.1) - co₂ (lft g.1)) / den g
  let H : G → ℝ := fun g => co₂ (lft g.1) + σ₀ g * (co₂ (rgt g.1) - co₂ (lft g.1))
  have hσ₀ : ∀ g : G, σ₀ g ∈ Ioo (0 : ℝ) 1 := by
    intro g
    rcases mul_neg_iff.1 g.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨div_pos_of_neg_of_neg (by linarith) (by simp only [den]; linarith),
        (div_lt_one_of_neg (by simp only [den]; linarith)).2 (by simp only [den]; linarith)⟩
    · exact ⟨div_pos (by linarith) (by simp only [den]; linarith),
        (div_lt_one (by simp only [den]; linarith)).2 (by simp only [den]; linarith)⟩
  have hsegG : ∀ (g : G) (σ : ℝ), σ ∈ Icc (0 : ℝ) 1 →
      routePath D path g.1.1 ((g.1.2 : ℕ) + σ) = segPoint (lft g.1) (rgt g.1) σ :=
    fun g σ hσ => routePath_add _ _ hσ
  have hcoG : ∀ g : G, co₁ (segPoint (lft g.1) (rgt g.1) (σ₀ g)) = 0 ∧
      co₂ (segPoint (lft g.1) (rgt g.1) (σ₀ g)) = H g := fun g => by
    refine ⟨?_, (hcoseg _ _ _).2⟩
    rw [(hcoseg _ _ _).1]
    change co₁ (lft g.1) + -co₁ (lft g.1) / den g * den g = 0
    rw [div_mul_cancel₀ _ (hden g), add_neg_cancel]
  have hH0 : ∀ g : G, H g ≠ 0 := by
    intro g h0
    have e1 : routePath D path g.1.1 ((g.1.2 : ℕ) + σ₀ g) =
        routePath D path (c, 0) ((0 : ℕ) + (0 : ℝ)) := by
      rw [hsegG g _ (Ioo_subset_Icc_self (hσ₀ g)),
        routePath_add _ _ ⟨le_rfl, zero_le_one⟩]
      rw [← hinv (segPoint (lft g.1) (rgt g.1) (σ₀ g)), (hcoG g).1, (hcoG g).2, h0]
      simp [routePoint_zero, segPoint, hC]
    rcases segment_eq h g.1.2.2 (by simp [routeLen]) (hσ₀ g) ⟨le_rfl, zero_le_one⟩ e1 with
      ⟨-, -, e2⟩ | ⟨-, -, e2⟩ <;> linarith [(hσ₀ g).1, (hσ₀ g).2]
  have hsame : ∀ g g' : G, H g = H g' → m g = m g' := by
    intro g g' hHH
    have e1 : routePath D path g.1.1 ((g.1.2 : ℕ) + σ₀ g) =
        routePath D path g'.1.1 ((g'.1.2 : ℕ) + σ₀ g') := by
      rw [hsegG g _ (Ioo_subset_Icc_self (hσ₀ g)), hsegG g' _ (Ioo_subset_Icc_self (hσ₀ g')),
        ← hinv (segPoint (lft g.1) (rgt g.1) (σ₀ g)),
        ← hinv (segPoint (lft g'.1) (rgt g'.1) (σ₀ g')), (hcoG g).1, (hcoG g).2, (hcoG g').1,
        (hcoG g').2, hHH]
    rcases segment_eq h g.1.2.2 g'.1.2.2 (hσ₀ g) (Ioo_subset_Icc_self (hσ₀ g')) e1 with
      ⟨hd, hi, -⟩ | ⟨hd, hi, -⟩
    · have el : lft g'.1 = lft g.1 := by simp only [lft, hd, hi]
      have er : rgt g'.1 = rgt g.1 := by simp only [rgt, hd, hi]
      simp only [m, den, el, er]
    · have el : lft g'.1 = rgt g.1 := by
        simp only [lft, rgt, hd, routePoint_edge h g.1.1
          (show (g'.1.2 : ℕ) ≤ routeLen D path g.1.1 by omega)]
        congr 1
        omega
      have er : rgt g'.1 = lft g.1 := by
        simp only [lft, rgt, hd]
        rw [show ((g'.1.2 : ℕ) : ℤ) + 1 = (((g'.1.2 : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl,
          routePoint_edge h g.1.1
            (show (g'.1.2 : ℕ) + 1 ≤ routeLen D path g.1.1 by omega)]
        congr 1
        omega
      simp only [m, den, el, er, ← neg_sub (co₁ (rgt g.1)) (co₁ (lft g.1)),
        ← neg_sub (co₂ (rgt g.1)) (co₂ (lft g.1)), neg_div_neg_eq]
  -- the levels
  set Hs : Finset ℝ := (Finset.univ.image H).filter (0 < ·) with hHs
  set n := Hs.card
  have hlev : ∀ j : Fin n, ∃ g : G, H g = Hs.orderEmbOfFin rfl j ∧ 0 < H g := by
    intro j
    have hj : Hs.orderEmbOfFin rfl j ∈ (Finset.univ.image H).filter (0 < ·) :=
      hHs ▸ Finset.orderEmbOfFin_mem Hs rfl j
    rw [Finset.mem_filter, Finset.mem_image] at hj
    obtain ⟨⟨g, -, hg⟩, hpos⟩ := hj
    exact ⟨g, hg, hg.symm ▸ hpos⟩
  choose lev hlev₁ hlev₂ using hlev
  have hfar : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p : Σ d : D.Dart, Fin (routeLen D path d + 1),
      routePoint D path p.1 (p.2 : ℕ) = C ∨ 10 * ρ < |co₁ (routePoint D path p.1 (p.2 : ℕ))| :=
    eventually_all.2 fun p => by
      by_cases hp : routePoint D path p.1 (p.2 : ℕ) = C
      · exact Eventually.of_forall fun _ => Or.inl hp
      refine (eventually_mul_lt 10 (abs_pos.2 ?_)).mono fun ρ hρ => Or.inr (by linarith)
      exact mul_ne_zero (left_ne_zero_of_mul_eq_one hs) (sub_ne_zero.2 fun e' =>
        hp (hgen c p.1 p.2 (by omega) e'))
  have hside : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ g : G,
      (0 < H g → ρ * (30 + 10 * |m g|) < H g) ∧
      (H g < 0 → ρ * (30 + n + 10 * |m g|) < -H g) ∧
      ∀ g' : G, H g < H g' → ρ * (10 * |m g| + 10 * |m g'|) < H g' - H g :=
    eventually_all.2 fun g => by
      refine eventually_and.2 ⟨?_, eventually_and.2 ⟨?_, eventually_all.2 fun g' => ?_⟩⟩
      · by_cases hg : 0 < H g
        · exact (eventually_mul_lt _ hg).mono fun ρ hρ _ => hρ
        · exact Eventually.of_forall fun _ h' => absurd h' hg
      · by_cases hg : H g < 0
        · exact (eventually_mul_lt _ (neg_pos.2 hg)).mono fun ρ hρ _ => hρ
        · exact Eventually.of_forall fun _ h' => absurd h' hg
      · by_cases hg : H g < H g'
        · exact (eventually_mul_lt _ (sub_pos.2 hg)).mono fun ρ hρ _ => hρ
        · exact Eventually.of_forall fun _ h' => absurd h' hg
  filter_upwards [self_mem_nhdsWithin, hfar, hside, eventually_mul_lt 10 (abs_pos.2 ha),
    eventually_mul_lt 10 (abs_pos.2 hb)] with ρ hρ hfar hside hρa hρb
  replace hρ : 0 < ρ := hρ
  have hbound : ∀ g : G, ∀ t ∈ Icc (-10 : ℝ) 10, |ρ * (m g * t)| ≤ ρ * (10 * |m g|) := by
    intro g t ht
    rw [abs_mul, abs_mul, abs_of_pos hρ, mul_comm 10]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_le.2 ht) (abs_nonneg _))
      hρ.le
  let hgt : Fin n → ℝ → ℝ := fun j t => H (lev j) / ρ + m (lev j) * t
  have hscale : ∀ (g : G) (t : ℝ), ρ * (H g / ρ + m g * t) = H g + ρ * (m g * t) := fun g t => by
    rw [mul_add, mul_div_cancel₀ _ hρ.ne']
  obtain ⟨Φ, hfst, hid, hmono, hlevel⟩ := exists_fibreStretch hgt (fun j => by fun_prop)
    (fun t ht j => lt_of_mul_lt_mul_left (by
      rw [hscale]
      linarith [(hside (lev j)).1 (hlev₂ j), (abs_le.1 (hbound (lev j) t ht)).1]) hρ.le)
    (fun t ht i j hij => lt_of_mul_lt_mul_left (by
      change ρ * (H (lev i) / ρ + m (lev i) * t) < ρ * (H (lev j) / ρ + m (lev j) * t)
      rw [hscale, hscale]
      have hlt : H (lev i) < H (lev j) := by
        rw [hlev₁, hlev₁]
        exact (Hs.orderEmbOfFin rfl).strictMono hij
      linarith [(hside (lev i)).2.2 (lev j) hlt, (abs_le.1 (hbound (lev i) t ht)).2,
        (abs_le.1 (hbound (lev j) t ht)).1]) hρ.le)
  let T₁ : ℂ ≃ₜ ℝ × ℝ :=
    { toFun := fun z => (across e z, along e z)
      invFun := fun p => point e p.1 p.2
      left_inv := fun z => point_across_along e z
      right_inv := fun p => by simp
      continuous_toFun := by unfold across along; fun_prop
      continuous_invFun := by
        unfold point
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (f := fun p : ℝ × ℝ => ((p.1 - p.2) / 2, ε * ((p.1 + p.2) / 2))) (by fun_prop) }
  let T₂ : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p => C + ((ρ * p.1) • B + (ρ * p.2) • A)
      invFun := fun p => (co₁ p / ρ, co₂ p / ρ)
      left_inv := fun p => by
        simp only [(hco _ _).1, (hco _ _).2, mul_div_cancel_left₀ _ hρ.ne']
      right_inv := fun p => by
        simp only [mul_div_cancel₀ _ hρ.ne', hinv]
      continuous_toFun := by fun_prop
      continuous_invFun := by
        simp only [co₂, co₁, shearCoord]
        fun_prop }
  let place : ℂ ≃ₜ ℂ := ((T₁.trans Φ).trans T₂).trans toPlane
  have hplace : ∀ z, toPlane.symm (place z) =
      C + ((ρ * across e z) • B + (ρ * (Φ (across e z, along e z)).2) • A) := fun z => by
    change toPlane.symm (toPlane (C + ((ρ * (Φ (across e z, along e z)).1) • B + _))) = _
    rw [toPlane.symm_apply_apply, hfst]
    rfl
  have hnear : ∀ x y : ℝ, C + ((ρ * x) • B + (ρ * y) • A) =
      D.frame path c (ρ / |a| * (point e x y).re, ρ / |b| * (point e x y).im) := by
    intro x y
    rw [hframe, hA, hB]
    refine Prod.ext ?_ ?_ <;>
      simp only [point, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring
  have habs : |s| = 1 := by rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> simp
  -- a point of a step across the strip
  have hstep : ∀ (g : G) (t : ℝ), |t| ≤ 10 → -co₁ (lft g.1) / den g + ρ / den g * t ∈ Ioo 0 1 ∧
      segPoint (lft g.1) (rgt g.1) (-co₁ (lft g.1) / den g + ρ / den g * t) =
        C + ((ρ * t) • B + (ρ * (H g / ρ + m g * t)) • A) := by
    intro g t ht
    obtain ⟨⟨d, i⟩, hg⟩ := g
    have hl := (hfar ⟨d, i.castSucc⟩).resolve_left fun e' => by
      simp only [lft] at hg
      rw [show ((i.castSucc : Fin (routeLen D path d + 1)) : ℕ) = (i : ℕ) from rfl] at e'
      rw [e', hcoC.1] at hg
      simp at hg
    have hr := (hfar ⟨d, i.succ⟩).resolve_left fun e' => by
      simp only [rgt] at hg
      rw [show ((i.succ : Fin (routeLen D path d + 1)) : ℕ) = (i : ℕ) + 1 from rfl,
        Nat.cast_succ] at e'
      rw [e', hcoC.1] at hg
      simp at hg
    simp only [Fin.val_succ, Nat.cast_succ, Fin.val_castSucc] at hl hr
    change 10 * ρ < |co₁ (lft ⟨d, i⟩)| at hl
    change 10 * ρ < |co₁ (rgt ⟨d, i⟩)| at hr
    have ht' : |ρ * t| ≤ 10 * ρ := by
      rw [abs_mul, abs_of_pos hρ, mul_comm 10]
      exact mul_le_mul_of_nonneg_left ht hρ.le
    obtain ⟨t1, t2⟩ := abs_le.1 ht'
    refine ⟨?_, ?_⟩
    · rw [div_mul_eq_mul_div, ← add_div, mem_Ioo]
      simp only [den]
      rcases mul_neg_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1] at hl
        rw [abs_of_neg h2] at hr
        exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
          (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
      · rw [abs_of_neg h1] at hl
        rw [abs_of_pos h2] at hr
        exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    · rw [hscale]
      conv_lhs => rw [← hinv (segPoint _ _ _)]
      rw [(hcoseg _ _ _).1, (hcoseg _ _ _).2]
      have hd0 := hden ⟨⟨d, i⟩, hg⟩
      congr 3
      · change _ + _ * den ⟨⟨d, i⟩, hg⟩ = _
        field_simp
        ring
      · simp only [H, m, σ₀]
        ring
  refine ⟨e, n, place, (ρ / |a|, ρ / |b|), ⟨div_pos hρ (abs_pos.2 ha), div_pos hρ (abs_pos.2 hb),
    by rw [← mul_div_assoc, div_lt_one (abs_pos.2 ha)]; linarith,
    by rw [← mul_div_assoc, div_lt_one (abs_pos.2 hb)]; linarith⟩, fun z hz => ?_, fun z => ?_,
    fun j => ?_, ?_⟩
  · rw [← toPlane.apply_symm_apply (place z), hplace,
      hid _ (show along e z ≤ 30 by linarith), hnear, point_across_along]
  · have h1 : s * (shearCoord slope (toPlane.symm (place z)) - shearCoord slope C) = ρ * across e z := by
      rw [hplace]
      exact (hco _ _).1
    rw [← abs_of_pos hρ, ← abs_mul, ← h1, abs_mul, habs, one_mul]
  · refine ⟨(lev j).1.1, ((lev j).1.2 : ℕ) + -co₁ (lft (lev j).1) / den (lev j),
      ρ / den (lev j), div_ne_zero hρ.ne' (hden _), fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hstep (lev j) t (abs_le.2 ht)
    rw [add_assoc]
    have hlt : ((lev j).1.2 : ℕ) + (1 : ℝ) ≤ routeLen D path (lev j).1.1 := by
      exact_mod_cast (lev j).1.2.2
    refine ⟨⟨by linarith [h1.1, ((lev j).1.2 : ℕ).cast_nonneg (α := ℝ)], by linarith [h1.2]⟩, ?_⟩
    rw [← toPlane.apply_symm_apply (place _), hplace, hsegG _ _ (Ioo_subset_Icc_self h1), h2]
    simp only [linePoint, across_point, along_point, level, hlevel t ht j, hgt]
  · rintro z ⟨hz, hz1, hz2⟩
    obtain ⟨d, τ, hτ, hp⟩ := mem_iUnion.1 hz |>.imp fun d hd => by exact hd
    replace hp : toPlane.symm (place z) = routePath D path d τ := by
      rw [← hp, toPlane.symm_apply_apply]
    rw [hplace] at hp
    set t := across e z with ht
    set φ := (Φ (t, along e z)).2 with hφ
    have htI : t ∈ Icc (-10 : ℝ) 10 := abs_le.1 hz1
    have hlow : -(30 + (n : ℝ)) ≤ φ := by
      have h30 : -(30 + (n : ℝ)) ≤ 30 := by linarith [n.cast_nonneg (α := ℝ)]
      calc -(30 + (n : ℝ)) = (Φ (t, -(30 + (n : ℝ)))).2 := by rw [hid (t, _) h30]
        _ ≤ φ := (hmono t).monotone hz2
    have hflat : ∀ r, φ = r → r ≤ 30 → z = point e t r := by
      intro r hr hr30
      have : along e z = r := (hmono t).injective (by
        change φ = (Φ (t, r)).2
        rw [hid (t, r) hr30, hr])
      rw [← this, ht, point_across_along]
    -- on a diagonal of the crossing
    have first : ∀ (k : ZMod 4) (σ : ℝ), σ ∈ Icc (0 : ℝ) 1 →
        routePath D path (c, k) σ = C + ((ρ * t) • B + (ρ * φ) • A) → z ∈ drawn e n 10 := by
      intro k σ hσ he
      rw [routePath_first h c k hσ, hnear] at he
      have hv := h.frame_injective c he
      have e1 := congrArg Prod.fst hv
      have e2 := congrArg Prod.snd hv
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
      set w := point e t φ with hw
      have hρa' : ρ / |a| ≠ 0 := (div_pos hρ (abs_pos.2 ha)).ne'
      have hρb' : ρ / |b| ≠ 0 := (div_pos hρ (abs_pos.2 hb)).ne'
      have h0 : w.re = 0 ∨ w.im = 0 := by
        rcases PD.zmod_four (k - D.overIndex c) with e' | e' | e' | e' <;> rw [e'] at e1 e2
        · exact Or.inr (by simpa [PD.cornerCoord, hρb'] using e2.symm)
        · exact Or.inl (by simpa [PD.cornerCoord, show (1 : ZMod 4) ≠ 0 by decide, hρa']
            using e1.symm)
        · exact Or.inr (by simpa [PD.cornerCoord, show (2 : ZMod 4) ≠ 0 by decide,
            show (2 : ZMod 4) ≠ 1 by decide, hρb'] using e2.symm)
        · exact Or.inl (by simpa [PD.cornerCoord, show (3 : ZMod 4) ≠ 0 by decide,
            show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide, hρa'] using e1.symm)
      have hε : |ε| = 1 := by
        rcases mul_self_eq_one_iff.1 (unit_mul_self e) with h' | h' <;> simp [ε, h']
      have hc1 : across e w = t := across_point e t φ
      have hc2 : along e w = φ := along_point e t φ
      have hzw : |φ| ≤ 10 := by
        have hφt : φ = t ∨ φ = -t := by
          rw [← hc1, ← hc2]
          simp only [across, along]
          rcases h0 with h0 | h0 <;> rw [h0]
          · exact Or.inl (by ring)
          · exact Or.inr (by ring)
        rcases hφt with e' | e' <;> rw [e', abs_le] <;> constructor <;>
          linarith [htI.1, htI.2]
      rw [hflat φ rfl (by linarith [(abs_le.1 hzw).2]), ← hw]
      rw [← hc1] at htI
      simp only [across] at htI
      rcases h0 with h0 | h0
      · refine ⟨.axis true, w.im, ?_, Complex.ext h0.symm rfl⟩
        rw [h0, zero_add] at htI
        have := abs_le.2 htI
        rwa [abs_mul, hε, one_mul] at this
      · refine ⟨.axis false, w.re, ?_, Complex.ext rfl h0.symm⟩
        rw [h0, mul_zero, add_zero] at htI
        exact abs_le.2 htI
    obtain ⟨i, σ, hi, hσ, rfl⟩ := exists_index hτ
    by_cases hl : routePoint D path d i = C
    · rcases routePoint_eq_centre h hi.le hl with ⟨rfl, hd⟩ | ⟨e', -⟩
      · obtain ⟨c', k⟩ := d
        obtain rfl : c' = c := hd
        exact first k σ hσ (by simpa using hp.symm)
      · omega
    by_cases hr : routePoint D path d ((i : ℤ) + 1) = C
    · rw [← Nat.cast_succ] at hr
      rcases routePoint_eq_centre h hi hr with ⟨e', -⟩ | ⟨e', hd⟩
      · omega
      · set d' := D.edge d with hd'
        obtain ⟨c', k⟩ := d'
        obtain rfl : c' = c := hd
        refine first k (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ ?_
        rw [hp, hd', routePath_edge h d ⟨by linarith [hσ.2], by
          rw [← e']; push_cast; linarith [hσ.1, (i : ℕ).cast_nonneg (α := ℝ)]⟩, ← e']
        congr 1
        push_cast
        ring
    have hl' : 10 * ρ < |co₁ (routePoint D path d i)| :=
      (hfar ⟨d, ⟨i, by omega⟩⟩).resolve_left hl
    have hr' : 10 * ρ < |co₁ (routePoint D path d ((i : ℤ) + 1))| := by
      have := (hfar ⟨d, ⟨i + 1, by omega⟩⟩).resolve_left (by push_cast; exact hr)
      push_cast at this
      exact this
    rw [routePath_add _ _ hσ] at hp
    have e1 := congrArg co₁ hp
    have e2 := congrArg co₂ hp
    rw [(hco _ _).1, (hcoseg _ _ _).1] at e1
    rw [(hco _ _).2, (hcoseg _ _ _).2] at e2
    have ht' : |ρ * t| ≤ 10 * ρ := by
      rw [abs_mul, abs_of_pos hρ, mul_comm 10]
      exact mul_le_mul_of_nonneg_left hz1 hρ.le
    have hG : co₁ (lft ⟨d, i, hi⟩) * co₁ (rgt ⟨d, i, hi⟩) < 0 := by
      change co₁ (routePoint D path d i) * co₁ (routePoint D path d ((i : ℤ) + 1)) < 0
      obtain ⟨u, v⟩ := abs_le.1 ht'
      set P := co₁ (routePoint D path d i)
      set Q := co₁ (routePoint D path d ((i : ℤ) + 1))
      rcases lt_abs.1 hl' with hl' | hl' <;> rcases lt_abs.1 hr' with hr' | hr'
      · exfalso
        nlinarith [mul_le_mul_of_nonneg_left hr'.le hσ.1,
          mul_le_mul_of_nonneg_left hl'.le (sub_nonneg.2 hσ.2)]
      · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
      · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      · exfalso
        nlinarith [mul_le_mul_of_nonneg_left hr'.le hσ.1,
          mul_le_mul_of_nonneg_left hl'.le (sub_nonneg.2 hσ.2)]
    set g : G := ⟨⟨d, i, hi⟩, hG⟩
    have hφg : φ = H g / ρ + m g * t := by
      have hd0 := hden g
      have hσe : σ = -co₁ (lft g.1) / den g + ρ / den g * t := by
        rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hd0]
        change ρ * t = co₁ (lft g.1) + σ * den g at e1
        linarith
      refine mul_left_cancel₀ hρ.ne' ?_
      rw [hscale, e2]
      change co₂ (lft g.1) + σ * (co₂ (rgt g.1) - co₂ (lft g.1)) = _
      rw [hσe]
      simp only [H, m, σ₀]
      ring
    rcases lt_or_gt_of_ne (hH0 g) with hneg | hpos
    · exfalso
      have h1 := (hside g).2.1 hneg
      have h2 := (abs_le.1 (hbound g t htI)).2
      have h3 : ρ * φ < ρ * (-(30 + (n : ℝ))) := by
        rw [hφg, hscale]
        linarith
      exact absurd (lt_of_mul_lt_mul_left h3 hρ.le) (not_lt.2 hlow)
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, Hs.orderEmbOfFin rfl j = H g := by
        have hmem : H g ∈ (Hs : Set ℝ) := by
          rw [hHs]
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨g, Finset.mem_univ _, rfl⟩, hpos⟩
        rwa [← Finset.range_orderEmbOfFin Hs rfl] at hmem
      refine ⟨.level j, t, hz1, ?_⟩
      have : along e z = level j := (hmono t).injective (by
        change φ = (Φ (t, level j)).2
        rw [show level j = 40 + 10 * ((j : ℕ) : ℝ) from rfl, hlevel t htI j, hφg]
        simp only [hgt, hlev₁ j ▸ hj, hsame _ _ ((hlev₁ j).trans hj)])
      change point e t (level j) = z
      rw [← this, ht, point_across_along]

end FloerAnalysis.BDC

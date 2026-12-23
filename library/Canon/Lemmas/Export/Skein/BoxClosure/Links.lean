/-
The closures of the diagrams on two strands, as framed links.
-/
import Canon.Lemmas.Export.Skein.BoxClosure.Arcs
import Canon.TemperleyLieb.Diagram

/-!
# The closures of the diagrams on two strands

There are two diagrams from two points to two points: the vertical strands, and the cup under the
cap.  Their closures are framed links in space, with bands of any small width.

## Main definitions

* `Export.BoxClosure.link`: the closure of a diagram.

## Main results

* `Export.BoxClosure.exists_arcs`: in the box the closure draws its diagram.
* `Export.BoxClosure.bands_diff_eq`: outside the compact box the closures coincide.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Export.BoxClosure

open TemperleyLiebB (Diagram)

/-- The two diagrams on two strands. -/
theorem diagram_two (D : Diagram 2 2) :
    D.1 = Sum.swap ∨ D.1 = Sum.map Fin.rev Fin.rev := by
  revert D
  decide

/-- The bands of the closure of a diagram. -/
def bands (ε : ℝ) (D : Diagram 2 2) : Σ k, Fin k → ℝ × ℝ → Space :=
  if D.1 = Sum.swap then ⟨2, strands ε⟩ else ⟨1, turn ε⟩

theorem bands_eq (ε : ℝ) (D : Diagram 2 2) :
    D.1 = Sum.swap ∧ bands ε D = ⟨2, strands ε⟩ ∨
      D.1 = Sum.map Fin.rev Fin.rev ∧ bands ε D = ⟨1, turn ε⟩ := by
  rcases diagram_two D with h | h
  · exact Or.inl ⟨h, if_pos h⟩
  · refine Or.inr ⟨h, if_neg fun h' => ?_⟩
    have := congrFun (h.symm.trans h') (.inl 0)
    simp at this

variable {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)

include hε hε1 in
theorem isBandFamily_bands (D : Diagram 2 2) : Skein.IsBandFamily (𝓡 3) (bands ε D).2 := by
  rcases bands_eq ε D with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact isBandFamily_strands hε hε1
  · exact isBandFamily_turn hε hε1

/-- The closure of a diagram on two strands, with bands of half-width `ε`. -/
def link (D : Diagram 2 2) : Skein.FramedLink (𝓡 3) Space where
  carrier := Skein.bandSet (bands ε D).2
  exists_bands := ⟨_, _, isBandFamily_bands hε hε1 D, rfl⟩

include hε hε1 in
/-- The closures are flat in the box, with the same side up. -/
theorem bands_flat (D : Diagram 2 2) (i : Fin (bands ε D).1) (s t : ℝ) (ht : |t| < 1)
    (h : (bands ε D).2 i (s, t) ∈ range box) :
    ∃ g : ℝ × ℝ → ℝ × ℝ, (∀ᶠ p in 𝓝 (s, t), (bands ε D).2 i p = box !₂[(g p).1, (g p).2, 0]) ∧
      0 < (fderiv ℝ g (s, t)).det := by
  revert i
  rcases bands_eq ε D with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> intro i hi
  · exact exists_flat (contDiff_strandLog ε i) (jacobian_strandLog hε i _) hi
  · exact exists_flat (contDiff_turnLog ε) (jacobian_turnLog hε hε1 ht.le) hi

/-- In the box the closure of a diagram is drawn by arcs that join each end to its partner,
continued by the half-lines. -/
theorem exists_arcs (ε : ℝ) (D : Diagram 2 2) :
    ∃ γ : Fin 2 ⊕ Fin 2 → ℝ → ℝ × ℝ,
      ((∀ p, ContinuousOn (γ p) (Icc 0 1) ∧ InjOn (γ p) (Icc 0 1) ∧ γ p 0 = rowEnd p ∧
          γ p 1 = rowEnd (D.1 p) ∧ MapsTo (γ p) (Ioo 0 1) (Ioo (-1) 1 ×ˢ Ioo (-1) 1)) ∧
        (∀ p, γ (D.1 p) '' Icc 0 1 = γ p '' Icc 0 1) ∧
        ∀ p q, q ≠ p → q ≠ D.1 p → Disjoint (γ p '' Icc 0 1) (γ q '' Icc 0 1)) ∧
      {q | ∃ i s, (bands ε D).2 i (s, 0) = q} ∩ range box =
        (fun w : ℝ × ℝ => box !₂[w.1, w.2, 0]) '' ((⋃ p, γ p '' Icc 0 1) ∪ halfLines) := by
  rcases bands_eq ε D with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
  · refine ⟨strandArc, ⟨strandArc_spec, ?_, fun p q => disjoint_strandArc⟩, ?_⟩
    · rintro (p | p)
      · exact (image_strandArc p).2.trans (image_strandArc p).1.symm
      · exact (image_strandArc p).1.trans (image_strandArc p).2.symm
    · rw [iUnion_strandArc]
      exact strands_inter_range ε
  · refine ⟨turnArc, ⟨turnArc_spec, ?_, fun p q => disjoint_turnArc⟩, ?_⟩
    · rintro (p | p)
      · exact (image_turnArc p.rev).1.trans (image_turnArc p).1.symm
      · exact (image_turnArc p.rev).2.trans (image_turnArc p).2.symm
    · rw [iUnion_turnArc]
      exact turn_inter_range ε

include hε hε1 in
/-- Outside the compact box the closures have the same centre lines and the same bands. -/
theorem bands_diff_eq (D D' : Diagram 2 2) {A : Set ℝ} (hA : ∀ t ∈ A, |t| ≤ 1)
    (hA' : ∀ t ∈ A, ∀ t', |t'| = |t| → t' ∈ A) :
    {q | ∃ i s, ∃ t ∈ A, (bands ε D).2 i (s, t) = q} \ box '' {p | ∀ i, |p i| ≤ 1} =
      {q | ∃ i s, ∃ t ∈ A, (bands ε D').2 i (s, t) = q} \ box '' {p | ∀ i, |p i| ≤ 1} := by
  have key := diff_cube_eq hε hε1 hA hA'
  rcases bands_eq ε D with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases bands_eq ε D' with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
    rw [h, h']
  · exact key
  · exact key.symm

/-- The centre lines do not depend on the width of the bands. -/
theorem bands_centre_eq (ε ε' : ℝ) (D : Diagram 2 2) :
    {q | ∃ i s, (bands ε D).2 i (s, 0) = q} = {q | ∃ i s, (bands ε' D).2 i (s, 0) = q} := by
  rcases bands_eq ε D with ⟨h, h1⟩ | ⟨h, h1⟩ <;> rcases bands_eq ε' D with ⟨h', h2⟩ | ⟨h', h2⟩ <;>
    rw [h1, h2]
  · simp only [strands, strandLog, mul_zero]
  · have := congrFun (h.symm.trans h') (.inl 0)
    simp at this
  · have := congrFun (h.symm.trans h') (.inl 0)
    simp at this
  · simp only [turn_zero]

/-- The vertical strands. -/
def vertical : Diagram 2 2 :=
  ⟨Sum.swap, by decide⟩

/-- The cup under the cap. -/
def cupCap : Diagram 2 2 :=
  ⟨Sum.map Fin.rev Fin.rev, by decide⟩

theorem bands_vertical (ε : ℝ) : bands ε vertical = ⟨2, strands ε⟩ :=
  if_pos rfl

theorem bands_cupCap (ε : ℝ) : bands ε cupCap = ⟨1, turn ε⟩ :=
  if_neg (by decide)

/-- Different widths for the two diagrams. -/
def width (D : Diagram 2 2) : ℝ :=
  if D = vertical then 1 / 10 else 1 / 20

theorem width_pos (D : Diagram 2 2) : 0 < width D := by
  unfold width
  split_ifs <;> norm_num

theorem width_le (D : Diagram 2 2) : width D ≤ 1 / 10 := by
  unfold width
  split_ifs <;> norm_num

/-- The closures with bands of different widths. -/
def unevenLink (D : Diagram 2 2) : Skein.FramedLink (𝓡 3) Space :=
  link (width_pos D) (width_le D) D

/-- The closures with bands of different widths do not coincide outside the compact box. -/
theorem unevenLink_diff_ne : (unevenLink vertical : Set Space) \ box '' {p | ∀ i, |p i| ≤ 1} ≠
    (unevenLink cupCap : Set Space) \ box '' {p | ∀ i, |p i| ≤ 1} := fun h => by
  have h1 : width vertical = 1 / 10 := if_pos rfl
  have h2 : width cupCap = 1 / 20 := if_neg (by decide)
  change Skein.bandSet (bands (width vertical) vertical).2 \ _ =
    Skein.bandSet (bands (width cupCap) cupCap).2 \ _ at h
  rw [h1, h2, bands_vertical, bands_cupCap] at h
  have hz : strandLog (1 / 10) 1 (1 / 2, -1) = ((7 / 5 : ℝ) : ℂ) + Real.pi * Complex.I := by
    apply Complex.ext
    · rw [re_strandLog]
      simp [side]
      norm_num
    · rw [im_strandLog]
      simp
      ring
  have hre : (Complex.exp (strandLog (1 / 10) 1 (1 / 2, -1))).re < 0 := by
    rw [hz, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, Complex.neg_re,
      Complex.exp_ofReal_re]
    exact neg_neg_of_pos (Real.exp_pos _)
  obtain ⟨⟨i, s, t, ht, h3⟩, -⟩ := h.le ⟨⟨1, 1 / 2, -1, by simp, rfl⟩, fun hmem =>
    absurd ((plane_exp_mem_cube_iff (by
      rw [hz]
      simp [abs_of_pos]
      norm_num)).1 hmem) (not_le.2 hre)⟩
  have h4 := norm_of_turn_eq (i := i) (by norm_num) (by norm_num) ht h3
  rw [Complex.norm_exp, Real.exp_le_exp, hz] at h4
  simp at h4
  norm_num at h4

end Export.BoxClosure

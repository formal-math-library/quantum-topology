/-
Upright curves beside those of the standard frame of the torus without discs.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Frame

/-!
# Upright curves beside the standard ones

The annulus `γ' j` is the annulus `γ j` of the standard frame with a core that runs a little to the
right of the line of real part `j + 1/2`.  It has the properties of `γ j`, only the place of its
core in the hole chart is another one.

## Main definitions

* `ComplementaryLemmas.TorusFrame.slide`: the annulus `γ' j`.

## Main results

* `ComplementaryLemmas.TorusFrame.positive_slide`, `ComplementaryLemmas.TorusFrame.cross_slide_beta`,
  `ComplementaryLemmas.TorusFrame.disjoint_slide`, `ComplementaryLemmas.TorusFrame.joinedIn_slide_rings`: the
  properties that it shares with `γ j`.
* `ComplementaryLemmas.TorusFrame.exists_holeChart_mem_core_slide`: its core meets the hole chart off the
  line of real part `j + 1/2`.
-/

open Set Topology TorusWinding unitInterval
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.TorusFrame

universe v

variable {n : ℕ} {C : Type v} (label : Fin n → C)

/-- The annulus `γ j` with its core moved to the right. -/
def slide (j : Fin n) : UnitAddCircle × ℝ → surface label :=
  upright label (fun r => gap j (r + 1 / 2)) fun r y => gap_mem j (r + 1 / 2) y

/-- The annulus `γ' j` is the annulus `γ j` with another core. -/
theorem slide_apply (j : Fin n) (q : UnitAddCircle × ℝ) :
    slide label j q = gamma label j (q.1, q.2 + 1 / 2) := rfl

/-- The annuli `γ' j` and `γ j` have the same points. -/
theorem range_slide (j : Fin n) : range (slide label j) = range (gamma label j) := by
  refine Subset.antisymm (range_subset_iff.2 fun q => ⟨_, (slide_apply label j q).symm⟩)
    (range_subset_iff.2 fun q => ⟨(q.1, q.2 - 1 / 2), ?_⟩)
  rw [slide_apply, sub_add_cancel]

/-- The curves `γ' j` are positive annuli. -/
theorem positive_slide (j : Fin n) :
    ∃ h : IsOpenEmbedding fun z : (univ : Set (UnitAddCircle × ℝ)) => slide label j z,
      ∀ φ : C(I × I, (univ : Set (UnitAddCircle × ℝ))),
        (∀ p, (φ p : UnitAddCircle × ℝ) = modelSquare p) →
          (⟨_, h.continuous⟩ : C((univ : Set (UnitAddCircle × ℝ)), surface label)).comp φ ∈
            (surface label).orientation.discs :=
  positive_upright label _
    ((isOpenEmbedding_gap j).comp (Homeomorph.addRight (1 / 2 : ℝ)).isOpenEmbedding)
    (fun _ _ h => strictMono_gap j (add_lt_add_left h _)) fun x y => by
      unfold gap
      linarith [(squeeze_mem (j + squeeze (x + 1 / 2 - 1 / 2))).2,
        (squeeze_mem (j + squeeze (y + 1 / 2 - 1 / 2))).1]

/-- The curves `γ' j` and `β` cross once. -/
theorem cross_slide_beta (j : Fin n) : ∃ φ ∈ (surface label).orientation.discs,
    (∀ p : I × I, (p.1 : ℝ) = 1 / 2 → φ p ∈ slide label j '' univ ×ˢ {1 / 2}) ∧
    (∀ p : I × I, (p.2 : ℝ) = 1 / 2 → φ p ∈ beta label '' univ ×ˢ {1 / 2}) ∧
    slide label j '' univ ×ˢ {1 / 2} ∩ beta label '' univ ×ˢ {1 / 2} ⊆
      φ '' {p | (p.1 : ℝ) = 1 / 2 ∧ (p.2 : ℝ) = 1 / 2} :=
  cross_upright_level label _ _ 0 narrow_half

/-- The curve `δ` does not meet the curves `γ' j`. -/
theorem disjoint_delta_slide (j : Fin n) :
    Disjoint (range (delta label)) (range (slide label j)) := by
  rw [range_slide]
  exact disjoint_delta_gamma label j

/-- The curves `γ' j` do not meet each other. -/
theorem disjoint_slide {j l : Fin n} (h : j ≠ l) :
    Disjoint (range (slide label j)) (range (slide label l)) := by
  rw [range_slide, range_slide]
  exact disjoint_gamma label h

/-- The core of `γ' j` is an upright circle. -/
theorem mem_core_slide_iff {j : Fin n} {q : Holed n} :
    q ∈ slide label j '' univ ×ˢ {1 / 2} ↔ q.1.1 = (squeeze ((j : ℕ) + squeeze (1 / 2)) : ℝ) := by
  have h0 : gap j (1 / 2 + 1 / 2) = squeeze ((j : ℕ) + squeeze (1 / 2)) := by
    rw [gap, add_sub_cancel_right]
  constructor
  · rintro ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩
    have hr' : r = 1 / 2 := hr
    subst hr'
    show ((gap j (1 / 2 + 1 / 2) : ℝ) : UnitAddCircle) = _
    rw [h0]
  · intro h
    refine ⟨(q.1.2, 1 / 2), ⟨mem_univ _, rfl⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
    show ((gap j (1 / 2 + 1 / 2) : ℝ) : UnitAddCircle) = q.1.1
    rw [h0, h]

/-- The core of `γ' j` runs between the rings around the discs `j - 1` and `j`, to the right of the
middle. -/
theorem squeeze_half_mem : squeeze (1 / 2) ∈ Ioo (1 / 2 : ℝ) (5 / 8) := by
  have h1 := strictMono_squeeze (show (0 : ℝ) < 1 / 2 by norm_num)
  have h2 := strictMono_squeeze (show (1 / 2 : ℝ) < 1 by norm_num)
  have h3 : squeeze 1 = 5 / 8 := by
    rw [squeeze, Real.arctan_one]
    field_simp
    norm_num
  rw [squeeze_zero] at h1
  exact ⟨h1, h3 ▸ h2⟩

/-- The core of `γ' j` runs between the rings around the discs `j - 1` and `j`. -/
theorem abs_slide_sub_lt (j : Fin n) :
    |((j : ℕ) + squeeze (1 / 2) : ℝ) - ((j : ℕ) + 1 / 2)| < 1 / 8 := by
  rw [add_sub_add_left_eq_sub, abs_lt]
  constructor <;> linarith [squeeze_half_mem.1, squeeze_half_mem.2]

/-- The cores of `δ` and `γ' j` separate the rings around the discs `k < j` from the others. -/
theorem joinedIn_slide_rings {j k l : Fin n} {x y : surface label}
    (hx : x ∈ holeChart label '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8})
    (hy : y ∈ holeChart label '' {z | ‖(z : ℂ) - ((l : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) :
    JoinedIn (delta label '' univ ×ˢ {1 / 2} ∪ slide label j '' univ ×ˢ {1 / 2})ᶜ x y ↔
      (k < j ↔ l < j) :=
  joinedIn_core_rings label (fun _ => mem_core_slide_iff label) (abs_slide_sub_lt j) hx hy

/-- Off the cores of `δ` and `γ' j`, the right side of `δ` is joined to the discs `k < j`. -/
theorem joinedIn_slide_right {j k : Fin n} {x : surface label}
    (hx : x ∈ holeChart label '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) :
    JoinedIn (delta label '' univ ×ˢ {1 / 2} ∪ slide label j '' univ ×ˢ {1 / 2})ᶜ
      (delta label (0, 1)) x ↔ k < j :=
  joinedIn_core_right label (fun _ => mem_core_slide_iff label) (abs_slide_sub_lt j) hx

/-- Off the cores of `δ` and `γ' j`, the left side of `δ` is joined to the discs `k ≥ j`. -/
theorem joinedIn_slide_left {j k : Fin n} {x : surface label}
    (hx : x ∈ holeChart label '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) :
    JoinedIn (delta label '' univ ×ˢ {1 / 2} ∪ slide label j '' univ ×ˢ {1 / 2})ᶜ
      (delta label (0, 0)) x ↔ j ≤ k :=
  joinedIn_core_left label (fun _ => mem_core_slide_iff label) (abs_slide_sub_lt j) hx

/-- The core of `γ' j` meets the hole chart off the line of real part `j + 1/2`. -/
theorem exists_holeChart_mem_core_slide (j : Fin n) :
    ∃ z, holeChart label z ∈ slide label j '' univ ×ˢ {1 / 2} ∧
      (z : ℂ).re ≠ (j : ℕ) + 1 / 2 := by
  refine ⟨⟨⟨(j : ℕ) + squeeze (1 / 2), 1⟩, fun k => ?_⟩, (mem_core_slide_iff label).2 rfl, ?_⟩
  · have h := Complex.abs_im_le_norm (⟨(j : ℕ) + squeeze (1 / 2), 1⟩ - ((k : ℕ) + 1 : ℂ))
    have h1 : (⟨(j : ℕ) + squeeze (1 / 2), 1⟩ - ((k : ℕ) + 1 : ℂ) : ℂ).im = 1 := by simp
    rw [h1, abs_one] at h
    linarith
  · intro h
    have h1 : ((j : ℕ) + squeeze (1 / 2) : ℝ) = (j : ℕ) + 1 / 2 := h
    linarith [squeeze_half_mem.1]

end ComplementaryLemmas.TorusFrame

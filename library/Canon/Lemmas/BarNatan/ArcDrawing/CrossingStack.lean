/-
Stacks of surfaces between smoothings of crossings.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Crossing
import Canon.Lemmas.BarNatan.ArcDrawing.Vertical

/-!
# Stacks of surfaces between smoothings of crossings

If each crossing changes in one of two stacked surfaces at most, then the stack is isotopic to the
surface in which all crossings change at the same time. The isotopy moves points vertically.

## Main results

* `RefinedNotions.ArcPicture.boundaryIsotopic_stack_crossingSurface`: the isotopy.
-/

open Set Metric BarNatan BarNatan.EmbeddedCob3 CylinderCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions

/-- The upper quarter of the surface between two smoothings is a curtain. -/
theorem mem_crossingSurface_of_ge (oddOver b b' : Bool) {z : ℂ} {t : ℝ} (h : 3 / 4 ≤ t)
    (h' : t ≤ 1) : (z, t) ∈ crossingSurface oddOver b b' ↔ z ∈ crossingCurve oddOver b :=
  mem_crossingSurface_iff _ _ _ (crossingLevel_of_ge _ _ _ h) ⟨by linarith, h'⟩

/-- The lower quarter of the surface between two smoothings is a curtain. -/
theorem mem_crossingSurface_of_le (oddOver b b' : Bool) {z : ℂ} {t : ℝ} (h : 0 ≤ t)
    (h' : t ≤ 1 / 4) : (z, t) ∈ crossingSurface oddOver b b' ↔ z ∈ crossingCurve oddOver b' :=
  mem_crossingSurface_iff _ _ _ (crossingLevel_of_le _ _ _ h') ⟨h, by linarith⟩

/-- **A curtain on top of the surface between two smoothings, or below it**, is taken off by a
vertical map. -/
theorem exists_reparam_crossingSurface (oddOver : Bool) {b b' e : Bool} (he : e = b ∨ e = b') :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, t < 1 / 32 ∨ 1 - 1 / 32 < t → φ t = t) ∧ ∀ q ∈ solidCylinder,
        q ∈ crossingSurface oddOver b b' ↔
          (q.1, φ q.2) ∈ stack (crossingSurface oddOver b e) (crossingSurface oddOver e b') := by
  have hsub := fun b b' => (isCobordism_crossingSurface oddOver b b').2.2.2.1
  have hmid : ∀ z : ℂ, (z, 1 / 2) ∈ stack (crossingSurface oddOver b e)
      (crossingSurface oddOver e b') ↔ z ∈ crossingCurve oddOver e := fun z => by
    rw [mem_stack, mem_crossingSurface_of_ge _ _ _ (by norm_num) (by norm_num),
      mem_crossingSurface_of_le _ _ _ (by norm_num) (by norm_num), or_self]
  rcases he with rfl | rfl
  · obtain ⟨φ, hφ, hφ', h1, h2, h3⟩ := Reparam.exists_lower (ε := 1 / 8) (by norm_num) (by norm_num)
    have hmono : Monotone φ := (strictMono_of_deriv_pos hφ').monotone
    refine ⟨φ, hφ, hφ', fun t ht => ht.elim (fun h => h1 t (by linarith)) fun h =>
      h3 t (by linarith), fun ⟨z, t⟩ ⟨_, h0, h0'⟩ => ?_⟩
    simp only at h0 h0' ⊢
    rcases le_total t (1 / 8) with z1 | z1
    · have b1 := hmono h0
      have b2 := hmono z1
      rw [h1 0 (by norm_num)] at b1
      rw [h2 (1 / 8) (by norm_num) (by norm_num)] at b2
      rw [mem_stack_of_lt (hsub _ _) (by linarith),
        mem_crossingSurface_of_le _ _ _ h0 (by linarith),
        mem_crossingSurface_of_le _ _ _ (by linarith) (by linarith)]
    rcases le_total t (7 / 8) with z2 | z2
    · rw [h2 t z1 (by linarith), mem_stack_of_lt (hsub _ _) (by linarith), mul_div_cancel₀]
      norm_num
    · have b1 := hmono z2
      have b2 := hmono h0'
      rw [h2 (7 / 8) (by norm_num) (by norm_num)] at b1
      rw [h3 1 (by norm_num)] at b2
      rw [mem_crossingSurface_of_ge _ _ _ (by linarith) h0']
      rcases lt_trichotomy (φ t) (1 / 2) with h | h | h
      · rw [mem_stack_of_lt (hsub _ _) h, mem_crossingSurface_of_ge _ _ _ (by linarith)
          (by linarith)]
      · rw [h, hmid]
      · rw [mem_stack_of_gt (hsub _ _) h, crossingSurface_self, mem_curtain]
        exact ⟨fun h => ⟨h, by linarith, by linarith⟩, fun h => h.1⟩
  · obtain ⟨φ, hφ, hφ', h1, h2, h3⟩ := Reparam.exists_upper (ε := 1 / 8) (by norm_num) (by norm_num)
    have hmono : Monotone φ := (strictMono_of_deriv_pos hφ').monotone
    refine ⟨φ, hφ, hφ', fun t ht => ht.elim (fun h => h1 t (by linarith)) fun h =>
      h3 t (by linarith), fun ⟨z, t⟩ ⟨_, h0, h0'⟩ => ?_⟩
    simp only at h0 h0' ⊢
    rcases le_total t (1 / 8) with z1 | z1
    · have b1 := hmono h0
      have b2 := hmono z1
      rw [h1 0 (by norm_num)] at b1
      rw [h2 (1 / 8) (by norm_num) (by norm_num)] at b2
      rw [mem_crossingSurface_of_le _ _ _ h0 (by linarith)]
      rcases lt_trichotomy (φ t) (1 / 2) with h | h | h
      · rw [mem_stack_of_lt (hsub _ _) h, crossingSurface_self, mem_curtain]
        exact ⟨fun h => ⟨h, by linarith, by linarith⟩, fun h => h.1⟩
      · rw [h, hmid]
      · rw [mem_stack_of_gt (hsub _ _) h, mem_crossingSurface_of_le _ _ _ (by linarith)
          (by linarith)]
    rcases le_total t (7 / 8) with z2 | z2
    · rw [h2 t z1 (by linarith), mem_stack_of_gt (hsub _ _) (by linarith), mul_div_cancel₀,
        add_sub_cancel_right]
      norm_num
    · have b1 := hmono z2
      have b2 := hmono h0'
      rw [h2 (7 / 8) (by norm_num) (by norm_num)] at b1
      rw [h3 1 (by norm_num)] at b2
      rw [mem_stack_of_gt (hsub _ _) (by linarith),
        mem_crossingSurface_of_ge _ _ _ (by linarith) h0',
        mem_crossingSurface_of_ge _ _ _ (by linarith) (by linarith)]

/-- **The crossings of a picture change one after the other or at the same time**, up to isotopy. -/
theorem ArcPicture.boundaryIsotopic_stack_crossingSurface {d k : ℕ} {p : Fin k → ℂ}
    (P : ArcPicture (fun _ : Fin d => 4) p) (oddOver : Fin d → Bool) {s u t : Fin d → Bool}
    (h : ∀ c, u c = s c ∨ u c = t c) :
    BoundaryIsotopic (stack (P.surface fun c => crossingSurface (oddOver c) (s c) (u c))
        (P.surface fun c => crossingSurface (oddOver c) (u c) (t c)))
      (P.surface fun c => crossingSurface (oddOver c) (s c) (t c)) := by
  choose φ hφ hφ' hid hmem using fun c => exists_reparam_crossingSurface (oddOver c) (h c)
  have hC := fun c (b b' : Bool) => isCobordism_crossingSurface (oddOver c) b b'
  have hv := fun c (b b' : Bool) => isVertical_crossingSurface (oddOver c) b b'
  rw [← P.surface_stack]
  exact (P.boundaryIsotopic_surface (by norm_num) hφ hφ' hid (fun c => hC c (s c) (t c))
    (fun c => isCobordism_stack (hC c (s c) (u c)) (hv _ _ _) (hC c (u c) (t c)) (hv _ _ _))
    hmem).symm (P.surface_subset fun c => (hC c _ _).2.2.2.1)

end RefinedNotions

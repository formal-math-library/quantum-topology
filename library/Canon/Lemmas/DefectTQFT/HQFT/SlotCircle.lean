/-
A small circle around a slot of a drawing, joined to the viewer.
-/
import Canon.Lemmas.DefectTQFT.HQFT.RowLoop
import Canon.Lemmas.FurtherTheory.GraphHQFT.Stabilisation

/-!
# Small circles around a slot

The loop around a slot of a drawing shrinks to a small circle.  Between the angles `0` and `π / 2`
this circle can be joined to the viewer by any path in front of the strands.

## Main results

* `DefectTQFT.RowLoop.mk_eq_of_front`: the loop around a slot and the joined circle have the same
  image in the fundamental group.
-/

open Set
open scoped unitInterval

noncomputable section

namespace DefectTQFT.RowLoop

variable {n : ℕ}

/-- The circle of radius `r` around the slot `a`, clockwise from its point next to the viewer. -/
def circle (a : ℕ) (r s : ℝ) : ℂ :=
  a - r * (Real.sin (2 * Real.pi * s) + Real.cos (2 * Real.pi * s) * Complex.I)

/-- The part of a drawing in front of the strands, between the angles `0` and `π / 2`. -/
def frontNear (n : ℕ) : Set (ℂ × ℝ) :=
  near n ×ˢ Icc 0 (Real.pi / 2)

/-- The part of a drawing in front of the strands, and the page at the angle `π / 2`. -/
def front (n : ℕ) : Set (ℂ × ℝ) :=
  frontNear n ∪ page n ×ˢ {Real.pi / 2}

theorem convex_frontNear : Convex ℝ (frontNear n) :=
  convex_near.prod (convex_Icc _ _)

theorem mem_near_of_im {z : ℂ} (a : Fin n) (hr : z.re ≤ a) (hi : z.im < 0) : z ∈ near n :=
  ⟨hr.trans_lt (by exact_mod_cast a.2), hi⟩

/-- Small circles around a slot keep off all slots. -/
theorem circle_mem (a : Fin n) {r : ℝ} (h₀ : 0 < r) (h₁ : r < 1) (s : ℝ) :
    circle a r s ∈ page n := by
  have ha : ((a : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast a.isLt
  have hs := Real.neg_one_le_sin (2 * Real.pi * s)
  refine ⟨?_, fun k h => ?_⟩
  · simp [circle, -Complex.ofReal_sin, -Complex.ofReal_cos]
    nlinarith
  · obtain ⟨hr, hi⟩ : (a : ℕ) - r * Real.sin (2 * Real.pi * s) = (k : ℕ) ∧
        Real.cos (2 * Real.pi * s) = 0 := by
      simpa [circle, -Complex.ofReal_sin, -Complex.ofReal_cos, h₀.ne', Complex.ext_iff] using h
    have h : r ^ 2 = (((a : ℕ) - (k : ℕ) : ℤ) ^ 2 : ℤ) := by
      push_cast
      rw [← hr]
      linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * s) +
        r ^ 2 * Real.cos (2 * Real.pi * s) * hi
    have h₂ : (0 : ℝ) < (((a : ℕ) - (k : ℕ) : ℤ) ^ 2 : ℤ) := h ▸ by positivity
    have h₃ : ((((a : ℕ) - (k : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) < 1 := h ▸ by nlinarith
    norm_cast at h₂ h₃
    omega

/-- The loop around a slot shrinks to a circle of radius `1 / 8`. -/
theorem lineMap_mem (a : Fin n) (s t : I) : AffineMap.lineMap (slotLoop a s)
    (circle a (1 / 8) (projIcc (0 : ℝ) 1 zero_le_one (3 * s - 1))) (t : ℝ) ∈ page n := by
  have hs := s.2
  have ha : ((a : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
  have h₀ : ∀ r : ℝ, r = 0 ∨ r = 1 → circle a (1 / 8) r ∈ near n := by
    rintro _ (rfl | rfl) <;> exact mem_near_of_im a (by simp [circle]) (by simp [circle])
  rcases le_total (s : ℝ) (1 / 3) with h | h
  · rw [projIcc_of_le_left _ (by linarith), slotLoop_of_le _ h]
    exact near_subset (convex_near.lineMap_mem (mem_near_of_im a (by simp only; nlinarith [hs.1])
      (by simp only; linarith)) (h₀ _ (.inl rfl)) t.2)
  rcases le_total (2 / 3) (s : ℝ) with h' | h'
  · rw [projIcc_of_right_le _ (by linarith), slotLoop_of_ge _ h']
    exact near_subset (convex_near.lineMap_mem (mem_near_of_im a (by simp only; nlinarith [hs.2])
      (by simp only; linarith)) (h₀ _ (.inr rfl)) t.2)
  · rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩, slotLoop_of_mem _ ⟨h, h'⟩]
    convert circle_mem a (r := 1 / 4 - t / 8) (by linarith [t.2.2]) (by linarith [t.2.1])
      (3 * s - 1) using 1
    apply Complex.ext <;>
      simp [circle, AffineMap.lineMap_apply, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

/-- **A circle around a slot** at the angle `π / 2` that is joined to the viewer by the path `l` in
front of the strands has the class of the loop around the slot. -/
theorem mk_eq_of_front {X : Type*} [TopologicalSpace X] {x y : X} (f : C(front n, X)) (a : Fin n)
    (hx : ∀ p, p.1.1.im = -1 → f p = x) {p : Path x x}
    (hp : ∀ s : I, p s = f ⟨(slotLoop a s, Real.pi / 2),
      .inr ⟨FurtherTheory.XBraidSurgery.slotLoop_mem a s, rfl⟩⟩) {v : ℂ × ℝ} (hv : v.1.im = -1)
    {l : Path v (circle a (1 / 8) 0, Real.pi / 2)} (hl : ∀ s, l s ∈ frontNear n) {α : Path x y}
    (hα : ∀ s, α s = f ⟨l s, .inl (hl s)⟩) {c : Path y y}
    (hc : ∀ s : I, c s = f ⟨(circle a (1 / 8) s, Real.pi / 2),
      .inr ⟨circle_mem a (by norm_num) (by norm_num) s, rfl⟩⟩) :
    Path.Homotopic.Quotient.mk p = ((Path.Homotopic.Quotient.mk α).trans (.mk c)).trans
      (Path.Homotopic.Quotient.mk α).symm := by
  have hπ := Real.pi_pos
  have hu : ((-Complex.I, Real.pi / 2) : ℂ × ℝ) ∈ frontNear n :=
    ⟨neg_I_mem a.pos, by positivity, le_rfl⟩
  have hw : ((circle a (1 / 8) 0, Real.pi / 2) : ℂ × ℝ) ∈ frontNear n := by simpa using hl 1
  obtain rfl : f ⟨_, .inl hu⟩ = x := hx _ (by simp)
  obtain rfl : f ⟨_, .inl hw⟩ = y := by simpa using (hc 0).symm
  let g : C(page n, X) := f.comp ⟨fun z => ⟨(z, Real.pi / 2), .inr ⟨z.2, rfl⟩⟩, by fun_prop⟩
  let m : Path (f ⟨_, .inl hu⟩) (f ⟨_, .inl hw⟩) := ((Path.segment _ _).subtypeMk fun t =>
    near_subset (Path.segment_mem_of_convex convex_near hu.1 hw.1 t)).map g.continuous
  -- the loop around the slot shrinks to the circle
  let r (s : I) : I := projIcc 0 1 zero_le_one (3 * s - 1)
  have hr₀ : r 0 = 0 := projIcc_of_le_left _ (by norm_num)
  have hr₁ : r 1 = 1 := projIcc_of_right_le _ (by norm_num)
  have he : ∀ s : I, s = 0 ∨ s = 1 → ∀ t : I, AffineMap.lineMap (-Complex.I)
      (circle a (1 / 8) 0) (t : ℝ) = AffineMap.lineMap (slotLoop a s) (circle a (1 / 8) (r s))
        (t : ℝ) := by
    rintro _ (rfl | rfl) t
    · rw [hr₀]
      exact congrArg (AffineMap.lineMap · _ (t : ℝ)) (slotPath a).source.symm
    · rw [hr₁]
      exact congrArg₂ (AffineMap.lineMap · · (t : ℝ)) (slotPath a).target.symm (by simp [circle])
  have key : ∀ {z z' : ℂ} {h h'}, z = z' → f ⟨(z, Real.pi / 2), h⟩ = f ⟨(z', Real.pi / 2), h'⟩ := by
    rintro z _ _ _ rfl
    rfl
  have h₁ := FurtherTheory.GraphHQFT.mk_trans_eq_of_square
    (g.comp ⟨fun q : I × I => ⟨_, lineMap_mem a q.1 q.2⟩, by
      have h : Continuous fun q : I × I => slotLoop a q.1 :=
        (slotPath a).continuous.comp continuous_fst
      simp only [AffineMap.lineMap_apply, circle]
      fun_prop⟩) p m (c.reparam r (by fun_prop) hr₀ hr₁) m
      (fun s => (hp s).trans (key (AffineMap.lineMap_apply_zero _ _).symm))
      (fun t => key (he 1 (.inr rfl) t))
      (fun s => (hc (r s)).trans (key (AffineMap.lineMap_apply_one _ _).symm))
      (fun t => key (he 0 (.inl rfl) t))
  have h₂ : m.Homotopic ((Path.refl _).trans α) := by
    have hd := Path.segment_mem_of_convex convex_frontNear hu (by simpa using hl 0 : v ∈ _)
    obtain ⟨h, h', H⟩ := Path.HomotopicIn.of_convex (S := front n) convex_frontNear
      subset_union_left (Path.segment_mem_of_convex convex_frontNear hu hw) (Path.trans_mem hd hl)
    refine Path.Homotopic.of_forall_eq (fun s => ?_) (fun s => ?_) (H.map f)
    · refine congrArg f (Subtype.ext (Prod.ext ?_ ?_)) <;> simp [AffineMap.lineMap_apply]
    · rw [Path.trans_apply]
      split_ifs with hs
      · refine (hx _ ?_).symm
        change (((Path.segment _ v).trans l) s).1.im = -1
        rw [Path.trans_apply, dif_pos hs]
        simp [AffineMap.lineMap_apply, hv]
      · refine (hα _).trans (congrArg f (Subtype.ext ?_))
        change _ = ((Path.segment _ v).trans l) s
        rw [Path.trans_apply, dif_neg hs]
  have h₃ : Path.Homotopic.Quotient.mk m = .mk α :=
    Quotient.sound (h₂.trans ⟨Path.Homotopy.reflTrans α⟩)
  have h₄ : Path.Homotopic.Quotient.mk (c.reparam r (by fun_prop) hr₀ hr₁) = .mk c :=
    Quotient.sound ⟨(Path.Homotopy.reparam c r (by fun_prop) hr₀ hr₁).symm⟩
  rw [h₃, h₄] at h₁
  rw [← h₁, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

end DefectTQFT.RowLoop

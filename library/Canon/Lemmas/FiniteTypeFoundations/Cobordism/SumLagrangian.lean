/-
The Lagrangian of a boundary-connected sum of standard surfaces.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumHomology

/-!
# `A_(g + h) = A_g ⊕ A_h`

Each handlebody is a retract of `V_(g + h)` by a map which sends the other summand into a segment
on the edge of the square.  So the sum of a class of either summand vanishes in `V_(g + h)` only
if each vanishes in its own handlebody.

## Main results

* `FiniteTypeFoundations.surfaceLagrangian_add`: `A_(g + h) = A_g ⊕ A_h`.
-/

open AlgebraicTopology Set Topology SingularHomology

noncomputable section

namespace FiniteTypeFoundations

/-- A class `u a + v b` which vanishes in a handlebody has `a` in the Lagrangian, if a map of the
handlebodies restricts to a retraction of `u` and carries `v` into an edge of the square. -/
theorem mem_surfaceLagrangian_of_retraction {n m N : ℕ}
    (u : C(standardSurface n, standardSurface N)) (v : C(standardSurface m, standardSurface N))
    (Φ : Space → Space) (hΦ : Continuous Φ)
    (hV : MapsTo Φ (standardHandlebody N) (standardHandlebody n))
    (hu : ∀ p, Φ (u p) = p) {e : ℝ} (he : |e| = 1)
    (hv : ∀ p, Φ (v p) = !₂[e, (p : Space) 1, 0]) {a : integralH1 (standardSurface n)}
    {b : integralH1 (standardSurface m)}
    (hab : integralH1.map u a + integralH1.map v b ∈ surfaceLagrangian N) :
    a ∈ surfaceLagrangian n := by
  let G : C(standardHandlebody N, standardHandlebody n) :=
    ⟨fun x => ⟨Φ x, hV x.2⟩, by fun_prop⟩
  let E : C(standardSurface m, standardSurface n) :=
    ⟨fun p => ⟨!₂[e, (p : Space) 1, 0],
      edge_mem_standardSurface (by simp [he]) (by simpa using p.2.2.1) rfl (Or.inl (by simp [he]))⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  have hsq : ∀ t : unitInterval, ∀ p : standardSurface m,
      !₂[e, (1 - (t : ℝ)) * (p : Space) 1, 0] ∈ standardSurface n := fun t p => by
    refine edge_mem_standardSurface (by simp [he]) ?_ rfl (Or.inl (by simp [he]))
    show |(1 - (t : ℝ)) * (p : Space) 1| ≤ 1
    rw [abs_mul, abs_of_nonneg (by linarith [t.2.2] : (0 : ℝ) ≤ 1 - t)]
    exact mul_le_one₀ (by linarith [t.2.1]) (abs_nonneg _) p.2.2.1
  have hE : E.Homotopic (ContinuousMap.const _
      ⟨!₂[e, 0, 0], edge_mem_standardSurface (by simp [he]) (by simp) rfl
        (Or.inl (by simp [he]))⟩) := by
    refine ⟨⟨⟨fun q => ⟨_, hsq q.1 q.2⟩, Continuous.subtype_mk (by fun_prop) _⟩, fun p => ?_,
      fun p => ?_⟩⟩
    · exact Subtype.ext (space_ext rfl (by simp [E]) rfl)
    · exact Subtype.ext (space_ext rfl (by simp) rfl)
  have eu : G.comp ((handlebodyInclusion N).comp u) = handlebodyInclusion n :=
    ContinuousMap.ext fun p => Subtype.ext (hu p)
  have ev : G.comp ((handlebodyInclusion N).comp v) = (handlebodyInclusion n).comp E :=
    ContinuousMap.ext fun p => Subtype.ext (hv p)
  change integralH1.map (handlebodyInclusion N) (integralH1.map u a + integralH1.map v b) = 0
    at hab
  have key := congrArg (integralH1.map G) hab
  rw [map_zero, map_add, map_add] at key
  simp only [← integralH1.map_comp_apply] at key
  rw [eu, ev, integralH1.map_comp
    (handlebodyInclusion n) E, integralH1.map_eq_zero_of_homotopic_const hE, LinearMap.comp_zero,
    LinearMap.zero_apply, add_zero] at key
  exact key

variable (g h : ℕ)

/-- The stretched first coordinate over the square of `F_(g + h)`. -/
def sumStretched (q : Space) : ℝ :=
  ((g : ℝ) + h + 1) / 2 * (q 0 + 1)

/-- The retraction of `V_(g + h)` onto the left handlebody. -/
def leftRetraction (q : Space) : Space :=
  !₂[2 * max (min (sumStretched g h q) (g + 1 / 2))
      ((g : ℝ) + 11 / 24 + 13 * (min (sumStretched g h q) (g + 1 / 2) - g - 11 / 24)) / ((g : ℝ) + 1) - 1,
    q 1, min (q 2) (max 0 (3 * ((g : ℝ) + 1 / 2 - sumStretched g h q)))]

/-- The retraction of `V_(g + h)` onto the right handlebody. -/
def rightRetraction (q : Space) : Space :=
  !₂[2 * min (max (sumStretched g h q) (g + 1 / 2) - g)
      (13 * (max (sumStretched g h q) (g + 1 / 2) - g - 1 / 2)) / ((h : ℝ) + 1) - 1,
    q 1, min (q 2) (max 0 (3 * (sumStretched g h q - g - 1 / 2)))]

theorem handleCoord_eq_sumStretched (j : Fin (g + h)) (q : Space) :
    handleCoord (g + h) j q = sumStretched g h q - ((j : ℕ) + 1) := by
  simp [handleCoord, sumStretched]

theorem sumStretched_leftPoint (q : Space) :
    sumStretched g h (leftPoint g h q) = leftStretch g (((g : ℝ) + 1) / 2 * (q 0 + 1)) := by
  simp only [sumStretched, leftPoint, leftCoord, PiLp.toLp_apply, Matrix.cons_val_zero]
  field_simp
  ring

theorem sumStretched_rightPoint (q : Space) :
    sumStretched g h (rightPoint g h q) = rightStretch g (((h : ℝ) + 1) / 2 * (q 0 + 1)) := by
  simp only [sumStretched, rightPoint, rightCoord, PiLp.toLp_apply, Matrix.cons_val_zero]
  field_simp
  ring

variable {g h}

theorem abs_two_mul_div_sub_one_le {n : ℕ} {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ n + 1) :
    |2 * X / ((n : ℝ) + 1) - 1| ≤ 1 := by
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> linarith

theorem sumStretched_mem {q : Space} (hq : |q 0| ≤ 1) :
    0 ≤ sumStretched g h q ∧ sumStretched g h q ≤ g + h + 1 := by
  rw [abs_le] at hq
  have hN : (0 : ℝ) ≤ (g : ℝ) + h + 1 := by positivity
  constructor <;> unfold sumStretched <;> nlinarith

/-- A point of a tube is at height at most `1/3`. -/
theorem height_le_of_coreDistSq_le {n : ℕ} {i : Fin n} {q : Space}
    (hi : coreDistSq n i q ≤ (1 / 12) ^ 2) : q 2 ≤ 1 / 3 := by
  have hs : (√(handleCoord n i q ^ 2 + q 2 ^ 2) - 1 / 4) ^ 2 ≤ (1 / 12) ^ 2 := by
    unfold coreDistSq at hi
    linarith [sq_nonneg (q 1)]
  have := (abs_le.1 (abs_le_of_sq_le_sq hs (by norm_num))).2
  have hle : |q 2| ≤ √(handleCoord n i q ^ 2 + q 2 ^ 2) :=
    (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  linarith [le_abs_self (q 2)]

theorem mapsTo_leftRetraction :
    MapsTo (leftRetraction g h) (standardHandlebody (g + h)) (standardHandlebody g) := by
  rintro q ⟨hx, hy, hz⟩
  obtain ⟨h0, h1⟩ := sumStretched_mem (g := g) (h := h) hx
  refine ⟨abs_two_mul_div_sub_one_le ?_ ?_, hy, ?_⟩
  · exact le_max_of_le_left (le_min h0 (by positivity))
  · have := min_le_right (sumStretched g h q) ((g : ℝ) + 1 / 2)
    exact max_le (by linarith) (by linarith)
  · show min (q 2) (max 0 _) ∈ Icc (-2 : ℝ) 0 ∨ 0 ≤ min (q 2) (max 0 _) ∧ _
    rcases hz with hz | ⟨hz, j, hj⟩
    · left
      rwa [min_eq_left (hz.2.trans (le_max_left _ _))]
    · have hd := abs_le.1 (abs_handleCoord_le hj)
      rw [handleCoord_eq_sumStretched] at hd
      rcases lt_or_ge (j : ℕ) g with hjg | hjg
      · have hc : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast hjg
        have h3 := height_le_of_coreDistSq_le hj
        have ez : min (q 2) (max 0 (3 * ((g : ℝ) + 1 / 2 - sumStretched g h q))) = q 2 :=
          min_eq_left (le_max_of_le_right (by linarith))
        refine Or.inr ⟨by rw [ez]; exact hz, ⟨j, hjg⟩, le_of_eq_of_le ?_ hj⟩
        have ey : min (sumStretched g h q) ((g : ℝ) + 1 / 2) = sumStretched g h q :=
          min_eq_left (by linarith)
        have ex : handleCoord g ⟨j, hjg⟩ (leftRetraction g h q) = handleCoord (g + h) j q := by
          rw [handleCoord_eq_sumStretched]
          simp only [handleCoord, leftRetraction, PiLp.toLp_apply, Matrix.cons_val_zero, ey]
          rw [max_eq_left (by linarith)]
          field_simp
          ring
        show (√(handleCoord g ⟨j, hjg⟩ (leftRetraction g h q) ^ 2 + min (q 2) _ ^ 2) - 1 / 4) ^ 2 +
          q 1 ^ 2 = _
        rw [ex, ez]
        rfl
      · have hc : (g : ℝ) ≤ (j : ℕ) := by exact_mod_cast hjg
        rw [max_eq_left (by linarith), min_eq_right hz]
        exact Or.inl (by norm_num)

theorem mapsTo_rightRetraction :
    MapsTo (rightRetraction g h) (standardHandlebody (g + h)) (standardHandlebody h) := by
  rintro q ⟨hx, hy, hz⟩
  obtain ⟨h0, h1⟩ := sumStretched_mem (g := g) (h := h) hx
  refine ⟨abs_two_mul_div_sub_one_le ?_ ?_, hy, ?_⟩
  · have := le_max_right (sumStretched g h q) ((g : ℝ) + 1 / 2)
    exact le_min (by linarith) (by linarith)
  · have : max (sumStretched g h q) ((g : ℝ) + 1 / 2) ≤ g + h + 1 :=
      max_le h1 (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)])
    exact min_le_of_left_le (by linarith)
  · show min (q 2) (max 0 _) ∈ Icc (-2 : ℝ) 0 ∨ 0 ≤ min (q 2) (max 0 _) ∧ _
    rcases hz with hz | ⟨hz, j, hj⟩
    · left
      rwa [min_eq_left (hz.2.trans (le_max_left _ _))]
    · have hd := abs_le.1 (abs_handleCoord_le hj)
      rw [handleCoord_eq_sumStretched] at hd
      rcases lt_or_ge (j : ℕ) g with hjg | hjg
      · have hc : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast hjg
        rw [max_eq_left (by linarith), min_eq_right hz]
        exact Or.inl (by norm_num)
      · have hc : (g : ℝ) ≤ (j : ℕ) := by exact_mod_cast hjg
        have h3 := height_le_of_coreDistSq_le hj
        have ez : min (q 2) (max 0 (3 * (sumStretched g h q - g - 1 / 2))) = q 2 :=
          min_eq_left (le_max_of_le_right (by linarith))
        have hlt : (j : ℕ) - g < h := by omega
        refine Or.inr ⟨by rw [ez]; exact hz, ⟨(j : ℕ) - g, hlt⟩, le_of_eq_of_le ?_ hj⟩
        have ey : max (sumStretched g h q) ((g : ℝ) + 1 / 2) = sumStretched g h q :=
          max_eq_left (by linarith)
        have ex : handleCoord h ⟨(j : ℕ) - g, hlt⟩ (rightRetraction g h q) =
            handleCoord (g + h) j q := by
          rw [handleCoord_eq_sumStretched]
          simp only [handleCoord, rightRetraction, PiLp.toLp_apply, Matrix.cons_val_zero, ey]
          rw [min_eq_left (by linarith), Nat.cast_sub hjg]
          field_simp
          ring
        show (√(handleCoord h _ (rightRetraction g h q) ^ 2 + min (q 2) _ ^ 2) - 1 / 4) ^ 2 +
          q 1 ^ 2 = _
        rw [ex, ez]
        rfl

theorem leftRetraction_leftPoint (p : standardSurface g) :
    leftRetraction g h (leftPoint g h p) = p := by
  refine space_ext ?_ rfl ?_
  · show 2 * max (min (sumStretched g h (leftPoint g h p)) ((g : ℝ) + 1 / 2))
        ((g : ℝ) + 11 / 24 + 13 * (min (sumStretched g h (leftPoint g h p)) ((g : ℝ) + 1 / 2) - g - 11 / 24))
      / ((g : ℝ) + 1) - 1 = _
    set X := ((g : ℝ) + 1) / 2 * ((p : Space) 0 + 1) with hX
    have hle : leftStretch g X ≤ g + 1 / 2 := by
      rw [← leftStretch_end g]
      exact (strictMono_leftStretch g).monotone
        (by nlinarith [(abs_le.1 p.2.1).2, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
    have hinv : max (leftStretch g X) ((g : ℝ) + 11 / 24 + 13 * (leftStretch g X - g - 11 / 24)) = X := by
      rcases le_total X ((g : ℝ) + 11 / 24) with e | e
      · rw [leftStretch_of_le e, max_eq_left (by linarith)]
      · rw [leftStretch, min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
    rw [sumStretched_leftPoint, ← hX, min_eq_left hle, hinv, hX]
    field_simp
    ring
  · show min ((p : Space) 2) (max 0 _) = _
    refine min_eq_left ?_
    obtain ⟨-, -, -, ⟨h2, -⟩ | ⟨i, hi⟩⟩ := p.2
    · exact h2.le.trans (le_max_left _ _)
    · have h3 := height_le_of_coreDistSq_le hi.le
      have hd := (abs_le.1 (abs_handleCoord_le hi.le)).2
      have hc : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
      rw [handleCoord] at hd
      refine le_max_of_le_right ?_
      rw [sumStretched_leftPoint, leftStretch_of_le (by linarith)]
      linarith

theorem rightRetraction_rightPoint (p : standardSurface h) :
    rightRetraction g h (rightPoint g h p) = p := by
  refine space_ext ?_ rfl ?_
  · show 2 * min (max (sumStretched g h (rightPoint g h p)) ((g : ℝ) + 1 / 2) - g)
        (13 * (max (sumStretched g h (rightPoint g h p)) ((g : ℝ) + 1 / 2) - g - 1 / 2))
      / ((h : ℝ) + 1) - 1 = _
    set X := ((h : ℝ) + 1) / 2 * ((p : Space) 0 + 1) with hX
    have hle : (g : ℝ) + 1 / 2 ≤ rightStretch g X := by
      rw [← rightStretch_zero g]
      exact (strictMono_rightStretch g).monotone
        (by nlinarith [(abs_le.1 p.2.1).1, (Nat.cast_nonneg h : (0 : ℝ) ≤ h)])
    have hinv : min (rightStretch g X - g) (13 * (rightStretch g X - g - 1 / 2)) = X := by
      rcases le_total (13 / 24) X with e | e
      · rw [rightStretch_of_ge g e, add_sub_cancel_left, min_eq_left (by linarith)]
      · rw [rightStretch, max_eq_right (by linarith), add_sub_cancel_left,
          min_eq_right (by linarith)]
        ring
    rw [sumStretched_rightPoint, ← hX, max_eq_left hle, hinv, hX]
    field_simp
    ring
  · show min ((p : Space) 2) (max 0 _) = _
    refine min_eq_left ?_
    obtain ⟨-, -, -, ⟨h2, -⟩ | ⟨i, hi⟩⟩ := p.2
    · exact h2.le.trans (le_max_left _ _)
    · have h3 := height_le_of_coreDistSq_le hi.le
      have hd := (abs_le.1 (abs_handleCoord_le hi.le)).1
      have hc : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      rw [handleCoord] at hd
      refine le_max_of_le_right ?_
      rw [sumStretched_rightPoint, rightStretch_of_ge g (by linarith)]
      linarith

theorem leftRetraction_rightPoint (p : standardSurface h) :
    leftRetraction g h (rightPoint g h p) = !₂[1, (p : Space) 1, 0] := by
  have hle : (g : ℝ) + 1 / 2 ≤ sumStretched g h (rightPoint g h p) := by
    rw [sumStretched_rightPoint, ← rightStretch_zero g]
    exact (strictMono_rightStretch g).monotone
      (by nlinarith [(abs_le.1 p.2.1).1, (Nat.cast_nonneg h : (0 : ℝ) ≤ h)])
  refine space_ext ?_ rfl ?_
  · show 2 * max _ _ / ((g : ℝ) + 1) - 1 = 1
    rw [min_eq_right hle, max_eq_right (by linarith)]
    field_simp
    ring
  · show min ((p : Space) 2) (max 0 _) = 0
    rw [max_eq_left (by linarith), min_eq_right p.2.2.2.1]

theorem rightRetraction_leftPoint (p : standardSurface g) :
    rightRetraction g h (leftPoint g h p) = !₂[-1, (p : Space) 1, 0] := by
  have hle : sumStretched g h (leftPoint g h p) ≤ g + 1 / 2 := by
    rw [sumStretched_leftPoint, ← leftStretch_end g]
    exact (strictMono_leftStretch g).monotone
      (by nlinarith [(abs_le.1 p.2.1).2, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  refine space_ext ?_ rfl ?_
  · show 2 * min _ _ / ((h : ℝ) + 1) - 1 = -1
    rw [max_eq_right hle, min_eq_right (by linarith)]
    ring
  · show min ((p : Space) 2) (max 0 _) = 0
    rw [max_eq_left (by linarith), min_eq_right p.2.2.2.1]

variable (g h)

/-- **`A_(g + h) = A_g ⊕ A_h`.** -/
theorem surfaceLagrangian_add :
    surfaceLagrangian (g + h) = (surfaceLagrangian g).map (firstHomologyMap (sumLeft g h)) ⊔
      (surfaceLagrangian h).map (firstHomologyMap (sumRight g h)) := by
  refine le_antisymm (fun c hc => ?_)
    (sup_le (map_surfaceLagrangian_sumLeft g h) (map_surfaceLagrangian_sumRight g h))
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 ((range_sumLeft_sup_range_sumRight (g := g) (h := h)).ge
      (Submodule.mem_top : c ∈ ⊤))
  refine Submodule.add_mem_sup (Submodule.mem_map_of_mem ?_) (Submodule.mem_map_of_mem ?_)
  · exact mem_surfaceLagrangian_of_retraction (sumLeft g h) (sumRight g h) (leftRetraction g h)
      (by unfold leftRetraction sumStretched; fun_prop) mapsTo_leftRetraction
      leftRetraction_leftPoint abs_one leftRetraction_rightPoint hc
  · exact mem_surfaceLagrangian_of_retraction (sumRight g h) (sumLeft g h) (rightRetraction g h)
      (by unfold rightRetraction sumStretched; fun_prop) mapsTo_rightRetraction
      rightRetraction_rightPoint (e := -1) (by simp) rightRetraction_leftPoint
      ((add_comm (firstHomologyMap (sumLeft g h) a) _) ▸ hc)

end FiniteTypeFoundations

end

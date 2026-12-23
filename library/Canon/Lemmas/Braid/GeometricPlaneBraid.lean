/-
Tuples of paths and braids as subsets of `ℂ × [0, 1]`.
-/
import Canon.Braid.PlaneBraid
import Canon.Topology.Knot.Braid

/-!
# Braids as tuples of paths and as subsets of space

A braid is a tuple of paths of the plane (`GeometricBraid`) or the subset of `ℂ × [0, 1]` that these
paths sweep out (`Braid.PlaneBraid`).  Stacking is the same for both.  Two braids whose strands pass
each other in the same way can be deformed into each other.

## Main definitions

* `GeometricBraid.planeBraid`: the subset of `ℂ × [0, 1]` that the strands sweep out.

## Main results

* `GeometricBraid.planeBraid_trans`: stacking.
* `GeometricBraid.homotopic_planeBraid`: a criterion for deformable braids.
-/

open unitInterval Braid

namespace GeometricBraid

variable {n : ℕ}

/-- A strand of a braid as a curve of the complex plane, with the ends moved to `1, …, n`. -/
noncomputable def planeStrand (β : GeometricBraid n) (j : Fin n) (t : I) : ℂ :=
  Complex.equivRealProdCLM.symm (β.strand j t) + 1

theorem planeStrand_eq_iff {β γ : GeometricBraid n} {j k : Fin n} {t u : I} :
    β.planeStrand j t = γ.planeStrand k u ↔ β.strand j t = γ.strand k u :=
  (add_left_inj 1).trans Complex.equivRealProdCLM.symm.injective.eq_iff

theorem planeStrand_zero (β : GeometricBraid n) (j : Fin n) :
    β.planeStrand j 0 = ((j : ℕ) : ℂ) + 1 := by
  rw [planeStrand, (β.strand j).source]
  simp [basePoint, Complex.ext_iff]

theorem planeStrand_one (β : GeometricBraid n) (j : Fin n) :
    β.planeStrand j 1 = ((β.perm j : ℕ) : ℂ) + 1 := by
  rw [planeStrand, (β.strand j).target]
  simp [basePoint, Complex.ext_iff]

theorem isStrandFamily_planeStrand (β : GeometricBraid n) : IsStrandFamily β.planeStrand where
  continuous j := (Complex.equivRealProdCLM.symm.continuous.comp (β.strand j).continuous).add
    continuous_const
  injective t j k h := β.injective t (Complex.equivRealProdCLM.symm.injective (add_right_cancel h))
  range_zero := by simp only [planeStrand_zero, braidEnds]
  range_one := by
    simp only [planeStrand_one, braidEnds]
    exact β.perm.surjective.range_comp fun k : Fin n => ((k : ℕ) : ℂ) + 1

/-- The subset of `ℂ × [0, 1]` that the strands of a braid sweep out. -/
noncomputable def planeBraid (β : GeometricBraid n) : PlaneBraid n :=
  .ofStrands β.isStrandFamily_planeStrand

theorem planeBraid_refl (n : ℕ) : (refl n).planeBraid = .straight n :=
  PlaneBraid.ext (congrArg strandGraph (funext fun j => funext fun _ =>
    (refl n).planeStrand_zero j))

/-- Stacking is the same for tuples of paths and for subsets of space. -/
theorem planeBraid_trans (β γ : GeometricBraid n) :
    (β.trans γ).planeBraid = β.planeBraid.stack γ.planeBraid := by
  have he (j : Fin n) : β.planeStrand j 1 = γ.planeStrand (β.perm j) 0 := by
    rw [planeStrand_one, planeStrand_zero]
  rw [planeBraid, planeBraid, planeBraid, PlaneBraid.stack_ofStrands _ _ β.perm he]
  refine PlaneBraid.ext (congrArg strandGraph (funext fun j => funext fun t => ?_))
  change Complex.equivRealProdCLM.symm (((β.strand j).trans (γ.strand (β.perm j))) t) + 1 =
    PlaneBraid.joinStrands _ _ _ _ j t
  rw [PlaneBraid.joinStrands, Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- A braid run through backwards is the braid turned upside down. -/
theorem planeBraid_eq_reverse {β γ : GeometricBraid n}
    (h : ∀ j t, γ.strand (β.perm j) t = β.strand j (σ t)) :
    γ.planeBraid = β.planeBraid.reverse := by
  refine PlaneBraid.ext (Set.ext fun p => ?_)
  change (∃ j, γ.planeStrand j p.2 = p.1) ↔ ∃ j, β.planeStrand j (σ p.2) = p.1
  rw [← β.perm.exists_congr_right]
  exact exists_congr fun j => by rw [planeStrand_eq_iff.2 (h j p.2)]

/-- The inverse of an elementary braid is the elementary braid run through backwards. -/
theorem strand_generator_symm (i : Fin (n - 1)) (j : Fin n) (t : I) :
    (generator i false).strand ((generator i true).perm j) t =
      (generator i true).strand j (σ t) := by
  have e : ((((generator i true).perm j : Fin n) : ℕ) : ℝ) = j + generatorShift i j ∧
      generatorShift i ((generator i true).perm j : Fin n) = -generatorShift i j := by
    change ((((Equiv.swap (⟨i, _⟩ : Fin n) ⟨i + 1, _⟩ j : Fin n) : ℕ) : ℝ) = _) ∧
      generatorShift i (Equiv.swap (⟨i, _⟩ : Fin n) ⟨i + 1, _⟩ j : Fin n) = _
    simp only [Equiv.swap_apply_def, Fin.ext_iff, generatorShift]
    split_ifs <;> simp_all
  change ((((generator i true).perm j : Fin n) : ℕ) +
    (t : ℝ) * generatorShift i ((generator i true).perm j : Fin n),
      (if false then (-1 : ℝ) else 1) * (t * (1 - t)) *
        generatorShift i ((generator i true).perm j : Fin n)) =
    (((j : ℕ) : ℝ) + (1 - t) * generatorShift i j, (if true then (-1 : ℝ) else 1) *
      ((1 - t) * (1 - (1 - t))) * generatorShift i j)
  rw [e.1, e.2]
  exact Prod.ext (by ring) (by simp only [Bool.false_eq_true, if_false, if_true]; ring)

/-- **A criterion for deformable braids.**  Let `β` and `γ` be braids with the same end points, and
let `d` number the strands by their depths.  Any two strands are next to each other in the same
order in both braids at all times, or the one with the smaller number never lies deeper than the
other.  Then `β` can be deformed into `γ`. -/
theorem homotopic_planeBraid {β γ : GeometricBraid n} (hperm : β.perm = γ.perm) (d : Fin n → ℝ)
    (h : ∀ j k, j ≠ k →
      (∀ t, (β.strand j t).1 < (β.strand k t).1 ∧ (γ.strand j t).1 < (γ.strand k t).1) ∨
      (∀ t, (β.strand k t).1 < (β.strand j t).1 ∧ (γ.strand k t).1 < (γ.strand j t).1) ∨
      (d j < d k ∧
        ∀ t, (β.strand j t).2 ≤ (β.strand k t).2 ∧ (γ.strand j t).2 ≤ (γ.strand k t).2) ∨
      (d k < d j ∧
        ∀ t, (β.strand k t).2 ≤ (β.strand j t).2 ∧ (γ.strand k t).2 ≤ (γ.strand j t).2)) :
    β.planeBraid.Homotopic γ.planeBraid := by
  let X (j : Fin n) (p : I × I) : ℝ × ℝ :=
    ((1 - (p.1 : ℝ)) * (β.strand j p.2).1 + p.1 * (γ.strand j p.2).1,
      (1 - (p.1 : ℝ)) * (β.strand j p.2).2 + p.1 * (γ.strand j p.2).2 +
        p.1 * (1 - p.1) * (p.2 * (1 - p.2)) * d j)
  have hX0 (s : I) (j : Fin n) : X j (s, 0) = basePoint j := by
    simp only [X]
    rw [(β.strand j).source, (γ.strand j).source]
    exact Prod.ext (by simp only [basePoint]; ring) (by simp [basePoint])
  have hX1 (s : I) (j : Fin n) : X j (s, 1) = basePoint (β.perm j) := by
    simp only [X]
    rw [(β.strand j).target, (γ.strand j).target, hperm]
    exact Prod.ext (by simp only [basePoint]; ring) (by simp [basePoint])
  refine ⟨fun j p => Complex.equivRealProdCLM.symm (X j p) + 1, fun j => ?_, fun s => ⟨fun j => ?_,
    fun t j k hjk => ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hβ := (β.strand j).continuous
    have hγ := (γ.strand j).continuous
    exact (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)).add continuous_const
  · have hβ := (β.strand j).continuous
    have hγ := (γ.strand j).continuous
    exact (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)).add continuous_const
  · replace hjk : X j (s, t) = X k (s, t) :=
      Complex.equivRealProdCLM.symm.injective (add_right_cancel hjk)
    by_contra hne
    have hs := s.2.1
    have hs' := s.2.2
    have hx (j k : Fin n) (h : (β.strand j t).1 < (β.strand k t).1 ∧
        (γ.strand j t).1 < (γ.strand k t).1) : X j (s, t) ≠ X k (s, t) := fun e => by
      have e1 := congrArg Prod.fst e
      simp only [X] at e1
      obtain h0 | h0 := hs.eq_or_lt
      · rw [← h0] at e1
        linarith [h.1]
      · linarith [mul_lt_mul_of_pos_left h.2 h0,
          mul_le_mul_of_nonneg_left h.1.le (sub_nonneg.2 hs')]
    have hy (j k : Fin n) (hne : j ≠ k) (hd : d j < d k) (h : (β.strand j t).2 ≤ (β.strand k t).2 ∧
        (γ.strand j t).2 ≤ (γ.strand k t).2) : X j (s, t) ≠ X k (s, t) := fun e => by
      have e2 := congrArg Prod.snd e
      simp only [X] at e2
      have hpos : 0 ≤ (s : ℝ) * (1 - s) * (t * (1 - t)) :=
        mul_nonneg (mul_nonneg hs (sub_nonneg.2 hs')) (mul_nonneg t.2.1 (sub_nonneg.2 t.2.2))
      obtain h0 | h0 := hpos.eq_or_lt
      · simp only [zero_eq_mul, mul_eq_zero, sub_eq_zero] at h0
        obtain (h0 | h0) | h0 | h0 := h0
        · obtain rfl : s = 0 := Subtype.ext h0
          exact hne (β.injective t (by simpa [X] using e))
        · obtain rfl : s = 1 := Subtype.ext h0.symm
          exact hne (γ.injective t (by simpa [X] using e))
        · obtain rfl : t = 0 := Subtype.ext h0
          rw [hX0, hX0] at e
          exact hne (Fin.ext (by simpa [basePoint] using e))
        · obtain rfl : t = 1 := Subtype.ext h0.symm
          rw [hX1, hX1] at e
          exact hne (β.perm.injective (Fin.ext (by simpa [basePoint] using e)))
      · linarith [mul_lt_mul_of_pos_left hd h0, mul_le_mul_of_nonneg_left h.2 hs,
          mul_le_mul_of_nonneg_left h.1 (sub_nonneg.2 hs')]
    obtain h1 | h1 | ⟨hd, h1⟩ | ⟨hd, h1⟩ := h j k hne
    · exact hx j k (h1 t) hjk
    · exact hx k j (h1 t) hjk.symm
    · exact hy j k hne hd (h1 t) hjk
    · exact hy k j (Ne.symm hne) hd (h1 t) hjk.symm
  · have e (j : Fin n) : Complex.equivRealProdCLM.symm (X j (s, 0)) + 1 = β.planeStrand j 0 := by
      rw [hX0, planeStrand, (β.strand j).source]
    simp only [e]
    exact β.isStrandFamily_planeStrand.range_zero
  · have e (j : Fin n) : Complex.equivRealProdCLM.symm (X j (s, 1)) + 1 = β.planeStrand j 1 := by
      rw [hX1, planeStrand, (β.strand j).target]
    simp only [e]
    exact β.isStrandFamily_planeStrand.range_one
  · refine congrArg strandGraph (funext fun j => funext fun t => ?_)
    simp [X, planeStrand]
  · refine congrArg strandGraph (funext fun j => funext fun t => ?_)
    simp [X, planeStrand]

end GeometricBraid

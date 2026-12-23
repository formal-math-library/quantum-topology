/-
A strip of the plane with bands hanging under it, as a space étale over the plane.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Canon.Lemmas.Topology.GraphSheets
import Canon.Lemmas.FactorizationHomology.Orthant

/-!
# A strip with bands, étale over the plane

Let `U i`, for `i < n`, be open subsets of the plane such that no point with second coordinate
above `-1` lies in two of them.  The subset of `ℝ² × ℝ` made of the strip `0 < y < 1` at height
`0` and of the sets `U i` at the heights `(i + 1) * min y 0` is, near each of its points, the
graph of a continuous function over an open subset of the plane: the sets `U i` are glued to the
strip where they meet it and to nothing else, although they may lie over one another.  So its
projection to the plane is a local homeomorphism (`isLocalHomeomorph_bandSheets`).
-/

open Set Topology

universe u

namespace FactorizationHomology

/-- The plane `ℝ²` is homeomorphic to its model space `Orthant ∅`. -/
def planeHomeomorph : EuclideanSpace ℝ (Fin 2) ≃ₜ Orthant ∅ where
  toFun y := ⟨y, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  invFun := Orthant.val
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_id _
  continuous_invFun := Orthant.continuous_val

/-- Each coordinate of the plane is a continuous function. -/
theorem continuous_coord (i : Fin 2) : Continuous fun q : EuclideanSpace ℝ (Fin 2) => q i :=
  (EuclideanSpace.proj i).continuous

/-- The strip `0 < y < 1` at height `0` together with open sets `U i` at the heights
`(i + 1) * min y 0`, no two of which meet above the line `y = -1`, projects to the plane by a
local homeomorphism. -/
theorem isLocalHomeomorph_fst_bandSheets {n : ℕ} {U : Fin n → Set (EuclideanSpace ℝ (Fin 2))}
    (hU : ∀ i, IsOpen (U i)) (hdisj : ∀ i j q, q ∈ U i → q ∈ U j → -1 < q 1 → i = j) :
    IsLocalHomeomorph fun m : ↥{p : EuclideanSpace ℝ (Fin 2) × ℝ |
      (0 < p.1 1 ∧ p.1 1 < 1 ∧ p.2 = 0) ∨
        ∃ i : Fin n, p.1 ∈ U i ∧ p.2 = ((i : ℕ) + 1 : ℝ) * min (p.1 1) 0} => m.1.1 := by
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 1 :=
    (continuous_coord 1).comp continuous_fst
  refine isLocalHomeomorph_fst_of_graph ?_
  rintro p (⟨hp0, hp1, hpz⟩ | ⟨i, hpU, hpz⟩)
  · -- the strip
    refine ⟨{p | 0 < p.1 1 ∧ p.1 1 < 1}, (isOpen_lt continuous_const hc1).inter
      (isOpen_lt hc1 continuous_const), ⟨hp0, hp1⟩, {q | 0 < q 1 ∧ q 1 < 1},
      (isOpen_lt continuous_const (continuous_coord 1)).inter
        (isOpen_lt (continuous_coord 1) continuous_const), fun _ => 0, continuous_const,
      fun q z => ⟨?_, fun h => ⟨Or.inl ⟨h.1.1, h.1.2, h.2⟩, h.1⟩⟩⟩
    rintro ⟨h | ⟨j, _, hz⟩, hW⟩
    · exact ⟨hW, h.2.2⟩
    · refine ⟨hW, ?_⟩
      have h0 : 0 < q 1 := hW.1
      change z = ((j : ℕ) + 1 : ℝ) * min (q 1) 0 at hz
      rw [hz, min_eq_right h0.le, mul_zero]
  · -- the band `i`
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 ∈ U i ∧
        (-1 < p.1 1 ∨ |p.2 - ((i : ℕ) + 1 : ℝ) * p.1 1| < -(p.1 1) / 2)} := by
      refine ((hU i).preimage continuous_fst).inter ((isOpen_lt continuous_const hc1).union ?_)
      exact isOpen_lt (continuous_abs.comp (continuous_snd.sub (continuous_const.mul hc1)))
        (hc1.neg.div_const 2)
    have hgraph : ∀ q : EuclideanSpace ℝ (Fin 2), -1 < q 1 ∨
        |((i : ℕ) + 1 : ℝ) * min (q 1) 0 - ((i : ℕ) + 1 : ℝ) * q 1| < -(q 1) / 2 := by
      intro q
      by_cases h : -1 < q 1
      · exact Or.inl h
      · refine Or.inr ?_
        have h' : q 1 ≤ -1 := not_lt.1 h
        rw [min_eq_left (by linarith), sub_self, abs_zero]
        linarith
    refine ⟨_, hopen, ⟨hpU, ?_⟩, U i, hU i, fun q => ((i : ℕ) + 1 : ℝ) * min (q 1) 0,
      continuous_const.mul ((continuous_coord 1).min continuous_const), fun q z => ⟨?_, ?_⟩⟩
    · rw [hpz]
      exact hgraph p.1
    · rintro ⟨hS, hqU, hW⟩
      change q ∈ U i at hqU
      change -1 < q 1 ∨ |z - ((i : ℕ) + 1 : ℝ) * q 1| < -(q 1) / 2 at hW
      refine ⟨hqU, ?_⟩
      change z = ((i : ℕ) + 1 : ℝ) * min (q 1) 0
      rcases hS with ⟨h0, _, hz⟩ | ⟨j, hqj, hz⟩
      · change 0 < q 1 at h0
        change z = 0 at hz
        rw [hz, min_eq_right h0.le, mul_zero]
      · change q ∈ U j at hqj
        change z = ((j : ℕ) + 1 : ℝ) * min (q 1) 0 at hz
        by_cases hij : j = i
        · rw [hz, hij]
        by_cases hy : 0 ≤ q 1
        · rw [hz, min_eq_right hy, mul_zero, mul_zero]
        exfalso
        have hy' : q 1 < 0 := not_le.1 hy
        rcases hW with hW | hW
        · exact hij (hdisj i j q hqU hqj hW).symm
        · rw [hz, min_eq_left hy'.le, abs_lt] at hW
          have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h).symm
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · have h1 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
            nlinarith [hW.1, hW.2]
          · have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hlt
            nlinarith [hW.1, hW.2]
    · rintro ⟨hqU, hz⟩
      refine ⟨Or.inr ⟨i, hqU, hz⟩, hqU, ?_⟩
      change -1 < q 1 ∨ |z - ((i : ℕ) + 1 : ℝ) * q 1| < -(q 1) / 2
      rw [hz]
      exact hgraph q

/-- The same set in any universe projects to the model space of the plane by a local
homeomorphism. -/
theorem isLocalHomeomorph_bandSheets {n : ℕ} {U : Fin n → Set (EuclideanSpace ℝ (Fin 2))}
    (hU : ∀ i, IsOpen (U i)) (hdisj : ∀ i j q, q ∈ U i → q ∈ U j → -1 < q 1 → i = j) :
    IsLocalHomeomorph fun m : ULift.{u} ↥{p : EuclideanSpace ℝ (Fin 2) × ℝ |
      (0 < p.1 1 ∧ p.1 1 < 1 ∧ p.2 = 0) ∨
        ∃ i : Fin n, p.1 ∈ U i ∧ p.2 = ((i : ℕ) + 1 : ℝ) * min (p.1 1) 0} =>
      (⟨m.down.1.1, fun i hi => absurd hi (Finset.notMem_empty i)⟩ : Orthant ∅) :=
  (planeHomeomorph.isLocalHomeomorph.comp (isLocalHomeomorph_fst_bandSheets hU hdisj)).comp
    Homeomorph.ulift.isLocalHomeomorph

end FactorizationHomology

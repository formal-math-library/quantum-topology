import Canon.CobordismProgram.Strata.Proofs.Excision.Side
import Canon.CobordismProgram.Strata.Proofs.WallShear.Local

/-!
# Framed bordisms with a wall, as a side condition

A continuous family of framed bordisms has a wall when at the points with first coordinate zero
the last vector of the frame has a positive first coordinate and, over an interval of a direction,
the tangent vectors map onto the first coordinate and the times from that direction on.

## Main definitions

* `CobordismProgram.Wall.wallSide n`: framed bordisms with a wall, as a side condition.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow (Opens.value)
open CobordismLow.Tower (IsAlikeAt PointProperty IsPointProperty)
open CobordismProgram.Excision (Side IsAdmissible)
open scoped Topology

noncomputable section

namespace CobordismProgram.Wall

variable (n : ℕ)

/-- At the wall the last vector of the frame points to the positive side. -/
def wallInward : PointProperty (frameType (n + 1) (n + 1)) :=
  fun _ _ _ x p ↦ p.1.1.1 0 = 0 → 0 < (Opens.value x p (Fin.last n)).1 0

/-- At the wall the tangent vectors map onto the first coordinate together with the times from a
direction on: the wall is crossed keeping these times. -/
def leavesWall (i : Fin (n + 1)) : PointProperty (frameType (n + 1) (n + 1)) :=
  fun _ _ _ x p ↦ p.1.1.1 0 = 0 → ∀ (c : ℝ) (w : Fin (n + 1) → ℝ),
    ∃ v ∈ verticalTangent x.family.total p.1, v.1 0 = c ∧ ∀ i', i ≤ i' → v.2 i' = w i'

variable {n}

/-- Where two families look alike they have one value. -/
theorem value_eq_of_isAlikeAt {D : FieldType (n + 1)} {m m' : ℕ} {k k' : Fin (n + 1) → ℕ}
    {a b : SimplexCategory} {x : StructuredFamily (fieldStructure D) m k a} {p : x.family.total}
    {y : StructuredFamily (fieldStructure D) m' k' b} {q : y.family.total}
    (h : IsAlikeAt x p y q) : Opens.value y q = Opens.value x p := by
  have hp : (q.1.1, p.1.2) = p.1 := Prod.ext h.fst_eq rfl
  exact (h.value_eq q.1.1 q.2 (hp.symm ▸ p.2)).trans
    (congrArg (Opens.value x) (Subtype.ext hp))

/-- The first coordinate or a time from a direction on. -/
def wallCoordinate (i : Fin (n + 1)) (o : Option {j : Fin (n + 1) // i ≤ j})
    (v : Ambient (n + 1)) : ℝ :=
  o.elim (v.1 0) fun j ↦ v.2 j

/-- A coordinate of a combination of vectors. -/
theorem wallCoordinate_sum (i : Fin (n + 1)) (o : Option {j : Fin (n + 1) // i ≤ j})
    {ι : Type} [Fintype ι] (c : ι → ℝ) (u : ι → Ambient (n + 1)) :
    wallCoordinate i o (∑ a, c a • u a) = ∑ a, c a * wallCoordinate i o (u a) := by
  cases o <;> simp [wallCoordinate, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

/-- Mapping onto the first coordinate and the later times holds on an open set. -/
theorem isOpen_setOf_surjective_wallCoordinate {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    (σ : BordismFamily (n + 1) m k a.len) (i : Fin (n + 1)) :
    IsOpen {p : σ.total | ∀ (c : ℝ) (w : Fin (n + 1) → ℝ),
      ∃ v ∈ verticalTangent σ.total p.1, v.1 0 = c ∧ ∀ i', i ≤ i' → v.2 i' = w i'} := by
  classical
  refine isOpen_iff_mem_nhds.2 fun p₀ hp₀ ↦ ?_
  have hunit : ∀ o' : Option {j : Fin (n + 1) // i ≤ j}, ∃ u : σ.total → Ambient (n + 1),
      ContinuousAt u p₀ ∧ (∀ᶠ p in 𝓝 p₀, u p ∈ verticalTangent σ.total p.1) ∧
        ∀ o, wallCoordinate i o (u p₀) = if o = o' then 1 else 0 := fun o' ↦ by
    obtain ⟨v, hv, hv0, hvt⟩ := hp₀ (if none = o' then 1 else 0)
      fun j ↦ if h : i ≤ j then (if some ⟨j, h⟩ = o' then 1 else 0) else 0
    obtain ⟨u, hu, hup, huT⟩ := Strata.exists_continuous_tangent σ p₀ hv
    refine ⟨u, hu, huT, fun o ↦ ?_⟩
    rw [hup]
    cases o with
    | none => exact hv0
    | some j => exact (hvt j.1 j.2).trans (dif_pos j.2)
  choose u hu huT huc using hunit
  let M : σ.total → Matrix (Option {j : Fin (n + 1) // i ≤ j})
      (Option {j : Fin (n + 1) // i ≤ j}) ℝ := fun p o o' ↦ wallCoordinate i o (u o' p)
  have hM : ContinuousAt (fun p ↦ (M p).det) p₀ := by
    refine (continuous_id.matrix_det).continuousAt.comp
      (continuousAt_pi.2 fun o ↦ continuousAt_pi.2 fun o' ↦ ?_)
    cases o with
    | none => exact ((continuous_apply 0).comp continuous_fst).continuousAt.comp (hu o')
    | some j => exact ((continuous_apply j.1).comp continuous_snd).continuousAt.comp (hu o')
  have hM1 : M p₀ = 1 := Matrix.ext fun o o' ↦ (huc o' o).trans Matrix.one_apply.symm
  filter_upwards [eventually_all.2 huT,
    hM.eventually_ne (by rw [hM1, Matrix.det_one]; exact one_ne_zero)] with p hT hdet c w
  let r : Option {j : Fin (n + 1) // i ≤ j} → ℝ := fun o ↦ o.elim c fun j ↦ w j.1
  let d := (M p)⁻¹.mulVec r
  have hd : (M p).mulVec d = r := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have hco : ∀ o, wallCoordinate i o (∑ o', d o' • u o' p) = r o := fun o ↦ by
    rw [wallCoordinate_sum, ← hd]
    simp [Matrix.mulVec, dotProduct, M, mul_comm]
  exact ⟨∑ o', d o' • u o' p, Submodule.sum_mem _ fun o' _ ↦ Submodule.smul_mem _ _ (hT o'),
    hco none, fun i' hi' ↦ hco (some ⟨i', hi'⟩)⟩

/-- Pointing to the positive side at the wall is a condition at the points. -/
theorem isPointProperty_wallInward : IsPointProperty (wallInward n) where
  congr h := by simp only [wallInward, value_eq_of_isAlikeAt h, h.fst_eq]
  isOpen x := by
    have hc : Continuous fun p : x.family.total ↦
        (Opens.value x p : Fin (n + 1) → Ambient (n + 1)) (Fin.last n) :=
      (continuous_apply (Fin.last n)).comp
        (x.str : TangentField _ x.family.total).continuous_value
    simp only [wallInward, imp_iff_not_or, Set.ofPred_or]
    exact (isClosed_eq (by fun_prop) continuous_const).isOpen_compl.union
      (isOpen_lt continuous_const (((continuous_apply 0).comp continuous_fst).comp hc))

/-- Leaving the wall inside the later times is a condition at the points. -/
theorem isPointProperty_leavesWall (i : Fin (n + 1)) : IsPointProperty (leavesWall n i) where
  congr h := by simp only [leavesWall, Strata.verticalTangent_eq_of_isAlikeAt h, h.fst_eq]
  isOpen x := by
    rw [show {p : x.family.total | leavesWall n i x p} = {p | p.1.1.1 0 = 0}ᶜ ∪
      {p | ∀ (c : ℝ) (w : Fin (n + 1) → ℝ), ∃ v ∈ verticalTangent x.family.total p.1,
        v.1 0 = c ∧ ∀ i', i ≤ i' → v.2 i' = w i'} from Set.ext fun p ↦ imp_iff_not_or]
    exact (isClosed_eq (by fun_prop) continuous_const).isOpen_compl.union
      (isOpen_setOf_surjective_wallCoordinate x.family i)

variable (n) in
/-- The framed bordisms with a wall: the last vector of the frame points to the positive side at
the wall, and the cuts cross the wall transversally. -/
def wallSide : Side (frameType (n + 1) (n + 1)) where
  everywhere := wallInward n
  overCut := leavesWall n
  isPointProperty_everywhere := isPointProperty_wallInward
  isPointProperty_overCut := isPointProperty_leavesWall

end CobordismProgram.Wall

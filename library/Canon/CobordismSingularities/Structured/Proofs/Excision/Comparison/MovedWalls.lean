import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigMove
import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls

/-!
# Walls composed with moves of strata

Let the strata of each codimension be moved in the coordinates of their doubles, with linear maps
of vectors.  A value over a point is moved by taking its vectors by the linear map there, keeping
its frame, and composing its walls with the moves: a point of a link is sent to the offset of the
moved point of the shallower stratum from the moved point, and a vector to the difference of the
moved vector there and the combination of the moved vectors of the frame.  This commutes with
rotations, so it passes to values.

## Main definitions

* `CobordismSingularities.Structured.Excision.belowPoint k c`: the coordinates of a stratum.
* `CobordismSingularities.Structured.Excision.moveWalls`, `moveRep`, `moveClass`, `moveValue`:
  walls, representatives, classes and values moved.

## Main results

* `CobordismSingularities.Structured.Excision.smul_moveRep`: moves commute with rotations.
* `CobordismSingularities.Structured.Excision.exists_moveValue_eq`: moved values have moved
  representatives.
-/

open Set Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k c : ℕ} {P : Type}

variable (n k c) in
/-- The part of a point or vector in the coordinates of the stratum `c`, with its times. -/
def belowPoint : Ambient n →ₗ[ℝ] Ambient n where
  toFun e := ((stratumCoords k c).indicator e.1, e.2)
  map_add' _ _ := Prod.ext (Set.indicator_add' _ _ _) rfl
  map_smul' t u := Prod.ext (Set.indicator_const_smul _ t u.1) rfl

/-- The part in the coordinates of a stratum. -/
theorem belowPoint_apply (e : Ambient n) :
    belowPoint n k c e = ((stratumCoords k c).indicator e.1, e.2) :=
  rfl

variable (k) in
/-- The walls over the point `x` of the stratum `c` with vectors `v`, composed with the moves. -/
def moveWalls (c : ℕ) (ψ : ℕ → Ambient n → Ambient n)
    (D : ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n) (x : Ambient n) (v : Fin n → Ambient n)
    (o : Walls n) : Walls n :=
  fun j ↦ (fun w ↦ (w.1, ((ψ j (w.2.1 + x.1, x.2)).1 - (ψ c x).1,
    (D j (w.2.1 + x.1, x.2) (((w.2.2, 0) : Ambient n) + boxComb c (withRadial k c v) w.1.2.2) -
      boxComb c (withRadial k c fun d ↦ D c x (v d)) w.1.2.2).1))) '' o j

variable (k) in
/-- A representative over the point `x` moved. -/
def moveRep (ψ : ℕ → Ambient n → Ambient n) (D : ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n)
    (x : Ambient n) (r : Rep P n c) : Rep P n c :=
  ⟨r.frame, fun d ↦ D c x (r.vec d), moveWalls k c ψ D x r.vec r.walls⟩

/-- Rotated walls move to rotated walls. -/
theorem moveWalls_padSMul (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ)
    (ψ : ℕ → Ambient n → Ambient n) (D : ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n)
    (x : Ambient n) (v : Fin n → Ambient n) (o : Walls n) :
    moveWalls k c ψ D x (padSMul g v) (rotWalls g o) = rotWalls g (moveWalls k c ψ D x v o) := by
  have hbox : ∀ u a, boxComb c (withRadial k c (padSMul g u)) a =
      boxComb c (withRadial k c u) (rotBox g⁻¹ a) := fun u a ↦ by
    rw [withRadial_padSMul, boxComb_padSMul]
  have hD : (fun d ↦ D c x (padSMul g v d)) = padSMul g fun d ↦ D c x (v d) :=
    (padSMul_map (D c x) g v).symm
  funext j
  ext ⟨⟨e, u, a⟩, o'⟩
  simp only [moveWalls, hD, hbox, rotWalls, Set.mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨e₀, u₀, a₀⟩, o₀⟩, ho, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := he
    exact ⟨_, ho, rfl⟩
  · rintro ⟨⟨⟨e₀, u₀, a₀⟩, o₀⟩, ho, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := he
    exact ⟨((e₀, (u₀, a)), o₀), ho, rfl⟩

variable [MulAction (Matrix.orthogonalGroup (Fin (n - c)) ℝ) P]

/-- Moves commute with rotations. -/
theorem smul_moveRep (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (ψ : ℕ → Ambient n → Ambient n)
    (D : ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n) (x : Ambient n) (r : Rep P n c) :
    g • moveRep k ψ D x r = moveRep k ψ D x (g • r) :=
  Rep.ext rfl (padSMul_map (D c x) g r.vec) (moveWalls_padSMul g ψ D x r.vec r.walls).symm

variable {X : ConfigShape n k}

/-- A class over the point `x` moved. -/
def moveClass {j : Fin (k + 1)} (ψ : ℕ → Ambient n → Ambient n)
    (D : ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n) (x : Ambient n) (q : StratumValue X j) :
    StratumValue X j :=
  Quotient.map (moveRep k ψ D x) (fun r r' hr ↦ by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 hr
    exact MulAction.orbitRel_apply.2 ⟨g, smul_moveRep g ψ D x r'⟩) q

/-- A value over the point `x` moved. -/
def moveValue (ψ : ℕ → Ambient n → Ambient n) (D : ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n)
    (x : Ambient n) (v : ConfigValue X) : ConfigValue X :=
  ⟨v.1, moveClass ψ D x v.2⟩

/-- The moved value of a representative. -/
@[simp]
theorem moveValue_mkValue (ψ : ℕ → Ambient n → Ambient n)
    (D : ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n) (x : Ambient n) (j : Fin (k + 1))
    (r : StratumRep X j) : moveValue ψ D x (mkValue j r) = mkValue j (moveRep k ψ D x r) :=
  rfl

/-- A moved value has the moved representatives. -/
theorem exists_moveValue_eq {ψ : ℕ → Ambient n → Ambient n}
    {D : ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n} {x : Ambient n} {v : ConfigValue X}
    {j : Fin (k + 1)} {r' : StratumRep X j} (h : moveValue ψ D x v = mkValue j r') :
    ∃ r, v = mkValue j r ∧ moveRep k ψ D x r = r' := by
  obtain ⟨j₀, r₀, rfl⟩ := exists_mkValue v
  rw [moveValue_mkValue] at h
  obtain rfl : j₀ = j := congrArg Sigma.fst h
  obtain ⟨g, hg⟩ := mkValue_eq_iff.1 h.symm
  exact ⟨g • r₀, (mkValue_eq_iff.2 ⟨g, rfl⟩).symm, (smul_moveRep g ψ D x r₀).symm.trans hg⟩

end CobordismSingularities.Structured.Excision

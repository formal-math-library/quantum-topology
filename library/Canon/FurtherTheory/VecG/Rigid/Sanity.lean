import Canon.FurtherTheory.VecG.Rigid
import Canon.Lemmas.FurtherTheory.ToricCode.Transpose
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.DualCoend
import Canon.Lemmas.TensorCat.VecG.NonUnitary
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for the duals in `Vec_G^ω`

For every group, cocycle and ring of scalars: the dual of `δ_g` is `δ_{g⁻¹}` on both sides and no
other line, the dual of the dual is the object, the coevaluations of lines are identities and the
evaluations of lines are isomorphisms. The zigzag identity alone forces the scalar of the
evaluation once the coevaluation is the identity; for a cocycle on `ℤ/3` it is not the value
`ω(g, g⁻¹, g)`. For the infinite cyclic group a line is not self-dual, and the discrete category
of a monoid, the category of lines, has duals exactly when the monoid is a group.
-/

namespace FurtherTheory.VecGRigidSanity

universe u v

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG groupCohomology

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The duality of `X` with its right dual. -/
abbrev rightData (X : TensorCat.VecG k ω) : HasRightDual X :=
  (FurtherTheory.VecG.rigidCategory ω).toRightRigidCategory.rightDual X

/-- The duality of `X` with its left dual. -/
abbrev leftData (X : TensorCat.VecG k ω) : HasLeftDual X :=
  (FurtherTheory.VecG.rigidCategory ω).toLeftRigidCategory.leftDual X

/-- The dual of the line of degree `g` is the line of degree `g⁻¹`, on either side. -/
theorem dual_single (g : G) :
    (rightData (single k ω g)).rightDual = single k ω g⁻¹ ∧
      (leftData (single k ω g)).leftDual = single k ω g⁻¹ :=
  ⟨rfl, rfl⟩

/-- Twice the dual is the object, and so is the left dual of the right dual. -/
theorem dual_dual (X : TensorCat.VecG k ω) :
    (rightData (rightData X).rightDual).rightDual = X ∧
      (leftData (rightData X).rightDual).leftDual = X := by
  have h : Obj.of k ω X.ι (fun i => ((X.deg i)⁻¹)⁻¹) = X := by
    rw [funext (fun i => inv_inv (X.deg i))]
    rfl
  exact ⟨h, h⟩

/-- The duals are those of the lemmas on graded vector spaces. -/
theorem rigidCategory_eq :
    FurtherTheory.VecG.rigidCategory ω = VecG.instRigidCategory :=
  rfl

/-- The coevaluation of the right duality is the sum of the pairs of dual basis vectors. -/
theorem rightCoev_apply (X : TensorCat.VecG k ω) (u : PUnit) (i j : X.ι) :
    mat (rightData X).exact.coevaluation' u (i, j) = if i = j then 1 else 0 :=
  rfl

/-- The coevaluation of the left duality is the sum of the pairs of dual basis vectors. -/
theorem leftCoev_apply (X : TensorCat.VecG k ω) (u : PUnit) (i j : X.ι) :
    mat (leftData X).exact.coevaluation' u (i, j) = if i = j then 1 else 0 :=
  rfl

/-- On lines both coevaluations are the identity of the one-dimensional space. -/
theorem coev_single (g : G) (u : PUnit) (i j : PUnit) :
    mat (rightData (single k ω g)).exact.coevaluation' u (i, j) = 1 ∧
      mat (leftData (single k ω g)).exact.coevaluation' u (i, j) = 1 :=
  ⟨(rightCoev_apply _ _ _ _).trans (if_pos rfl), (leftCoev_apply _ _ _ _).trans (if_pos rfl)⟩

/-- In a duality of the lines `δ_g`, `δ_h` with identity coevaluation the zigzag identity
determines the evaluation: its scalar times `ω(g, h, g)` is the scalar of the two unitors. -/
theorem evaluation_forced (g h : G) (p : ExactPairing (single k ω g) (single k ω h))
    (hc : ∀ u i j, mat p.coevaluation' u (i, j) = 1) (i j : PUnit) (u : PUnit) :
    (ω.1 g h g : k) * mat p.evaluation' (i, j) u =
      (((ω.1 1 1 g)⁻¹ * (ω.1 g 1 1)⁻¹ : kˣ) : k) := by
  have e := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit))
    p.evaluation_coevaluation'
  rw [mat_leftUnitor_hom_comp, mat_rightUnitor_inv, mat_comp_apply] at e
  change (∑ x : (PUnit.{1} × PUnit.{1}) × PUnit.{1}, _) = _ at e
  rw [Finset.sum_eq_single ((PUnit.unit, PUnit.unit), PUnit.unit)
    (fun b _ hb => absurd (Subsingleton.elim _ _) hb) (fun h => absurd (Finset.mem_univ _) h)] at e
  rw [mat_whiskerRight, mat_associator_hom_comp, mat_whiskerLeft] at e
  obtain ⟨⟩ := i
  obtain ⟨⟩ := j
  obtain ⟨⟩ := u
  simpa [hc] using e

/-- Every duality of the lines `δ_g`, `δ_{g⁻¹}` with identity coevaluation has the evaluation of
the right duality. -/
theorem evaluation_eq_rightEv (g : G) (p : ExactPairing (single k ω g) (single k ω g⁻¹))
    (hc : ∀ u i j, mat p.coevaluation' u (i, j) = 1) (i j u : PUnit) :
    mat p.evaluation' (i, j) u = mat (rightData (single k ω g)).exact.evaluation' (i, j) u :=
  (ω.1 g g⁻¹ g).isUnit.mul_left_cancel ((evaluation_forced g g⁻¹ p hc i j u).trans
    (evaluation_forced g g⁻¹ (rightData (single k ω g)).exact
      (fun u i j => (coev_single g u i j).1) i j u).symm)

/-- For a normalised cocycle the evaluation `δ_{g⁻¹} ⊗ δ_g ⟶ 𝟙` is `ω(g, g⁻¹, g)⁻¹`. -/
theorem rightEv_single (hω : ∀ a b, ω.1 a 1 b = 1) (g : G) (i j u : PUnit) :
    mat (rightData (single k ω g)).exact.evaluation' (i, j) u = ((ω.1 g g⁻¹ g)⁻¹ : kˣ) := by
  have h1 : ω.1 1 1 g = 1 := hω 1 g
  have h2 : ω.1 g 1 1 = 1 := hω g 1
  have e := evaluation_forced g g⁻¹ (rightData (single k ω g)).exact
    (fun u i j => (coev_single g u i j).1) i j u
  rw [h1, h2, inv_one, one_mul, Units.val_one] at e
  exact (Units.inv_eq_of_mul_eq_one_right e).symm

/-- For a normalised cocycle the evaluation `δ_g ⊗ δ_{g⁻¹} ⟶ 𝟙` is `ω(g, g⁻¹, g)`. -/
theorem leftEv_single (hω : ∀ a b, ω.1 a 1 b = 1) (g : G) (i j u : PUnit) :
    mat (leftData (single k ω g)).exact.evaluation' (i, j) u = (ω.1 g g⁻¹ g : k) := by
  have h1 : ω.1 1 1 g⁻¹ = 1 := hω 1 _
  have h2 : ω.1 g⁻¹ 1 1 = 1 := hω _ 1
  have e := evaluation_forced g⁻¹ g (leftData (single k ω g)).exact
    (fun u i j => (coev_single g u i j).2) i j u
  rw [h1, h2, inv_one, one_mul, Units.val_one] at e
  have z : ω.1 g g⁻¹ g * ω.1 g⁻¹ g g⁻¹ = 1 := by
    have z := IsMulCocycle₃B.map_inv_zigzag ω.2 g
    rwa [hω 1 g, hω g 1, h1, h2, one_mul, mul_one, mul_one] at z
  have z' : (ω.1 g g⁻¹ g : k) * (ω.1 g⁻¹ g g⁻¹ : k) = 1 := by
    rw [← Units.val_mul, z, Units.val_one]
  calc mat (leftData (single k ω g)).exact.evaluation' (i, j) u
      = (ω.1 g g⁻¹ g : k) * (ω.1 g⁻¹ g g⁻¹ : k) *
          mat (leftData (single k ω g)).exact.evaluation' (i, j) u := by rw [z', one_mul]
    _ = (ω.1 g g⁻¹ g : k) := by rw [mul_assoc, e, mul_one]

/-- The generator of the group with three elements. -/
abbrev gen : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1

/-- The cocycle of `ℤ/3` is normalised. -/
theorem stretchedCocycle_normalised (a b : Multiplicative (ZMod 3)) :
    stretchedCocycle.1 a 1 b = 1 := by
  rw [IsMulCocycle₃B.map_one_mid stretchedCocycle.2, stretchedCocycle_one_one_right,
    stretchedCocycle_one_one, one_mul]

/-- For that cocycle `ω(g, g⁻¹, g)` is `1 / 2` at the generator. -/
theorem stretchedCocycle_zigzag : (stretchedCocycle.1 gen gen⁻¹ gen : ℂ) = 1 / 2 := by
  have h1 : stretchedCochain gen⁻¹ gen = 1 := if_neg (fun h => absurd h.2 (by decide))
  have h2 : stretchedCochain gen (gen⁻¹ * gen) = 1 := if_neg (fun h => absurd h.2 (by decide))
  have h3 : stretchedCochain (gen * gen⁻¹) gen = 1 := if_neg (fun h => absurd h.1 (by decide))
  have h4 : stretchedCochain gen gen⁻¹ = Units.mk0 2 two_ne_zero := if_pos ⟨rfl, by decide⟩
  rw [stretchedCocycle, coboundaryCocycle_apply, h1, h2, h3, h4]
  simp

/-- For that cocycle the two evaluations of the generating line are `2` and `1 / 2`, so the
first is not `ω(g, g⁻¹, g)`. -/
theorem ev_stretchedCocycle (i j u : PUnit) :
    mat (rightData (single ℂ stretchedCocycle gen)).exact.evaluation' (i, j) u = 2 ∧
      mat (leftData (single ℂ stretchedCocycle gen)).exact.evaluation' (i, j) u = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [rightEv_single stretchedCocycle_normalised, Units.val_inv_eq_inv_val,
      stretchedCocycle_zigzag]
    norm_num
  · rw [leftEv_single stretchedCocycle_normalised, stretchedCocycle_zigzag]

/-- No duality of that line has identity coevaluation and the evaluation `ω(g, g⁻¹, g)`. -/
theorem not_exists_printed_evaluation :
    ¬ ∃ p : ExactPairing (single ℂ stretchedCocycle gen) (single ℂ stretchedCocycle gen⁻¹),
      (∀ u i j, mat p.coevaluation' u (i, j) = 1) ∧
        ∀ i j u, mat p.evaluation' (i, j) u = (stretchedCocycle.1 gen gen⁻¹ gen : ℂ) := by
  rintro ⟨p, hc, he⟩
  have e := evaluation_forced gen gen⁻¹ p hc PUnit.unit PUnit.unit PUnit.unit
  rw [he, stretchedCocycle_one_one, stretchedCocycle_one_one_right,
    stretchedCocycle_zigzag] at e
  norm_num at e

/-- The evaluation of a line is invertible, so the line is an invertible object. -/
theorem isUnit_rightEv_single (g : G) (i j u : PUnit) :
    IsUnit (mat (rightData (single k ω g)).exact.evaluation' (i, j) u) := by
  have e := evaluation_forced g g⁻¹ (rightData (single k ω g)).exact
    (fun u i j => (coev_single g u i j).1) i j u
  exact isUnit_of_mul_isUnit_right (e ▸ Units.isUnit _)

/-- The transpose of a morphism for these duals has the transposed matrix. -/
theorem mat_rightDual_map {X Y : TensorCat.VecG k ω} (f : X ⟶ Y) (b : Y.ι) (a : X.ι) :
    mat (X := (rightData Y).rightDual) (Y := (rightData X).rightDual)
      (@rightAdjointMate _ _ _ X Y (rightData X) (rightData Y) f) b a = mat f a b :=
  FurtherTheory.mat_rightAdjointMate f b a

/-- The transpose for the left duals has the transposed matrix too. -/
theorem mat_leftDual_map {H : Type} [Group H] {η : mulCocycles₃ H kˣ}
    {X Y : TensorCat.VecG k η} (f : X ⟶ Y) (b : Y.ι) (a : X.ι) :
    mat (X := (leftData Y).leftDual) (Y := (leftData X).leftDual)
      (@leftAdjointMate _ _ _ X Y (leftData X) (leftData Y) f) b a = mat f a b :=
  VecG.mat_leftAdjointMate f b a

/-- The line of degree `h` is no dual of the line of degree `g` unless `h = g⁻¹`. -/
theorem isEmpty_exactPairing {K : Type u} [Field K] {η : mulCocycles₃ G Kˣ} {g h : G}
    (hgh : h ≠ g⁻¹) : IsEmpty (ExactPairing (single K η g) (single K η h)) :=
  ⟨fun p => hgh (single_iso_iff.1 ⟨rightDualIso p (rightData (single K η g)).exact⟩)⟩

/-- The dual of the line of degree `g` is isomorphic to the line of degree `g⁻¹` alone. -/
theorem dual_single_iso_iff {K : Type u} [Field K] {η : mulCocycles₃ G Kˣ} {g h : G} :
    Nonempty ((rightData (single K η g)).rightDual ≅ single K η h) ↔ g⁻¹ = h := by
  rw [(dual_single g).1]
  exact single_iso_iff

/-- Over the infinite cyclic group the line of degree `1` is not its own dual. -/
theorem not_selfDual_int :
    IsEmpty (ExactPairing (single ℂ (1 : mulCocycles₃ (Multiplicative ℤ) ℂˣ)
      (Multiplicative.ofAdd 1)) (single ℂ _ (Multiplicative.ofAdd 1))) :=
  isEmpty_exactPairing (by decide)

/-- The category of lines of a monoid, the discrete one, has duals exactly when the monoid is a
group. -/
theorem nonempty_rightRigid_discrete_iff (M : Type u) [Monoid M] :
    (∀ m : Discrete M, Nonempty (HasRightDual m) ∧ Nonempty (HasLeftDual m)) ↔
      ∀ m : M, IsUnit m := by
  constructor
  · intro h m
    obtain ⟨⟨d⟩, -⟩ := h ⟨m⟩
    exact ⟨⟨m, d.rightDual.as, (Discrete.eq_of_hom d.exact.coevaluation').symm,
      Discrete.eq_of_hom d.exact.evaluation'⟩, rfl⟩
  · intro h m
    obtain ⟨n, hn⟩ := h m.as
    exact
      ⟨⟨{ rightDual := ⟨(n⁻¹ : Mˣ)⟩
          exact :=
            { coevaluation' := Discrete.eqToHom (by simp [← hn])
              evaluation' := Discrete.eqToHom (by simp [← hn])
              coevaluation_evaluation' := Subsingleton.elim _ _
              evaluation_coevaluation' := Subsingleton.elim _ _ } }⟩,
        ⟨{ leftDual := ⟨(n⁻¹ : Mˣ)⟩
           exact :=
            { coevaluation' := Discrete.eqToHom (by simp [← hn])
              evaluation' := Discrete.eqToHom (by simp [← hn])
              coevaluation_evaluation' := Subsingleton.elim _ _
              evaluation_coevaluation' := Subsingleton.elim _ _ } }⟩⟩

end FurtherTheory.VecGRigidSanity

/-
The cone at a block of the family of a grid, in block form.
-/
import Canon.Lemmas.Dowlin.BlockGridWeights
import Canon.Lemmas.Dowlin.BlockMatrix
import Canon.Lemmas.Dowlin.Family.Operations
import Canon.Lemmas.Dowlin.Family.Push
import Canon.Lemmas.Dowlin.InterpolatedMap

/-!
# The cone at a block in block form

The family of a grid with blocks is read along an injection of blocks.  At a block, its two values
are `boundaryA`, `boundaryB` of the block algebra, the map between them is the interpolated map,
and the matrix of the cone is that of the interpolated cone
(`Dowlin.BlockGrid.cone_mat_eq_coordMatrix`).

## Main declarations

* `Dowlin.BlockGrid.pushWeight`, `Dowlin.BlockGrid.pushBlock`.
* `Dowlin.BlockGrid.mapHom`: the morphism of a change of rings.
* `Dowlin.BlockGrid.cone_mat_eq_coordMatrix`.
-/

open Finset Function Grid Matrix

namespace BlockAlgebra

variable {R R' : Type*} [CommRing R] [CommRing R'] {X Y X' Y' : Type*} [AddCommGroup X]
  [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup X'] [Module R' X'] [AddCommGroup Y']
  [Module R' Y'] {σ : R →+* R'} {B : BlockAlgebra R X Y} {B' : BlockAlgebra R' X' Y'}
  (f : Hom σ B B')

/-- The first divided difference is natural. -/
theorem Hom.slopeA (e : R) (v : X × Y) :
    f.onPair (B.slopeA e v) = B'.slopeA (σ e) (f.onPair v) := by
  obtain ⟨x, y⟩ := v
  simp [BlockAlgebra.slopeA, f.psiP, f.psiQ, f.north, f.south, f.west, f.east, f.inner]

/-- The second divided difference is natural. -/
theorem Hom.slopeB (e : R) (v : X × Y) :
    f.onPair (B.slopeB e v) = B'.slopeB (σ e) (f.onPair v) := by
  obtain ⟨x, y⟩ := v
  simp [BlockAlgebra.slopeB, f.phiR, f.phiS, f.north, f.south, f.west, f.east, f.inner]

end BlockAlgebra

namespace Dowlin

open MvPolynomial

/-- The divided difference at a block is evaluated entry by entry. -/
private theorem Family.evalDiff_eq_map {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (F : Family R m ι) (κ : R) (j : Fin m) (c : Fin m → Bool) (b : Bool) :
    F.evalDiff κ j c b = ((F.mat (update c j b)).map (divDiff j)).map
      (substVar j (C (κ * F.slope j (!b)))).toRingHom := by
  rw [Family.evalDiff, Matrix.map_map]
  rfl

namespace BlockGrid

variable {A : Type} [CommRing A] [Invertible (2 : A)] {n k m : ℕ} (G : BlockGrid A n k)
  {e : Fin k → Fin m} (he : Injective e) (S : SignAssignment n) (j : Fin k) (c : Fin m → Bool)

/-- The weights of the family read along `e`. -/
noncomputable def pushWeight (e : Fin k → Fin m) (c : Fin m → Bool) :
    Fin n × Fin n → MvPolynomial (Fin m) A :=
  G.weightAt C G.mid (c ∘ e) (X ∘ e)

/-- The matrices of the family read along `e`. -/
theorem push_family_mat :
    ((G.family S).push e he).mat c = weightedMatrix S (G.pushWeight e c) := by
  rw [Family.push_mat, show ((rename (R := A) e) : _ → _) = (rename (R := A) e).toRingHom from rfl,
    map_family_mat, pushWeight]
  congr 2
  · ext a
    simp
  · funext t
    simp

/-- The block algebra at a block of the grid, over polynomials. -/
noncomputable def pushBlock (e : Fin k → Fin m) :
    BlockAlgebra (MvPolynomial (Fin m) A) (ThroughState (G.point j) →₀ MvPolynomial (Fin m) A)
      (OffState (G.point j) →₀ MvPolynomial (Fin m) A) :=
  blockAlgebra (G.point j) S (G.pushWeight e c) G.two_le

include he in
/-- The choice of the block itself is not seen outside it. -/
theorem offBlock_pushWeight_update (b : Bool) :
    offBlock (G.pushWeight e (update c (e j) b)) (G.point j) =
      offBlock (G.pushWeight e c) (G.point j) :=
  G.offBlock_weightAt_congr C G.mid j
    (fun t ht => by simp [update_of_ne (he.ne ht)]) fun _ _ => rfl

/-- A change of rings of the weights is a morphism of block algebras. -/
noncomputable def mapHom {P P' : Type} [CommRing P] [CommRing P'] (σ : P →+* P')
    (z : Fin n × Fin n) (hn : 2 ≤ n) {w : Fin n × Fin n → P} {w' : Fin n × Fin n → P'}
    (h : σ ∘ offBlock w z = offBlock w' z) :
    BlockAlgebra.Hom σ (blockAlgebra z S w hn) (blockAlgebra z S w' hn) :=
  blockAlgebraHom σ S z hn (g := fun _ => 1)
    (fun r => by rw [mul_one, one_mul, map_cellWeight, h])
    (fun i _ => by rw [rowProd, rowProd, ← h, map_prod]; rfl)
    (fun i _ => by rw [colProd, colProd, ← h, map_prod]; rfl)

include he in
/-- The substitution at the variable of the block fixes the weights outside it. -/
theorem substVar_comp_offBlock (x : MvPolynomial (Fin m) A) :
    (substVar (e j) x).toRingHom ∘ offBlock (G.pushWeight e c) (G.point j) =
      offBlock (G.pushWeight e c) (G.point j) := by
  have h : (substVar (e j) x).toRingHom ∘ G.pushWeight e c =
      G.weightAt C G.mid (c ∘ e) ((substVar (e j) x).toRingHom ∘ X ∘ e) := by
    rw [pushWeight, map_weightAt]
    congr 1
    ext a
    simp
  have key := G.offBlock_weightAt_congr C G.mid j (c := c ∘ e) (c' := c ∘ e)
    (v := (substVar (e j) x).toRingHom ∘ X ∘ e) (v' := X ∘ e) (fun _ _ => rfl)
    fun t ht => by simp [substVar_X_of_ne (he.ne ht)]
  rw [← h] at key
  refine Eq.trans ?_ key
  funext y
  simp only [Function.comp_apply, offBlock, apply_ite (substVar (e j) x).toRingHom, map_one]

/-- The morphism of the substitution at the variable of the block. -/
noncomputable def substHom (x : MvPolynomial (Fin m) A) :
    BlockAlgebra.Hom (substVar (e j) x).toRingHom (G.pushBlock S j c e) (G.pushBlock S j c e) :=
  mapHom S _ _ G.two_le (G.substVar_comp_offBlock he j c x)

/-- A change of rings acts on a matrix of maps entry by entry. -/
theorem map_coordMatrix {P P' : Type} [CommRing P] [CommRing P'] (σ : P →+* P')
    {z : Fin n × Fin n} {hn : 2 ≤ n} {w : Fin n × Fin n → P} {w' : Fin n × Fin n → P'}
    (h : σ ∘ offBlock w z = offBlock w' z)
    {f : ((ThroughState z →₀ P) × (OffState z →₀ P)) →ₗ[P]
      (ThroughState z →₀ P) × (OffState z →₀ P)}
    {f' : ((ThroughState z →₀ P') × (OffState z →₀ P')) →ₗ[P']
      (ThroughState z →₀ P') × (OffState z →₀ P')}
    (hf : ∀ v, (mapHom S σ z hn h).onPair (f v) = f' ((mapHom S σ z hn h).onPair v)) :
    (coordMatrix (stateCoords z) (stateCoords z) f).map σ =
      coordMatrix (stateCoords z) (stateCoords z) f' := by
  have := coordMatrix_semiconj (stateCoords z) (stateCoords z) σ (g := fun _ => 1)
    (g' := fun _ => 1) (gaugeMap_stateCoords z σ fun _ => 1)
    (gaugeMap_stateCoords z σ fun _ => 1) hf
  simpa using this.symm

include he in
/-- The matrices of the two choices at the block in block form. -/
theorem push_mat_update (b : Bool) :
    ((G.family S).push e he).mat (update c (e j) b) =
      coordMatrix (stateCoords (G.point j)) (stateCoords (G.point j))
        (bif b then (G.pushBlock S j c e).boundary 1 1 (C (G.mid j) + X (e j))
            (C (G.mid j) - X (e j))
          else (G.pushBlock S j c e).boundary (C (G.mid j) + X (e j))
            (C (G.mid j) - X (e j)) 1 1) := by
  rw [push_family_mat, coordMatrix_boundary _ S G.two_le (G.offBlock_pushWeight_update he j c b)]
  have h := G.weightAt_point C G.mid j (c := update c (e j) b ∘ e) (v := X ∘ e)
  simp only [Prod.ext_iff] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only [pushWeight] at h₁ h₂ h₃ h₄ ⊢
  rw [h₁, h₂, h₃, h₄]
  cases b <;> simp [choiceValues, pushBlock, pushWeight]

/-- The middle is a half of the total. -/
theorem invOf_two_mul_total :
    C ⅟2 * (G.pushBlock S j c e).total = C (G.mid j) := by
  simp [BlockAlgebra.total, pushBlock, pushWeight, blockAlgebra, mid, upperRow, lowerRow, leftCol,
    rightCol, G.rowProd_weightAt C G.mid j (i := (G.point j).2) (by simp [pointRows]),
    G.rowProd_weightAt C G.mid j (i := predCircle (G.point j).2) (by simp [pointRows]),
    G.colProd_weightAt C G.mid j (i := (G.point j).1) (by simp [pointCols]),
    G.colProd_weightAt C G.mid j (i := predCircle (G.point j).1) (by simp [pointCols])]

/-- The coefficient of the variable in the square is the slope, first choice. -/
theorem squareSlopeA_pushBlock :
    (G.pushBlock S j c e).squareSlopeA = C (G.slope j false) := by
  simp [BlockAlgebra.squareSlopeA, pushBlock, pushWeight, blockAlgebra, slope, upperRow, lowerRow,
    leftCol, rightCol,
    G.rowProd_weightAt C G.mid j (i := (G.point j).2) (by simp [pointRows]),
    G.rowProd_weightAt C G.mid j (i := predCircle (G.point j).2) (by simp [pointRows]),
    G.colProd_weightAt C G.mid j (i := (G.point j).1) (by simp [pointCols]),
    G.colProd_weightAt C G.mid j (i := predCircle (G.point j).1) (by simp [pointCols])]
  ring

/-- The coefficient of the variable in the square is the slope, second choice. -/
theorem squareSlopeB_pushBlock :
    (G.pushBlock S j c e).squareSlopeB = C (G.slope j true) := by
  simp [BlockAlgebra.squareSlopeB, pushBlock, pushWeight, blockAlgebra, slope, upperRow, lowerRow,
    leftCol, rightCol,
    G.rowProd_weightAt C G.mid j (i := (G.point j).2) (by simp [pointRows]),
    G.rowProd_weightAt C G.mid j (i := predCircle (G.point j).2) (by simp [pointRows]),
    G.colProd_weightAt C G.mid j (i := (G.point j).1) (by simp [pointCols]),
    G.colProd_weightAt C G.mid j (i := predCircle (G.point j).1) (by simp [pointCols])]
  ring

/-- The slope of the block is kept. -/
theorem push_slope : ((G.family S).push e he).slope (e j) = G.slope j :=
  he.extend_apply _ _ _

include he in
/-- **The values at the block** are `boundaryA`, `boundaryB`. -/
theorem evalMat_push (b : Bool) :
    ((G.family S).push e he).evalMat ⅟2 (e j) c b =
      coordMatrix (stateCoords (G.point j)) (stateCoords (G.point j))
        (bif b then (G.pushBlock S j c e).boundaryB else (G.pushBlock S j c e).boundaryA) := by
  set B := G.pushBlock S j c e with hB
  have hC : ((C (2 : A) : MvPolynomial (Fin m) A)) * C ⅟2 = 1 := by
    rw [← C_mul, mul_invOf_self, C_1]
  rw [map_ofNat] at hC
  rw [Family.evalMat, push_mat_update G he S j c b,
    show ((substVar (e j) (C (⅟2 * ((G.family S).push e he).slope (e j) (!b)))) : _ → _) =
      (substVar (e j) (C (⅟2 * ((G.family S).push e he).slope (e j) (!b)))).toRingHom from rfl]
  refine map_coordMatrix S _ (hn := G.two_le) (G.substVar_comp_offBlock he j c _) fun v => ?_
  change (G.substHom he S j c _).onPair _ = _
  have ht := G.invOf_two_mul_total S j c (e := e)
  have hA := G.squareSlopeA_pushBlock S j c (e := e)
  have hb := G.squareSlopeB_pushBlock S j c (e := e)
  rw [← hB] at ht hA hb
  simp only [BlockAlgebra.total, BlockAlgebra.squareSlopeA, BlockAlgebra.squareSlopeB] at ht hA hb
  cases b
  · rw [cond_false, cond_false, (G.substHom he S j c _).boundary]
    simp only [map_add, map_sub, map_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substVar_C,
      substVar_X_self, push_slope, Bool.not_false, map_mul, BlockAlgebra.boundaryA]
    rw [← hb, ← ht]
    congr 2
    · linear_combination (B.rN + B.cE) * hC
    · linear_combination (B.rS + B.cW) * hC
  · rw [cond_true, cond_true, (G.substHom he S j c _).boundary]
    simp only [map_add, map_sub, map_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substVar_C,
      substVar_X_self, push_slope, Bool.not_true, map_mul, BlockAlgebra.boundaryB]
    rw [← hA, ← ht]
    congr 2
    · linear_combination (B.rN + B.cW) * hC
    · linear_combination (B.rS + B.cE) * hC

include he in
/-- The divided differences at the block are the slopes of the block algebra. -/
theorem evalDiff_push (b : Bool) :
    ((G.family S).push e he).evalDiff ⅟2 (e j) c b =
      coordMatrix (stateCoords (G.point j)) (stateCoords (G.point j))
        (bif b then (G.pushBlock S j c e).slopeB (C ⅟2 * (G.pushBlock S j c e).squareSlopeA)
          else (G.pushBlock S j c e).slopeA (C ⅟2 * (G.pushBlock S j c e).squareSlopeB)) := by
  set B := G.pushBlock S j c e with hB
  set st := stateCoords (A := MvPolynomial (Fin m) A) (G.point j)
  set K := bif b then B.slopeB (X (e j)) else B.slopeA (X (e j)) with hK
  set M := ((G.family S).push e he).mat (update c (e j) b) with hM
  have h0 : M.map (substVar (e j) 0) = coordMatrix st st
      (bif b then B.boundary 1 1 (C (G.mid j)) (C (G.mid j))
        else B.boundary (C (G.mid j)) (C (G.mid j)) 1 1) := by
    rw [hM, push_mat_update G he S j c b,
      show ((substVar (e j) (0 : MvPolynomial (Fin m) A)) : _ → _) =
        (substVar (e j) (0 : MvPolynomial (Fin m) A)).toRingHom from rfl]
    refine map_coordMatrix S _ (hn := G.two_le) (G.substVar_comp_offBlock he j c _) fun v => ?_
    change (G.substHom he S j c 0).onPair _ = _
    cases b <;> simp only [cond_true, cond_false] <;>
      rw [(G.substHom he S j c 0).boundary] <;>
      simp only [map_add, map_sub, map_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substVar_C,
        substVar_X_self, add_zero, sub_zero] <;> rfl
  have h1 : M.map (divDiff (e j)) = coordMatrix st st K := by
    have h2 : M = M.map (substVar (e j) 0) + (X (e j) : MvPolynomial (Fin m) A) •
        coordMatrix st st K := by
      rw [h0, hM, push_mat_update G he S j c b, ← coordMatrix_smul, ← coordMatrix_add]
      refine congrArg _ (LinearMap.ext fun v => ?_)
      cases b
      · simpa [hK] using B.boundary_eq_add_slopeA (C (G.mid j)) (X (e j)) v
      · simpa [hK] using B.boundary_eq_add_slopeB (C (G.mid j)) (X (e j)) v
    refine Matrix.ext fun x y => eq_of_X_mul_eq (j := e j) ?_
    have h3 := congrFun (congrFun h2 x) y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h3
    rw [Matrix.map_apply, X_mul_divDiff]
    linear_combination h3
  have hdef : ((G.family S).push e he).evalDiff ⅟2 (e j) c b = (M.map (divDiff (e j))).map
      (substVar (e j) (C (⅟2 * ((G.family S).push e he).slope (e j) (!b)))).toRingHom :=
    Family.evalDiff_eq_map _ _ _ _ _
  rw [hdef, h1]
  refine map_coordMatrix S _ (hn := G.two_le) (G.substVar_comp_offBlock he j c _) fun v => ?_
  change (G.substHom he S j c _).onPair _ = _
  cases b
  · simp only [hK, cond_false, hB]
    rw [(G.substHom he S j c _).slopeA]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substVar_X_self, push_slope,
      Bool.not_false, map_mul, G.squareSlopeB_pushBlock S j c]
    rfl
  · simp only [hK, cond_true, hB]
    rw [(G.substHom he S j c _).slopeB]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substVar_X_self, push_slope,
      Bool.not_true, map_mul, G.squareSlopeA_pushBlock S j c]
    rfl

include he in
/-- **The map between the two choices** is the interpolated map. -/
theorem edgeMap_push :
    ((G.family S).push e he).edgeMap ⅟2 (e j) c =
      coordMatrix (stateCoords (G.point j)) (stateCoords (G.point j))
        ((G.pushBlock S j c e).interpolatedMap (C ⅟2)) := by
  set st := stateCoords (A := MvPolynomial (Fin m) A) (G.point j)
  have hg : (diagonal fun x => C (((G.family S).push e he).gauge (e j) x) :
      Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) (MvPolynomial (Fin m) A)) =
        coordMatrix st st (BlockAlgebra.blockGauge (C (G.mid j))) := by
    refine eq_coordMatrix _ _ fun v => ?_
    have hv : ∀ x, ((G.family S).push e he).gauge (e j) x =
        if x (G.point j).1 = (G.point j).2 then G.mid j else 1 := fun x => by
      simp only [Family.push, he.extend_apply]
      rfl
    classical
    refine Prod.ext (Finsupp.ext fun x => ?_) (Finsupp.ext fun x => ?_) <;>
      simp [st, stateCoords, splitEquiv_apply, BlockAlgebra.blockGauge, vecMul_diagonal, hv,
        x.2, mul_comm]
  rw [Family.edgeMap, G.evalDiff_push he S j c, G.evalDiff_push he S j c,
    BlockAlgebra.interpolatedMap, G.invOf_two_mul_total S j c, hg, coordMatrix_add,
    coordMatrix_smul, coordMatrix_comp st st st, coordMatrix_comp st st st]
  rfl

include he in
/-- **The cone at the block** is the cone of the interpolated map. -/
theorem cone_mat_eq_coordMatrix :
    (((G.family S).push e he).cone ⅟2 (e j)).mat c =
      coordMatrix (coneCoords (G.point j)) (coneCoords (G.point j))
        ((G.pushBlock S j c e).interpolatedCone (C ⅟2)) := by
  refine eq_coordMatrix _ _ fun v => ?_
  show coneCoords (G.point j) (v ᵥ* fromBlocks _ _ _ _) = _
  rw [G.evalMat_push he S j c, G.evalMat_push he S j c, G.edgeMap_push he S j c, vecMul_fromBlocks]
  simp [coneCoords, BlockAlgebra.interpolatedCone, LinearEquiv.sumArrowLequivProdArrow,
    Equiv.sumArrowEquivProdArrow, Function.comp_def, vecMul_neg, vecMul_coordMatrix]
  simp [← Pi.neg_def, ← Pi.add_def]

end BlockGrid

end Dowlin

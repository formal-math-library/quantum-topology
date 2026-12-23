import Canon.Hopf.UniversalInvariant
import Canon.Lemmas.Hopf.BeadBaseChange
import Canon.Other.Proofs.Lemmas.QuantumInvariant.DecorateMap

/-!
# Products of beads along maps of algebras over larger scalars

A map of algebras that commutes with the maps at flagged slots carries the product of beads
along strands to the product of beads of the images of the two-tensors and of the elements at
extrema; the scalars may grow on the way.

## Main results

* `Hopf.mapPower_slotElement`: the element of a slot goes to the element of that slot.
* `Hopf.mapPower_lift_beadMul`: multiplication along the strands commutes with the map.
* `Hopf.mapPower_beadValue`: the product of beads goes to the product of beads.
-/

noncomputable section

open scoped TensorProduct
open Canon.BeadCalculus Diagram.Sliced

namespace Hopf

variable {k k' A A' : Type*} [CommRing k] [CommRing k'] [Algebra k k'] [Ring A] [Algebra k A]
  [Ring A'] [Algebra k A'] [Algebra k' A'] [IsScalarTower k k' A']
  (φ : A →ₐ[k] A')

/-- The map of tensor powers induced by a map of algebras is multiplicative. -/
theorem mapPower_mul {n : ℕ} (x y : ⨂[k] _ : Fin n, A) :
    mapPower k' φ.toLinearMap n (x * y) =
      mapPower k' φ.toLinearMap n x * mapPower k' φ.toLinearMap n y := by
  induction x using PiTensorProduct.induction_on with
  | add x x' hx hx' => simp [add_mul, hx, hx']
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | smul_tprod r' g =>
      simp [PiTensorProduct.tprod_mul_tprod, Pi.mul_def]

/-- The map of tensor powers induced by a map of algebras keeps the unit. -/
theorem mapPower_one (n : ℕ) :
    mapPower k' φ.toLinearMap n (1 : ⨂[k] _ : Fin n, A) = 1 := by
  simp [PiTensorProduct.one_def, Pi.one_def]

/-- The map of tensor powers carries an element in one factor to its image in that factor. -/
theorem mapPower_single {n : ℕ} (p : Fin n) (a : A) :
    mapPower k' φ.toLinearMap n
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => A) p a) =
      PiTensorProduct.singleAlgHom (R := k') (A := fun _ : Fin n => A') p (φ a) := by
  simp only [PiTensorProduct.singleAlgHom_apply, mapPower_tprod, AlgHom.toLinearMap_apply]
  congr 1
  funext i
  rcases eq_or_ne i p with rfl | h <;> simp [*]

/-- The map of tensor powers commutes with products of lists. -/
theorem mapPower_listProd {n : ℕ} (l : List (⨂[k] _ : Fin n, A)) :
    mapPower k' φ.toLinearMap n l.prod = (l.map (mapPower k' φ.toLinearMap n)).prod := by
  induction l with
  | nil => exact mapPower_one φ n
  | cons a l ih => simp [mapPower_mul, ih]

/-- The map of tensor powers carries the element put at a slot to the element put there for the
images of the two-tensors and of the elements at extrema. -/
theorem mapPower_slotElement (R Rinv : A ⊗[k] A) (g ginv : A) (N : ℕ)
    (slots : List (ℕ × Bead)) (p : Fin N) :
    mapPower k' φ.toLinearMap N (slotElement k R Rinv g ginv N slots p) =
      slotElement k' (mapSquare k' φ.toLinearMap R) (mapSquare k' φ.toLinearMap Rinv) (φ g)
        (φ ginv) N slots p := by
  rcases h : slots[p.val]? with _ | ⟨i, ⟨c, _ | _, inv, anti⟩ | inv⟩
  · simp only [slotElement, h, mapPower_one]
  · simp only [slotElement, h]
    by_cases hc : secondLegSlot slots c < N
    · rw [dif_pos hc, dif_pos hc, ← apply_ite (mapSquare k' φ.toLinearMap)]
      induction (if inv = true then Rinv else R) using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [mapSquare_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply, mapPower_mul,
          AlgHom.toLinearMap_apply, mapPower_single]
      | add x y hx hy => simp only [map_add, hx, hy]
    · rw [dif_neg hc, dif_neg hc, mapPower_one]
  · simp only [slotElement, h, mapPower_one]
  · simp only [slotElement, h, mapPower_single, apply_ite φ]

variable {S : A →ₗ[k] A} {S' : A' →ₗ[k'] A'} {n : ℕ} {Q : Type*} [Ring Q] [Algebra k' Q]
  (q : (⨂[k'] _ : Fin n, A') →ₐ[k'] Q)
  (hq : ∀ i a, q (PiTensorProduct.singleAlgHom (R := k') (A := fun _ : Fin n => A') i (φ (S a))) =
    q (PiTensorProduct.singleAlgHom (R := k') (A := fun _ : Fin n => A') i (S' (φ a))))

include hq in
/-- After a map under which the two maps at flagged slots agree, the map of tensor powers
commutes with the treatment of the content of a slot. -/
theorem apply_mapPower_slotMap (o : Option (ℕ × Bead)) (a : A) :
    q (mapPower k' φ.toLinearMap n (slotMap k S n o a)) = q (slotMap k' S' n o (φ a)) := by
  rcases o with _ | ⟨i, ⟨c, s, inv, _ | _⟩ | inv⟩
  · simp [slotMap]
  all_goals
    simp only [slotMap]
    by_cases hi : i < n
    · simp only [dif_pos hi, LinearMap.comp_apply, AlgHom.toLinearMap_apply, mapPower_single, hq]
    · simp [hi]

include hq in
/-- After a map under which the two maps at flagged slots agree, multiplication along the strands
commutes with the map. -/
theorem apply_mapPower_lift_beadMul (N : ℕ) (slots : List (ℕ × Bead)) (z : ⨂[k] _ : Fin N, A) :
    q (mapPower k' φ.toLinearMap n (PiTensorProduct.lift (beadMul k S n N slots) z)) =
      q (PiTensorProduct.lift (beadMul k' S' n N slots) (mapPower k' φ.toLinearMap N z)) := by
  induction z using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod r f =>
    simp only [map_smul, LinearMap.map_smul_of_tower, mapPower_tprod, PiTensorProduct.lift.tprod]
    rw [algebra_compatible_smul k' r, map_smul, algebra_compatible_smul k' r, map_smul]
    congr 1
    simp only [beadMul, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
      mapPower_listProd, map_list_prod, List.map_ofFn, Function.comp_def,
      apply_mapPower_slotMap φ q hq, AlgHom.toLinearMap_apply]

variable (hS : ∀ a, φ (S a) = S' (φ a))

include hS in
/-- Multiplication along the strands commutes with the map. -/
theorem mapPower_lift_beadMul (n N : ℕ) (slots : List (ℕ × Bead)) (z : ⨂[k] _ : Fin N, A) :
    mapPower k' φ.toLinearMap n (PiTensorProduct.lift (beadMul k S n N slots) z) =
      PiTensorProduct.lift (beadMul k' S' n N slots) (mapPower k' φ.toLinearMap N z) :=
  apply_mapPower_lift_beadMul φ (AlgHom.id k' _) (fun i a => by rw [hS]) N slots z

include hS in
/-- The product of beads for given slots goes to the product of beads of the images. -/
theorem mapPower_beadValue (R Rinv : A ⊗[k] A) (g ginv : A) (n N : ℕ)
    (slots : List (ℕ × Bead)) :
    mapPower k' φ.toLinearMap n (PiTensorProduct.lift (beadMul k S n N slots)
        (List.ofFn (slotElement k R Rinv g ginv N slots)).prod) =
      PiTensorProduct.lift (beadMul k' S' n N slots)
        (List.ofFn (slotElement k' (mapSquare k' φ.toLinearMap R)
          (mapSquare k' φ.toLinearMap Rinv) (φ g) (φ ginv) N slots)).prod := by
  rw [mapPower_lift_beadMul φ hS, mapPower_listProd, List.map_ofFn]
  simp only [Function.comp_def, mapPower_slotElement]

end Hopf

end

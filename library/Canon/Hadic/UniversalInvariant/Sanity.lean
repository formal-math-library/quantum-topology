/-
Tests of the products of beads over a power series ring.
-/
import Canon.Hadic.UniversalInvariant
import Canon.Hadic.Core.Sanity
import Canon.Lemmas.Hopf.TangleBeads
import Canon.Lemmas.Hopf.UniversalInvariant
import Canon.Lemmas.Hopf.UniversalInvariantMoves

/-!
# Tests for `Canon.Hadic.UniversalInvariant`

The universal invariant of a diagram is taken here as the product of the lists
`Diagram.Sliced.bottomBeads`; `Canon.Hadic.BottomTangleInvariant.Sanity` transfers the values to
`Hadic.bottomTangleInvariant`.

* The universal invariant of the trivial bottom tangles is `1`.
* For `R = a ⊗̂ b` the universal invariant of the arc with a positive curl is the image of
  `S(a) g⁻¹ S(b)`; for a general `R` it is the image of `R` under the extension of this map.
* If `R⁻¹ = a ⊗̂ b`, the universal invariant of the arc with a negative curl is the image of
  `S(b) g⁻¹ S(a)`; for a ribbon Hopf algebra over `k⟦X⟧` the two curls give the inverse of the
  ribbon element and the ribbon element; the clasp with both crossings changed.
* The universal invariant of the arc with a zigzag is the image of `g g⁻¹`, with `g` at the
  minimum and `g⁻¹` at the second maximum; for `R = a ⊗̂ b` that of the arc with a curl through a
  minimum is the image of `S(a) g b`; for a ribbon Hopf algebra over `k⟦X⟧` these are `1` and
  the ribbon element.
* When `S` reverses products, the universal invariant of the clasp is the clasp element.
* For a Hopf algebra over `k⟦X⟧` and an invertible two-tensor of the algebraic tensor square,
  the universal invariant of a diagram of a bottom tangle is the image of the algebraic one,
  `Hopf.universalInvariant`.
* Invariance under a Reidemeister move of the second kind, for such a two-tensor.
-/

namespace Hadic.UniversalInvariantSanity

open PowerSeries TensorProduct Diagram.Sliced BottomWord

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The product of beads written with an explicit list of slots and an explicit number of
slots. -/
theorem beadProduct_eq_of_slots (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) {n : ℕ}
    {code : List (List Bead)} {slots : List (ℕ × Bead)} {N : ℕ}
    (h : Hopf.beadSlots code = slots) (hN : slots.length = N) :
    beadProduct k S R g n code =
      completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S n N slots))
        (List.ofFn (slotElement k R (Ring.inverse R) g (Ring.inverse g) N slots)).prod := by
  subst h; subst hN; rfl

/-- The multiplication along the strands sends a pure tensor to the product, in the order of the
slots, of its factors moved to the factors of their strands. -/
theorem lift_beadMul_tprod (S : A →ₗ[k⟦X⟧] A) (n N : ℕ) (slots : List (ℕ × Bead))
    (a : Fin N → A) :
    PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S n N slots) (PiTensorProduct.tprod k⟦X⟧ a) =
      (List.ofFn fun p : Fin N => Hopf.slotMap k⟦X⟧ S n slots[p.val]? (a p)).prod := by
  simp [Hopf.beadMul, MultilinearMap.mkPiAlgebraFin_apply]

/-- Without beads the product of beads is `1`. -/
theorem beadProduct_of_beadSlots_eq_nil (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A)
    {n : ℕ} {code : List (List Bead)} (h : Hopf.beadSlots code = []) :
    beadProduct k S R g n code = 1 := by
  rw [beadProduct_eq_of_slots k S R g h rfl]
  simp only [List.length_nil, List.ofFn_zero, List.prod_nil]
  rw [← map_one (toCompletion k _), completionLinearMap_toCompletion, PiTensorProduct.one_def,
    lift_beadMul_tprod]
  simp

/-- The universal invariant of the trivial one-component bottom tangle is `1`. -/
theorem universalInvariant_trivial_one (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) :
    beadProduct k S R g 1
      (bottomBeads (trivial 1) 1) = 1 :=
  beadProduct_of_beadSlots_eq_nil k S R g (by decide)

/-- The universal invariant of the trivial two-component bottom tangle is `1`. -/
theorem universalInvariant_trivial_two (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) :
    beadProduct k S R g 2
      (bottomBeads (trivial 2) 2) = 1 :=
  beadProduct_of_beadSlots_eq_nil k S R g (by decide)

/-! ### The arc with a positive curl -/

/-- The three slots of the arc with a positive curl: the first leg of the crossing, the bead at
the maximum, the second leg of the crossing. -/
theorem beadSlots_kink :
    Hopf.beadSlots (bottomBeads kink 1) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr true),
        (0, Sum.inl ((1, 1), true, false, true))] := by
  decide

/-- The multiplication along the strand of the arc with a positive curl: `a` and `b` placed at
the two legs of the crossing and `h` placed at the maximum give `S(a) h S(b)`. -/
theorem lift_beadMul_kink (S : A →ₗ[k⟦X⟧] A) (a b h : A) :
    PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 1 3
        [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr true),
          (0, Sum.inl ((1, 1), true, false, true))])
      ((LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 3, A) ∘ₗ
          TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 2).toLinearMap)
          (a ⊗ₜ[k⟦X⟧] b) *
        PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 1 h)) =
      PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => S a * h * S b := by
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod]
  simp [List.ofFn_succ, Hopf.slotMap, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
  congr 1
  ext i
  fin_cases i
  simp

/-- For `R = a ⊗̂ b` the universal invariant of the arc with a positive curl is the image of
`S(a) g⁻¹ S(b)`: the first factor of `R` is met first, the map `S` is applied to both factors,
and `g⁻¹` sits at the maximum between them. -/
theorem universalInvariant_kink_tmul (S : A →ₗ[k⟦X⟧] A) (a b g : A) :
    beadProduct k S (tmul k a b) g 1
      (bottomBeads kink 1) =
      toCompletion k _
        (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => S a * Ring.inverse g * S b) := by
  rw [beadProduct_eq_of_slots k S _ g beadSlots_kink rfl]
  simp only [slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons]
  simp
  rw [tmul, completionLinearMap_toCompletion, ← map_mul, completionLinearMap_toCompletion,
    lift_beadMul_kink]

/-- In the tensor power over `Fin 1`, putting `x` in the only place gives the pure tensor of
`x`. -/
theorem singleAlgHom_fin_one (x : A) :
    PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin 1 => A) 0 x =
      PiTensorProduct.tprod k⟦X⟧ fun _ => x := by
  rw [PiTensorProduct.singleAlgHom_apply]
  congr 1
  ext i
  fin_cases i
  simp

/-- For a two-tensor `R = ∑ α ⊗ β` of the completed tensor square of a separated and complete
algebra, the universal invariant of the arc with a positive curl is the image of
`∑ S(α) g⁻¹ S(β)`, the value at `R` of the extension of `a ⊗ b ↦ S(a) g⁻¹ S(b)`. -/
theorem universalInvariant_kink [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) :
    beadProduct k S R g 1
      (bottomBeads kink 1) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 =>
        completionLinearLift k (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂
          (LinearMap.mulRight k⟦X⟧ (Ring.inverse g) ∘ₗ S) S)) R) := by
  have hF : beadProduct k S R g 1
      (bottomBeads kink 1) =
      (completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 1 3
          [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr true),
            (0, Sum.inl ((1, 1), true, false, true))])) ∘ₗ
        LinearMap.mulRight k⟦X⟧ (toCompletion k (⨂[k⟦X⟧] _ : Fin 3, A)
          (PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 1 (Ring.inverse g)))) ∘ₗ
        completionLinearMap k (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 3, A) ∘ₗ
          TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 2).toLinearMap)) R := by
    rw [beadProduct_eq_of_slots k S _ g beadSlots_kink rfl]
    simp only [slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons]
    simp
  have hG : toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 =>
        completionLinearLift k (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂
          (LinearMap.mulRight k⟦X⟧ (Ring.inverse g) ∘ₗ S) S)) R) =
      ((toCompletion k (⨂[k⟦X⟧] _ : Fin 1, A)).toLinearMap ∘ₗ
        (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin 1 => A) 0).toLinearMap ∘ₗ
        completionLinearLift k (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂
          (LinearMap.mulRight k⟦X⟧ (Ring.inverse g) ∘ₗ S) S))) R := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, singleAlgHom_fin_one]
  rw [hF, hG]
  congr 1
  refine completedTensor_linearMap_ext k fun a b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, tmul,
    completionLinearMap_toCompletion, ← map_mul, completionLinearMap_toCompletion,
    lift_beadMul_kink, LinearMap.comp_apply, LinearMap.comp_apply,
    completionLinearLift_toCompletion, TensorProduct.lift.tmul, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, singleAlgHom_fin_one]
  rfl

/-! ### The arc with a negative curl -/

/-- The three slots of the arc with a negative curl: the second leg of the crossing, the bead at
the maximum, the first leg of the crossing. -/
theorem beadSlots_kinkNeg :
    Hopf.beadSlots (bottomBeads kinkNeg 1) =
      [(0, Sum.inl ((1, 1), true, true, true)), (0, Sum.inr true),
        (0, Sum.inl ((1, 1), false, true, true))] := by
  decide

/-- The multiplication along the strand of the arc with a negative curl: `a` and `b` placed at
the first and the second leg of the crossing and `h` placed at the maximum give
`S(b) h S(a)`. -/
theorem lift_beadMul_kinkNeg (S : A →ₗ[k⟦X⟧] A) (a b h : A) :
    PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 1 3
        [(0, Sum.inl ((1, 1), true, true, true)), (0, Sum.inr true),
          (0, Sum.inl ((1, 1), false, true, true))])
      (PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 1 h) *
        (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 3, A) ∘ₗ
          TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 2).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap)
          (a ⊗ₜ[k⟦X⟧] b)) =
      PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => S b * h * S a := by
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod]
  simp [List.ofFn_succ, Hopf.slotMap, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
  congr 1
  ext i
  fin_cases i
  simp

/-- If `R⁻¹ = a ⊗̂ b`, the universal invariant of the arc with a negative curl is the image of
`S(b) g⁻¹ S(a)`: at a negative crossing the factors of `R⁻¹` are used, the second factor is met
first, the map `S` is applied to both, and `g⁻¹` sits at the maximum between them. -/
theorem universalInvariant_kinkNeg_of_inverse_eq_tmul (S : A →ₗ[k⟦X⟧] A)
    (R : completedTensor k A A) (a b g : A) (hR : Ring.inverse R = tmul k a b) :
    beadProduct k S R g 1
      (bottomBeads kinkNeg 1) =
      toCompletion k _
        (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => S b * Ring.inverse g * S a) := by
  rw [beadProduct_eq_of_slots k S _ g beadSlots_kinkNeg rfl]
  simp only [slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons]
  simp
  rw [hR, tmul, completionLinearMap_toCompletion, ← map_mul, completionLinearMap_toCompletion,
    lift_beadMul_kinkNeg]

/-! ### The arc with a zigzag and the arc with a curl through a minimum -/

/-- The two slots of the arc with a zigzag: the bead at the minimum, then the bead at the second
maximum; the arc runs through both from left to right. -/
theorem beadSlots_zigzag :
    Hopf.beadSlots (bottomBeads zigzag 1) = [(0, Sum.inr false), (0, Sum.inr true)] := by
  decide

/-- The multiplication along the strand of the arc with a zigzag: `h` placed at the minimum and
`h'` placed at the second maximum give `h h'`. -/
theorem lift_beadMul_zigzag (S : A →ₗ[k⟦X⟧] A) (h h' : A) :
    PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 1 2 [(0, Sum.inr false), (0, Sum.inr true)])
      (PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 0 h) *
        PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 1 h')) =
      PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => h * h' := by
  simp only [PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod]
  simp [List.ofFn_succ, Hopf.slotMap, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul]
  congr 1
  ext i
  fin_cases i
  simp

/-- The universal invariant of the arc with a zigzag is the image of `g g⁻¹`, for all `S`, `R`
and `g`: the element `g` sits at the minimum and `g⁻¹` at the second maximum, through both of
which the arc is directed from left to right, and nothing at the first maximum. -/
theorem universalInvariant_zigzag (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) :
    beadProduct k S R g 1
      (bottomBeads zigzag 1) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => g * Ring.inverse g) := by
  rw [beadProduct_eq_of_slots k S _ g beadSlots_zigzag rfl]
  simp only [slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons]
  simp
  rw [← map_mul, completionLinearMap_toCompletion, lift_beadMul_zigzag]

/-- For an invertible `g` the universal invariant of the arc with a zigzag is `1`, the
universal invariant of the trivial bottom tangle, of which the zigzag is another diagram. -/
theorem universalInvariant_zigzag_of_isUnit (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    {g : A} (hg : IsUnit g) : beadProduct k S R g 1
      (bottomBeads zigzag 1) = 1 := by
  rw [universalInvariant_zigzag, Ring.mul_inverse_cancel g hg, ← map_one (toCompletion k _)]
  rfl

/-- The three slots of the arc with a curl through a minimum: the first leg of the crossing, on
a strand directed upwards, the bead at the minimum, the second leg of the crossing, on a strand
directed downwards. -/
theorem beadSlots_curl :
    Hopf.beadSlots (bottomBeads curl 1) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr false),
        (0, Sum.inl ((1, 1), true, false, false))] := by
  decide

/-- The multiplication along the strand of the arc with a curl through a minimum: `a` and `b`
placed at the two legs of the crossing and `h` placed at the minimum give `S(a) h b`. -/
theorem lift_beadMul_curl (S : A →ₗ[k⟦X⟧] A) (a b h : A) :
    PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 1 3
        [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr false),
          (0, Sum.inl ((1, 1), true, false, false))])
      ((LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 3, A) ∘ₗ
          TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 2).toLinearMap)
          (a ⊗ₜ[k⟦X⟧] b) *
        PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 1 h)) =
      PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => S a * h * b := by
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod]
  simp [List.ofFn_succ, Hopf.slotMap, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
  congr 1
  ext i
  fin_cases i
  simp

/-- For `R = a ⊗̂ b` the universal invariant of the arc with a curl through a minimum is the
image of `S(a) g b`: the map `S` is applied to the first factor of `R` only, on the strand
directed upwards, and `g` itself, not its inverse, sits at the minimum between the two
factors. -/
theorem universalInvariant_curl_tmul (S : A →ₗ[k⟦X⟧] A) (a b g : A) :
    beadProduct k S (tmul k a b) g 1
      (bottomBeads curl 1) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => S a * g * b) := by
  rw [beadProduct_eq_of_slots k S _ g beadSlots_curl rfl]
  simp only [slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons]
  simp
  rw [tmul, completionLinearMap_toCompletion, ← map_mul, completionLinearMap_toCompletion,
    lift_beadMul_curl]

/-! ### The clasp -/

/-- The four slots of the clasp: two on each component. -/
theorem beadSlots_clasp :
    Hopf.beadSlots (bottomBeads clasp 2) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inl ((2, 1), true, false, true)),
        (1, Sum.inl ((2, 1), false, false, false)), (1, Sum.inl ((1, 1), true, false, false))] := by
  decide

/-- The multiplication along the two strands of the clasp: `a ⊗ b` placed at the upper crossing
and `c ⊗ d` placed at the lower crossing give `S(a) S(d) ⊗ c b`. -/
theorem lift_beadMul_clasp (S : A →ₗ[k⟦X⟧] A) (a b c d : A) :
    PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 2 4
        [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inl ((2, 1), true, false, true)),
          (1, Sum.inl ((2, 1), false, false, false)), (1, Sum.inl ((1, 1), true, false, false))])
      ((LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 4, A) ∘ₗ
          TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 3).toLinearMap)
          (a ⊗ₜ[k⟦X⟧] b) *
        (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 4, A) ∘ₗ
          TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 2).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 1).toLinearMap)
          (c ⊗ₜ[k⟦X⟧] d)) =
      PiTensorProduct.tprod k⟦X⟧ ![S a * S d, c * b] := by
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod]
  simp [List.ofFn_succ, Hopf.slotMap, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The linear map from the completed tensor square to the completed tensor power of order `2`
that sends `a ⊗̂ b` to the image of the tensor with `a` in the place `0` and `b` in the
place `1`. -/
noncomputable def pairPower : completedTensor k A A →ₗ[k⟦X⟧] completedPower k A 2 :=
  completionLinearMap k (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 2, A) ∘ₗ
    TensorProduct.map (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap
      (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 1).toLinearMap)

theorem pairPower_tmul (a b : A) :
    pairPower k (tmul k a b) = toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ ![a, b]) := by
  rw [pairPower, tmul, completionLinearMap_toCompletion]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod]
  congr 2
  ext i
  fin_cases i <;> simp

/-- When `S` reverses products, as an antipode does, the universal invariant of the clasp is
the clasp element `(S ⊗̂ id)(R₂₁ R)`, for every two-tensor `R` of the completed tensor square. -/
theorem universalInvariant_clasp (S : A →ₗ[k⟦X⟧] A) (hS : ∀ x y : A, S (x * y) = S y * S x)
    (R : completedTensor k A A) (g : A) :
    beadProduct k S R g 2
      (bottomBeads clasp 2) = pairPower k (claspElement k S R) := by
  rw [beadProduct_eq_of_slots k S _ g beadSlots_clasp rfl]
  simp only [slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons]
  simp
  have key : ∀ R₁ R₂ : completedTensor k A A,
      completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 2 4
          [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inl ((2, 1), true, false, true)),
            (1, Sum.inl ((2, 1), false, false, false)),
            (1, Sum.inl ((1, 1), true, false, false))]))
        (completionLinearMap k (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 4, A) ∘ₗ
            TensorProduct.map
              (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap
              (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 3).toLinearMap) R₁ *
          completionLinearMap k (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 4, A) ∘ₗ
            TensorProduct.map
              (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 2).toLinearMap
              (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 1).toLinearMap) R₂) =
        pairPower k (completionLinearMap k (TensorProduct.map S LinearMap.id)
          (completedTensorComm k A A R₂ * R₁)) := by
    intro R₁ R₂
    refine DFunLike.congr_fun (completedTensor_linearMap_ext k (fun a b => ?_) :
      completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 2 4
          [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inl ((2, 1), true, false, true)),
            (1, Sum.inl ((2, 1), false, false, false)),
            (1, Sum.inl ((1, 1), true, false, false))])) ∘ₗ
        LinearMap.mulRight k⟦X⟧ (completionLinearMap k
          (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 4, A) ∘ₗ TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 2).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 1).toLinearMap) R₂) ∘ₗ
        completionLinearMap k (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 4, A) ∘ₗ
          TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 3).toLinearMap) =
      pairPower k ∘ₗ completionLinearMap k (TensorProduct.map S LinearMap.id) ∘ₗ
        LinearMap.mulLeft k⟦X⟧ (completedTensorComm k A A R₂)) R₁
    refine DFunLike.congr_fun (completedTensor_linearMap_ext k (fun c d => ?_) :
      completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 2 4
          [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inl ((2, 1), true, false, true)),
            (1, Sum.inl ((2, 1), false, false, false)),
            (1, Sum.inl ((1, 1), true, false, false))])) ∘ₗ
        LinearMap.mulLeft k⟦X⟧ (completionLinearMap k
          (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 4, A) ∘ₗ TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 3).toLinearMap)
          (tmul k a b)) ∘ₗ
        completionLinearMap k (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 4, A) ∘ₗ
          TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 2).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 1).toLinearMap) =
      pairPower k ∘ₗ completionLinearMap k (TensorProduct.map S LinearMap.id) ∘ₗ
        LinearMap.mulRight k⟦X⟧ (tmul k a b) ∘ₗ
        (completedTensorComm k A A).toLinearMap) R₂
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, tmul, tmul,
      completionLinearMap_toCompletion, completionLinearMap_toCompletion, ← map_mul,
      completionLinearMap_toCompletion, lift_beadMul_clasp, ← tmul, ← tmul,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, completedTensorComm_tmul,
      tmul_mul_tmul, completionLinearMap_map_tmul, pairPower_tmul, LinearMap.id_apply, hS]
  rw [key, claspElement]

/-! ### Comparison with the algebraic universal invariant -/

section Algebraic

variable {H : Type*} [Ring H] [HopfAlgebra k⟦X⟧ H]

/-- The image in the completion of the inverse of an invertible element is the inverse of its
image. -/
theorem ringInverse_toCompletion {T : Type*} [Ring T] [Algebra k⟦X⟧ T] {x : T} (hx : IsUnit x) :
    Ring.inverse (toCompletion k T x) = toCompletion k T (Ring.inverse x) := by
  obtain ⟨u, rfl⟩ := hx
  have h : toCompletion k T (u : T) = (Units.map (toCompletion k T : T →* completion k T) u :
      (completion k T)ˣ) := rfl
  rw [Ring.inverse_unit, h, Ring.inverse_unit]
  rfl

/-- The element put at a slot for the images of `R` and `R⁻¹` in the completed tensor square is
the image of the element put there in the algebraic setting. -/
theorem slotElement_toCompletion (R Rinv : H ⊗[k⟦X⟧] H) (g ginv : H) (N : ℕ)
    (slots : List (ℕ × Bead)) (p : Fin N) :
    slotElement k (toCompletion k (H ⊗[k⟦X⟧] H) R) (toCompletion k (H ⊗[k⟦X⟧] H) Rinv) g ginv N
        slots p =
      toCompletion k _ (Hopf.slotElement k⟦X⟧ R Rinv g ginv N slots p) := by
  rcases h : slots[p.val]? with _ | ⟨i, ⟨c, _ | _, inv, anti⟩ | inv⟩
  · simp only [slotElement, Hopf.slotElement, h, map_one]
  · simp only [slotElement, Hopf.slotElement, h]
    by_cases hc : Hopf.secondLegSlot slots c < N
    · rw [dif_pos hc, dif_pos hc]
      cases inv
      · exact completionLinearMap_toCompletion k _ R
      · exact completionLinearMap_toCompletion k _ Rinv
    · rw [dif_neg hc, dif_neg hc, map_one]
  · simp only [slotElement, Hopf.slotElement, h, map_one]
  · simp only [slotElement, Hopf.slotElement, h]

/-- For a Hopf algebra over `k⟦X⟧` and an invertible two-tensor of the algebraic tensor square,
the product of beads is the image of the algebraic one. -/
theorem beadProduct_toCompletion {R : H ⊗[k⟦X⟧] H} (hR : IsUnit R) (g : H) (n : ℕ)
    (code : List (List Bead)) :
    beadProduct k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R) g n code =
      toCompletion k _ (Hopf.beadProduct k⟦X⟧ R g n code) := by
  rw [beadProduct, Hopf.beadProduct, ringInverse_toCompletion k hR]
  have h : List.ofFn (slotElement k (toCompletion k (H ⊗[k⟦X⟧] H) R)
        (toCompletion k (H ⊗[k⟦X⟧] H) (Ring.inverse R)) g (Ring.inverse g)
        (Hopf.beadSlots code).length (Hopf.beadSlots code)) =
      (List.ofFn (Hopf.slotElement k⟦X⟧ R (Ring.inverse R) g (Ring.inverse g)
        (Hopf.beadSlots code).length (Hopf.beadSlots code))).map (toCompletion k _) := by
    rw [List.map_ofFn]
    congr 1
    funext p
    exact slotElement_toCompletion k R (Ring.inverse R) g (Ring.inverse g) _ _ p
  rw [h, ← map_list_prod, completionLinearMap_toCompletion]

/-- For a Hopf algebra over `k⟦X⟧`, an invertible two-tensor `R` of the algebraic tensor square
and the balancing element `g = u v⁻¹`, the universal invariant of a diagram of a bottom tangle
is the image in the completed tensor power of the algebraic one, `Hopf.universalInvariant`,
which reads the beads of the diagram in the other direction. -/
theorem universalInvariant_toCompletion {R : H ⊗[k⟦X⟧] H} (hR : IsUnit R) (v : H)
    {w : List (List Diagram.Elementary)} {n : ℕ} (hw : IsBottomTangle w n) :
    beadProduct k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R) (Hopf.balancingElement k⟦X⟧ R v) n
      (bottomBeads w n) =
      toCompletion k _ (Hopf.universalInvariant k⟦X⟧ R v w n) := by
  rw [Hopf.universalInvariant_of_isBottomTangle R v hw, Hopf.tangleBeads_eq_bottomBeads hw]
  exact beadProduct_toCompletion k hR _ n _

/-- For a ribbon Hopf algebra over `k⟦X⟧` with ribbon element `v`, the universal invariant of
the arc with a positive curl is the image of `v⁻¹`. -/
theorem universalInvariant_kink_of_isRibbonElement {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) :
    beadProduct k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R) (Hopf.balancingElement k⟦X⟧ R v) 1
      (bottomBeads kink 1) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => Ring.inverse v) := by
  rw [universalInvariant_toCompletion k (isUnit_iff_exists.mpr
    ⟨_, hv.toIsUniversalRMatrix.mul_antipode_rTensor,
      hv.toIsUniversalRMatrix.antipode_rTensor_mul⟩) v (by decide : IsBottomTangle kink 1),
    Hopf.universalInvariant_kink hv]

/-- For a ribbon Hopf algebra over `k⟦X⟧` with ribbon element `v`, the universal invariant of
the arc with a negative curl is the image of `v`. -/
theorem universalInvariant_kinkNeg_of_isRibbonElement {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) :
    beadProduct k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R) (Hopf.balancingElement k⟦X⟧ R v) 1
      (bottomBeads kinkNeg 1) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => v) := by
  rw [universalInvariant_toCompletion k (isUnit_iff_exists.mpr
    ⟨_, hv.toIsUniversalRMatrix.mul_antipode_rTensor,
      hv.toIsUniversalRMatrix.antipode_rTensor_mul⟩) v (by decide : IsBottomTangle kinkNeg 1),
    Hopf.universalInvariant_kinkNeg hv]

/-- For a ribbon Hopf algebra over `k⟦X⟧` with ribbon element `v` and balancing element
`g = u v⁻¹`, the universal invariant of the arc with a zigzag is `1`: the bead `g` at the
minimum cancels the bead `g⁻¹` at the second maximum. -/
theorem universalInvariant_zigzag_of_isRibbonElement {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) :
    beadProduct k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R) (Hopf.balancingElement k⟦X⟧ R v) 1
      (bottomBeads zigzag 1) = 1 := by
  rw [universalInvariant_toCompletion k (isUnit_iff_exists.mpr
    ⟨_, hv.toIsUniversalRMatrix.mul_antipode_rTensor,
      hv.toIsUniversalRMatrix.antipode_rTensor_mul⟩) v (by decide : IsBottomTangle zigzag 1),
    Hopf.universalInvariant_zigzag hv, map_one]

/-- For a ribbon Hopf algebra over `k⟦X⟧` with ribbon element `v`, the universal invariant of
the arc with a negative curl through a minimum is the image of `v`, as for the arc with a
negative curl through a maximum: here `v = ∑ S(α) g β`. -/
theorem universalInvariant_curl_of_isRibbonElement {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) :
    beadProduct k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R) (Hopf.balancingElement k⟦X⟧ R v) 1
      (bottomBeads curl 1) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => v) := by
  rw [universalInvariant_toCompletion k (isUnit_iff_exists.mpr
    ⟨_, hv.toIsUniversalRMatrix.mul_antipode_rTensor,
      hv.toIsUniversalRMatrix.antipode_rTensor_mul⟩) v (by decide : IsBottomTangle curl 1),
    Hopf.universalInvariant_curl hv]

/-- For a Hopf algebra over `k⟦X⟧` and a two-tensor `R` of the algebraic tensor square with
inverse `a ⊗ b`, the universal invariant of the clasp with both crossings changed is the image
of `S(b) S(a) ⊗ b a`. -/
theorem universalInvariant_claspNeg_of_inverse {R : H ⊗[k⟦X⟧] H} {a b : H}
    (h1 : R * (a ⊗ₜ[k⟦X⟧] b) = 1) (h2 : (a ⊗ₜ[k⟦X⟧] b) * R = 1) (v : H) :
    beadProduct k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R) (Hopf.balancingElement k⟦X⟧ R v) 2
      (bottomBeads claspNeg 2) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
        ![HopfAlgebra.antipode k⟦X⟧ b * HopfAlgebra.antipode k⟦X⟧ a, b * a]) := by
  rw [universalInvariant_toCompletion k (isUnit_iff_exists.mpr ⟨_, h1, h2⟩) v
      (by decide : IsBottomTangle claspNeg 2),
    Hopf.universalInvariant_claspNeg_of_inverse h1 h2]

end Algebraic

/-! ### The functions on `ℤ/2 × ℤ/2` -/

section Quad

open QuadFun

variable (k : Type) [CommRing k]

attribute [local instance] QuadFun.isAdicComplete

/-- In the algebra of functions on `ℤ/2 × ℤ/2`, with its universal R-matrix, the identity as
antipode and the balanced element `1`, the universal invariant of the arc with a positive curl
is the image of the ribbon element, the function `a ↦ (-1)^(a₁ a₂)`. -/
theorem universalInvariant_kink_quadFun :
    beadProduct k LinearMap.id (QuadFun.rMatrix k) (1 : QuadFun k) 1
      (bottomBeads kink 1) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => ribbon k) := by
  rw [universalInvariant_kink, Ring.inverse_one, ← CoreSanity.ribbonElement_quadFun]
  rfl

/-- In the algebra of functions on `ℤ/2 × ℤ/2` the universal invariant of the clasp is the image
of `∑ δ_a ⊗̂ χ_a`. -/
theorem universalInvariant_clasp_quadFun :
    beadProduct k LinearMap.id (QuadFun.rMatrix k) (1 : QuadFun k) 2
      (bottomBeads clasp 2) =
      pairPower k (∑ a, tmul k (dirac k a) (chi k a)) := by
  rw [universalInvariant_clasp k _ (fun x y => mul_comm x y), CoreSanity.claspElement_quadFun]

end Quad

/-! ### A move of the diagram -/

section Moves

variable {H : Type*} [Ring H] [HopfAlgebra k⟦X⟧ H]

/-- Invariance under a Reidemeister move of the second kind: for a Hopf algebra over `k⟦X⟧` and
an invertible two-tensor `R` of the algebraic tensor square, the universal invariant of the two
arcs with two cancelling crossings, in either order, is `1`, the universal invariant of the two
arcs without crossings. -/
theorem universalInvariant_reidemeisterTwo_of_isUnit {R : H ⊗[k⟦X⟧] H} (hR : IsUnit R) (v : H) :
    beadProduct k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R) (Hopf.balancingElement k⟦X⟧ R v) 2
      (bottomBeads reidemeisterTwo 2) = 1 ∧
      beadProduct k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R) (Hopf.balancingElement k⟦X⟧ R v) 2
      (bottomBeads reidemeisterTwoNeg 2) = 1 := by
  rw [universalInvariant_toCompletion k hR v (by decide : IsBottomTangle reidemeisterTwo 2),
    universalInvariant_toCompletion k hR v (by decide : IsBottomTangle reidemeisterTwoNeg 2),
    Hopf.universalInvariant_reidemeisterTwo hR, Hopf.universalInvariant_reidemeisterTwoNeg hR,
    map_one]
  exact ⟨rfl, rfl⟩

end Moves

end Hadic.UniversalInvariantSanity

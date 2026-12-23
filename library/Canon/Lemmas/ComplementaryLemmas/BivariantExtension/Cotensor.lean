/-
The Morita bicategory has cotensors with the arrow.
-/
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Extension
import Canon.Lemmas.Morita.Alg2
import Canon.Lemmas.ComplementaryLemmas.BivariantExtension.TriangularMatrices

/-!
# The Morita bicategory has cotensors with the arrow

Let `T` be the algebra of upper triangular two by two matrices over `A`. In the Morita bicategory
`T` is the cotensor `A^[1]`: its two columns are maps `T ⟶ A`, with a map between them, and
composition with it identifies the maps `C ⟶ T` with the arrows of the category of maps `C ⟶ A`.

## Main result

* `ComplementaryLemmas.BivariantExtension.isEquivalence_postcompArrow`
-/

universe u

open CategoryTheory Morita MulOpposite Bicategory

namespace ComplementaryLemmas.BivariantExtension

open triangular

variable {k : Type u} [CommRing k] {A C : Alg2.{u} k}

variable (A) in
/-- The first column, as a map of the Morita bicategory. -/
def leftColumnHom : Alg2.of k (triangular k A.carrier) ⟶ A :=
  BimoduleCat.of (leftColumn k A.carrier)

variable (A) in
/-- The second column, as a map of the Morita bicategory. -/
def rightColumnHom : Alg2.of k (triangular k A.carrier) ⟶ A :=
  BimoduleCat.of (rightColumn k A.carrier)

variable (A) in
/-- Right multiplication by the upper right matrix unit takes the first column into the second. -/
def columnMap : leftColumnHom A ⟶ rightColumnHom A :=
  BimoduleCat.Hom.mk' (LinearMap.inl k A.carrier A.carrier)
    ⟨fun t (x : A.carrier) => Prod.ext (by
        change ul k A.carrier t * x = ul k A.carrier t * x + ur k A.carrier t * 0
        rw [mul_zero, add_zero]) (mul_zero _).symm,
      fun a _ => Prod.ext rfl (zero_mul a.unop).symm⟩

variable (N : C ⟶ Alg2.of k (triangular k A.carrier))

/-- The tensor of an element of a bimodule and an element of the first column. -/
def leftTensor (n : N.carrier) (x : A.carrier) : (N ≫ leftColumnHom A).carrier :=
  Bimodule.tmul N.str (leftColumnHom A).str n (x : A.carrier)

/-- The tensor of an element of a bimodule and an element of the second column. -/
def rightTensor (n : N.carrier) (x y : A.carrier) : (N ≫ rightColumnHom A).carrier :=
  Bimodule.tmul N.str (rightColumnHom A).str n ((x, y) : A.carrier × A.carrier)

/-- Triangular matrices cross the tensor with the first column. -/
theorem leftTensor_rsmul (n : N.carrier) (t : triangular k A.carrier) (x : A.carrier) :
    leftTensor N (N.str.rsmul (op t) n) x = leftTensor N n (ul k _ t * x) :=
  Bimodule.tmul_rsmul t n (x : A.carrier)

/-- Triangular matrices cross the tensor with the second column. -/
theorem rightTensor_rsmul (n : N.carrier) (t : triangular k A.carrier) (x y : A.carrier) :
    rightTensor N (N.str.rsmul (op t) n) x y =
      rightTensor N n (ul k _ t * x + ur k _ t * y) (lr k _ t * y) :=
  Bimodule.tmul_rsmul t n ((x, y) : A.carrier × A.carrier)

/-- The tensor with the second column is additive in the column. -/
theorem rightTensor_add (n : N.carrier) (x y x' y' : A.carrier) :
    rightTensor N n (x + x') (y + y') = rightTensor N n x y + rightTensor N n x' y' :=
  map_add (Bimodule.tmul N.str (rightColumnHom A).str n)
    ((x, y) : A.carrier × A.carrier) ((x', y') : A.carrier × A.carrier)

/-- The tensor with the zero of the first column vanishes. -/
theorem leftTensor_zero (n : N.carrier) : leftTensor N n 0 = 0 :=
  map_zero (Bimodule.tmul N.str (leftColumnHom A).str n)

/-- The tensor with the zero of the second column vanishes. -/
theorem rightTensor_zero (n : N.carrier) : rightTensor N n 0 0 = 0 :=
  map_zero (Bimodule.tmul N.str (rightColumnHom A).str n)

/-- An element `n` of a bimodule over the triangular matrices gives the row `(n ⊗ e₁, n ⊗ e₂)` of
tensors with the columns. -/
def toRows : N.carrier →ₗ[k] (N ≫ leftColumnHom A).carrier × (N ≫ rightColumnHom A).carrier :=
  LinearMap.prod
    ((Bimodule.tmul N.str (leftColumnHom A).str).flip (1 : A.carrier))
    ((Bimodule.tmul N.str (rightColumnHom A).str).flip ((0, 1) : A.carrier × A.carrier))

/-- The row of tensors of an element with the two columns. -/
theorem toRows_apply (n : N.carrier) :
    toRows N n = (leftTensor N n 1, rightTensor N n 0 1) := rfl

/-- The rows of tensors as a map of bimodules. -/
def toRowsHom : N ⟶ (rows.obj ((postcompArrow C (columnMap A)).obj N) :
    C ⟶ Alg2.of k (triangular k A.carrier)) :=
  BimoduleCat.Hom.mk' (toRows N)
    ⟨fun c n => rfl, fun t n => by
      change toRows N (N.str.rsmul (op t.unop) n) = rowAct (N ◁ columnMap A) t (toRows N n)
      rw [toRows_apply, rowAct_apply, toRows_apply, leftTensor_rsmul, rightTensor_rsmul]
      refine Prod.ext ?_ ?_
      · change leftTensor N n (ul k _ t.unop * 1) = leftTensor N n (1 * ul k _ t.unop)
        rw [one_mul, mul_one]
      · change rightTensor N n (ul k _ t.unop * 0 + ur k _ t.unop * 1) (lr k _ t.unop * 1) =
          rightTensor N n (1 * ur k _ t.unop) (0 * ur k _ t.unop) +
            rightTensor N n (0 * lr k _ t.unop) (1 * lr k _ t.unop)
        rw [← rightTensor_add]
        simp only [one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero]⟩

/-- The pairing of a bimodule with the first column. -/
def ofLeft : (N ≫ leftColumnHom A).carrier →ₗ[k] N.carrier :=
  Bimodule.Tensor.lift (LinearMap.flip
    { toFun := fun x : A.carrier => N.str.rsmul (op (mk x 0 0))
      map_add' := fun x y => by
        rw [← map_add, ← op_add]
        exact congrArg (fun t => N.str.rsmul (op t))
          (triangular.ext rfl (add_zero 0).symm (add_zero 0).symm)
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul, ← op_smul]
        exact congrArg (fun t => N.str.rsmul (op t))
          (triangular.ext rfl (smul_zero c).symm (smul_zero c).symm) })
    (fun t n (x : A.carrier) => by
      change N.str.rsmul (op (mk x 0 0)) (N.str.rsmul (op t) n) =
        N.str.rsmul (op (mk (ul k _ t * x) 0 0)) n
      rw [← rsmul_mul]
      refine congrArg (fun t => N.str.rsmul (op t) n) (triangular.ext ?_ ?_ ?_)
      · exact map_mul (ul k A.carrier) t (mk x 0 0)
      · rw [ur_mul, ur_mk, lr_mk, ur_mk, mul_zero, mul_zero, zero_add]
      · exact (map_mul (lr k A.carrier) t (mk x 0 0)).trans (mul_zero _))

/-- The pairing of a bimodule with the second column. -/
def ofRight : (N ≫ rightColumnHom A).carrier →ₗ[k] N.carrier :=
  Bimodule.Tensor.lift (LinearMap.flip
    { toFun := fun x : A.carrier × A.carrier => N.str.rsmul (op (mk 0 x.1 x.2))
      map_add' := fun x y => by
        rw [← map_add, ← op_add]
        exact congrArg (fun t => N.str.rsmul (op t))
          (triangular.ext (add_zero 0).symm rfl rfl)
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul, ← op_smul]
        exact congrArg (fun t => N.str.rsmul (op t))
          (triangular.ext (smul_zero c).symm rfl rfl) })
    (fun t n (x : A.carrier × A.carrier) => by
      change N.str.rsmul (op (mk 0 x.1 x.2)) (N.str.rsmul (op t) n) =
        N.str.rsmul (op (mk 0 (ul k _ t * x.1 + ur k _ t * x.2) (lr k _ t * x.2))) n
      rw [← rsmul_mul]
      refine congrArg (fun t => N.str.rsmul (op t) n) (triangular.ext ?_ ?_ ?_)
      · exact (map_mul (ul k A.carrier) t (mk 0 x.1 x.2)).trans (mul_zero _)
      · exact ur_mul t (mk 0 x.1 x.2)
      · exact map_mul (lr k A.carrier) t (mk 0 x.1 x.2))

/-- The pairing with the first column, on tensors. -/
theorem ofLeft_leftTensor (n : N.carrier) (x : A.carrier) :
    ofLeft N (leftTensor N n x) = N.str.rsmul (op (mk x 0 0)) n := rfl

/-- The pairing with the second column, on tensors. -/
theorem ofRight_rightTensor (n : N.carrier) (x y : A.carrier) :
    ofRight N (rightTensor N n x y) = N.str.rsmul (op (mk 0 x y)) n := rfl

/-- The row of a tensor with the first column has right entry zero. -/
theorem toRows_leftTensor (n : N.carrier) (x : A.carrier) :
    toRows N (ofLeft N (leftTensor N n x)) = (leftTensor N n x, 0) := by
  rw [ofLeft_leftTensor, toRows_apply, leftTensor_rsmul, rightTensor_rsmul, ul_mk, ur_mk,
    lr_mk, mul_one, mul_zero, zero_mul, add_zero, rightTensor_zero]

/-- The row of a tensor with the second column has left entry zero. -/
theorem toRows_rightTensor (n : N.carrier) (x y : A.carrier) :
    toRows N (ofRight N (rightTensor N n x y)) = (0, rightTensor N n x y) := by
  rw [ofRight_rightTensor, toRows_apply, leftTensor_rsmul, rightTensor_rsmul, ul_mk, ur_mk,
    lr_mk, mul_one, mul_one, mul_one, zero_mul, zero_add, leftTensor_zero]

/-- A bimodule over the triangular matrices is the bimodule of rows of its tensors with the
columns. -/
def rowsEquiv :
    N.carrier ≃ₗ[k] (N ≫ leftColumnHom A).carrier × (N ≫ rightColumnHom A).carrier :=
  LinearEquiv.ofLinearMap (toRows N) (LinearMap.coprod (ofLeft N) (ofRight N))
    (by
      refine LinearMap.ext fun z => ?_
      have h₁ : ∀ z, toRows N (ofLeft N z) = (z, 0) := fun z => by
        induction z using Bimodule.Tensor.induction_on with
        | zero => rw [map_zero, map_zero]; rfl
        | tmul n x => exact toRows_leftTensor N n x
        | add z w hz hw => rw [map_add, map_add, hz, hw, Prod.mk_add_mk, add_zero]
      have h₂ : ∀ z, toRows N (ofRight N z) = (0, z) := fun z => by
        induction z using Bimodule.Tensor.induction_on with
        | zero => rw [map_zero, map_zero]; rfl
        | tmul n x => exact toRows_rightTensor N n x.1 x.2
        | add z w hz hw => rw [map_add, map_add, hz, hw, Prod.mk_add_mk, add_zero]
      change toRows N (ofLeft N z.1 + ofRight N z.2) = z
      rw [map_add, h₁, h₂, Prod.mk_add_mk, add_zero, zero_add])
    (LinearMap.ext fun n => by
      change ofLeft N (leftTensor N n 1) + ofRight N (rightTensor N n 0 1) = n
      rw [ofLeft_leftTensor, ofRight_rightTensor, ← LinearMap.add_apply, ← map_add, ← op_add]
      have : (mk 1 0 0 + mk 0 0 1 : triangular k A.carrier) = 1 :=
        triangular.ext (add_zero 1) (add_zero 0) (zero_add 1)
      rw [this, rsmul_one])

/-- The bimodules over the triangular matrices are the rows of their tensors with the columns. -/
def rowsIso : 𝟭 (C ⟶ Alg2.of k (triangular k A.carrier)) ≅ postcompArrow C (columnMap A) ⋙ rows :=
  NatIso.ofComponents
    (fun N => BimoduleCat.isoMk (rowsEquiv N) (toRowsHom N).2) fun _ => rfl

/-- The triangular matrices are the cotensor `A^[1]`: maps into them are arrows of maps into `A`. -/
instance isEquivalence_postcompArrow : (postcompArrow C (columnMap A)).IsEquivalence := by
  have : (postcompArrow C (columnMap A) ⋙ rows).IsEquivalence :=
    Functor.isEquivalence_of_iso rowsIso
  have : (rows (k := k) (A := A.carrier) (C := C.carrier)).EssSurj :=
    ⟨fun N => ⟨_, ⟨(rowsIso.app N).symm⟩⟩⟩
  have : (rows (k := k) (A := A.carrier) (C := C.carrier)).IsEquivalence := { }
  exact Functor.isEquivalence_of_comp_right _ rows

end ComplementaryLemmas.BivariantExtension

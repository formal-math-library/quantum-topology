/-
The Morita bicategory has tensors with the arrow.
-/
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Extension
import Canon.Lemmas.Morita.Alg2
import Canon.Lemmas.ComplementaryLemmas.BivariantExtension.TriangularMatrices

/-!
# The Morita bicategory has tensors with the arrow

Let `T` be the algebra of upper triangular two by two matrices over `A`. In the Morita bicategory
`T` is the tensor `[1] ⊗ A`: its two rows are maps `A ⟶ T`, with a map between them, and composition
with it identifies the maps `T ⟶ B` with the arrows of the category of maps `A ⟶ B`.

## Main result

* `ComplementaryLemmas.BivariantExtension.isEquivalence_precompArrow`
-/

universe u

open CategoryTheory Morita MulOpposite Bicategory

namespace ComplementaryLemmas.BivariantExtension

open triangular

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

variable (A) in
/-- The triangular matrices as an object of the Morita bicategory. -/
abbrev triangularAlg : Alg2.{u} k := Alg2.of k (triangular k A.carrier)

variable (A) in
/-- The second row, as a map of the Morita bicategory. -/
def lowRowHom : A ⟶ triangularAlg A := BimoduleCat.of (lowRow k A.carrier)

variable (A) in
/-- The first row, as a map of the Morita bicategory. -/
def topRowHom : A ⟶ triangularAlg A := BimoduleCat.of (topRow k A.carrier)

variable (A) in
/-- Left multiplication by the upper right matrix unit takes the second row into the first. -/
def rowMap : lowRowHom A ⟶ topRowHom A :=
  BimoduleCat.Hom.mk' (LinearMap.inr k A.carrier A.carrier)
    ⟨fun a _ => Prod.ext (mul_zero a).symm rfl, fun t (x : A.carrier) =>
      Prod.ext (zero_mul _).symm (by
        change x * lr k A.carrier t.unop =
          0 * ur k A.carrier t.unop + x * lr k A.carrier t.unop
        rw [zero_mul, zero_add])⟩

variable (N : triangularAlg A ⟶ B)

/-- The tensor of an element of the first row and an element of a bimodule. -/
def topTensor (x y : A.carrier) (n : N.carrier) : (topRowHom A ≫ N).carrier :=
  Bimodule.tmul (topRowHom A).str N.str ((x, y) : A.carrier × A.carrier) n

/-- The tensor of an element of the second row and an element of a bimodule. -/
def lowTensor (x : A.carrier) (n : N.carrier) : (lowRowHom A ≫ N).carrier :=
  Bimodule.tmul (lowRowHom A).str N.str (x : A.carrier) n

/-- Triangular matrices cross the tensor with the first row. -/
theorem topTensor_lsmul (x y : A.carrier) (t : triangular k A.carrier) (n : N.carrier) :
    topTensor N x y (N.str.lsmul t n) =
      topTensor N (x * ul k _ t) (x * ur k _ t + y * lr k _ t) n :=
  (Bimodule.tmul_rsmul t ((x, y) : A.carrier × A.carrier) n).symm

/-- Triangular matrices cross the tensor with the second row. -/
theorem lowTensor_lsmul (x : A.carrier) (t : triangular k A.carrier) (n : N.carrier) :
    lowTensor N x (N.str.lsmul t n) = lowTensor N (x * lr k _ t) n :=
  (Bimodule.tmul_rsmul t (x : A.carrier) n).symm

/-- An element `n` of a bimodule over the triangular matrices gives the column `(e₁ ⊗ n, e₂ ⊗ n)`
of tensors with the rows. -/
def toColumns : N.carrier →ₗ[k] (topRowHom A ≫ N).carrier × (lowRowHom A ≫ N).carrier :=
  LinearMap.prod
    (Bimodule.tmul (topRowHom A).str N.str ((1, 0) : A.carrier × A.carrier))
    (Bimodule.tmul (lowRowHom A).str N.str (1 : A.carrier))

/-- The column of tensors of an element with the two rows. -/
theorem toColumns_apply (n : N.carrier) :
    toColumns N n = (topTensor N 1 0 n, lowTensor N 1 n) := rfl

/-- The tensor with the first row is additive in the row. -/
theorem topTensor_add (x y x' y' : A.carrier) (n : N.carrier) :
    topTensor N (x + x') (y + y') n = topTensor N x y n + topTensor N x' y' n :=
  LinearMap.congr_fun (map_add (Bimodule.tmul (topRowHom A).str N.str)
    ((x, y) : A.carrier × A.carrier) ((x', y') : A.carrier × A.carrier)) n

/-- The tensor with the zero of the first row vanishes. -/
theorem topTensor_zero (n : N.carrier) : topTensor N 0 0 n = 0 :=
  LinearMap.congr_fun (map_zero (Bimodule.tmul (topRowHom A).str N.str)) n

/-- The tensor with the zero of the second row vanishes. -/
theorem lowTensor_zero (n : N.carrier) : lowTensor N 0 n = 0 :=
  LinearMap.congr_fun (map_zero (Bimodule.tmul (lowRowHom A).str N.str)) n

/-- The columns of tensors as a map of bimodules. -/
def toColumnsHom : N ⟶ (columns.obj ((precompArrow (rowMap A) B).obj N) : triangularAlg A ⟶ B) :=
  BimoduleCat.Hom.mk' (toColumns N)
    ⟨fun t n => by
      change toColumns N (N.str.lsmul t n) = columnAct (rowMap A ▷ N) t (toColumns N n)
      rw [toColumns_apply, columnAct_apply, toColumns_apply, topTensor_lsmul, lowTensor_lsmul]
      refine Prod.ext ?_ ?_
      · change topTensor N (1 * ul k _ t) (1 * ur k _ t + 0 * lr k _ t) n =
          topTensor N (ul k _ t * 1) (ul k _ t * 0) n +
            topTensor N (ur k _ t * 0) (ur k _ t * 1) n
        rw [← topTensor_add]
        simp only [one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero]
      · change lowTensor N (1 * lr k _ t) n = lowTensor N (lr k _ t * 1) n
        rw [one_mul, mul_one],
    fun b n => rfl⟩

/-- The pairing of the first row with a bimodule. -/
def ofTop : (topRowHom A ≫ N).carrier →ₗ[k] N.carrier :=
  Bimodule.Tensor.lift
    { toFun := fun x : A.carrier × A.carrier => N.str.lsmul (mk x.1 x.2 0)
      map_add' := fun x y => by
        rw [← map_add]
        exact congrArg N.str.lsmul (triangular.ext rfl rfl (add_zero 0).symm)
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg N.str.lsmul (triangular.ext rfl rfl (smul_zero c).symm) }
    (fun t (x : A.carrier × A.carrier) n => by
      change N.str.lsmul (mk (x.1 * ul k _ t) (x.1 * ur k _ t + x.2 * lr k _ t) 0) n =
        N.str.lsmul (mk x.1 x.2 0) (N.str.lsmul t n)
      rw [← lsmul_mul]
      refine congrArg (N.str.lsmul · n) (triangular.ext ?_ ?_ ?_)
      · exact (map_mul (ul k A.carrier) (mk x.1 x.2 0) t).symm
      · exact (ur_mul (mk x.1 x.2 0) t).symm
      · exact ((map_mul (lr k A.carrier) (mk x.1 x.2 0) t).trans (zero_mul _)).symm)

/-- The pairing of the second row with a bimodule. -/
def ofLow : (lowRowHom A ≫ N).carrier →ₗ[k] N.carrier :=
  Bimodule.Tensor.lift
    { toFun := fun x : A.carrier => N.str.lsmul (mk 0 0 x)
      map_add' := fun x y => by
        rw [← map_add]
        exact congrArg N.str.lsmul (triangular.ext (add_zero 0).symm (add_zero 0).symm rfl)
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg N.str.lsmul (triangular.ext (smul_zero c).symm (smul_zero c).symm rfl) }
    (fun t (x : A.carrier) n => by
      change N.str.lsmul (mk 0 0 (x * lr k _ t)) n = N.str.lsmul (mk 0 0 x) (N.str.lsmul t n)
      rw [← lsmul_mul]
      refine congrArg (N.str.lsmul · n) (triangular.ext ?_ ?_ ?_)
      · exact ((map_mul (ul k A.carrier) (mk 0 0 x) t).trans (zero_mul _)).symm
      · rw [ur_mul, ur_mk, ul_mk, ur_mk, zero_mul, zero_mul, zero_add]
      · exact (map_mul (lr k A.carrier) (mk 0 0 x) t).symm)

/-- The pairing with the first row, on tensors. -/
theorem ofTop_topTensor (x y : A.carrier) (n : N.carrier) :
    ofTop N (topTensor N x y n) = N.str.lsmul (mk x y 0) n := rfl

/-- The pairing with the second row, on tensors. -/
theorem ofLow_lowTensor (x : A.carrier) (n : N.carrier) :
    ofLow N (lowTensor N x n) = N.str.lsmul (mk 0 0 x) n := rfl

/-- The column of a tensor with the first row has lower entry zero. -/
theorem toColumns_topTensor (x y : A.carrier) (n : N.carrier) :
    toColumns N (ofTop N (topTensor N x y n)) = (topTensor N x y n, 0) := by
  rw [ofTop_topTensor, toColumns_apply, topTensor_lsmul, lowTensor_lsmul, ul_mk, ur_mk,
    lr_mk, one_mul, one_mul, zero_mul, add_zero, mul_zero, lowTensor_zero]

/-- The column of a tensor with the second row has upper entry zero. -/
theorem toColumns_lowTensor (x : A.carrier) (n : N.carrier) :
    toColumns N (ofLow N (lowTensor N x n)) = (0, lowTensor N x n) := by
  rw [ofLow_lowTensor, toColumns_apply, topTensor_lsmul, lowTensor_lsmul, ul_mk, ur_mk,
    lr_mk, mul_zero, zero_mul, add_zero, one_mul, topTensor_zero]

/-- A bimodule over the triangular matrices is the bimodule of columns of its tensors with the
rows. -/
def columnsEquiv :
    N.carrier ≃ₗ[k] (topRowHom A ≫ N).carrier × (lowRowHom A ≫ N).carrier :=
  LinearEquiv.ofLinearMap (toColumns N) (LinearMap.coprod (ofTop N) (ofLow N))
    (by
      refine LinearMap.ext fun z => ?_
      have h₁ : ∀ z, toColumns N (ofTop N z) = (z, 0) := fun z => by
        induction z using Bimodule.Tensor.induction_on with
        | zero => rw [map_zero, map_zero]; rfl
        | tmul x n => exact toColumns_topTensor N x.1 x.2 n
        | add z w hz hw => rw [map_add, map_add, hz, hw, Prod.mk_add_mk, add_zero]
      have h₂ : ∀ z, toColumns N (ofLow N z) = (0, z) := fun z => by
        induction z using Bimodule.Tensor.induction_on with
        | zero => rw [map_zero, map_zero]; rfl
        | tmul x n => exact toColumns_lowTensor N x n
        | add z w hz hw => rw [map_add, map_add, hz, hw, Prod.mk_add_mk, add_zero]
      change toColumns N (ofTop N z.1 + ofLow N z.2) = z
      rw [map_add, h₁, h₂, Prod.mk_add_mk, add_zero, zero_add])
    (LinearMap.ext fun n => by
      change ofTop N (topTensor N 1 0 n) + ofLow N (lowTensor N 1 n) = n
      rw [ofTop_topTensor, ofLow_lowTensor, ← LinearMap.add_apply, ← map_add]
      have : (mk 1 0 0 + mk 0 0 1 : triangular k A.carrier) = 1 :=
        triangular.ext (add_zero 1) (add_zero 0) (zero_add 1)
      rw [this, lsmul_one])

/-- The bimodules over the triangular matrices are the columns of their tensors with the rows. -/
def columnsIso : 𝟭 (triangularAlg A ⟶ B) ≅ precompArrow (rowMap A) B ⋙ columns :=
  NatIso.ofComponents
    (fun N => BimoduleCat.isoMk (columnsEquiv N) (toColumnsHom N).2) fun _ => rfl

/-- The triangular matrices are the tensor `[1] ⊗ A`: the maps out of them are the arrows of maps
out of `A`. -/
instance isEquivalence_precompArrow : (precompArrow (rowMap A) B).IsEquivalence := by
  have : (precompArrow (rowMap A) B ⋙ columns).IsEquivalence :=
    Functor.isEquivalence_of_iso columnsIso
  have : (columns (k := k) (A := A.carrier) (B := B.carrier)).EssSurj :=
    ⟨fun N => ⟨_, ⟨(columnsIso.app N).symm⟩⟩⟩
  have : (columns (k := k) (A := A.carrier) (B := B.carrier)).IsEquivalence := { }
  exact Functor.isEquivalence_of_comp_right _ columns

end ComplementaryLemmas.BivariantExtension

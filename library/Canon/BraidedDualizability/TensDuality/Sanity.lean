/-
Tests for dualities of tensor categories in the presentable setting.
-/
import Canon.BraidedDualizability.TensDuality
import Canon.Lemmas.BraidedDualizability.FamilyDual.Duality
import Canon.Lemmas.BraidedDualizability.MopDual.MopExternalProduct
import Canon.Lemmas.BraidedDualizability.MopDual.Zigzag
import Canon.Lemmas.BraidedDualizability.MopDual.ZigzagMirror
import Canon.Lemmas.BraidedDualizability.ProductSwap
import Canon.Lemmas.BraidedDualizability.TensorFunctor
import Canon.Lemmas.BraidedDualizability.ZeroCollapse
import Canon.Lemmas.BraidedDualizability.ZeroProducts
import Canon.Lemmas.BraidedDualizability.UnitActionProducts
import Canon.Lemmas.BraidedDualizability.UnitEnd
import Canon.Lemmas.BraidedDualizability.UnitEndTransfer
import Canon.Lemmas.BraidedDualizability.ZeroUnit
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.RelativeProductGenerators
import Canon.Lemmas.PrTensor.VectProduct
import Canon.Lemmas.PrTensor.ModuleCells
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.PrTensor.Bimodule.Sanity
import Canon.PrTensor.DeligneKelly.Sanity
import Canon.PrTensor.ExternalProduct.Sanity
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for duals of tensor categories

* Examples: the category of vector spaces is its own dual (`vectTensDuality`), and so is the
  zero tensor category (`zeroTensDuality`).
* A non-trivial example: a product of copies of `Vect`, the families of vector spaces indexed
  by `I`, is its own dual through the families on the diagonal of `I × I`
  (`nonempty_tensDuality_family`); for two or more indices it is not equivalent to `Vect`
  (`isEmpty_famTens_equivalence_vect`), as for `Vect × Vect`
  (`nonempty_tensDuality_vect_pair`).
* The main example: every tensor category `C` has the multiplication opposite `C.mulOpposite`
  as a dual, with `C` itself as evaluation and as coevaluation, given presentations of the
  products that occur (`mopDuality`). The action of `c ⊠ d` on the evaluation is `(c ⊗ m) ⊗ d`
  and that of `d ⊠ c` on the coevaluation is `(d ⊗ m) ⊗ c`
  (`mopDuality_ev_twoSided`, `mopDuality_coev_twoSided`).
* Each zigzag is used: if `D` is zero and `C` has a dual `D`, then `C` is zero
  (`TensDuality.isZero_of_isZero_dual`), and if `C` is zero then so is each of its duals
  (`TensDuality.isZero_dual_of_isZero`). So vector spaces and the zero tensor category are
  dual in neither order.
* Two nonzero tensor categories that are not dual: `Vect` and the vector spaces over an
  extension field `K` of `k` other than `k`, in either order
  (`isEmpty_tensDuality_vect_extension`, `isEmpty_tensDuality_extension_vect`), for instance
  `K = ℝ` over `k = ℚ` (`isEmpty_tensDuality_rat_real`).
* Duality is symmetric: if `D` is a dual of `C`, then `C` is a dual of `D`, through the same
  evaluation and coevaluation, the factors of the products exchanged (`TensDuality.symm`).
* The evaluation and the coevaluation of a duality of a nonzero tensor category are not zero
  (`TensDuality.isZero_of_isZero_ev`, `TensDuality.isZero_of_isZero_coev`).
* The evaluation and the coevaluation match the centres: if `s` is carried by the evaluation to
  `s'` and `s'` by the coevaluation to `r`, then `s = r`
  (`TensDuality.eq_of_unitActLeft_ev_of_unitActMul_coev`). This needs both unit constraints.
* The evaluation is faithful on the centre: a central endomorphism of the unit of `C` acting by
  zero on it is zero, and likewise for `D` (`TensDuality.eq_zero_of_unitActLeft_ev` and its
  primed form); so is the coevaluation (`TensDuality.eq_zero_of_unitActMul_coev`). Each uses
  the identification of the two bracketings of a triple product.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open TensorCat (unitEndMap IsCentralUnitEnd isCentralUnitEnd_id isCentralUnitEnd_smul_id)
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

section
variable {k : Type u} [Field k]

/-- A composite of bimodule categories whose first factor has only zero objects has only zero
objects. -/
theorem isZero_of_composite {A B C : TensCat k} {M : BimodCatB A B} {N : BimodCatB B C}
    {Q : BimodCatB A C} (Z : BimodCatB.Composite M N Q)
    (h : ∀ m : M.carrier, IsZero m) (q : Q.carrier) : IsZero q := by
  have := Q.isLocallyPresentable
  refine isZero_of_forall_isZero_pure Z.isRelativeDeligneKellyProduct (fun m n => ?_) q
  have hadd := (Z.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 n).1
  exact (Z.functor.functor.flip.obj n).map_isZero (h m)

/-- A bimodule category whose right acting category has zero unit has only zero objects. -/
theorem isZero_bimod_of_isZero_right {A B : TensCat k} (M : BimodCatB A B)
    (h : IsZero (𝟙_ B.carrier)) (m : M.carrier) : IsZero m := by
  have := (M.rightAction_bilinear.2 m).1
  exact (((MonoidalRightAction.curriedAction B.carrier M.carrier).flip.obj m).map_isZero h).of_iso
    (ρᵣ m).symm

end

section Vect
variable (k : Type u) [Field k]

/-- The unit object is its own dual, with the identity 1-morphism as evaluation and as
coevaluation. -/
noncomputable def vectTensDuality :
    TensDuality (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat where
  prod := (BrTensCat.vect k).toTensCat
  prodPresentation := PrTensorLemmas.vectProduct k
  prod' := (BrTensCat.vect k).toTensCat
  prodPresentation' := PrTensorLemmas.vectProduct k
  ev := BimodCatB.regular _
  coev := BimodCatB.regular _
  zigzag := ⟨_, PrTensorLemmas.vectProduct k, PrTensorLemmas.vectProduct k,
    PrTensorLemmas.vectProduct k, PrTensorLemmas.vectProduct k,
    BimodCatB.regular _, BimodCatB.regular _, BimodCatB.regular _,
    isAssociatedProduct_tensor (ModuleCat.{u} k), isRightUnitProduct_tensor (ModuleCat.{u} k),
    isLeftUnitProduct_tensor (ModuleCat.{u} k),
    ⟨BimodCatB.ExternalProduct.ofProduct _⟩, ⟨BimodCatB.ExternalProduct.ofProduct _⟩,
    ⟨BimodCatB.Composite.ofLeftAction _⟩, ⟨Bicategory.Equivalence.id _⟩⟩
  zigzag' := ⟨_, PrTensorLemmas.vectProduct k, PrTensorLemmas.vectProduct k,
    PrTensorLemmas.vectProduct k, PrTensorLemmas.vectProduct k,
    BimodCatB.regular _, BimodCatB.regular _, BimodCatB.regular _,
    isAssociatedProduct_tensor (ModuleCat.{u} k), isRightUnitProduct_tensor (ModuleCat.{u} k),
    isLeftUnitProduct_tensor (ModuleCat.{u} k),
    ⟨BimodCatB.ExternalProduct.ofProduct _⟩, ⟨BimodCatB.ExternalProduct.ofProduct _⟩,
    ⟨BimodCatB.Composite.ofLeftAction _⟩, ⟨Bicategory.Equivalence.id _⟩⟩

end Vect

section Family

open FamilyDual (famTens toFunctors famTensDuality)

variable (k : Type u) [Field k] (I : Type u)

/-- The families of vector spaces indexed by `I`, a product of copies of `Vect`, are their own
dual: the evaluation and the coevaluation are the families indexed by `I`, acted on through
the diagonal of `I × I`. -/
theorem nonempty_tensDuality_family :
    Nonempty (TensDuality (famTens k I) (famTens k I)) :=
  ⟨famTensDuality k I⟩

/-- With two distinct indices, families of vector spaces are not equivalent to `Vect`. -/
theorem isEmpty_famTens_equivalence_vect {i j : I} (h : i ≠ j) :
    IsEmpty ((famTens k I).carrier ≌ (BrTensCat.vect k).toTensCat.carrier) :=
  ⟨fun e => (PrTensorLemmas.isEmpty_equivalence_discrete_functor_moduleCat k h).false
    ((toFunctors k I).symm.trans e)⟩

/-- `Vect × Vect` is its own dual and is not equivalent to `Vect`. -/
theorem nonempty_tensDuality_vect_pair :
    Nonempty (TensDuality (famTens k (ULift.{u} Bool)) (famTens k (ULift.{u} Bool))) ∧
      IsEmpty ((famTens k (ULift.{u} Bool)).carrier ≌ (BrTensCat.vect k).toTensCat.carrier) :=
  ⟨nonempty_tensDuality_family k _, isEmpty_famTens_equivalence_vect k _
    (i := ⟨true⟩) (j := ⟨false⟩) (by simp)⟩

end Family

section MultiplicationOpposite

open TensDual MonoidalOpposite

variable {k : Type u} [Field k] {C E E' W W₂ : TensCat k}

/-- The main example: the multiplication opposite is a dual of every tensor category. The
products, bracketed in both ways, the unit constraints and the products of bimodule categories
in the two zigzags enter through presentations: nothing is assumed about them beyond what
`TensDuality` asks of them. The evaluation and the coevaluation are `C`. -/
noncomputable def mopDuality (P : TensCat.Product C (mop C) E) (P' : TensCat.Product (mop C) C E')
    (T : TensCat.Product C E' W) (T' : TensCat.Product E C W)
    (hT : IsAssociatedProduct P.functor P'.functor T.functor T'.functor)
    (U : TensCat.Product C (BrTensCat.vect k).toTensCat C) (hU : IsRightUnitProduct U.functor)
    (U' : TensCat.Product (BrTensCat.vect k).toTensCat C C) (hU' : IsLeftUnitProduct U'.functor)
    {I : BimodCatB C W} (eI : BimodCatB.ExternalProduct (BimodCatB.regular C) (coevaluation P') U T I)
    {J : BimodCatB W C} (eJ : BimodCatB.ExternalProduct (evaluation P) (BimodCatB.regular C) T' U' J)
    (S : TensCat.Product (mop C) E W₂) (S' : TensCat.Product E' (mop C) W₂)
    (hS : IsAssociatedProduct P'.functor P.functor S.functor S'.functor)
    (V : TensCat.Product (mop C) (BrTensCat.vect k).toTensCat (mop C))
    (hV : IsRightUnitProduct V.functor)
    (V' : TensCat.Product (BrTensCat.vect k).toTensCat (mop C) (mop C))
    (hV' : IsLeftUnitProduct V'.functor)
    {I₂ : BimodCatB (mop C) W₂}
    (eI₂ : BimodCatB.ExternalProduct (coevaluation P') (BimodCatB.regular (mop C)) V' S' I₂)
    {J₂ : BimodCatB W₂ (mop C)}
    (eJ₂ : BimodCatB.ExternalProduct (BimodCatB.regular (mop C)) (evaluation P) S V J₂) :
    TensDuality C C.mulOpposite where
  prod := E
  prodPresentation := rightMopProduct P
  prod' := E'
  prodPresentation' := leftMopProduct P'
  ev := evaluation P
  coev := coevaluation P'
  zigzag := ⟨W, T, T', U, U', I, J, BimodCatB.regular C, isAssociatedProduct_mop₂ hT, hU, hU',
    ⟨eI⟩, ⟨eJ⟩, nonempty_composite_zigzag hT hU hU' eI eJ, ⟨Bicategory.Equivalence.id _⟩⟩
  zigzag' := by
    obtain ⟨c⟩ := nonempty_composite_zigzagMirror hS hV hV' eI₂ eJ₂
    exact ⟨W₂, leftMopProduct S, rightMopProduct S', targetMopProduct (leftMopProduct V),
      targetMopProduct (rightMopProduct V'), restrictLeft I₂, restrictRight J₂,
      restrictRight (restrictLeft (BimodCatB.regular (mop C))),
      isAssociatedProduct_mop₁₃ hS, isRightUnitProduct_mop hV, isLeftUnitProduct_mop hV',
      nonempty_externalProduct_restrictLeft eI₂, nonempty_externalProduct_restrictRight eJ₂,
      nonempty_composite_restrict c, nonempty_equivalence_restrict_regular C⟩

variable (P : TensCat.Product C (mop C) E) (P' : TensCat.Product (mop C) C E')
    (T : TensCat.Product C E' W) (T' : TensCat.Product E C W)
    (hT : IsAssociatedProduct P.functor P'.functor T.functor T'.functor)
    (U : TensCat.Product C (BrTensCat.vect k).toTensCat C) (hU : IsRightUnitProduct U.functor)
    (U' : TensCat.Product (BrTensCat.vect k).toTensCat C C) (hU' : IsLeftUnitProduct U'.functor)
    {I : BimodCatB C W} (eI : BimodCatB.ExternalProduct (BimodCatB.regular C) (coevaluation P') U T I)
    {J : BimodCatB W C} (eJ : BimodCatB.ExternalProduct (evaluation P) (BimodCatB.regular C) T' U' J)
    (S : TensCat.Product (mop C) E W₂) (S' : TensCat.Product E' (mop C) W₂)
    (hS : IsAssociatedProduct P'.functor P.functor S.functor S'.functor)
    (V : TensCat.Product (mop C) (BrTensCat.vect k).toTensCat (mop C))
    (hV : IsRightUnitProduct V.functor)
    (V' : TensCat.Product (BrTensCat.vect k).toTensCat (mop C) (mop C))
    (hV' : IsLeftUnitProduct V'.functor)
    {I₂ : BimodCatB (mop C) W₂}
    (eI₂ : BimodCatB.ExternalProduct (coevaluation P') (BimodCatB.regular (mop C)) V' S' I₂)
    {J₂ : BimodCatB W₂ (mop C)}
    (eJ₂ : BimodCatB.ExternalProduct (BimodCatB.regular (mop C)) (evaluation P) S V J₂)

/-- The evaluation of this duality is `C`, on which `c ⊠ d` acts by `m ↦ (c ⊗ m) ⊗ d`: the
second factor acts from the right, in the opposite order. -/
theorem mopDuality_ev_twoSided :
    let δ := mopDuality P P' T T' hT U hU U' hU' eI eJ S S' hS V hV V' hV' eI₂ eJ₂
    δ.ev.carrier = C.carrier ∧
      ∀ (c d : C.carrier) (m : δ.ev.carrier),
        Nonempty (δ.prodPresentation.functor.obj (c, d) ⊙ₗ m ≅
          (((c ⊗ (show C.carrier from m)) ⊗ d : C.carrier) : δ.ev.carrier)) :=
  ⟨rfl, fun c d m => ⟨evaluationIso P (c, ⟨d⟩) m⟩⟩

/-- The coevaluation of this duality is `C`, on which `d ⊠ c` acts by `m ↦ (d ⊗ m) ⊗ c`. -/
theorem mopDuality_coev_twoSided :
    let δ := mopDuality P P' T T' hT U hU U' hU' eI eJ S S' hS V hV V' hV' eI₂ eJ₂
    δ.coev.carrier = C.carrier ∧
      ∀ (c d : C.carrier) (m : δ.coev.carrier),
        Nonempty (m ⊙ᵣ δ.prodPresentation'.functor.obj (d, c) ≅
          (((d ⊗ (show C.carrier from m)) ⊗ c : C.carrier) : δ.coev.carrier)) :=
  ⟨rfl, fun c d m => ⟨coevaluationIso P' m (⟨d⟩, c)⟩⟩

/-- The tensor product of the dual is that of `C` in the opposite order. -/
theorem mulOpposite_tensor_reversed (c d : C.carrier) :
    MonoidalCategoryStruct.tensorObj (C := C.mulOpposite.carrier) c d =
      MonoidalCategoryStruct.tensorObj (C := C.carrier) d c :=
  rfl

end MultiplicationOpposite

section Zero
variable {k : Type u} [Field k]

/-- If a bimodule category with only zero objects is equivalent to the regular one, every object
of the tensor category is zero. -/
theorem isZero_of_equivalence_regular {C : TensCat k} {Z : BimodCatB C C}
    (e : Bicategory.Equivalence Z (BimodCatB.regular C)) (h : ∀ z : Z.carrier, IsZero z)
    (c : C.carrier) : IsZero c := by
  have hF := e.hom.toBimoduleFunctor.isRightExactLinear.1
  let F := e.hom.toBimoduleFunctor.toFunctor
  let G := e.inv.toBimoduleFunctor.toFunctor
  have i : F.obj (G.obj c) ≅ c :=
    { hom := e.counit.hom.1.app c
      inv := e.counit.inv.1.app c
      hom_inv_id := congrArg (fun t => t.1.app c) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.1.app c) e.counit.inv_hom_id }
  exact (F.map_isZero (h _)).of_iso i.symm

variable {C D : TensCat k}

/-- The first zigzag: a tensor category with a zero dual is zero. -/
theorem TensDuality.isZero_of_isZero_dual (d : TensDuality C D) (hD : IsZero (𝟙_ D.carrier))
    (c : C.carrier) : IsZero c := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, -, ⟨cZ⟩, ⟨eZ⟩⟩ := d.zigzag
  have hW := isZero_tensorUnit_product_right T (isZero_tensorUnit_product_left d.prodPresentation' hD)
  exact isZero_of_equivalence_regular eZ
    (isZero_of_composite cZ (isZero_bimod_of_isZero_right I hW)) c

/-- The second zigzag: every dual of a zero tensor category is zero. -/
theorem TensDuality.isZero_dual_of_isZero (d : TensDuality C D) (hC : IsZero (𝟙_ C.carrier))
    (x : D.carrier) : IsZero x := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, -, ⟨cZ⟩, ⟨eZ⟩⟩ := d.zigzag'
  have hW := isZero_tensorUnit_product_right T (isZero_tensorUnit_product_left d.prodPresentation hC)
  exact isZero_of_equivalence_regular eZ
    (isZero_of_composite cZ (isZero_bimod_of_isZero_right I hW)) x


/-- A product of bimodule categories one of which has only zero objects has only zero
objects. -/
theorem isZero_of_externalProduct {A₁ A₂ A B₁ B₂ B : TensCat k} {M : BimodCatB A₁ B₁}
    {N : BimodCatB A₂ B₂} {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B}
    {P : BimodCatB A B} (E : BimodCatB.ExternalProduct M N TA TB P)
    (h : (∀ m : M.carrier, IsZero m) ∨ ∀ n : N.carrier, IsZero n) (p : P.carrier) :
    IsZero p := by
  have := P.isLocallyPresentable
  have e : (𝟙 (𝟭 P.carrier)) = 0 :=
    E.isDeligneKellyProduct.natTrans_ext (isCocontinuousLinear_id k) (isCocontinuousLinear_id k)
      fun m n => by
        rcases h with h | h
        · have := (E.isDeligneKellyProduct.isCocontinuousBilinear.2 n).1
          exact ((E.functor.flip.obj n).map_isZero (h m)).eq_of_src _ _
        · have := (E.isDeligneKellyProduct.isCocontinuousBilinear.1 m).1
          exact ((E.functor.obj m).map_isZero (h n)).eq_of_src _ _
  exact (IsZero.iff_id_eq_zero p).2
    (congrArg (fun t : 𝟭 P.carrier ⟶ 𝟭 P.carrier => t.app p) e)

/-- The evaluation of a duality of a nonzero tensor category is not zero. -/
theorem TensDuality.isZero_of_isZero_ev (d : TensDuality C D)
    (h : ∀ m : d.ev.carrier, IsZero m) (c : C.carrier) : IsZero c := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, ⟨EJ⟩, ⟨cZ⟩, ⟨eZ⟩⟩ := d.zigzag
  have := Z.isLocallyPresentable
  have hJ := isZero_of_externalProduct EJ (Or.inl h)
  refine isZero_of_equivalence_regular eZ (fun z => ?_) c
  refine isZero_of_forall_isZero_pure cZ.isRelativeDeligneKellyProduct (fun m n => ?_) z
  have := (cZ.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 m).1
  exact (cZ.functor.functor.obj m).map_isZero (hJ n)

/-- The coevaluation of a duality of a nonzero tensor category is not zero. -/
theorem TensDuality.isZero_of_isZero_coev (d : TensDuality C D)
    (h : ∀ m : d.coev.carrier, IsZero m) (c : C.carrier) : IsZero c := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, ⟨EI⟩, -, ⟨cZ⟩, ⟨eZ⟩⟩ := d.zigzag
  exact isZero_of_equivalence_regular eZ
    (isZero_of_composite cZ (isZero_of_externalProduct EI (Or.inr h))) c

end Zero


section NotDual
variable (k : Type u) [Field k]

/-- The zero tensor category is not a dual of vector spaces. -/
theorem isEmpty_tensDuality_vect_zero :
    IsEmpty (TensDuality (BrTensCat.vect k).toTensCat (PrTensorLemmas.zeroTensCat k)) :=
  ⟨fun d => PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
    (d.isZero_of_isZero_dual (isZero_zeroTensCat _) _)⟩

/-- Vector spaces are not a dual of the zero tensor category. -/
theorem isEmpty_tensDuality_zero_vect :
    IsEmpty (TensDuality (PrTensorLemmas.zeroTensCat k) (BrTensCat.vect k).toTensCat) :=
  ⟨fun d => PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
    (d.isZero_dual_of_isZero (isZero_zeroTensCat _) _)⟩

/-- The zero tensor category is its own dual, through zero bimodule categories. -/
noncomputable def zeroTensDuality :
    TensDuality (PrTensorLemmas.zeroTensCat k) (PrTensorLemmas.zeroTensCat k) where
  prod := PrTensorLemmas.zeroTensCat k
  prodPresentation := zeroProductLeft _
  prod' := PrTensorLemmas.zeroTensCat k
  prodPresentation' := zeroProductLeft _
  ev := BimodCatB.zero _ _
  coev := BimodCatB.zero _ _
  zigzag := ⟨_, zeroProductLeft _, zeroProductLeft _, zeroProductLeft _, zeroProductRight _,
    BimodCatB.regular _, BimodCatB.regular _, BimodCatB.regular _,
    isAssociatedProduct_of_isZero _ _ _ _ isZero_zeroTensCat,
    isRightUnitProduct_of_isZero _ isZero_zeroTensCat,
    isLeftUnitProduct_of_isZero _ isZero_zeroTensCat,
    ⟨externalProductOfIsZero _ _ (𝟙_ (PrTensorLemmas.zeroTensCat k).carrier)
      (isZero_zeroTensCat (k := k)) (Or.inl (isZero_zeroTensCat (k := k)))⟩,
    ⟨externalProductOfIsZero _ _ (𝟙_ (PrTensorLemmas.zeroTensCat k).carrier)
      (isZero_zeroTensCat (k := k)) (Or.inr (isZero_zeroTensCat (k := k)))⟩,
    ⟨BimodCatB.Composite.ofLeftAction _⟩, ⟨Bicategory.Equivalence.id _⟩⟩
  zigzag' := ⟨_, zeroProductLeft _, zeroProductLeft _, zeroProductLeft _, zeroProductRight _,
    BimodCatB.regular _, BimodCatB.regular _, BimodCatB.regular _,
    isAssociatedProduct_of_isZero _ _ _ _ (isZero_zeroTensCat (k := k)),
    isRightUnitProduct_of_isZero _ (isZero_zeroTensCat (k := k)),
    isLeftUnitProduct_of_isZero _ (isZero_zeroTensCat (k := k)),
    ⟨externalProductOfIsZero _ _ (𝟙_ (PrTensorLemmas.zeroTensCat k).carrier)
      (isZero_zeroTensCat (k := k)) (Or.inr (isZero_zeroTensCat (k := k)))⟩,
    ⟨externalProductOfIsZero _ _ (𝟙_ (PrTensorLemmas.zeroTensCat k).carrier)
      (isZero_zeroTensCat (k := k)) (Or.inl (isZero_zeroTensCat (k := k)))⟩,
    ⟨BimodCatB.Composite.ofLeftAction _⟩, ⟨Bicategory.Equivalence.id _⟩⟩

end NotDual

section Extension

variable (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K]

/-- Multiplication by a scalar of `K`, on the unit object of the vector spaces over `K`. -/
noncomputable def scalarUnitEnd (a : K) :
    𝟙_ (PrTensorLemmas.moduleBrTensCat k K).toTensCat.carrier ⟶
      𝟙_ (PrTensorLemmas.moduleBrTensCat k K).toTensCat.carrier :=
  show 𝟙_ (ModuleCat.{u} K) ⟶ 𝟙_ (ModuleCat.{u} K) from a • 𝟙 _

open ModuleCat in
/-- Let `P` be `Vect_K ⊠ Vect` and `W` be `Vect ⊠ P`. If a composite over `W` is equivalent to
the identity 1-morphism of `Vect`, then `K = k`: the scalars of `K` act on it through the
centre of `W`, and `Vect` has only the scalars of `k` as endomorphisms of its unit object. -/
theorem surjective_algebraMap_of_equivalence_regular_vect {P W : TensCat k}
    (Pres : TensCat.Product (PrTensorLemmas.moduleBrTensCat k K).toTensCat
      (BrTensCat.vect k).toTensCat P)
    (T : TensCat.Product (BrTensCat.vect k).toTensCat P W)
    {I : BimodCatB (BrTensCat.vect k).toTensCat W} {J : BimodCatB W (BrTensCat.vect k).toTensCat}
    {Z : BimodCatB (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat}
    (cZ : BimodCatB.Composite I J Z)
    (eZ : Bicategory.Equivalence Z (BimodCatB.regular (BrTensCat.vect k).toTensCat)) :
    Function.Surjective (algebraMap k K) := by
  let e : Z.carrier ≌ (BimodCatB.regular (BrTensCat.vect k).toTensCat).carrier :=
    CategoryTheory.Equivalence.mk eZ.hom.toBimoduleFunctor.toFunctor
      eZ.inv.toBimoduleFunctor.toFunctor
      { hom := eZ.unit.hom.1
        inv := eZ.unit.inv.1
        hom_inv_id := congrArg (fun t => t.1) eZ.unit.hom_inv_id
        inv_hom_id := congrArg (fun t => t.1) eZ.unit.inv_hom_id }
      { hom := eZ.counit.hom.1
        inv := eZ.counit.inv.1
        hom_inv_id := congrArg (fun t => t.1) eZ.counit.hom_inv_id
        inv_hom_id := congrArg (fun t => t.1) eZ.counit.inv_hom_id }
  have hadd : e.inverse.Additive := eZ.inv.toBimoduleFunctor.isRightExactLinear.1
  have hlin : Functor.Linear k e.inverse := eZ.inv.toBimoduleFunctor.isRightExactLinear.2.1
  let v : (BimodCatB.regular (BrTensCat.vect k).toTensCat).carrier :=
    𝟙_ (BrTensCat.vect k).toTensCat.carrier
  refine surjective_algebraMap_of_composite cZ (K := K)
    (fun a => unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ (BrTensCat.vect k).toTensCat.carrier))
      (unitEndMap Pres.functor (Prod.mkHom (scalarUnitEnd k K a)
        (𝟙 (𝟙_ (BrTensCat.vect k).toTensCat.carrier))))))
    (fun a => isCentralUnitEnd_product T isCentralUnitEnd_id
      (isCentralUnitEnd_product Pres (isCentralUnitEnd_smul_id (C := ModuleCat.{u} K) a)
        isCentralUnitEnd_id))
    ?_ ?_ ?_ (z := e.inverse.obj v) ?_ ?_
  · have h0 : scalarUnitEnd k K 1 = 𝟙 _ := one_smul K (𝟙 (𝟙_ (ModuleCat.{u} K)))
    rw [h0]
    simp [unitEndMap]
  · intro a a'
    have h0 : scalarUnitEnd k K (a * a') = scalarUnitEnd k K a ≫ scalarUnitEnd k K a' := by
      have h : (a * a') • 𝟙 (𝟙_ (ModuleCat.{u} K)) =
          (a • 𝟙 (𝟙_ (ModuleCat.{u} K))) ≫ (a' • 𝟙 (𝟙_ (ModuleCat.{u} K))) := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, mul_smul]
      exact h
    rw [h0, ← TensorCat.unitEndMap_comp]
    congr 1
    refine Prod.ext (Category.id_comp _).symm ?_
    exact (congrArg (unitEndMap Pres.functor)
      (Prod.ext rfl (Category.id_comp _).symm)).trans
        (TensorCat.unitEndMap_comp Pres.functor (Prod.mkHom (scalarUnitEnd k K a) (𝟙 _))
          (Prod.mkHom (scalarUnitEnd k K a') (𝟙 _)))
  · intro a c
    have h0 : scalarUnitEnd k K (a - algebraMap k K c) = scalarUnitEnd k K a - c • 𝟙 _ := by
      have h : (a - algebraMap k K c) • 𝟙 (𝟙_ (ModuleCat.{u} K)) =
          a • 𝟙 (𝟙_ (ModuleCat.{u} K)) - c • 𝟙 (𝟙_ (ModuleCat.{u} K)) := by
        have hc : c • 𝟙 (𝟙_ (ModuleCat.{u} K)) =
            algebraMap k K c • 𝟙 (𝟙_ (ModuleCat.{u} K)) := by
          refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
          exact (algebraMap_smul K c x).symm
        rw [sub_smul, hc]
      exact h
    rw [h0, unitEndMap_sub_smul_left, unitEndMap_sub_smul_right]
  · intro f
    let g : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) := e.inverse.preimage f
    have hg : e.inverse.preimage f = (g.hom (1 : k) : k) • 𝟙 v := by
      change g = (g.hom (1 : k) : k) • 𝟙 (𝟙_ (ModuleCat.{u} k))
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      exact (mul_one (g.hom (1 : k) : k)).symm
    refine ⟨(g.hom (1 : k) : k), ?_⟩
    rw [← e.inverse.map_preimage f, hg, Functor.map_smul, CategoryTheory.Functor.map_id]
  · intro h0
    have h1 : e.inverse.map (𝟙 v) = e.inverse.map 0 := by
      rw [CategoryTheory.Functor.map_id, h0, Functor.map_zero]
    exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
      ((IsZero.iff_id_eq_zero _).mpr (e.inverse.map_injective h1))

/-- For an extension field `K` of `k` other than `k`, the vector spaces over `K` are not a dual
of `Vect`. -/
theorem isEmpty_tensDuality_vect_extension (h : ¬ Function.Surjective (algebraMap k K)) :
    IsEmpty (TensDuality (BrTensCat.vect k).toTensCat
      (PrTensorLemmas.moduleBrTensCat k K).toTensCat) := by
  refine ⟨fun d => h ?_⟩
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, -, ⟨cZ⟩, ⟨eZ⟩⟩ := d.zigzag
  exact surjective_algebraMap_of_equivalence_regular_vect k K d.prodPresentation' T cZ eZ

/-- For an extension field `K` of `k` other than `k`, `Vect` is not a dual of the vector spaces
over `K`. -/
theorem isEmpty_tensDuality_extension_vect (h : ¬ Function.Surjective (algebraMap k K)) :
    IsEmpty (TensDuality (PrTensorLemmas.moduleBrTensCat k K).toTensCat
      (BrTensCat.vect k).toTensCat) := by
  refine ⟨fun d => h ?_⟩
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, -, ⟨cZ⟩, ⟨eZ⟩⟩ := d.zigzag'
  exact surjective_algebraMap_of_equivalence_regular_vect k K d.prodPresentation T cZ eZ

/-- Over the rational numbers, the vector spaces over the real numbers are not a dual of the
rational vector spaces, although neither tensor category is zero. -/
theorem isEmpty_tensDuality_rat_real :
    IsEmpty (TensDuality (BrTensCat.vect ℚ).toTensCat
      (PrTensorLemmas.moduleBrTensCat ℚ ℝ).toTensCat) := by
  refine isEmpty_tensDuality_vect_extension ℚ ℝ fun h => ?_
  obtain ⟨q, hq⟩ := h (Real.sqrt 2)
  exact irrational_sqrt_two.ne_rat q (by simpa using hq.symm)

end Extension

section Symmetry

attribute [local instance] TensorCat.monoidalProdSwap

variable {k : Type u} [Field k]

/-- A product `C ⊠ D` presented as a product `D ⊠ C`, by `(d, c) ↦ c ⊠ d`. -/
noncomputable def productSwap {C D E : TensCat k} (T : TensCat.Product C D E) :
    TensCat.Product D C E where
  functor := CategoryTheory.Prod.swap D.carrier C.carrier ⋙ T.functor
  isDeligneKellyProduct := T.isDeligneKellyProduct.flip k

variable {A₁ A₂ A B₁ B₂ B : TensCat k} {M : BimodCatB A₁ B₁} {N : BimodCatB A₂ B₂}
  {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B} {P : BimodCatB A B}

/-- An external product `M ⊠ N` presented as an external product `N ⊠ M`. -/
noncomputable def externalProductSwap (e : BimodCatB.ExternalProduct M N TA TB P) :
    BimodCatB.ExternalProduct N M (productSwap TA) (productSwap TB) P where
  functor := e.functor.flip
  isDeligneKellyProduct := e.isDeligneKellyProduct.flip k
  leftIso a₂ a₁ n m := e.leftIso a₁ a₂ m n
  rightIso n m b₂ b₁ := e.rightIso m n b₁ b₂
  leftIso_naturality {a₂ a₂' a₁ a₁' n n' m m'} f₂ f₁ h g := by
    have h₀ := e.leftIso_naturality f₁ f₂ g h
    have h₁ := (e.functor.map (f₁ ⊙ₗₘ g)).naturality (f₂ ⊙ₗₘ h)
    have h₂ := (e.functor.map g).naturality h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans (h₀.trans (congrArg
        (fun t => _ ≫ (TA.functor.map (Prod.mkHom f₁ f₂) ⊙ₗₘ t)) h₂.symm))))
  rightIso_naturality {n n' m m' b₂ b₂' b₁ b₁'} h g f₂ f₁ := by
    have h₀ := e.rightIso_naturality g h f₁ f₂
    have h₁ := (e.functor.map (g ⊙ᵣₘ f₁)).naturality (h ⊙ᵣₘ f₂)
    have h₂ := (e.functor.map g).naturality h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans (h₀.trans (congrArg
        (fun t => _ ≫ (t ⊙ᵣₘ TB.functor.map (Prod.mkHom f₁ f₂))) h₂.symm))))
  leftIso_associativity a₂ a₂' a₁ a₁' n m := by
    have h₁ := (e.functor.map (αₗ a₁ a₁' m).hom).naturality (αₗ a₂ a₂' n).hom
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((e.leftIso_associativity a₁ a₁' a₂ a₂' m n).trans ?_)))
    exact congrArg (fun d => _ ≫ (d ⊵ₗ (e.functor.obj m).obj n) ≫ _)
      ((congrArg (fun t => t ≫ δ TA.functor (a₁, a₂) (a₁', a₂')) (TA.functor.map_id _)).trans
        (Category.id_comp _)).symm
  leftIso_unitality n m := by
    refine Eq.trans ?_ ((e.leftIso_unitality m n).trans
      ((e.functor.map (λₗ m).hom).naturality (λₗ n).hom).symm)
    exact congrArg (fun d => _ ≫ (d ⊵ₗ (e.functor.obj m).obj n) ≫ _)
      ((congrArg (fun t => t ≫ η TA.functor) (TA.functor.map_id _)).trans (Category.id_comp _))
  rightIso_associativity n m b₂ b₂' b₁ b₁' := by
    have h₁ := (e.functor.map (αᵣ m b₁ b₁').hom).naturality (αᵣ n b₂ b₂').hom
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((e.rightIso_associativity m n b₁ b₁' b₂ b₂').trans ?_)))
    exact congrArg (fun d => _ ≫ ((e.functor.obj m).obj n ⊴ᵣ d) ≫ _)
      ((congrArg (fun t => t ≫ δ TB.functor (b₁, b₂) (b₁', b₂')) (TB.functor.map_id _)).trans
        (Category.id_comp _)).symm
  rightIso_unitality n m := by
    refine Eq.trans ?_ ((e.rightIso_unitality m n).trans
      ((e.functor.map (ρᵣ m).hom).naturality (ρᵣ n).hom).symm)
    exact congrArg (fun d => _ ≫ ((e.functor.obj m).obj n ⊴ᵣ d) ≫ _)
      ((congrArg (fun t => t ≫ η TB.functor) (TB.functor.map_id _)).trans (Category.id_comp _))
  middle a₂ a₁ n m b₂ b₁ := by
    have h₁ := (e.functor.map (TensorCat.BimoduleCategory.middleAssocIso a₁ m b₁).hom).naturality
      (TensorCat.BimoduleCategory.middleAssocIso a₂ n b₂).hom
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans (e.middle a₁ a₂ m n b₁ b₂)))

/-- Duality is symmetric: with the factors of every product exchanged, a duality that exhibits
`D` as a dual of `C` exhibits `C` as a dual of `D`. The two zigzags change places. -/
noncomputable def TensDuality.symm {C D : TensCat k} (d : TensDuality C D) : TensDuality D C where
  prod := d.prod
  prodPresentation := productSwap d.prodPresentation
  prod' := d.prod'
  prodPresentation' := productSwap d.prodPresentation'
  ev := d.ev
  coev := d.coev
  zigzag := by
    obtain ⟨W, T, T', U, U', I, J, Z, hW, hU, hU', ⟨EI⟩, ⟨EJ⟩, hZ⟩ := d.zigzag'
    exact ⟨W, productSwap T', productSwap T, productSwap U', productSwap U, I, J, Z,
      isAssociatedProduct_swap hW, isRightUnitProduct_swap hU', isLeftUnitProduct_swap hU,
      ⟨externalProductSwap EI⟩, ⟨externalProductSwap EJ⟩, hZ⟩
  zigzag' := by
    obtain ⟨W, T, T', U, U', I, J, Z, hW, hU, hU', ⟨EI⟩, ⟨EJ⟩, hZ⟩ := d.zigzag
    exact ⟨W, productSwap T', productSwap T, productSwap U', productSwap U, I, J, Z,
      isAssociatedProduct_swap hW, isRightUnitProduct_swap hU', isLeftUnitProduct_swap hU,
      ⟨externalProductSwap EI⟩, ⟨externalProductSwap EJ⟩, hZ⟩

end Symmetry

section Centre

open TensorCat (unitActMul unitActMul_id unitActMul_naturality)

variable {k : Type u} [Field k]

variable {C D : TensCat k}

/-- In a duality the evaluation and the coevaluation match the centres of `C` and `D`: if on
the evaluation `s ⊠ 𝟙` acts as `𝟙 ⊠ s'` and on the coevaluation `s' ⊠ 𝟙` acts as `𝟙 ⊠ r`,
for endomorphisms of units with `s` and `r` central, then `s = r`. Both unit constraints and
the associativity constraint of the first zigzag are used. -/
theorem TensDuality.eq_of_unitActLeft_ev_of_unitActMul_coev (d : TensDuality C D)
    {s r : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier} {s' : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier}
    (hs : IsCentralUnitEnd s) (hr : IsCentralUnitEnd r)
    (h : ∀ m : d.ev.carrier,
      unitActLeft (unitEndMap d.prodPresentation.functor (Prod.mkHom s (𝟙 (𝟙_ D.carrier)))) m =
        unitActLeft
          (unitEndMap d.prodPresentation.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier)) s')) m)
    (h' : ∀ m : d.coev.carrier,
      unitActMul (unitEndMap d.prodPresentation'.functor (Prod.mkHom s' (𝟙 (𝟙_ C.carrier)))) m =
        unitActMul
          (unitEndMap d.prodPresentation'.functor (Prod.mkHom (𝟙 (𝟙_ D.carrier)) r)) m) :
    s = r := by
  obtain ⟨W, T, T', U, U', I, J, Z, hA, hU, hU', ⟨EI⟩, ⟨EJ⟩, ⟨cZ⟩, ⟨eZ⟩⟩ := d.zigzag
  have := I.isLocallyPresentable
  have := J.isLocallyPresentable
  have := Z.isLocallyPresentable
  let t₁ := unitEndMap T.functor (Prod.mkHom s (𝟙 (𝟙_ d.prod'.carrier)))
  let t := unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier))
    (unitEndMap d.prodPresentation'.functor (Prod.mkHom s' (𝟙 (𝟙_ C.carrier)))))
  let t₂ := unitEndMap T'.functor (Prod.mkHom (𝟙 (𝟙_ d.prod.carrier)) r)
  have eC : unitEndMap d.prodPresentation.functor
      (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (𝟙 (𝟙_ D.carrier))) = 𝟙 _ := TensorCat.unitEndMap_id _
  have eD : unitEndMap d.prodPresentation'.functor
      (Prod.mkHom (𝟙 (𝟙_ D.carrier)) (𝟙 (𝟙_ C.carrier))) = 𝟙 _ := TensorCat.unitEndMap_id _
  have ht₁ : t₁ = unitEndMap T'.functor
      (Prod.mkHom (unitEndMap d.prodPresentation.functor (Prod.mkHom s (𝟙 (𝟙_ D.carrier))))
        (𝟙 (𝟙_ C.carrier))) := by
    simpa only [eD] using unitEndMap_associated hA s (𝟙 _) (𝟙 _)
  have ht : t = unitEndMap T'.functor
      (Prod.mkHom (unitEndMap d.prodPresentation.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier)) s'))
        (𝟙 (𝟙_ C.carrier))) := unitEndMap_associated hA (𝟙 _) s' (𝟙 _)
  have ht₂ : t₂ = unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier))
      (unitEndMap d.prodPresentation'.functor (Prod.mkHom (𝟙 (𝟙_ D.carrier)) r))) := by
    simpa only [eC] using (unitEndMap_associated hA (𝟙 _) (𝟙 _) r).symm
  have hI : ∀ i : I.carrier, unitActLeft s i = unitActMul t₁ i ∧
      unitActMul t i = unitActMul t₂ i := fun i => by
    let nat (w : 𝟙_ W.carrier ⟶ 𝟙_ W.carrier) : 𝟭 I.carrier ⟶ 𝟭 I.carrier :=
      { app := fun i => unitActMul w i
        naturality := fun _ _ f => (unitActMul_naturality w f).symm }
    let l : 𝟭 I.carrier ⟶ 𝟭 I.carrier :=
      { app := fun i => unitActLeft s i
        naturality := fun _ _ f => (unitActLeft_naturality s f).symm }
    have e₁ : l = nat t₁ := EI.isDeligneKellyProduct.natTrans_ext (isCocontinuousLinear_id k)
      (isCocontinuousLinear_id k) fun c v => by
        change unitActLeft s ((EI.functor.obj c).obj v) = unitActMul t₁ ((EI.functor.obj c).obj v)
        rw [unitActMul_externalProduct EI]
        conv_lhs => rw [← unitEndMap_of_isRightUnitProduct hU s]
        rw [unitActLeft_externalProduct EI, unitActLeft_id, unitActMul_id]
        exact congrArg (fun f => (EI.functor.map f).app v ≫ _) (hs c)
    have e₂ : nat t = nat t₂ := EI.isDeligneKellyProduct.natTrans_ext (isCocontinuousLinear_id k)
      (isCocontinuousLinear_id k) fun c v => by
        change unitActMul t ((EI.functor.obj c).obj v) = unitActMul t₂ ((EI.functor.obj c).obj v)
        rw [ht₂, unitActMul_externalProduct EI, unitActMul_externalProduct EI, h' v]
    exact ⟨congrArg (fun n => n.app i) e₁, congrArg (fun n => n.app i) e₂⟩
  have hJ : ∀ j : J.carrier, unitActLeft t₁ j = unitActLeft t j ∧
      unitActMul r j = unitActLeft t₂ j := fun j => by
    let nat (w : 𝟙_ W.carrier ⟶ 𝟙_ W.carrier) : 𝟭 J.carrier ⟶ 𝟭 J.carrier :=
      { app := fun j => unitActLeft w j
        naturality := fun _ _ f => (unitActLeft_naturality w f).symm }
    let l : 𝟭 J.carrier ⟶ 𝟭 J.carrier :=
      { app := fun j => unitActMul r j
        naturality := fun _ _ f => (unitActMul_naturality r f).symm }
    have e₁ : nat t₁ = nat t := EJ.isDeligneKellyProduct.natTrans_ext (isCocontinuousLinear_id k)
      (isCocontinuousLinear_id k) fun m c => by
        change unitActLeft t₁ ((EJ.functor.obj m).obj c) = unitActLeft t ((EJ.functor.obj m).obj c)
        rw [ht₁, ht, unitActLeft_externalProduct EJ, unitActLeft_externalProduct EJ, h m]
    have e₂ : l = nat t₂ := EJ.isDeligneKellyProduct.natTrans_ext (isCocontinuousLinear_id k)
      (isCocontinuousLinear_id k) fun m c => by
        change unitActMul r ((EJ.functor.obj m).obj c) = unitActLeft t₂ ((EJ.functor.obj m).obj c)
        rw [unitActLeft_externalProduct EJ]
        conv_lhs => rw [← unitEndMap_of_isLeftUnitProduct hU' r]
        rw [unitActMul_externalProduct EJ, unitActLeft_id, unitActMul_id]
        exact congrArg (fun f => _ ≫ (EJ.functor.obj m).map f) (hr c).symm
    exact ⟨congrArg (fun n => n.app j) e₁, congrArg (fun n => n.app j) e₂⟩
  have hZ : ∀ z : Z.carrier, unitActLeft s z = unitActMul r z := fun z => by
    let l : 𝟭 Z.carrier ⟶ 𝟭 Z.carrier :=
      { app := fun z => unitActLeft s z
        naturality := fun _ _ f => (unitActLeft_naturality s f).symm }
    let l' : 𝟭 Z.carrier ⟶ 𝟭 Z.carrier :=
      { app := fun z => unitActMul r z
        naturality := fun _ _ f => (unitActMul_naturality r f).symm }
    have e : l = l' := cZ.isRelativeDeligneKellyProduct.natTrans_ext_balanced
      (isCocontinuousLinear_id k) (isCocontinuousLinear_id k) fun i j => by
        change unitActLeft s ((cZ.functor.functor.obj i).obj j) =
          unitActMul r ((cZ.functor.functor.obj i).obj j)
        rw [unitActLeft_composite cZ, unitActMul_composite cZ, (hI i).1,
          composite_map_unitActMul cZ, (hJ j).1, ← composite_map_unitActMul cZ, (hI i).2,
          composite_map_unitActMul cZ, (hJ j).2]
    exact congrArg (fun n => n.app z) e
  let x : (BimodCatB.regular C).carrier := 𝟙_ C.carrier
  let i : eZ.hom.toBimoduleFunctor.toFunctor.obj
      (eZ.inv.toBimoduleFunctor.toFunctor.obj x) ≅ x :=
    { hom := eZ.counit.hom.1.app x
      inv := eZ.counit.inv.1.app x
      hom_inv_id := congrArg (fun n => n.1.app x) eZ.counit.hom_inv_id
      inv_hom_id := congrArg (fun n => n.1.app x) eZ.counit.inv_hom_id }
  have he : i.hom ≫ unitActLeft (N := (BimodCatB.regular C).carrier) s x =
      i.hom ≫ unitActMul (M := (BimodCatB.regular C).carrier) r x := by
    rw [← unitActLeft_naturality, ← unitActMul_naturality, ← unitActLeft_map, ← unitActMul_map,
      hZ]
  have h1 : unitActLeft (N := (BimodCatB.regular C).carrier) s x =
      unitActMul (M := (BimodCatB.regular C).carrier) r x :=
    (i.inv_hom_id_assoc _).symm.trans ((congrArg (i.inv ≫ ·) he).trans (i.inv_hom_id_assoc _))
  have h2 : (λ_ (𝟙_ C.carrier)).inv ≫ s ▷ 𝟙_ C.carrier ≫ (λ_ (𝟙_ C.carrier)).hom =
      (ρ_ (𝟙_ C.carrier)).inv ≫ 𝟙_ C.carrier ◁ r ≫ (ρ_ (𝟙_ C.carrier)).hom := h1
  simpa [unitors_equal, unitors_inv_equal] using h2

/-- The evaluation of a duality is faithful on the centre: if a central endomorphism `s` of the
unit of `C`, carried to `C ⊠ D` as `s ⊠ 𝟙`, acts by zero on the evaluation, then `s` is zero. -/
theorem TensDuality.eq_zero_of_unitActLeft_ev (d : TensDuality C D)
    {s : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier} (hs : IsCentralUnitEnd s)
    (h : ∀ m : d.ev.carrier,
      unitActLeft (unitEndMap d.prodPresentation.functor (Prod.mkHom s (𝟙 (𝟙_ D.carrier)))) m = 0) :
    s = 0 :=
  d.eq_of_unitActLeft_ev_of_unitActMul_coev (s' := 0) hs isCentralUnitEnd_zero
    (fun m => (h m).trans (by rw [unitEndMap_zero_right, unitActLeft_zero]))
    (fun m => by rw [unitEndMap_zero_right, unitEndMap_zero_left, unitActMul_zero])

/-- The coevaluation is faithful on the centre of `C` too, by the same zigzag. -/
theorem TensDuality.eq_zero_of_unitActMul_coev (d : TensDuality C D)
    {s : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier} (hs : IsCentralUnitEnd s)
    (h : ∀ m : d.coev.carrier,
      unitActMul (unitEndMap d.prodPresentation'.functor (Prod.mkHom (𝟙 (𝟙_ D.carrier)) s)) m = 0) :
    s = 0 :=
  (d.eq_of_unitActLeft_ev_of_unitActMul_coev (s' := 0) isCentralUnitEnd_zero hs
    (fun m => by rw [unitEndMap_zero_left, unitEndMap_zero_right])
    (fun m => (h m).trans (by rw [unitEndMap_zero_left, unitActMul_zero]) |>.symm)).symm

attribute [local instance] TensorCat.monoidalProdSwap in
/-- Likewise on the centre of the dual, by the other zigzag. -/
theorem TensDuality.eq_zero_of_unitActLeft_ev' (d : TensDuality C D)
    {s : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier} (hs : IsCentralUnitEnd s)
    (h : ∀ m : d.ev.carrier,
      unitActLeft (unitEndMap d.prodPresentation.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier)) s)) m = 0) :
    s = 0 :=
  d.symm.eq_zero_of_unitActLeft_ev hs fun m => by
    refine Eq.trans ?_ (h m)
    simp only [unitEndMap, TensDuality.symm, productSwap]
    congr 1
    exact congrArg₂ (fun a b => a ≫ d.prodPresentation.functor.map (Prod.mkHom (𝟙 _) s) ≫ b)
      ((congrArg (fun t => ε d.prodPresentation.functor ≫ t)
        (d.prodPresentation.functor.map_id _)).trans (Category.comp_id _))
      ((congrArg (fun t => t ≫ η d.prodPresentation.functor)
        (d.prodPresentation.functor.map_id _)).trans (Category.id_comp _))

end Centre

end BraidedDualizability

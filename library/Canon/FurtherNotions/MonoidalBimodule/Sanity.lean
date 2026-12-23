/-
Tests for finite monoidal categories and for monoidal bimodules, as functors on a Deligne product
and as pairs of functors.
-/
import Canon.FurtherTheory.MonoidalBimodule.Sanity
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.AlgebraBimodules
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.BraidedProduct
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.CentreExact
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.ComplexBimodules
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.FiniteMonoidal
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.Restriction
import Canon.Lemmas.TensorCat.Dual.ImperfectProduct
import Canon.Lemmas.TensorCat.DualNumberOpposite
import Canon.Lemmas.TensorCat.FiniteModules.Reduced
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.UnitReduced
import Canon.FurtherNotions.MonoidalBimodule
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.TC.Cells
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts

/-!
# Tests for monoidal bimodules as functors on a Deligne product

Finite monoidal categories:

* The source's form: modules over a finite-dimensional algebra with a balanced tensor product.
* The rigid ones are the finite tensor categories of the library.
* The bimodules over two algebras form a finite category. Deligne products are finite monoidal.
* Examples: multifusion categories; vector spaces graded by a finite group; the finitely generated
  modules over the dual numbers, which are not rigid; the Deligne product with itself of the vector
  spaces over an inseparable extension, which is not rigid either.
* Non-examples: vector spaces graded by an infinite group; vector spaces with the direct sum in
  place of the tensor product; complex bimodules over the real numbers, where the tensor product is
  additive and exact and not complex linear; the opposite of the modules over the dual numbers,
  where it is not right exact.

Monoidal bimodule structures, as functors on `C^flp ⊠ D`:

* They are the monoidal right modules over `C^flp ⊠ D`, and the values at `a ⊠ 𝟙` and `𝟙 ⊠ b`
  centralise each other.
* Examples: a finite braided category acts on itself, `a ⊠ b` by `a ⊗ b`, so the semion category.
* Non-example: on the semion category the two sides cannot act by the same half-braidings.

Pairs of functors on `C^flp` and `D`:

* The source's form: each pair comes from a monoidal bimodule structure with the value `T a ⊗ S b`
  at `a ⊠ b`.
* Reversal: with the reversed tensor product of `M` the categories `C` and `D` change places.
* Values: scalar self-braidings are inverted by `T` and kept by `S`; the semion category acts from
  the left on itself with its right action, and the reversed semion category does not.
* Examples: the bimodule endofunctors of a finite bimodule category, over the two centres; the
  semion category, from the left by the inverse braiding.
* Non-example: the semion category does not act on itself from the left by its braiding.
-/

noncomputable section

namespace ComparisonTheorems.MonoidalBimoduleSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat MonoidalBimodule FurtherTheory
open MonoidalRightModuleSanity FurtherTheory.MonoidalBimoduleSanity

universe w v u

section Finite

/-- Characterisation, the source's form. A monoidal category with actions of the finite-dimensional
vector spaces is finite monoidal exactly when it is linearly equivalent to the modules over a
finite-dimensional algebra and its tensor product is balanced over the vector spaces. -/
theorem isFiniteMonoidal_iff_modules {k : Type w} [Field k] {C : Type (w + 1)} [Category.{w} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalRightAction (FGModuleCat.{w} k) C]
    [MonoidalLeftAction (FGModuleCat.{w} k) C]
    (hr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) C))
    (hl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) C)) :
    IsFiniteMonoidal k C ↔
      (∃ (A : Type w) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A)
        (e : C ≌ FGModuleCat.{w} A), e.functor.Additive ∧ e.functor.Linear k) ∧
      ∃ B : TensorCat.BalancedFunctor k (FGModuleCat.{w} k) C C C, B.functor = curriedTensor C :=
  isFiniteMonoidal_iff hr hl

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear in
/-- Property, the source's. The bimodules over two algebras of a finite monoidal category form a
finite category. -/
theorem isFiniteAbelian_bimod_of_isFiniteMonoidal (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [h : IsFiniteMonoidal k C] (A B : Mon C) :
    IsFiniteAbelian k (Bimod A B) :=
  isFiniteAbelian_bimod k h.tensor_bilinear A B

/-- Property. Two finite monoidal categories have a Deligne product that is a finite monoidal
category and has a monoidal universal functor. -/
theorem exists_isFiniteMonoidal_deligneProduct (k : Type w) [Field k]
    (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [hC : IsFiniteMonoidal k C]
    (D : Type (v + 1)) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [hD : IsFiniteMonoidal k D] :
    ∃ (E : Type (v + 1)) (_ : Category.{v} E) (_ : Preadditive E) (_ : Linear k E)
      (_ : MonoidalCategory E) (K : C ⥤ D ⥤ E) (_ : (Functor.uncurry.obj K).Monoidal),
      IsDeligneTensorProduct k K ∧ IsFiniteMonoidal k E := by
  obtain ⟨E, _, _, _, K, hE, hK⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct k C D
  obtain ⟨_, _, h⟩ := hK.exists_monoidalCategory hC.tensor_bilinear hD.tensor_bilinear
  exact ⟨E, _, _, _, _, K, ‹_›, hK, { hE with tensor_bilinear := h }⟩

/-- A finite abelian category with a rigid bilinear tensor product is a finite monoidal category. -/
theorem isFiniteMonoidal_of_rigid (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteAbelian k C] (h : Nonempty (RigidCategory C)) : IsFiniteMonoidal k C where
  tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid k C h

/-- Property. A finite tensor category is a finite monoidal category. -/
theorem isFiniteMonoidal_finTensorCat {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k) :
    IsFiniteMonoidal k C.carrier where
  tensor_bilinear := C.tensor_bilinear

/-- Property. A rigid finite monoidal category is a finite tensor category. -/
def toFinTensorCat (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [h : IsFiniteMonoidal k C] (hC : Nonempty (RigidCategory C)) :
    FinTensorCat.{w, v, u} k where
  carrier := C
  isFiniteAbelian := h.toIsFiniteAbelian
  tensor_bilinear := h.tensor_bilinear
  rigid := hC

/-- Example. A multifusion category is a finite monoidal category. -/
theorem isFiniteMonoidal_of_isMultifusion (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [h : IsMultifusion k C] :
    IsFiniteMonoidal k C :=
  have := h.monoidalPreadditiveB
  have := h.monoidalLinear
  isFiniteMonoidal_of_rigid k C h.rigid

/-- Example and non-example. The vector spaces graded by a group are a finite monoidal category
exactly when the group is finite. -/
theorem isFiniteMonoidal_vecG_iff (k : Type u) [Field k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : IsFiniteMonoidal k (VecG k ω) ↔ Finite G :=
  ⟨fun h => (BasicSanity.isFiniteAbelian_vecG_iff k ω).1 h.toIsFiniteAbelian, fun h =>
    have := (BasicSanity.isFiniteAbelian_vecG_iff k ω).2 h
    isFiniteMonoidal_of_rigid k _ ⟨inferInstance⟩⟩

/-- The tensor product of finitely generated modules over a commutative algebra is right exact and
linear in each variable. -/
theorem isRightExactBilinear_fgModuleCat (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    IsRightExactBilinear k (curriedTensor (FGModuleCat.{u} A)) := by
  let F := forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)
  have h (X : FGModuleCat.{u} A) :
      IsRightExactLinear k ((curriedTensor (FGModuleCat.{u} A)).obj X) := by
    have : PreservesColimitsOfSize.{0, 0} (tensorLeft (F.obj X)) :=
      (ihom.adjunction (F.obj X)).leftAdjoint_preservesColimits
    have : PreservesFiniteColimits (tensorLeft (F.obj X)) := ⟨fun _ _ _ => inferInstance⟩
    have : PreservesFiniteColimits ((curriedTensor (FGModuleCat.{u} A)).obj X ⋙ F) :=
      comp_preservesFiniteColimits F (tensorLeft (F.obj X))
    refine ⟨⟨fun {Y Z f g} => F.map_injective ?_⟩, ⟨fun {Y Z} f r => F.map_injective ?_⟩,
      preservesFiniteColimits_of_reflects_of_preserves _ F⟩
    · exact MonoidalPreadditive.whiskerLeft_add (X := F.obj X) (F.map f) (F.map g)
    · have hr (U V : FGModuleCat.{u} A) (g : U ⟶ V) : r • g = algebraMap k A r • g := rfl
      change F.map (X ◁ (r • f)) = F.map (r • X ◁ f)
      rw [hr, hr]
      exact MonoidalLinear.whiskerLeft_smul (X := F.obj X) (algebraMap k A r) (F.map f)
  exact ⟨h, fun Y => (h Y).of_iso (BraidedCategory.tensorLeftIsoTensorRight Y)⟩

/-- Example. Finitely generated modules over the dual numbers are a finite monoidal category. It is
not rigid. -/
theorem isFiniteMonoidal_dualNumber (k : Type u) [Field k] :
    IsFiniteMonoidal k (FGModuleCat.{u} (DualNumber k)) ∧
      IsEmpty (RigidCategory (FGModuleCat.{u} (DualNumber k))) := by
  have hk := FiniteModules.isFiniteAbelian_dualNumber k
  refine ⟨{ hk with tensor_bilinear := isRightExactBilinear_fgModuleCat k (DualNumber k) },
    ⟨fun _ => ?_⟩⟩
  have hr : IsReduced (DualNumber k) := FiniteModules.isReduced_of_isReduced_end_ring
    (isReduced_end_unit_of_rigid (C := FGModuleCat.{u} (DualNumber k)) hk.abelian)
  have h0 : (DualNumber.eps : DualNumber k) = 0 := hr.eq_zero _ ⟨2, DualNumber.eps_pow_two⟩
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h0 : (1 : k) = 0)

open scoped TensorProduct in
/-- Example, the source's. For a finite inseparable field extension `K` of `k` the vector spaces
over `K` are rigid, and their Deligne product with themselves is a finite monoidal category that is
not rigid. -/
theorem isFiniteMonoidal_deligneSquare (k K : Type u) [Field k] [Field K] [Algebra k K]
    [Module.Finite k K] (hK : ¬ Algebra.IsSeparable k K) :
    Nonempty (RigidCategory (FGModuleCat.{u} K)) ∧
      ∃ (T : FGModuleCat.{u} K × FGModuleCat.{u} K ⥤ FGModuleCat.{u} (K ⊗[k] K)) (_ : T.Monoidal),
        IsDeligneTensorProduct k (Functor.curry.obj T) ∧
        IsFiniteMonoidal k (FGModuleCat.{u} (K ⊗[k] K)) ∧
        IsEmpty (RigidCategory (FGModuleCat.{u} (K ⊗[k] K))) := by
  let e : K ⊗[k] K ≃ₐ[k] K ⊗[k] K := .refl
  have hP := CommModules.isDeligneTensorProduct_curry_prodFunctor e
  have h : IsFiniteMonoidal k (FGModuleCat.{u} (K ⊗[k] K)) :=
    { FiniteModules.isFiniteAbelian k (K ⊗[k] K) with
      tensor_bilinear := isRightExactBilinear_fgModuleCat k (K ⊗[k] K) }
  exact ⟨(CommModules.commAlg k K).rigid, _, CommModules.prodMonoidal e, hP, h, ⟨fun r =>
    (isEmpty_product_commAlg_of_not_isSeparable k K hK (toFinTensorCat k _ ⟨r⟩)).false
      { functor := CommModules.prodFunctor e
        monoidal := CommModules.prodMonoidal e
        isDeligneTensorProduct := hP }⟩⟩

/-- Non-example. Finite-dimensional vector spaces, with the direct sum in place of the tensor
product, are no finite monoidal category. -/
theorem not_isFiniteMonoidal_coprod (k : Type u) [Field k] :
    ¬ @IsFiniteMonoidal k _ (FGModuleCat.{u} k) _ _ _ (monoidalOfHasFiniteCoproducts _) := by
  intro h
  let V := FGModuleCat.of k k
  let _ := monoidalOfHasFiniteCoproducts (FGModuleCat.{u} k)
  have := (h.tensor_bilinear.1 V).1
  have h₁ : coprod.map (𝟙 V) (0 : V ⟶ V) = 0 := ((curriedTensor _).obj V).map_zero V V
  have h₂ := congrArg (fun f => coprod.inl ≫ f ≫ coprod.desc (𝟙 V) 0) h₁
  rw [coprod.map_desc, coprod.inl_desc, zero_comp, comp_zero, Category.id_comp] at h₂
  exact one_ne_zero (congrArg (fun f => f.hom.hom (1 : k)) h₂ : (1 : k) = 0)

/-- Non-example, Remark 4.2.2 in the book of Etingof, Gelaki, Nikshych and Ostrik. The
finite-dimensional complex bimodules over the real numbers are a finite abelian category over the
complex numbers, which act from the left. They are finite monoidal over the real numbers and not
over the complex numbers, for which the tensor product is additive and not linear. -/
theorem isFiniteMonoidal_complexBimodule :
    IsFiniteMonoidal ℝ ComplexBimodule ∧ letI := complexLinear
      IsFiniteAbelian ℂ ComplexBimodule ∧ ¬ IsFiniteMonoidal ℂ ComplexBimodule :=
  have := isMultifusion_complexBimodule
  ⟨isFiniteMonoidal_of_isMultifusion ℝ ComplexBimodule, isFiniteAbelian_complexLinear,
    fun h => not_isRightExactBilinear_complexLinear h.tensor_bilinear⟩

attribute [local instance] opLinear in
/-- Non-example. The opposite of the category of finitely generated modules over the dual numbers is
no finite monoidal category: its tensor product is left exact and not right exact. -/
theorem not_isFiniteMonoidal_op_dualNumber (k : Type u) [Field k] :
    ¬ IsFiniteMonoidal k (FGModuleCat.{u} (DualNumber k))ᵒᵖ := by
  intro h
  have := (h.tensor_bilinear.2 (.op (epsObj k))).2.2
  have := mono_epsIncl k
  have h₁ : Epi (((curriedTensor (FGModuleCat.{u} (DualNumber k))ᵒᵖ).flip.obj
    (.op (epsObj k))).map (epsIncl k).op) := inferInstance
  exact not_epi_epsIncl_op_whiskerRight k h₁

end Finite

section Bimodule

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {M : LinearMonoidalCat.{w, v, u} k}

section Structure

variable [IsFiniteMonoidal k C] [IsFiniteMonoidal k D]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {K : C × D ⥤ E} [K.Monoidal]
  (hK : IsDeligneTensorProduct k (Functor.curry.obj K))
  (bK : letI := reverseBraiding C; IsProdBraided K)
  (hE : IsRightExactBilinear k (curriedTensor E))

variable (M) in
/-- Characterisation, linking the two notions. A monoidal `C`–`D`-bimodule structure is a monoidal
right module over the Deligne product `C^flp ⊠ D`. -/
def equivRightModule [IsFiniteMonoidal k M] :
    BimoduleStructure hK bK hE M ≃ MonoidalRightModule k E M where
  toFun φ :=
    letI := φ.braided
    { functor := φ.functor
      additive := φ.additive
      linear := φ.linear
      preservesFiniteColimits := φ.preservesFiniteColimits
      braided := Functor.LaxBraided.braided }
  invFun S :=
    { functor := S.functor
      braided := { toMonoidal := S.monoidal, braided := S.braided }
      additive := S.additive
      linear := S.linear
      preservesFiniteColimits := S.preservesFiniteColimits }
  left_inv _ := rfl
  right_inv _ := rfl

variable {hK bK hE} in
/-- Property. For a bimodule structure `φ` the values `φ (a ⊠ 𝟙)` and `φ (𝟙 ⊠ b)` centralise each
other. -/
theorem centralize_left_right [IsFiniteMonoidal k M] (φ : BimoduleStructure hK bK hE M) (a : C)
    (b : D) : Centralize (φ.functor.obj (K.obj (a, 𝟙_ D))) (φ.functor.obj (K.obj (𝟙_ C, b))) := by
  obtain ⟨F, _, _, _⟩ := φ
  let _ := reverseBraiding C
  exact PrTensorLemmas.centralize_sectL_sectR (comp_braided_braiding K F bK) a b

/-- Property, the source's form of a pair. If `C`, `D` and `M` are finite, then every pair `(T, S)`
comes from a bimodule structure `φ`, with `φ (a ⊠ b) ≅ T a ⊗ S b`. -/
theorem exists_bimoduleStructure [hM : IsFiniteMonoidal k M] (p : BimodulePair k C D M) :
    ∃ φ : BimoduleStructure hK bK hE M, Nonempty (K ⋙ φ.functor ≅ pairFunctor p.left) := by
  have h (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A] (F : A ⥤ DrinfeldCenter M) :=
    isRightExactLinear_comp_forget_iff hM.abelian hM.tensor_bilinear F
  obtain ⟨⟨S, S₁, S₂, S₃, S₄⟩, ⟨⟨T, T₁, T₂, T₃, T₄⟩, hc⟩⟩ := p
  let _ : S.Braided := { braided := S₄ }
  obtain ⟨Φ, _, i, hΦ, -⟩ :=
    let _ := reverseBraiding C
    let _ : T.Braided := { braided := T₄ }
    exists_braided_extension hK bK hE hM.abelian hM.tensor_bilinear ((h C T).2 ⟨T₁, T₂, T₃⟩)
      ((h D S).2 ⟨S₁, S₂, S₃⟩) fun a b => (hc a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := (h E Φ).1 hΦ
  exact ⟨⟨Φ, h₁, h₂, h₃⟩, ⟨i⟩⟩

end Structure

/-- Property. The values of the two functors of a pair centralise each other. -/
theorem doubleBraiding_eq_id (p : BimodulePair k C D M) (a : C) (b : D) :
    (β_ ((leftFunctor p.left).obj a) ((moduleFunctor p.right).obj b)).hom ≫
      (β_ ((moduleFunctor p.right).obj b) ((leftFunctor p.left).obj a)).hom = 𝟙 _ :=
  (p.left.centralize a b).symm

/-- Value. Let `a` and `b` have the scalar self-braidings `q` and `r`. For a pair `(T, S)` the
self-braiding of `T a` is `q⁻¹`, and that of `S b` is `r`. -/
theorem braiding_of_scalar_pair (p : BimodulePair k C D M) (a : C) (b : D) (q : kˣ) (r : k)
    (ha : (β_ a a).hom = (q : k) • 𝟙 (a ⊗ a)) (hb : (β_ b b).hom = r • 𝟙 (b ⊗ b)) :
    (β_ ((leftFunctor p.left).obj a) ((leftFunctor p.left).obj a)).hom =
        ((q⁻¹ : kˣ) : k) • 𝟙 _ ∧
      (β_ ((moduleFunctor p.right).obj b) ((moduleFunctor p.right).obj b)).hom = r • 𝟙 _ :=
  ⟨braiding_left_of_scalar p.left a q ha, braiding_of_scalar p.right b r hb⟩

/-- Property, the source's remark. With the reversed tensor product of `M` the categories `C` and
`D` change places. -/
def reversePair (p : BimodulePair k C D M) : BimodulePair k D C (reverseCat M) :=
  ⟨_, reverseBimodule p.left⟩

/-- Example, the source's. The bimodule endofunctors of a finite bimodule category `M` from `C` to
`D` are a monoidal bimodule over the centres of `C` and `D`. -/
def endofunctorPair {C D : FinTensorCat.{w, v, v} k} (M : FinBimodCat k C D) :
    BimodulePair k (DrinfeldCenter C.carrier) (DrinfeldCenter D.carrier) M.endCat :=
  ⟨_, endofunctorCompBimodule M⟩

end Bimodule

section Braided

/-- Example. A finite braided monoidal category is a monoidal bimodule over itself: `a ⊠ b` acts by
`a ⊗ b`, where `a` has the inverse braiding and `b` the braiding as half-braiding. -/
theorem exists_braidedBimodule {k : Type w} [Field k] (B : LinearMonoidalCat.{w, v, u} k)
    [BraidedCategory B.carrier] [h : IsFiniteMonoidal k B.carrier]
    {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E] {K : B.carrier × B.carrier ⥤ E} [K.Monoidal]
    (hK : IsDeligneTensorProduct k (Functor.curry.obj K))
    (bK : @IsProdBraided _ _ _ (reverseBraiding B.carrier) _ _ _ _ _ _ _ _ K _)
    (hE : IsRightExactBilinear k (curriedTensor E)) :
    ∃ φ : BimoduleStructure hK bK hE B, Nonempty (K ⋙ φ.functor ≅
      (DrinfeldCenter.ofReverseBraided B.carrier).prod (DrinfeldCenter.ofBraided B.carrier) ⋙
        tensor (DrinfeldCenter B.carrier)) :=
  have (y : B.carrier) : PreservesFiniteColimits (tensorRight y) := (h.tensor_bilinear.2 y).2.2
  exists_bimoduleStructure hK bK hE ⟨braidedModule B, braidedBimodule B⟩

local instance isFiniteMonoidal_semions : IsFiniteMonoidal ℂ semions.carrier :=
  isFiniteMonoidal_of_isMultifusion ℂ semions.carrier

/-- Example. The semion category is a monoidal bimodule over itself, with the braiding as
half-braiding for the right action. -/
theorem exists_semion_bimoduleStructure :
    ∃ (E : Type 1) (_ : Category.{0} E) (_ : Preadditive E) (_ : Linear ℂ E)
      (_ : MonoidalCategory E) (_ : BraidedCategory E) (K : semions.carrier × semions.carrier ⥤ E)
      (_ : K.Monoidal) (hK : IsDeligneTensorProduct ℂ (Functor.curry.obj K))
      (bK : @IsProdBraided _ _ _ (reverseBraiding semions.carrier) _ _ _ _ _ _ _ _ K _)
      (hE : IsRightExactBilinear ℂ (curriedTensor E)) (φ : BimoduleStructure hK bK hE semions),
      Nonempty (Prod.sectR (𝟙_ semions.carrier) semions.carrier ⋙ K ⋙ φ.functor ≅
        DrinfeldCenter.ofBraided semions.carrier) := by
  obtain ⟨E, _, _, _, _, _, K, _, -, hE, hK, bK⟩ :=
    @exists_braidedProduct ℂ _ semions.carrier _ _ _ _ _ (reverseBraiding semions.carrier)
      semions.carrier _ _ _ _ _ _ IsFiniteMonoidal.tensor_bilinear IsFiniteMonoidal.tensor_bilinear
  obtain ⟨φ, ⟨i⟩⟩ := exists_braidedBimodule semions hK bK hE
  exact ⟨E, _, _, _, _, _, K, _, hK, bK, hE, φ,
    ⟨Functor.isoWhiskerLeft _ i ≪≫ PrTensorLemmas.sectRCompProdCompTensorIso _ _⟩⟩

/-- Non-example. The semion category is no monoidal bimodule over itself with the same half-braiding
on both sides, since the semion does not centralise itself. -/
theorem not_semion_bimoduleStructure_same_functor :
    ¬ ∃ (E : Type 1) (_ : Category.{0} E) (_ : Preadditive E) (_ : Linear ℂ E)
      (_ : MonoidalCategory E) (_ : BraidedCategory E) (K : semions.carrier × semions.carrier ⥤ E)
      (_ : K.Monoidal) (hK : IsDeligneTensorProduct ℂ (Functor.curry.obj K))
      (bK : @IsProdBraided _ _ _ (reverseBraiding semions.carrier) _ _ _ _ _ _ _ _ K _)
      (hE : IsRightExactBilinear ℂ (curriedTensor E)) (φ : BimoduleStructure hK bK hE semions),
      Nonempty (Prod.sectL semions.carrier (𝟙_ semions.carrier) ⋙ K ⋙ φ.functor ≅
        DrinfeldCenter.ofBraided semions.carrier) ∧
      Nonempty (Prod.sectR (𝟙_ semions.carrier) semions.carrier ⋙ K ⋙ φ.functor ≅
        DrinfeldCenter.ofBraided semions.carrier) := by
  rintro ⟨E, _, _, _, _, _, K, _, hK, bK, hE, φ, ⟨i⟩, ⟨j⟩⟩
  exact CentralHopfMonad.semion_braiding_comp_ne
    (congrArg (DrinfeldCenter.forget semions.carrier).map
      (((centralize_left_right φ oddLine oddLine).of_iso_right (j.app oddLine)).of_iso_left
        (i.app oddLine)))

/-- Example. The semion category acts on itself from the right by its braiding and from the left by
the inverse braiding. -/
theorem exists_semion_pair :
    ∃ p : BimodulePair ℂ semions.carrier semions.carrier semions,
      Nonempty (moduleFunctor p.right ≅ DrinfeldCenter.ofBraided semions.carrier) ∧
        Nonempty (leftFunctor p.left ≅ DrinfeldCenter.ofReverseBraided semions.carrier) := by
  obtain ⟨S, T, hS, hT⟩ := exists_semion_bimodule
  exact ⟨⟨S, T⟩, hS, hT⟩

/-- The functor `S` of a pair `(T, S)`, for any braidings of `C` and `D`. -/
abbrev rightFunctor {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {_ : BraidedCategory C} {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] {_ : BraidedCategory D}
    {M : LinearMonoidalCat.{w, v, u} k} (p : BimodulePair k C D M) : D ⥤ DrinfeldCenter M :=
  moduleFunctor p.right

/-- There is a pair `(T, S)` of functors to the centre of the semion category, where `S` is its
right action on itself by the braiding, and `T` is defined on the semion category with the reverse
of the braiding `b`. -/
abbrev HasSemionPair (b : BraidedCategory semions.carrier) : Prop :=
  ∃ p : @BimodulePair ℂ _ semions.carrier _ _ _ _ b semions.carrier _ _ _ _
      (VecG.braidedCategory VecG.semion) semions,
    Nonempty (rightFunctor p ≅ moduleFunctor semionModule)

/-- Value. Beside its right action on itself, the semion category acts on itself from the left, and
the reversed semion category does not. -/
theorem hasSemionPair :
    HasSemionPair inferInstance ∧ ¬ HasSemionPair (reverseBraiding semions.carrier) := by
  obtain ⟨S, ⟨i⟩, ⟨T⟩, -⟩ := exists_semion_leftAction
  refine ⟨⟨⟨S, T⟩, ⟨i⟩⟩, ?_⟩
  rintro ⟨⟨S, ⟨⟨T, _, _, _, hT⟩, hc⟩⟩, ⟨i⟩⟩
  exact not_centralize_ofBraided_semion T (fun s => hT s s) fun a b =>
    (hc a b).of_iso_left (i.app b)

/-- Non-example. The semion category does not act on itself from the left by its braiding: the
functor `T` of a pair `(T, S)` reverses the braiding. -/
theorem not_exists_pair_ofBraided :
    ¬ ∃ p : BimodulePair ℂ semions.carrier semions.carrier semions,
      Nonempty (leftFunctor p.left ≅ DrinfeldCenter.ofBraided semions.carrier) := by
  rintro ⟨p, ⟨e⟩⟩
  have h : (β_ oddLine oddLine).hom = Complex.I⁻¹ • 𝟙 (oddLine ⊗ oddLine) :=
    congrArg (DrinfeldCenter.forget semions.carrier).map (braiding_self_eq_smul_of_iso
      (e.app oddLine) (braiding_left_of_scalar p.left oddLine (.mk0 Complex.I Complex.I_ne_zero)
        braiding_oddLine))
  have h₁ : (Complex.I - Complex.I⁻¹) • 𝟙 (oddLine ⊗ oddLine) = 0 := by
    rw [sub_smul, ← h, ← braiding_oddLine, sub_self]
  exact VecG.id_single_tensor_single_ne_zero VecG.genTwo VecG.genTwo
    ((smul_eq_zero.1 h₁).resolve_left (by
      rw [Complex.inv_I, sub_neg_eq_add, ← two_mul]
      exact mul_ne_zero two_ne_zero Complex.I_ne_zero))

end Braided

end ComparisonTheorems.MonoidalBimoduleSanity

end

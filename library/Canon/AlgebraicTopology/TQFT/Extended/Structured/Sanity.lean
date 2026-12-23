import Canon.AlgebraicTopology.TQFT.Extended.Structured
import Canon.Lemmas.ComplementaryLemmas.CollarGluing.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Monoidal.Linear

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal ClosedOrientedManifold Set Limits

universe u v w w₁ w₂

namespace ExtendedStructuredSanity

section OneDim

variable {C : OrientedBordismCategory.{u} 0} {S : DisjointUnionMonoidal C} {D : Type w}
  [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- A 1-dimensional TFT sends every twist cobordism `Y ⊔ Y' → Y' ⊔ Y` to an isomorphism (it is
`μ⁻¹ ≫ β ≫ μ`).
Catalogue: qt-def-topological-quantum-field-theory-1-dimensional. -/
theorem oneDim_isIso_map_twist (Z : OneDimensionalTFT S D) (Y Y' : S.Cob)
    (W : Cobordism (Y ⊗ Y' : S.Cob) (Y' ⊗ Y : S.Cob)) (hW : S.IsTwist W) :
    IsIso (Z.toFunctor.map W.toClass) := by
  have h : Z.toFunctor.map W.toClass =
      inv (μ Z.toFunctor Y Y') ≫ (β_ _ _).hom ≫ μ Z.toFunctor Y' Y := by
    rw [← Z.map_twist Y Y' W hW, IsIso.inv_hom_id_assoc]
  rw [h]
  infer_instance

/-- Degenerate case: a 1-dimensional TFT sends the empty 0-manifold to the unit of `D`.
Catalogue: qt-def-topological-quantum-field-theory-1-dimensional. -/
theorem oneDim_nonempty_obj_tensorUnit (Z : OneDimensionalTFT S D) :
    Nonempty (Z.toFunctor.obj (𝟙_ S.Cob) ≅ 𝟙_ D) :=
  ⟨(Functor.Monoidal.εIso Z.toFunctor).symm⟩

variable (S D) in
/-- Degenerate witness: the 1-dimensional TFT constant at `𝟙_ D` (`μ = λ_𝟙`, `ε = 𝟙`), for every
`Bord₁^or` given by `S` and every symmetric monoidal `D`; the twist goes to `β_{𝟙,𝟙} = 𝟙`.
Catalogue: qt-def-topological-quantum-field-theory-1-dimensional. -/
def oneDimTrivial : OneDimensionalTFT S D where
  toFunctor := (Functor.const S.Cob).obj (𝟙_ D)
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ D)
      μIso_hom_natural_left := by intros; simp
      μIso_hom_natural_right := by intros; simp
      associativity := by intros; simp [unitors_equal]
      left_unitality := by intros; simp [unitors_equal]
      right_unitality := by intros; simp [unitors_equal] }
  map_twist _ _ _ _ := by
    change (λ_ (𝟙_ D)).hom ≫ 𝟙 _ = (β_ (𝟙_ D) (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom
    rw [Category.comp_id, braiding_leftUnitor, unitors_equal]

end OneDim

section TensorUniqueness

variable (k : Type w) [Field k] {C D T E : Type w₁} [Category.{w₂} C] [Category.{w₂} D]
  [Category.{w₂} T] [Category.{w₂} E] [Preadditive C] [Preadditive D] [Preadditive T]
  [Preadditive E] [Linear k C] [Linear k D] [Linear k T] [Linear k E] [HasColimits T]
  [HasColimits E]

omit [HasColimits T] in
/-- The identity is cocontinuous and `k`-linear. -/
theorem isCocontinuousLinear_id : (𝟭 T).IsCocontinuousLinear k :=
  { linear := inferInstance, preservesColimits := inferInstance }

omit [HasColimits T] [HasColimits E] in
/-- Composites of cocontinuous `k`-linear functors are cocontinuous and `k`-linear. -/
theorem isCocontinuousLinear_comp {F : T ⥤ E} {G : E ⥤ T} (hF : F.IsCocontinuousLinear k)
    (hG : G.IsCocontinuousLinear k) : (F ⋙ G).IsCocontinuousLinear k :=
  have := hF.additive; have := hG.additive; have := hF.linear; have := hG.linear
  have := hF.preservesColimits; have := hG.preservesColimits
  { linear := inferInstance, preservesColimits := inferInstance }

variable {k}

/-- Cocontinuous `k`-linear functors out of a tensor product are isomorphic once their restrictions
along `⊠` are. -/
def isoOfWhiskerLeft {P : C × D ⥤ T} (hP : P.IsTensorProduct k) {A B : T ⥤ E}
    (hA : A.IsCocontinuousLinear k) (hB : B.IsCocontinuousLinear k) (e : P ⋙ A ≅ P ⋙ B) :
    A ≅ B :=
  have h₁ : Functor.whiskerLeft P ((hP.2.2 E A B hA hB).2 e.hom).choose = e.hom :=
    ((hP.2.2 E A B hA hB).2 e.hom).choose_spec
  have h₂ : Functor.whiskerLeft P ((hP.2.2 E B A hB hA).2 e.inv).choose = e.inv :=
    ((hP.2.2 E B A hB hA).2 e.inv).choose_spec
  { hom := ((hP.2.2 E A B hA hB).2 e.hom).choose
    inv := ((hP.2.2 E B A hB hA).2 e.inv).choose
    hom_inv_id := (hP.2.2 E A A hA hA).1 <| by
      change Functor.whiskerLeft P (_ ≫ _) = Functor.whiskerLeft P (𝟙 A)
      rw [Functor.whiskerLeft_comp, h₁, h₂, e.hom_inv_id, Functor.whiskerLeft_id']
    inv_hom_id := (hP.2.2 E B B hB hB).1 <| by
      change Functor.whiskerLeft P (_ ≫ _) = Functor.whiskerLeft P (𝟙 B)
      rw [Functor.whiskerLeft_comp, h₁, h₂, e.inv_hom_id, Functor.whiskerLeft_id'] }

/-- Any two tensor products of `C` and `D` are equivalent. -/
def tensorEquiv {P : C × D ⥤ T} {P' : C × D ⥤ E} (h : P.IsTensorProduct k)
    (h' : P'.IsTensorProduct k) : T ≌ E :=
  let hF := h.2.1 E P' h'.1
  let hG := h'.2.1 T P h.1
  CategoryTheory.Equivalence.mk hF.choose hG.choose
    (isoOfWhiskerLeft h (isCocontinuousLinear_id k)
      (isCocontinuousLinear_comp k hF.choose_spec.1 hG.choose_spec.1)
      (Functor.rightUnitor P ≪≫ hG.choose_spec.2.some.symm ≪≫
        Functor.isoWhiskerRight hF.choose_spec.2.some.symm _ ≪≫ Functor.associator _ _ _))
    (isoOfWhiskerLeft h' (isCocontinuousLinear_comp k hG.choose_spec.1 hF.choose_spec.1)
      (isCocontinuousLinear_id k)
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight hG.choose_spec.2.some _ ≪≫
        hF.choose_spec.2.some ≪≫ (Functor.rightUnitor P').symm))

end TensorUniqueness

/-- Uniqueness: any two tensor products `C ⊠ D` in `Vect₂(k)` are equivalent categories.
Catalogue: qt-con-tensor-product-of-cocomplete-k-linear-categories. -/
theorem tensorProduct_nonempty_equiv {k : Type u} [Field k] {C D : Vect2.{u, v} k}
    (X Y : Vect2.TensorProduct C D) : Nonempty (X.obj.carrier ≌ Y.obj.carrier) :=
  ⟨tensorEquiv X.isTensorProduct Y.isTensorProduct⟩

/-- The universal functor `⊠` of a tensor product is cocontinuous and `k`-linear in each variable.
Catalogue: qt-con-tensor-product-of-cocomplete-k-linear-categories. -/
theorem tensorProduct_isBilinear {k : Type u} [Field k] {C D : Vect2.{u, v} k}
    (X : Vect2.TensorProduct C D) : X.functor.IsBilinear k :=
  X.isTensorProduct.1

section Extended

variable {n : ℕ}

/-- Reconstruction by gluing, easiest instance: if `W : Y → Y` is glued from `W₁ : Y → Y'` and
`W₂ : Y' → Y` with `Z(W₁) ≫ Z(W₂) ≅ 𝟙`, then `Z(W) ≅ 𝟙`.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoExtended_nonempty_iso_id_of_isGluing {k : Type v} [Field k] (Z : TwoExtendedTFT k n)
    {Y Y' : ClosedOrientedManifold n} {W₁ : Cobordism Y Y'} {W₂ : Cobordism Y' Y}
    {W : Cobordism Y Y} (h : W₁.IsGluing W₂ W) (e : Z.map W₁ ≫ Z.map W₂ ≅ 𝟙 (Z.obj Y)) :
    Nonempty (Z.map W ≅ 𝟙 (Z.obj Y)) :=
  let ⟨j₁, j₂, h⟩ := h
  ⟨Z.mapGluing j₁ j₂ h ≪≫ e⟩

/-- Gluing the cylinder `Y₁ × I` onto `W₁ : Y₀ → Y₁` does not change its value:
`Z(W₁ ∪ (Y₁ × I)) ≅ Z(W₁)`.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoExtended_nonempty_iso_of_isGluingAlong_cylinder {k : Type v} [Field k] (Z : TwoExtendedTFT k n)
    {Y₀ Y₁ : ClosedOrientedManifold n} {W₁ W : Cobordism Y₀ Y₁} {C : Cobordism Y₁ Y₁}
    (hC : C.IsMappingCylinderFun id) (j₁ : W₁.W → W.W) (j₂ : C.W → W.W)
    (h : W₁.IsGluingAlong C W j₁ j₂) : Nonempty (Z.map W ≅ Z.map W₁) :=
  let ⟨F, h₀, h₁⟩ := hC
  ⟨Z.mapGluing j₁ j₂ h ≪≫ Bicategory.whiskerLeftIso (Z.map W₁) (Z.mapCylinder C F ⟨h₀, h₁⟩) ≪≫
    Bicategory.rightUnitor _⟩

/-- Gluing the product `W₁ × I` onto a bordism with corners `S : W₀ ⇒ W₁` does not change its
value: `Z[S ∪ (W₁ × I)] = Z[S]`.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoExtended_map₂_eq_of_isVerticalGluing_product {k : Type v} [Field k] (Z : TwoExtendedTFT k n)
    {Y₀ Y₁ : ClosedOrientedManifold n} {W₀ W₁ : Cobordism Y₀ Y₁} (S : OrientedTwoBordism W₀ W₁)
    (P : OrientedTwoBordism W₁ W₁) (T : OrientedTwoBordism W₀ W₁)
    (hP : P.toTwoBordism.IsProduct)
    (h : S.IsVerticalGluing P T) : Z.map₂ T.toClass = Z.map₂ S.toClass := by
  rw [Z.map₂_verticalGluing S P T h, Z.map₂_product P hP, Category.comp_id]

/-- A bordism with corners glued vertically from two whose values are invertible has invertible
value.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoExtended_isIso_map₂_of_isVerticalGluing {k : Type v} [Field k] (Z : TwoExtendedTFT k n)
    {Y₀ Y₁ : ClosedOrientedManifold n} {W₀ W₁ W₂ : Cobordism Y₀ Y₁}
    (S : OrientedTwoBordism W₀ W₁) (S' : OrientedTwoBordism W₁ W₂) (T : OrientedTwoBordism W₀ W₂)
    (h : S.IsVerticalGluing S' T) [IsIso (Z.map₂ S.toClass)] [IsIso (Z.map₂ S'.toClass)] :
    IsIso (Z.map₂ T.toClass) := by
  rw [Z.map₂_verticalGluing S S' T h]
  infer_instance

open Bicategory in
/-- A bordism with corners glued horizontally (along `Y₁ × I`) from two whose values are
invertible has invertible value.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoExtended_isIso_map₂_of_isHorizontalGluing {k : Type v} [Field k] (Z : TwoExtendedTFT k n)
    {Y₀ Y₁ Y₂ : ClosedOrientedManifold n} {W W' : Cobordism Y₀ Y₁} {W'' W''' : Cobordism Y₁ Y₂}
    {V V' : Cobordism Y₀ Y₂} (S : OrientedTwoBordism W W') (S' : OrientedTwoBordism W'' W''')
    (T : OrientedTwoBordism V V') (e₀ : W.W → V.W) (e₀' : W''.W → V.W) (e₁ : W'.W → V'.W)
    (e₁' : W'''.W → V'.W) (h₀ : W.IsGluingAlong W'' V e₀ e₀')
    (h₁ : W'.IsGluingAlong W''' V' e₁ e₁')
    (h : S.IsHorizontalGluing S' T e₀ e₀' e₁ e₁')
    [IsIso (Z.map₂ S.toClass)] [IsIso (Z.map₂ S'.toClass)] : IsIso (Z.map₂ T.toClass) := by
  have e : Z.map₂ T.toClass = (Z.mapGluing e₀ e₀' h₀).hom ≫
      (Z.map₂ S.toClass ▷ Z.map W'' ≫ Z.map W' ◁ Z.map₂ S'.toClass) ≫
        (Z.mapGluing e₁ e₁' h₁).inv := by
    rw [← Category.assoc, ← Z.map₂_horizontalGluing S S' T e₀ e₀' e₁ e₁' h₀ h₁ h,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

/-- Degenerate case: the value `Z(∅) ≃ Vect_k` on the empty `n`-manifold has a nonzero object.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoExtended_exists_not_isZero {k : Type v} [Field k] (Z : TwoExtendedTFT k n)
    (Y : ClosedOrientedManifold n) [IsEmpty Y] :
    ∃ X : (Z.obj Y : Vect2.{v, v} k).carrier, ¬ IsZero X := by
  obtain ⟨e, he⟩ := Z.unit Y inferInstance
  have := he.additive
  refine ⟨e.inverse.obj (ModuleCat.of k k), fun h => ?_⟩
  have h1 : IsZero (ModuleCat.of k k) := (e.functor.map_isZero h).of_iso (e.counitIso.app _).symm
  exact one_ne_zero ((ModuleCat.subsingleton_of_isZero h1).elim (1 : k) 0)

/-- `Z(Y ⊔ Y')` is equivalent to every tensor product `Z(Y) ⊠ Z(Y')`.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoExtended_nonempty_equiv_tensorProduct {k : Type v} [Field k] (Z : TwoExtendedTFT k n)
    {Y Y' Y'' : ClosedOrientedManifold n} (i : Y → Y'') (i' : Y' → Y'')
    (h : IsDisjointUnion i i') (X : Vect2.TensorProduct (Z.obj Y) (Z.obj Y')) :
    Nonempty ((Z.obj Y'').carrier ≌ X.obj.carrier) :=
  ⟨tensorEquiv (Z.isTensorProduct i i' h) X.isTensorProduct⟩

/-- Symmetry: reading `Y ⊔ Y'` as `Y' ⊔ Y`, `X ⊠ X' ≅ X' ⊠ X` in `Z(Y ⊔ Y')`.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoExtended_nonempty_tensor_obj_iso_swap {k : Type v} [Field k] (Z : TwoExtendedTFT k n)
    {Y Y' Y'' : ClosedOrientedManifold n} (i : Y → Y'') (i' : Y' → Y'')
    (h : IsDisjointUnion i i') (h' : IsDisjointUnion i' i) (X : (Z.obj Y).carrier)
    (X' : (Z.obj Y').carrier) :
    Nonempty ((Z.tensor i i' h).obj (X, X') ≅ (Z.tensor i' i h').obj (X', X)) :=
  let ⟨e⟩ := Z.tensor_swap i i' h h'
  ⟨e.app (X, X')⟩

/-- Monoidality on bordisms: if `Z(W)` and `Z(W')` are the identity up to isomorphism, so is
`Z(W ⊔ W')`.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoExtended_nonempty_map_iso_id_of_isDisjointUnion {k : Type v} [Field k]
    (Z : TwoExtendedTFT k n) {Y Y' Y'' : ClosedOrientedManifold n} (W : Cobordism Y Y)
    (W' : Cobordism Y' Y') (V : Cobordism Y'' Y'') (a : Y → Y'') (a' : Y' → Y'')
    (ha : IsDisjointUnion a a') (hV : V.IsDisjointUnion W W' a a' a a')
    (e : (Z.map W).toFunctor ≅ 𝟭 _) (e' : (Z.map W').toFunctor ≅ 𝟭 _) :
    Nonempty ((Z.map V).toFunctor ≅ 𝟭 _) :=
  let ⟨ι, ι', hV⟩ := hV
  ⟨isoOfWhiskerLeft (Z.isTensorProduct a a' ha) (Z.map V).isCocontinuousLinear
    (isCocontinuousLinear_id k)
    (Z.mapTensor W W' V a a' a a' ι ι' ha ha hV ≪≫
      Functor.isoWhiskerRight (NatIso.prod e e') _ ≪≫ Iso.refl _)⟩

/-- Monoidality on bordisms with corners: if `Z[S] = 𝟙` and `Z[S'] = 𝟙`, then `Z[S ⊔ S'] = 𝟙`, for
`S ⊔ S'` along the same embeddings `ι`, `ι'` on both faces.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoExtended_map₂_eq_id_of_isDisjointUnion {k : Type v} [Field k]
    (Z : TwoExtendedTFT k n) {Y Y' Y'' : ClosedOrientedManifold n} {W : Cobordism Y Y}
    {W' : Cobordism Y' Y'} {V : Cobordism Y'' Y''} (S : OrientedTwoBordism W W)
    (S' : OrientedTwoBordism W' W') (T : OrientedTwoBordism V V) (a : Y → Y'') (a' : Y' → Y'')
    (ι : W.W → V.W) (ι' : W'.W → V.W) (ha : IsDisjointUnion a a')
    (hV : V.IsDisjointUnionAlong W W' a a' a a' ι ι')
    (hT : S.IsDisjointUnion S' T a a' a a' ι ι' ι ι')
    (hS : Z.map₂ S.toClass = 𝟙 _) (hS' : Z.map₂ S'.toClass = 𝟙 _) :
    Z.map₂ T.toClass = 𝟙 _ := by
  have h := Z.map₂_tensor S S' T a a' a a' ι ι' ι ι' ha ha hV hV hT
  rw [hS, hS'] at h
  refine ((Z.isTensorProduct a a' ha).2.2 _ _ _ (Z.map V).isCocontinuousLinear
    (Z.map V).isCocontinuousLinear).1 ?_
  rw [← cancel_mono (Z.mapTensor W W' V a a' a a' ι ι' ha ha hV).hom]
  refine h.trans ?_
  ext x
  change _ ≫ (Z.tensor a a' ha).map (𝟙 _) = 𝟙 _ ≫ _
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

/-- A cylinder trivialized by `F` is the mapping cylinder of `id`.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem isMappingCylinderFun_id_of_isCylinderVia {Y : ClosedOrientedManifold n}
    (C : Cobordism Y Y) (F : C.Trivialization) (hF : C.IsCylinderVia F) :
    C.IsMappingCylinderFun id :=
  ⟨F, hF.1, hF.2⟩

/-- `φ ∘ F` trivializes `C'` when `F` trivializes `C` and `φ : C ≅ C'` fixes both ends.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem isCylinderVia_trans {Y : ClosedOrientedManifold n} {C C' : Cobordism Y Y}
    (F : C.Trivialization) (φ : C.TotalDiffeomorph C') (hF : C.IsCylinderVia F)
    (h₀ : ∀ y, φ (C.inclIn y) = C'.inclIn y) (h₁ : ∀ y, φ (C.inclOut y) = C'.inclOut y) :
    C'.IsCylinderVia (F.trans φ) :=
  ⟨fun y => (congrArg φ (hF.1 y)).trans (h₀ y), fun y => (congrArg φ (hF.2 y)).trans (h₁ y)⟩

/-- The cylinder of `id` is the product bordism with corners.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoBordism_isCylinderAlong_id_iff_isProduct {Y₀ Y₁ : ClosedOrientedManifold n}
    {W : Cobordism Y₀ Y₁} (S : TwoBordism W W) : S.IsCylinderAlong id ↔ S.IsProduct :=
  Iff.rfl

/-- Every cylinder can be glued to the incoming end of every bordism in the standard form, also for
`n = 0` and a bordism without outgoing end. -/
theorem exists_isLeftCollarGluing {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{0} n}
    (C : Cobordism Y₀ Y₀) (W : Cobordism Y₀ Y₁) (F : C.Trivialization) (hF : C.IsCylinderVia F) :
    ∃ j₁ j₂, C.IsGluingAlong W W j₁ j₂ ∧ C.IsLeftCollarGluing W F j₁ j₂ :=
  ComplementaryLemmas.CollarGluing.exists_isLeftCollarGluing C W F hF

/-- Every cylinder can be glued to the outgoing end of every bordism in the standard form. -/
theorem exists_isRightCollarGluing {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{0} n}
    (W : Cobordism Y₀ Y₁) (C : Cobordism Y₁ Y₁) (F : C.Trivialization) (hF : C.IsCylinderVia F) :
    ∃ j₁ j₂, W.IsGluingAlong C W j₁ j₂ ∧ W.IsRightCollarGluing C F j₁ j₂ :=
  ComplementaryLemmas.CollarGluing.exists_isRightCollarGluing W C F hF

/-- In a left collar-standard gluing, `j₁ ∘ F` carries `Y₀ × 0` to the incoming end of `W`.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem isLeftCollarGluing_apply_zero {Y₀ Y₁ : ClosedOrientedManifold n} (C : Cobordism Y₀ Y₀)
    (W : Cobordism Y₀ Y₁) (F : C.Trivialization) (j₁ : C.W → W.W) (j₂ : W.W → W.W)
    (h : C.IsLeftCollarGluing W F j₁ j₂) (y : Y₀) : j₁ (F (y, 0)) = W.inclIn y := by
  obtain ⟨c, σ, ρ, -, hc, -, -, hσ, -, -, -, -, -, -, hj, -, -⟩ := h
  exact (congrFun hj (y, 0)).trans ((congrArg (fun t => c (y, t)) hσ).trans (hc y))

/-- In a right collar-standard gluing, `j₂ ∘ F` carries `Y₁ × 1` to the outgoing end of `W`.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem isRightCollarGluing_apply_one {Y₀ Y₁ : ClosedOrientedManifold n} (W : Cobordism Y₀ Y₁)
    (C : Cobordism Y₁ Y₁) (F : C.Trivialization) (j₁ : W.W → W.W) (j₂ : C.W → W.W)
    (h : W.IsRightCollarGluing C F j₁ j₂) (y : Y₁) : j₂ (F (y, 1)) = W.inclOut y := by
  obtain ⟨c, σ, ρ, -, hc, -, -, -, hσ, -, -, -, -, -, hj, -, -⟩ := h
  exact (congrFun hj (y, 1)).trans ((congrArg (fun t => c (y, t)) hσ).trans (hc y))

/-- Two left collar-standard gluings of one trivialized cylinder and `W` into `W` have the same
gluing isomorphism: the left unit law fixes it.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoExtended_mapGluing_hom_eq_of_isLeftCollarGluing {k : Type v} [Field k]
    (Z : TwoExtendedTFT k n) {Y₀ Y₁ : ClosedOrientedManifold n} (C : Cobordism Y₀ Y₀)
    (W : Cobordism Y₀ Y₁) (F : C.Trivialization) (hF : C.IsCylinderVia F)
    (j₁ j₁' : C.W → W.W) (j₂ j₂' : W.W → W.W) (h : C.IsGluingAlong W W j₁ j₂)
    (h' : C.IsGluingAlong W W j₁' j₂') (hc : C.IsLeftCollarGluing W F j₁ j₂)
    (hc' : C.IsLeftCollarGluing W F j₁' j₂') :
    (Z.mapGluing j₁ j₂ h).hom = (Z.mapGluing j₁' j₂' h').hom := by
  refine (Iso.cancel_iso_hom_right _ _ (Bicategory.whiskerRightIso (Z.mapCylinder C F hF)
    (Z.map W) ≪≫ Bicategory.leftUnitor (Z.map W))).mp ?_
  exact (Z.mapCylinder_leftUnit C W F hF j₁ j₂ h hc).trans
    (Z.mapCylinder_leftUnit C W F hF j₁' j₂' h' hc').symm

/-- Two right collar-standard gluings of `W` and one trivialized cylinder into `W` have the same
gluing isomorphism: the right unit law fixes it.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoExtended_mapGluing_hom_eq_of_isRightCollarGluing {k : Type v} [Field k]
    (Z : TwoExtendedTFT k n) {Y₀ Y₁ : ClosedOrientedManifold n} (W : Cobordism Y₀ Y₁)
    (C : Cobordism Y₁ Y₁) (F : C.Trivialization) (hF : C.IsCylinderVia F)
    (j₁ j₁' : W.W → W.W) (j₂ j₂' : C.W → W.W) (h : W.IsGluingAlong C W j₁ j₂)
    (h' : W.IsGluingAlong C W j₁' j₂') (hc : W.IsRightCollarGluing C F j₁ j₂)
    (hc' : W.IsRightCollarGluing C F j₁' j₂') :
    (Z.mapGluing j₁ j₂ h).hom = (Z.mapGluing j₁' j₂' h').hom := by
  refine (Iso.cancel_iso_hom_right _ _ (Bicategory.whiskerLeftIso (Z.map W)
    (Z.mapCylinder C F hF) ≪≫ Bicategory.rightUnitor (Z.map W))).mp ?_
  exact (Z.mapCylinder_rightUnit W C F hF j₁ j₂ h hc).trans
    (Z.mapCylinder_rightUnit W C F hF j₁' j₂' h' hc').symm

/-- The chosen symmetry of `Y' ⊔ Y` is the inverse of that of `Y ⊔ Y'`.
Catalogue: qt-def-2-extended-topological-field-theory. -/
theorem twoExtended_tensorSwap_hom_app_eq_inv_app {k : Type v} [Field k]
    (Z : TwoExtendedTFT k n) {Y Y' Y'' : ClosedOrientedManifold n} (i : Y → Y'') (i' : Y' → Y'')
    (h : IsDisjointUnion i i') (h' : IsDisjointUnion i' i) (X : (Z.obj Y).carrier)
    (X' : (Z.obj Y').carrier) :
    (Z.tensorSwap i' i h' h).hom.app (X', X) = (Z.tensorSwap i i' h h').inv.app (X, X') :=
  (Iso.hom_comp_eq_id ((Z.tensorSwap i i' h h').app (X, X'))).mp
    (Z.tensorSwap_symm i i' h h' X X')

end Extended

section VectTensor

open scoped Classical DirectSum

section Watts

variable {k : Type u} [Field k]

/-- The line `k`, the unit of `ModuleCat k`. -/
abbrev line (k : Type u) [Field k] : ModuleCat.{u} k := 𝟙_ (ModuleCat.{u} k)

/-- Morphisms out of the line agree when they agree on `1`. -/
theorem line_hom_ext {X : ModuleCat.{u} k} {f g : line k ⟶ X} (h : f.hom 1 = g.hom 1) :
    f = g :=
  ModuleCat.hom_ext (LinearMap.ext_ring h)

/-- The map `k ⟶ X`, `c ↦ c • m`. -/
def lineHom (X : ModuleCat.{u} k) (m : X) : line k ⟶ X :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k X m)

@[simp]
theorem lineHom_one (X : ModuleCat.{u} k) (m : X) : (lineHom X m).hom (1 : k) = m := by
  exact one_smul k m

/-- The free vector space `⨁_{x ∈ N} k` on the underlying set of `N`. -/
abbrev FreeOn (N : ModuleCat.{u} k) : ModuleCat.{u} k := ModuleCat.of k (⨁ _ : N, k)

/-- The summand inclusion `k ⟶ ⨁_{x ∈ N} k` at `x`. -/
def inj (N : ModuleCat.{u} k) (x : N) : line k ⟶ FreeOn N :=
  ModuleCat.ofHom (DirectSum.lof k N (fun _ => k) x)

/-- `⨁_{x ∈ N} k` is the coproduct of copies of `k`. -/
def freeIsColimit (N : ModuleCat.{u} k) : IsColimit (Cofan.mk (FreeOn N) (inj N)) :=
  ModuleCat.coproductCoconeIsColimit fun _ : N => line k

/-- The canonical surjection `⨁_{x ∈ N} k ⟶ N`. -/
def proj (N : ModuleCat.{u} k) : FreeOn N ⟶ N :=
  Cofan.IsColimit.desc (freeIsColimit N) fun x => lineHom N x

theorem inj_proj (N : ModuleCat.{u} k) (x : N) : inj N x ≫ proj N = lineHom N x :=
  Cofan.IsColimit.fac (freeIsColimit N) _ x

/-- Over a field the canonical surjection splits. -/
theorem exists_section (N : ModuleCat.{u} k) : ∃ s : N ⟶ FreeOn N, s ≫ proj N = 𝟙 N := by
  have hsurj : Function.Surjective (proj N).hom := fun x =>
    ⟨(inj N x).hom 1, by
      rw [← ModuleCat.comp_apply, inj_proj, lineHom_one]⟩
  obtain ⟨g, hg⟩ := (proj N).hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext (by simpa using hg)⟩

/-- Every `y : k ⟶ ⨁_{x ∈ N} k` is a finite combination of the summand inclusions. -/
theorem free_hom_induction {N : ModuleCat.{u} k} {P : (line k ⟶ FreeOn N) → Prop} (h0 : P 0)
    (hadd : ∀ y y', P y → P y' → P (y + y')) (hinj : ∀ (x : N) (c : k), P (c • inj N x))
    (y : line k ⟶ FreeOn N) : P y := by
  have hy : y = lineHom (FreeOn N) (y.hom 1) := line_hom_ext (by rw [lineHom_one])
  rw [hy]
  generalize y.hom 1 = Y
  induction Y using DirectSum.induction_on with
  | zero => convert h0 using 1; exact line_hom_ext (by simp [lineHom])
  | of x c =>
    convert hinj x c using 1
    refine line_hom_ext ?_
    simp only [lineHom, inj, ModuleCat.hom_ofHom, ModuleCat.hom_smul, LinearMap.smul_apply,
      DirectSum.lof_eq_of]
    change (1 : k) • DirectSum.of (fun _ => k) x c = c • DirectSum.of (fun _ => k) x (1 : k)
    rw [one_smul, ← DirectSum.of_smul, smul_eq_mul, mul_one]
  | add Y Y' h h' =>
    convert hadd _ _ h h' using 1
    refine line_hom_ext ?_
    simp only [lineHom, ModuleCat.hom_ofHom, ModuleCat.hom_add, LinearMap.add_apply]
    exact smul_add (1 : k) Y Y'

variable {E : Type (u + 1)} [Category.{u} E]

section OneFunctor

variable (F : ModuleCat.{u} k ⥤ E) [PreservesColimits F]

/-- `F(⨁_{x ∈ N} k)` is the coproduct of the `F(k)`. -/
def freeMapIsColimit (N : ModuleCat.{u} k) :
    IsColimit (Cofan.mk (F.obj (FreeOn N)) fun x => F.map (inj N x)) :=
  isColimitCofanMkObjOfIsColimit F _ _ (freeIsColimit N)

/-- A cocontinuous `F` out of `ModuleCat k`: maps out of `F(N)` are determined by their
restrictions along the `F(x)`, `x : k ⟶ N`. -/
theorem hom_ext_line {N : ModuleCat.{u} k} {X : E} {a b : F.obj N ⟶ X}
    (h : ∀ x : line k ⟶ N, F.map x ≫ a = F.map x ≫ b) : a = b := by
  obtain ⟨s, hs⟩ := exists_section N
  have hp : F.map (proj N) ≫ a = F.map (proj N) ≫ b :=
    Cofan.IsColimit.hom_ext (freeMapIsColimit F N) _ _ fun x => by
      have := h (inj N x ≫ proj N)
      simp only [F.map_comp, Category.assoc] at this
      exact this
  calc a = F.map s ≫ F.map (proj N) ≫ a := by
          rw [← F.map_comp_assoc, hs, F.map_id, Category.id_comp]
    _ = b := by rw [hp, ← F.map_comp_assoc, hs, F.map_id, Category.id_comp]

end OneFunctor

section Extension

variable [Preadditive E] [Linear k E]

variable {F₁ F₂ : ModuleCat.{u} k ⥤ E} [F₁.Additive] [F₁.Linear k] [PreservesColimits F₁]
  [F₂.Additive] [F₂.Linear k]

/-- The map `F₁(⨁ k) ⟶ F₂(⨁ k)` with every component `φ`. -/
def extFree (φ : F₁.obj (line k) ⟶ F₂.obj (line k)) (N : ModuleCat.{u} k) :
    F₁.obj (FreeOn N) ⟶ F₂.obj (FreeOn N) :=
  Cofan.IsColimit.desc (freeMapIsColimit F₁ N) fun x => φ ≫ F₂.map (inj N x)

@[reassoc]
theorem map_extFree (φ : F₁.obj (line k) ⟶ F₂.obj (line k)) {N : ModuleCat.{u} k}
    (y : line k ⟶ FreeOn N) : F₁.map y ≫ extFree φ N = φ ≫ F₂.map y := by
  induction y using free_hom_induction with
  | h0 => simp
  | hadd y y' h h' => simp only [Functor.map_add, Preadditive.add_comp, h, h',
      Preadditive.comp_add]
  | hinj x c =>
    rw [Functor.map_smul, Linear.smul_comp, Functor.map_smul, Linear.comp_smul]
    exact congrArg (c • ·) (Cofan.IsColimit.fac (freeMapIsColimit F₁ N) _ x)

/-- The component at `N` of the extension of `φ`. -/
def extApp (φ : F₁.obj (line k) ⟶ F₂.obj (line k)) (N : ModuleCat.{u} k) :
    F₁.obj N ⟶ F₂.obj N :=
  F₁.map (exists_section N).choose ≫ extFree φ N ≫ F₂.map (proj N)

@[reassoc]
theorem map_extApp (φ : F₁.obj (line k) ⟶ F₂.obj (line k)) {N : ModuleCat.{u} k}
    (x : line k ⟶ N) : F₁.map x ≫ extApp φ N = φ ≫ F₂.map x := by
  rw [extApp, ← F₁.map_comp_assoc, map_extFree_assoc, ← F₂.map_comp, Category.assoc,
    (exists_section N).choose_spec, Category.comp_id]

/-- Eilenberg–Watts: `φ : F₁(k) ⟶ F₂(k)` extends to a natural transformation `F₁ ⟶ F₂`. -/
def extendNat (φ : F₁.obj (line k) ⟶ F₂.obj (line k)) : F₁ ⟶ F₂ where
  app := extApp φ
  naturality N N' f := hom_ext_line F₁ fun x => by
    rw [← F₁.map_comp_assoc, map_extApp, reassoc_of% (map_extApp φ x), F₂.map_comp]

/-- An isomorphism `F₁(k) ≅ F₂(k)` extends to an isomorphism `F₁ ≅ F₂`. -/
def extendIso {F₁ F₂ : ModuleCat.{u} k ⥤ E} [F₁.Additive] [F₁.Linear k] [PreservesColimits F₁]
    [F₂.Additive] [F₂.Linear k] [PreservesColimits F₂] (φ : F₁.obj (line k) ≅ F₂.obj (line k)) :
    F₁ ≅ F₂ where
  hom := extendNat φ.hom
  inv := extendNat φ.inv
  hom_inv_id := NatTrans.ext <| funext fun N => hom_ext_line F₁ fun x => by
    simp only [NatTrans.comp_app, NatTrans.id_app, Category.comp_id]
    rw [extendNat, extendNat]
    dsimp only
    rw [map_extApp_assoc, map_extApp, φ.hom_inv_id_assoc]
  inv_hom_id := NatTrans.ext <| funext fun N => hom_ext_line F₂ fun x => by
    simp only [NatTrans.comp_app, NatTrans.id_app, Category.comp_id]
    rw [extendNat, extendNat]
    dsimp only
    rw [map_extApp_assoc, map_extApp, φ.inv_hom_id_assoc]

theorem extIso_hom_app {F₁ F₂ : ModuleCat.{u} k ⥤ E} [F₁.Additive] [F₁.Linear k]
    [PreservesColimits F₁] [F₂.Additive] [F₂.Linear k] [PreservesColimits F₂]
    (φ : F₁.obj (line k) ≅ F₂.obj (line k)) {N : ModuleCat.{u} k} (x : line k ⟶ N) :
    F₁.map x ≫ (extendIso φ).hom.app N = φ.hom ≫ F₂.map x :=
  map_extApp φ.hom x

end Extension

end Watts

section TensorProduct

variable (k : Type u) [Field k]

/-- `(M ⊗ -)` as the curried tensor functor. -/
def curryObjIso (X : ModuleCat.{u} k) :
    (Functor.curry.obj (tensor (ModuleCat.{u} k))).obj X ≅ tensorLeft X :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun g => by simp [id_tensorHom]

/-- `(- ⊗ N)` as the curried tensor functor. -/
def curryFlipObjIso (Y : ModuleCat.{u} k) :
    (Functor.curry.obj (tensor (ModuleCat.{u} k))).flip.obj Y ≅ tensorRight Y :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun g => by simp [tensorHom_id]

/-- `⊗ : Vect_k × Vect_k ⥤ Vect_k` is cocontinuous and `k`-linear in each variable. -/
theorem tensor_isBilinear : (tensor (ModuleCat.{u} k)).IsBilinear k := by
  refine ⟨fun X => ?_, fun Y => ?_⟩
  · have := Functor.additive_of_iso (curryObjIso k X).symm
    have := Functor.linear_of_iso k (curryObjIso k X).symm
    have := preservesColimits_of_natIso (curryObjIso k X).symm
    exact { linear := inferInstance, preservesColimits := inferInstance }
  · have : PreservesColimits (tensorRight Y) :=
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)
    have := Functor.additive_of_iso (curryFlipObjIso k Y).symm
    have := Functor.linear_of_iso k (curryFlipObjIso k Y).symm
    have := preservesColimits_of_natIso (curryFlipObjIso k Y).symm
    exact { linear := inferInstance, preservesColimits := inferInstance }

variable {k} {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]

/-- `ρ_(M ⊗ 𝟙) = ρ_M ▷ 𝟙`. -/
theorem rightUnitor_hom_whiskerRight (M : ModuleCat.{u} k) :
    (ρ_ M).hom ▷ 𝟙_ (ModuleCat.{u} k) = (ρ_ (M ⊗ 𝟙_ (ModuleCat.{u} k))).hom := by
  rw [← cancel_mono (ρ_ M).hom, rightUnitor_naturality]

section Existence

variable (G : ModuleCat.{u} k × ModuleCat.{u} k ⥤ E) (hG : G.IsBilinear k)

/-- `M ↦ G(M, k)`. -/
abbrev restrictUnit : ModuleCat.{u} k ⥤ E := (Functor.curry.obj G).flip.obj (line k)

/-- For fixed `M`: `G(M ⊗ N, k) ≅ G(M, N)`, extended from `G(ρ_M, k)` at `N = k`. -/
def isoAt (M : ModuleCat.{u} k) :
    tensorLeft M ⋙ restrictUnit G ≅ (Functor.curry.obj G).obj M :=
  have := (hG.2 (line k)).additive
  have := (hG.2 (line k)).linear
  have := (hG.2 (line k)).preservesColimits
  have := (hG.1 M).additive
  have := (hG.1 M).linear
  have := (hG.1 M).preservesColimits
  extendIso (G.mapIso (Iso.prod (ρ_ M) (Iso.refl (line k))))

include hG in
theorem map_isoAt_hom_app (M : ModuleCat.{u} k) {N : ModuleCat.{u} k} (x : line k ⟶ N) :
    (tensorLeft M ⋙ restrictUnit G).map x ≫ (isoAt G hG M).hom.app N =
      G.map (((ρ_ M).hom, 𝟙 (line k)) : (M ⊗ line k, line k) ⟶ (M, line k)) ≫
        G.map ((𝟙 M, x) : (M, line k) ⟶ (M, N)) :=
  have := (hG.2 (line k)).additive
  have := (hG.2 (line k)).linear
  have := (hG.2 (line k)).preservesColimits
  have := (hG.1 M).additive
  have := (hG.1 M).linear
  have := (hG.1 M).preservesColimits
  extIso_hom_app _ x

/-- `G(M ⊗ N, k) ≅ G(M, N)`, naturally in `(M, N)`. -/
def bilinearIso : tensor (ModuleCat.{u} k) ⋙ restrictUnit G ≅ G :=
  NatIso.ofComponents (fun p => (isoAt G hG p.1).app p.2) fun {p q} f => by
    have := (hG.2 (line k)).preservesColimits
    have := (hG.1 p.1).preservesColimits
    refine hom_ext_line (tensorLeft p.1 ⋙ restrictUnit G) fun x => ?_
    have e : p.1 ◁ x ≫ (f.1 ⊗ₘ f.2) = f.1 ▷ line k ≫ q.1 ◁ (x ≫ f.2) := by
      rw [tensorHom_def, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp]
    have h₁ := map_isoAt_hom_app G hG q.1 (x ≫ f.2)
    have h₂ := map_isoAt_hom_app G hG p.1 x
    rw [Iso.app_hom, Iso.app_hom]
    conv_rhs => rw [← Category.assoc, h₂]
    change (restrictUnit G).map (p.1 ◁ x) ≫ (restrictUnit G).map (f.1 ⊗ₘ f.2) ≫ _ = _
    rw [← Functor.map_comp_assoc, e, Functor.map_comp_assoc]
    change _ ≫ (tensorLeft q.1 ⋙ restrictUnit G).map (x ≫ f.2) ≫ _ = _
    rw [h₁]
    simp only [Functor.flip_obj_map, Functor.curry_obj_map_app, ← G.map_comp]
    congr 1
    refine Prod.ext ?_ ?_
    · simp
    · simp

end Existence

section Whisker

variable {G₁ G₂ : ModuleCat.{u} k ⥤ E}

/-- A transformation `P ⋙ G₁ ⟶ P ⋙ G₂` read at `(M, k)`. -/
@[simps]
def liftNat (γ : tensor (ModuleCat.{u} k) ⋙ G₁ ⟶ tensor (ModuleCat.{u} k) ⋙ G₂) : G₁ ⟶ G₂ where
  app M := G₁.map (ρ_ M).inv ≫ γ.app (M, line k) ≫ G₂.map (ρ_ M).hom
  naturality M M' f := by
    have h := γ.naturality ((f, 𝟙 (line k)) : (M, line k) ⟶ (M', line k))
    simp only [Functor.comp_map, tensor_map, tensorHom_id] at h
    rw [← G₁.map_comp_assoc, rightUnitor_inv_naturality, G₁.map_comp_assoc, reassoc_of% h,
      ← G₂.map_comp, rightUnitor_naturality, G₂.map_comp]
    simp

omit [Preadditive E] [Linear k E] in
theorem liftNat_app_tensorUnit
    (γ : tensor (ModuleCat.{u} k) ⋙ G₁ ⟶ tensor (ModuleCat.{u} k) ⋙ G₂) (M : ModuleCat.{u} k) :
    (liftNat γ).app (M ⊗ line k) = γ.app (M, line k) := by
  have h := γ.naturality (((ρ_ M).hom, 𝟙 (line k)) : (M ⊗ line k, line k) ⟶ (M, line k))
  simp only [Functor.comp_map, tensor_map, tensorHom_id, rightUnitor_hom_whiskerRight] at h
  rw [liftNat_app, ← h]
  simp

variable [PreservesColimits G₁]

omit [Preadditive E] [Linear k E] in
theorem whiskerLeft_bijective :
    Function.Bijective fun α : G₁ ⟶ G₂ => Functor.whiskerLeft (tensor (ModuleCat.{u} k)) α := by
  refine ⟨fun α β h => ?_, fun γ => ⟨liftNat γ, ?_⟩⟩
  · ext N
    have key := congrArg (fun γ => NatTrans.app γ (N, line k)) h
    simp only [Functor.whiskerLeft_app] at key
    rw [← cancel_epi (G₁.map (ρ_ N).hom), α.naturality, β.naturality]
    exact congrArg (· ≫ _) key
  · ext ⟨M, N⟩
    change (liftNat γ).app (M ⊗ N) = γ.app (M, N)
    refine hom_ext_line (tensorLeft M ⋙ G₁) fun x => ?_
    have h := γ.naturality ((𝟙 M, x) : (M, line k) ⟶ (M, N))
    simp only [Functor.comp_map, tensor_map, id_tensorHom] at h
    change G₁.map (M ◁ x) ≫ (liftNat γ).app (M ⊗ N) = G₁.map (M ◁ x) ≫ γ.app (M, N)
    rw [(liftNat γ).naturality, liftNat_app_tensorUnit, h]

end Whisker

variable (k)

/-- `⊗ : Vect_k × Vect_k ⥤ Vect_k` exhibits `Vect_k` as `Vect_k ⊠ Vect_k`. -/
theorem tensor_isTensorProduct : (tensor (ModuleCat.{u} k)).IsTensorProduct k :=
  ⟨tensor_isBilinear k, fun _ _ _ _ _ G hG => ⟨restrictUnit G, hG.2 (line k), ⟨bilinearIso G hG⟩⟩,
    fun _ _ _ _ _ _ _ h₁ _ =>
      have := h₁.preservesColimits
      whiskerLeft_bijective⟩

/-- `Vect_k`, the category of `k`-vector spaces, as an object of `Vect₂(k)`. -/
def vect : Vect2.{u, u} k := ⟨ModuleCat.{u} k⟩

/-- `Vect_k ⊠ Vect_k = Vect_k` through `⊗`, for any field `k`. -/
def vectTensorProduct : Vect2.TensorProduct (vect k) (vect k) where
  obj := vect k
  functor := tensor (ModuleCat.{u} k)
  isTensorProduct := tensor_isTensorProduct k

/-- `Vect_k ⊠ Vect_k ≃ Vect_k`: every tensor product of `Vect_k` with itself in `Vect₂(k)` has
underlying category equivalent to `ModuleCat k`, the category of `k`-modules.
Catalogue: qt-con-tensor-product-of-cocomplete-k-linear-categories. -/
theorem tensorProduct_vect_nonempty_equiv_moduleCat (X : Vect2.TensorProduct (vect k) (vect k)) :
    Nonempty (X.obj.carrier ≌ ModuleCat.{u} k) :=
  ⟨tensorEquiv X.isTensorProduct (tensor_isTensorProduct k)⟩

end TensorProduct

/-- Lurie's Remark 1.2.7 at `C = D = Vect_ℚ`: `Vect_ℚ ⊠ Vect_ℚ = Vect_ℚ`, the universal
`ℚ`-bilinear functor being `⊗ : Vect_ℚ × Vect_ℚ ⥤ Vect_ℚ`. -/
def vectRatTensorProduct : Vect2.TensorProduct (vect ℚ) (vect ℚ) :=
  vectTensorProduct ℚ

section TwoExtended

/-- The trivial 2-extended TFT: `Z(Y) = Vect_k` for every closed `n`-manifold `Y`, every bordism
and bordism with corners acting by the identity, `Z(Y ⊔ Y') = Vect_k ⊠ Vect_k` through `⊗`. -/
def trivialTwoExtended (k : Type u) [Field k] (n : ℕ) : TwoExtendedTFT.{0} k n where
  obj _ := vect k
  map _ := 𝟙 (vect k)
  map₂ _ := 𝟙 _
  mapGluing _ _ _ := (Bicategory.leftUnitor _).symm
  map₂_product _ _ := rfl
  map₂_verticalGluing _ _ _ _ := (Category.comp_id _).symm
  map₂_horizontalGluing _ _ _ _ _ _ _ _ _ _ := by
    simp only [Category.id_comp, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.comp_id]
  tensor _ _ _ := tensor (ModuleCat.{u} k)
  isTensorProduct _ _ _ := tensor_isTensorProduct k
  tensor_swap _ _ _ _ :=
    ⟨NatIso.ofComponents (fun X => β_ X.1 X.2) fun f => BraidedCategory.braiding_naturality f.1 f.2⟩
  mapTensor _ _ _ _ _ _ _ _ _ _ _ _ :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl
  map₂_tensor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    ext x
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (tensor (ModuleCat.{u} k)).map (𝟙 _)
    rw [Category.id_comp, Category.id_comp]
    exact ((tensor (ModuleCat.{u} k)).map_id x).symm
  unit _ _ := ⟨CategoryTheory.Equivalence.refl,
    show (𝟭 (ModuleCat.{u} k)).IsCocontinuousLinear k from
      { linear := inferInstance, preservesColimits := inferInstance }⟩
  mapGluing_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := NatTrans.ext (funext fun _ => rfl)
  mapCylinder _ _ _ := Iso.refl _
  mapCylinder_natural _ _ _ _ _ _ := Category.comp_id _
  mapCylinder_leftUnit _ _ _ _ _ _ _ _ := NatTrans.ext (funext fun _ => rfl)
  mapCylinder_rightUnit _ _ _ _ _ _ _ _ := NatTrans.ext (funext fun _ => rfl)
  mapTensor_mapGluing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ :=
    NatTrans.ext (funext fun x => by
      change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (tensor (ModuleCat.{u} k)).map (𝟙 x)
      rw [Category.id_comp, Category.id_comp, Category.id_comp]
      exact ((tensor (ModuleCat.{u} k)).map_id x).symm)
  tensorAssoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ :=
    NatIso.ofComponents
      (fun X => MonoidalCategory.associator (C := ModuleCat.{u} k) X.1.1 X.1.2 X.2) fun f =>
        associator_naturality (C := ModuleCat.{u} k) f.1.1 f.1.2 f.2
  unitEquiv _ _ := CategoryTheory.Equivalence.refl
  unitEquiv_isCocontinuousLinear _ _ :=
    show (𝟭 (ModuleCat.{u} k)).IsCocontinuousLinear k from
      { linear := inferInstance, preservesColimits := inferInstance }
  tensorRightUnit _ _ _ :=
    NatIso.ofComponents (fun X => MonoidalCategory.rightUnitor (C := ModuleCat.{u} k) X)
      fun f => by
        refine Eq.trans ?_ (rightUnitor_naturality (C := ModuleCat.{u} k) f)
        exact congrArg (· ≫ _) (tensorHom_id (C := ModuleCat.{u} k) f _)
  tensorLeftUnit _ _ _ :=
    NatIso.ofComponents (fun X => MonoidalCategory.leftUnitor (C := ModuleCat.{u} k) X)
      fun f => by
        refine Eq.trans ?_ (leftUnitor_naturality (C := ModuleCat.{u} k) f)
        exact congrArg (· ≫ _) (id_tensorHom (C := ModuleCat.{u} k) _ f)
  tensorAssoc_unit _ _ _ _ _ _ _ _ _ X X' := by
    refine Eq.trans ?_ ((triangle (C := ModuleCat.{u} k) X X').trans ?_)
    · exact congrArg (_ ≫ ·) (id_tensorHom (C := ModuleCat.{u} k) X _)
    · exact (tensorHom_id (C := ModuleCat.{u} k) _ X').symm
  tensorSwap _ _ _ _ :=
    NatIso.ofComponents (fun X => β_ X.1 X.2) fun f => BraidedCategory.braiding_naturality f.1 f.2
  tensorSwap_symm _ _ _ _ X X' := SymmetricCategory.symmetry (C := ModuleCat.{u} k) X X'
  tensorSwap_hexagon _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X X' X'' := by
    refine (BraidedCategory.hexagon_forward (C := ModuleCat.{u} k) X X' X'').trans ?_
    exact congrArg₂ (· ≫ ·) (tensorHom_id (C := ModuleCat.{u} k) _ X'').symm
      (congrArg (_ ≫ ·) (id_tensorHom (C := ModuleCat.{u} k) X' _).symm)
  mapTensor_tensorSwap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  tensorAssoc_pentagon := by
    intros
    rename_i XA XB XC XD
    refine Eq.trans ?_ (pentagon (C := ModuleCat.{u} k) XA XB XC XD)
    exact congrArg₂ (· ≫ ·) (tensorHom_id (C := ModuleCat.{u} k) _ XD)
      (congrArg (_ ≫ ·) (id_tensorHom (C := ModuleCat.{u} k) XA _))
  mapTensor_tensorAssoc := by
    intros
    rename_i X X' X''
    change 𝟙 _ ≫ (tensor (ModuleCat.{u} k)).map (𝟙 ((tensor (ModuleCat.{u} k)).obj (X, X'),
          X'')) ≫ (MonoidalCategory.associator (C := ModuleCat.{u} k) X X' X'').hom =
      (MonoidalCategory.associator (C := ModuleCat.{u} k) X X' X'').hom ≫ 𝟙 _ ≫
        (tensor (ModuleCat.{u} k)).map (𝟙 (X, (tensor (ModuleCat.{u} k)).obj (X', X'')))
    erw [(tensor (ModuleCat.{u} k)).map_id, (tensor (ModuleCat.{u} k)).map_id]
    exact (Category.id_comp _).trans ((Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).symm)
  mapTensor_tensorRightUnit := by
    intros
    rename_i X
    change 𝟙 _ ≫ (tensor (ModuleCat.{u} k)).map (𝟙 (X, 𝟙_ (ModuleCat.{u} k))) ≫
        (MonoidalCategory.rightUnitor (C := ModuleCat.{u} k) X).hom =
      (MonoidalCategory.rightUnitor (C := ModuleCat.{u} k) X).hom
    erw [(tensor (ModuleCat.{u} k)).map_id]
    exact (Category.id_comp _).trans (Category.id_comp _)
  mapTensor_tensorLeftUnit := by
    intros
    rename_i X
    change 𝟙 _ ≫ (tensor (ModuleCat.{u} k)).map (𝟙 (𝟙_ (ModuleCat.{u} k), X)) ≫
        (MonoidalCategory.leftUnitor (C := ModuleCat.{u} k) X).hom =
      (MonoidalCategory.leftUnitor (C := ModuleCat.{u} k) X).hom
    erw [(tensor (ModuleCat.{u} k)).map_id]
    exact (Category.id_comp _).trans (Category.id_comp _)
  mapTensor_mapCylinder := by
    intros
    rename_i X X'
    change 𝟙 _ ≫ (tensor (ModuleCat.{u} k)).map (𝟙 (X, X')) = 𝟙 _
    exact (Category.id_comp _).trans ((tensor (ModuleCat.{u} k)).map_id _)

/-- The trivial 2-extended TFT of dimension 2 over `ℚ` (`n = 0`, `Z ≡ Vect_ℚ`). -/
def trivialTwoExtendedRat : TwoExtendedTFT.{0} ℚ 0 :=
  trivialTwoExtended ℚ 0

end TwoExtended

end VectTensor

end ExtendedStructuredSanity

end

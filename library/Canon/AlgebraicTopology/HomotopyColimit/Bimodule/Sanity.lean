import Canon.AlgebraicTopology.HomotopyColimit.Bimodule
import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar.Sanity
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.End
import Mathlib.CategoryTheory.Limits.Types.Products

universe u v u₂ v₂ u₄ v₄

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace CategoryTheory

variable {I : Type u} [SmallCategory I]

/-- With `Map` the hom bifunctor of `Type`, `F_I(X, Y)` is the set of natural transformations
`X ⟶ Y`.
Catalogue: ht-def-function-space-between-diagrams-f-i-x-y. -/
theorem functionSpace_coyoneda_equiv (X Y : I ⥤ Type u) :
    Nonempty (Functor.functionSpace coyoneda X Y ≃ (X ⟶ Y)) := by
  let F := functorCotensorProductDiagram coyoneda X Y
  let e : end_ F ≅ Types.end_.{u} F :=
    (limit.isLimit _).conePointUniqueUpToIso (Types.wedgeIsLimit.{u} F)
  exact ⟨e.toEquiv.trans
    { toFun x := { app j := x.1 j, naturality i j f := (x.2 f).symm }
      invFun τ := ⟨fun j ↦ τ.app j, fun i j f ↦ (τ.naturality f).symm⟩
      left_inv x := rfl
      right_inv τ := rfl }⟩

/-- Over the empty category, `F_I(X, Y)` (hom bifunctor of `Type`) is a single point.
Catalogue: ht-def-function-space-between-diagrams-f-i-x-y. -/
theorem functionSpace_coyoneda_unique_of_isEmpty [IsEmpty I] (X Y : I ⥤ Type u) :
    Nonempty (Unique (Functor.functionSpace coyoneda X Y)) := by
  obtain ⟨e⟩ := functionSpace_coyoneda_equiv X Y
  have : Unique (X ⟶ Y) := ⟨⟨{ app i := isEmptyElim i, naturality i := isEmptyElim i }⟩,
    fun τ ↦ NatTrans.ext (funext fun i ↦ isEmptyElim i)⟩
  exact ⟨e.unique⟩

/-- The `K`–`L` bimodule `F_I(X, Y)` (hom bifunctor of `Type`) at `(k, l)` is the set of natural
transformations from the slice `X_k` to the slice `Y_l`.
Catalogue: ht-def-function-space-between-diagrams-f-i-x-y. -/
theorem functionSpaceBimodule_coyoneda_obj {K L : Type u} [SmallCategory K] [SmallCategory L]
    (X : I × Kᵒᵖ ⥤ Type u) (Y : I × Lᵒᵖ ⥤ Type u) (k : K) (l : L) :
    Nonempty ((Functor.functionSpaceBimodule coyoneda X Y).obj (k, op l) ≃
      ((Functor.curry.obj (Prod.swap Kᵒᵖ I ⋙ X)).obj (op k) ⟶
        (Functor.curry.obj (Prod.swap Lᵒᵖ I ⋙ Y)).obj (op l))) :=
  functionSpace_coyoneda_equiv _ _

/-- In `Fin 2 = {0 → 1}`, the tautological bimodule at `(1, 0)` is `I(0, 1)`, which is inhabited.
Catalogue: ht-con-the-tautological-i-i-bimodule-i. -/
theorem tautologicalBimodule_fin_two_one_zero :
    Nonempty ((tautologicalBimodule (Fin 2)).obj (1, op 0)) :=
  ⟨show (0 : Fin 2) ⟶ 1 from homOfLE (by decide)⟩

/-- In `Fin 2 = {0 → 1}`, the tautological bimodule at `(0, 1)` is `I(1, 0)`, which is empty.
Catalogue: ht-con-the-tautological-i-i-bimodule-i. -/
theorem tautologicalBimodule_fin_two_zero_one :
    IsEmpty ((tautologicalBimodule (Fin 2)).obj (0, op 1)) :=
  ⟨fun f : (1 : Fin 2) ⟶ 0 ↦ absurd (leOfHom f) (by decide)⟩

/-- Over an empty middle category `J`, every level of the simplicial bimodule `B_•(W, J, X)` in
`Type` (cartesian product as tensor) is empty.
Catalogue: ht-def-bimodules-and-the-bar-construction-of-bimodules. -/
theorem bimoduleBarSimplicial_isEmpty {A K : Type u} [Category.{u} A] [Category.{u} K]
    {J : Type u} [SmallCategory J] [IsEmpty J] (W : A × Jᵒᵖ ⥤ Type u) (X : J × Kᵒᵖ ⥤ Type u)
    (a : A) (k : K) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (((bimoduleBarSimplicial (curriedTensor (Type u)) W X).obj (a, op k)).obj n) :=
  ⟨fun x ↦ isEmptyElim (((Types.coproductIso _).hom x).1.obj 0)⟩

/-- Over the one-object category, level `0` of `B_•(W, J, X)` at `(a, k)` in `Type` is
`W(a, ∗) × X(∗, k)`.
Catalogue: ht-def-bimodules-and-the-bar-construction-of-bimodules. -/
theorem bimoduleBarSimplicial_punit_zero {A K : Type u} [Category.{u} A] [Category.{u} K]
    (W : A × (Discrete PUnit.{u + 1})ᵒᵖ ⥤ Type u) (X : Discrete PUnit.{u + 1} × Kᵒᵖ ⥤ Type u)
    (a : A) (k : K) :
    Nonempty ((((bimoduleBarSimplicial (curriedTensor (Type u)) W X).obj (a, op k)).obj
      (op ⦋0⦌)) ≃ (W.obj (a, op ⟨⟨⟩⟩) ⊗ X.obj (⟨⟨⟩⟩, op k))) := by
  have : Unique (ComposableArrows (Discrete PUnit.{u + 1}) 0) :=
    ⟨⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩, fun _ ↦ ComposableArrows.ext₀ rfl⟩
  exact ⟨(Types.coproductIso _).toEquiv.trans (Equiv.uniqueSigma _)⟩

/-- Over an empty middle category `J`, the realized bimodule `B(W, J, X)` in `Type` (tensor
`T(K, Y) = K₀ × Y`) is empty at every `(a, k)`: every diagonal term `Δ[n]₀ × B_n` is empty.
Catalogue: ht-def-bimodules-and-the-bar-construction-of-bimodules. -/
theorem bimoduleBar_isEmpty {A K : Type} [Category.{0} A] [Category.{0} K]
    {J : Type} [SmallCategory J] [IsEmpty J] (W : A × Jᵒᵖ ⥤ SSet.{0}) (X : J × Kᵒᵖ ⥤ Type)
    (a : A) (k : K) :
    IsEmpty ((bimoduleBar EnrichedBarSanity.vertexTensor W X).obj (a, op k)) :=
  EnrichedBarSanity.isEmpty_coend _ fun _ ↦ ⟨fun y ↦
    isEmptyElim (((Types.coproductIso _).hom y.2).1.obj 0)⟩

/-- The realized bimodule `B(W, J, X)` in `Type` (tensor `T(K, Y) = K₀ × Y`) is inhabited at
`(a, k)` when some `W(a, j)` has a vertex `w` and `X(j, k)` a point `x`: the `0`-simplex
`(Δ⁰, (w, x))` of the summand of the string `j`.
Catalogue: ht-def-bimodules-and-the-bar-construction-of-bimodules. -/
theorem bimoduleBar_nonempty {A K : Type} [Category.{0} A] [Category.{0} K]
    {J : Type} [SmallCategory J] (W : A × Jᵒᵖ ⥤ SSet.{0}) (X : J × Kᵒᵖ ⥤ Type)
    (a : A) (k : K) (j : J) (w : (W.obj (a, op j)).obj (op ⦋0⦌)) (x : X.obj (j, op k)) :
    Nonempty ((bimoduleBar EnrichedBarSanity.vertexTensor W X).obj (a, op k)) := by
  let B := (bimoduleBarSimplicial EnrichedBarSanity.vertexTensor W X).obj (a, op k)
  let f := fun e : ComposableArrows J 0 ↦
    (((Functor.curry.obj W).obj a).prod
      ((Functor.curry.obj (Prod.swap Kᵒᵖ J ⋙ X)).obj (op k)) ⋙
      Functor.uncurry.obj EnrichedBarSanity.vertexTensor).obj (op (e.obj (Fin.last 0)), e.obj 0)
  let b : B.obj (op ⦋0⦌) := Limits.Sigma.ι f (ComposableArrows.mk₀ j) (w, x)
  exact ⟨coend.ι (B ⋙ EnrichedBarSanity.vertexTensor.flip ⋙
    (Functor.whiskeringLeft SimplexCategory SSet Type).obj SSet.stdSimplex) ⦋0⦌
      (SSet.stdSimplex.objEquiv.symm (𝟙 _), b)⟩

/-- `Ωⁿ_I(X, X)` (hom bifunctor of `Type`) is inhabited, by `d⃗ ↦ X(d₀ → dₙ)`: the factor at
`d⃗` is `Map(X d₀, X dₙ)`, not `Map(X dₙ, X d₀)`.
Catalogue: ht-def-two-sided-cobar-construction. -/
theorem twoSidedCobar_coyoneda_self_nonempty (X : I ⥤ Type u) (n : SimplexCategory) :
    Nonempty ((CosimplicialObject.twoSidedCobar coyoneda X X).obj n) :=
  ⟨(Types.productIso _).inv fun d ↦ X.map (d.map (homOfLE (Fin.zero_le _)))⟩

/-- Over the empty category every level `Ωⁿ_I(X, Y)` in `Type` is a subsingleton (empty product).
Catalogue: ht-def-two-sided-cobar-construction. -/
theorem twoSidedCobar_subsingleton_of_isEmpty [IsEmpty I] {V : Type u₂} [Category.{v₂} V]
    {M : Type u₄} [Category.{v₄} M] (Map : Vᵒᵖ ⥤ M ⥤ Type u) (X : I ⥤ V) (Y : I ⥤ M)
    (n : SimplexCategory) : Subsingleton ((CosimplicialObject.twoSidedCobar Map X Y).obj n) :=
  ⟨fun _ _ ↦ (Types.productIso _).toEquiv.injective (funext fun d ↦ (IsEmpty.false (d.obj 0)).elim)⟩

/-- When `Map` lands in `M` itself, `Ω^•_I(X, Y)` is Riehl's cobar construction `C^•(X, I, Y)`.
Catalogue: ht-def-two-sided-cobar-construction. -/
theorem twoSidedCobar_eq_cobar {V : Type u₂} [Category.{v₂} V] {M : Type u₄} [Category.{v₄} M]
    [HasProducts.{u} M] (P : Vᵒᵖ ⥤ M ⥤ M) (G : I ⥤ V) (F : I ⥤ M) :
    CosimplicialObject.twoSidedCobar P G F = CosimplicialObject.cobar P G F :=
  rfl

/-- `(RY)(j)` is the totalization `Ω_I(I(j, −), Y)` of the slice `I(j, −)` of the tautological
bimodule against `Y`, with `Map(S, y) = ∏_S y` (`piConst`).
Catalogue: ht-con-the-diagram-ry-dual-to-qx. -/
theorem cobarReplacement_obj {M : Type u₂} [Category.{v₂} M] [HasProducts.{u} M]
    [∀ F : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasEnd F] (P : SSet.{v}ᵒᵖ ⥤ M ⥤ M)
    (Y : I ⥤ M) (j : I) :
    (Functor.cobarReplacement P Y).obj j = Functor.twoSidedCobarTotalization P piConst.flip
      ((Functor.curry.obj (Prod.swap Iᵒᵖ I ⋙ tautologicalBimodule I)).obj (op j)) Y :=
  rfl

/-- In `Type`, `(RY)(j)` is the totalization of a two-sided cobar construction whose level `0`
is `∏_i Y(i)^{I(j, i)}`.
Catalogue: ht-con-the-diagram-ry-dual-to-qx. -/
theorem cobarReplacement_level_zero (P : SSet.{v}ᵒᵖ ⥤ Type u ⥤ Type u) (Y : I ⥤ Type u)
    (j : I) :
    (Functor.cobarReplacement P Y).obj j = CosimplicialObject.totalization P
      (CosimplicialObject.twoSidedCobar piConst.flip
        ((Functor.curry.obj (Prod.swap Iᵒᵖ I ⋙ tautologicalBimodule I)).obj (op j)) Y) ∧
    Nonempty (((CosimplicialObject.twoSidedCobar piConst.flip
      ((Functor.curry.obj (Prod.swap Iᵒᵖ I ⋙ tautologicalBimodule I)).obj (op j)) Y).obj ⦋0⦌) ≃
      ∀ i : I, (j ⟶ i) → Y.obj i) := by
  let e : ComposableArrows I 0 ≃ I :=
    { toFun d := d.obj 0, invFun i := ComposableArrows.mk₀ i
      left_inv _ := ComposableArrows.ext₀ rfl, right_inv _ := rfl }
  exact ⟨cobarReplacement_obj P Y j, ⟨(Types.productIso _).toEquiv.trans
    ((Equiv.piCongrRight fun _ ↦ (Types.productIso _).toEquiv).trans (Equiv.piCongrLeft' _ e))⟩⟩

/-- In `Type`, if `Y j` is empty then `(RY)(j)` is the totalization of a two-sided cobar
construction whose level `0` is empty (the factor `Y(j)^{I(j, j)}` has the point `𝟙 j` in its
exponent).
Catalogue: ht-con-the-diagram-ry-dual-to-qx. -/
theorem cobarReplacement_level_zero_isEmpty (P : SSet.{v}ᵒᵖ ⥤ Type u ⥤ Type u)
    (Y : I ⥤ Type u) (j : I) [IsEmpty (Y.obj j)] :
    (Functor.cobarReplacement P Y).obj j = CosimplicialObject.totalization P
      (CosimplicialObject.twoSidedCobar piConst.flip
        ((Functor.curry.obj (Prod.swap Iᵒᵖ I ⋙ tautologicalBimodule I)).obj (op j)) Y) ∧
    IsEmpty ((CosimplicialObject.twoSidedCobar piConst.flip
      ((Functor.curry.obj (Prod.swap Iᵒᵖ I ⋙ tautologicalBimodule I)).obj (op j)) Y).obj ⦋0⦌) := by
  obtain ⟨h, ⟨e⟩⟩ := cobarReplacement_level_zero P Y j
  exact ⟨h, ⟨fun x ↦ isEmptyElim (e x j (𝟙 j))⟩⟩

/-- With the cotensor `P(K, Y) = Y^{K₀}` of `Set`, if `Y j` is empty then `(RY)(j)` is empty: an
element of `Tot` has a `0`-component `Δ[0]₀ → ∏_i Y(i)^{I(j, i)}`, whose value at the vertex,
evaluated at `𝟙 j`, lies in `Y j`.
Catalogue: ht-con-the-diagram-ry-dual-to-qx. -/
theorem cobarReplacement_vertexCotensor_isEmpty {I : Type} [SmallCategory I] (Y : I ⥤ Type)
    (j : I) [IsEmpty (Y.obj j)] :
    IsEmpty ((Functor.cobarReplacement TwoSidedBarSanity.vertexCotensor Y).obj j) := by
  obtain ⟨-, h⟩ := cobarReplacement_level_zero_isEmpty TwoSidedBarSanity.vertexCotensor Y j
  exact ⟨fun t ↦ h.false ((show (SSet.stdSimplex.{0}.obj ⦋0⦌).obj (op ⦋0⦌) ⟶
      (CosimplicialObject.twoSidedCobar piConst.flip
        ((Functor.curry.obj (Prod.swap Iᵒᵖ I ⋙ tautologicalBimodule I)).obj (op j)) Y).obj ⦋0⦌
    from end_.π (functorCotensorProductDiagram TwoSidedBarSanity.vertexCotensor SSet.stdSimplex
      (CosimplicialObject.twoSidedCobar piConst.flip
        ((Functor.curry.obj (Prod.swap Iᵒᵖ I ⋙ tautologicalBimodule I)).obj (op j)) Y)) ⦋0⦌ t)
    (SSet.stdSimplex.objEquiv.symm (𝟙 _)))⟩

variable {M : Type u₂} [Category.{v₂} M] [HasProducts.{u} M]
  [∀ F : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasEnd F] (P : SSet.{v}ᵒᵖ ⥤ M ⥤ M)

/-- The relative homotopy limit along a functor out of the empty category is terminal (a right,
not a left, Kan extension).
Catalogue: ht-con-relative-homotopy-limit-holim-i-j. -/
theorem relativeHolim_isTerminal_of_isEmpty [IsEmpty I] {K : Type u₄} [Category.{v₄} K]
    (α : I ⥤ K) (X : I ⥤ M) [α.HasRightKanExtension (Functor.cobarReplacement P X)] :
    Nonempty (IsTerminal (Functor.relativeHolim P α X)) := by
  have : ∀ A B : I ⥤ M, Unique (A ⟶ B) := fun _ _ ↦
    ⟨⟨{ app i := isEmptyElim i, naturality i := isEmptyElim i }⟩,
      fun τ ↦ NatTrans.ext (funext fun i ↦ isEmptyElim i)⟩
  have : ∀ G : K ⥤ M, Unique (G ⟶ Functor.relativeHolim P α X) := fun G ↦
    (Functor.homEquivOfIsRightKanExtension (α.rightKanExtension _)
      (α.rightKanExtensionCounit _) G).unique
  exact ⟨IsTerminal.ofUnique _⟩

/-- The relative homotopy limit along the identity of `I` is `RX`.
Catalogue: ht-con-relative-homotopy-limit-holim-i-j. -/
theorem relativeHolim_id (X : I ⥤ M) [(𝟭 I).HasRightKanExtension (Functor.cobarReplacement P X)] :
    Nonempty (Functor.relativeHolim P (𝟭 I) X ≅ Functor.cobarReplacement P X) :=
  ⟨Functor.rightKanExtensionUnique ((𝟭 I).rightKanExtension _)
    ((𝟭 I).rightKanExtensionCounit _) _ (Functor.leftUnitor _).hom⟩

end CategoryTheory

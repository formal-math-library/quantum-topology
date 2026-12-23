import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar
import Mathlib.CategoryTheory.Functor.Hom
import Mathlib.CategoryTheory.Functor.KanExtension.Basic

universe w v u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ v₅

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory

variable {V : Type u₁} [Category.{v₁} V] {M : Type u₂} [Category.{v₂} M]
  {N : Type u₃} [Category.{v₃} N] {K : Type u₄} [Category.{v₄} K] {L : Type u₅} [Category.{v₅} L]

/-- The tautological `I`–`I` bimodule `I : I × Iᵒᵖ → Set`, `(i, j) ↦ I(j, i)`: the left modules
`I(j, −)` and right modules `I(−, i)` of Example 11.7 combined; Mathlib's `Functor.hom`
(`Iᵒᵖ × I`) with the factors swapped to the bimodule convention.
See more: Dugger, A primer on homotopy colimits, Example 11.9.
Catalogue: ht-con-the-tautological-i-i-bimodule-i. -/
def tautologicalBimodule (I : Type u₁) [Category.{v₁} I] : I × Iᵒᵖ ⥤ Type v₁ :=
  Prod.swap I Iᵒᵖ ⋙ Functor.hom I

section Bar

variable {I : Type u₄} [Category.{v₄} I] {J : Type w} [SmallCategory J]

/-- The simplicial `I`–`K` bimodule `(i, k) ↦ B_•(W_i, J, X_k)` of an `I`–`J` bimodule `W` (valued
in `V`) and a `J`–`K` bimodule `X` (valued in `M`), for a tensor `T : V × M → M`.
See more: Dugger, A primer on homotopy colimits, §11.1, unnumbered (after Example 11.7).
Catalogue: ht-def-bimodules-and-the-bar-construction-of-bimodules. -/
noncomputable def bimoduleBarSimplicial [HasCoproducts.{w} M] (T : V ⥤ M ⥤ M)
    (W : I × Jᵒᵖ ⥤ V) (X : J × Kᵒᵖ ⥤ M) : I × Kᵒᵖ ⥤ SimplicialObject M :=
  (Functor.curry.obj W).prod (Functor.curry.obj (Prod.swap Kᵒᵖ J ⋙ X)) ⋙
    SimplicialObject.twoSidedBarFunctor T

/-- The bar construction `B(W, J, X)` of bimodules, the `I`–`K` bimodule
`(i, k) ↦ B(W_i, J, X_k)`, packaged only for `W` valued in `sSet` (realization
`Δ• ⊗_{Δᵒᵖ} B_•` against `Δ• : Δ ⥤ sSet`). The single `T`, the `sSet`-tensor of `M`, serves both
as the levelwise tensor and as the realization tensor. For a general `V` (e.g.
See more: Dugger, A primer on homotopy colimits, §11.1, unnumbered (after Example 11.7).
Catalogue: ht-def-bimodules-and-the-bar-construction-of-bimodules. -/
noncomputable def bimoduleBar [HasCoproducts.{w} M]
    [∀ H : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasCoend H] (T : SSet.{v} ⥤ M ⥤ M)
    (W : I × Jᵒᵖ ⥤ SSet.{v}) (X : J × Kᵒᵖ ⥤ M) : I × Kᵒᵖ ⥤ M :=
  bimoduleBarSimplicial T W X ⋙ (Functor.whiskeringRight _ _ _).obj
    (T.flip ⋙ (Functor.whiskeringLeft SimplexCategory SSet.{v} M).obj SSet.stdSimplex) ⋙
    coendFunctor SimplexCategory M

end Bar

variable {I : Type w} [SmallCategory I]

namespace Functor

/-- The function space `F_I(X, Y) = eq[∏_i Map(X i, Y i) ⇉ ∏_{i → j} Map(X i, Y j)]`, the end of
`(i, j) ↦ Map(X i, Y j)`: the functor cotensor product of `X` and `Y` for `Map`.
See more: Dugger, A primer on homotopy colimits, §12, unnumbered (before Proposition 12.1).
Catalogue: ht-def-function-space-between-diagrams-f-i-x-y. -/
noncomputable def functionSpace (Map : Vᵒᵖ ⥤ M ⥤ N) (X : I ⥤ V) (Y : I ⥤ M)
    [HasEnd (functorCotensorProductDiagram Map X Y)] : N :=
  functorCotensorProduct Map X Y

/-- The diagram `(i, j) ↦ Map(X i, Y j)` as a functor of `X` (contravariant) and `Y`.
See more: Dugger, A primer on homotopy colimits, §12, unnumbered (before Proposition 12.1).
Catalogue: ht-def-function-space-between-diagrams-f-i-x-y. -/
def functionSpaceDiagram (Map : Vᵒᵖ ⥤ M ⥤ N) : (I ⥤ V)ᵒᵖ ⥤ (I ⥤ M) ⥤ Iᵒᵖ ⥤ I ⥤ N :=
  Functor.opHom I V ⋙ (Functor.whiskeringRight Iᵒᵖ Vᵒᵖ (M ⥤ N)).obj Map ⋙
    (Functor.whiskeringLeft I M N ⋙ Functor.whiskeringRight Iᵒᵖ (M ⥤ N) (I ⥤ N)).flip

/-- The `K`–`L` bimodule `(k, l) ↦ F_I(X_k, Y_l)` of an `I`–`K` bimodule `X` and an `I`–`L`
bimodule `Y`: a left `K`-module when `L` is trivial, a right `L`-module when `K` is.
See more: Dugger, A primer on homotopy colimits, §12, unnumbered (before Proposition 12.1).
Catalogue: ht-def-function-space-between-diagrams-f-i-x-y. -/
noncomputable def functionSpaceBimodule [∀ F : Iᵒᵖ ⥤ I ⥤ N, HasEnd F] (Map : Vᵒᵖ ⥤ M ⥤ N)
    (X : I × Kᵒᵖ ⥤ V) (Y : I × Lᵒᵖ ⥤ M) : K × Lᵒᵖ ⥤ N :=
  (Functor.curry.obj (Prod.swap Kᵒᵖ I ⋙ X)).rightOp.prod
      (Functor.curry.obj (Prod.swap Lᵒᵖ I ⋙ Y)) ⋙
    Functor.uncurry.obj (functionSpaceDiagram Map) ⋙ endFunctor I N

end Functor

namespace CosimplicialObject

/-- Dugger's cosimplicial object `Ω^•_I(X, Y)`, `[n] ↦ ∏_{i₀ → ⋯ → iₙ} Map(X i₀, Y iₙ)`; the
formula of `CosimplicialObject.cobar` with `Map` valued in a third category `N`.
See more: Dugger, A primer on homotopy colimits, §12, unnumbered (Remark 12.2).
Catalogue: ht-def-two-sided-cobar-construction. -/
noncomputable def twoSidedCobar [HasProducts.{w} N] (Map : Vᵒᵖ ⥤ M ⥤ N) (X : I ⥤ V)
    (Y : I ⥤ M) : CosimplicialObject N where
  obj n := ∏ᶜ fun d : ComposableArrows I n.len ↦
    (X.op.prod Y ⋙ Functor.uncurry.obj Map).obj (op (d.obj 0), d.obj (Fin.last _))
  map {m n} θ := Limits.Pi.lift fun d ↦ Limits.Pi.π (fun d' : ComposableArrows I m.len ↦
      (X.op.prod Y ⋙ Functor.uncurry.obj Map).obj (op (d'.obj 0), d'.obj (Fin.last _)))
      (θ.toOrderHom.monotone.functor ⋙ d) ≫ (X.op.prod Y ⋙ Functor.uncurry.obj Map).map
      ((d.map (homOfLE (Fin.zero_le _))).op, d.map (homOfLE (Fin.le_last _)))
  map_id n := Limits.Pi.hom_ext _ _ fun d ↦ by
    dsimp only
    rw [Limits.Pi.lift_π, Category.id_comp]
    refine (congrArg (_ ≫ ·) ((congrArg _ (Prod.ext ?_ ?_)).trans (Functor.map_id _ _))).trans
      (Category.comp_id _)
    · exact congrArg Quiver.Hom.op ((congrArg d.map (Subsingleton.elim _ _)).trans (d.map_id _))
    · exact (congrArg d.map (Subsingleton.elim _ _)).trans (d.map_id _)
  map_comp {m n k} θ θ' := Limits.Pi.hom_ext _ _ fun d ↦ by
    dsimp only
    rw [Limits.Pi.lift_π, Category.assoc, Limits.Pi.lift_π, ← Category.assoc, Limits.Pi.lift_π,
      Category.assoc, ← Functor.map_comp]
    refine congrArg (_ ≫ ·) (congrArg _ (Prod.ext ?_ ?_))
    · exact congrArg Quiver.Hom.op
        ((congrArg d.map (Subsingleton.elim _ _)).trans (d.map_comp _ _))
    · exact (congrArg d.map (Subsingleton.elim _ _)).trans (d.map_comp _ _)

/-- `Ω^•_I(−, Y)` as a functor of the first variable: `τ : X ⟶ X'` acts on the factor `d⃗` by
`Map(τ_{d₀}, Y dₙ)`.
See more: Dugger, A primer on homotopy colimits, §12, unnumbered (Remark 12.2).
Catalogue: ht-def-two-sided-cobar-construction. -/
noncomputable def twoSidedCobarFunctor [HasProducts.{w} N] (Map : Vᵒᵖ ⥤ M ⥤ N) (Y : I ⥤ M) :
    (I ⥤ V)ᵒᵖ ⥤ CosimplicialObject N where
  obj X := twoSidedCobar Map X.unop Y
  map {X X'} τ :=
    { app n := Limits.Pi.map fun d ↦ (Functor.whiskerRight (NatTrans.prod (NatTrans.op τ.unop)
        (𝟙 Y)) (Functor.uncurry.obj Map)).app (op (d.obj 0), d.obj (Fin.last _))
      naturality m n θ := Limits.Pi.hom_ext _ _ fun d ↦ by
        dsimp only [twoSidedCobar]
        simp only [Category.assoc, Limits.Pi.lift_π, Limits.Pi.map_π, Limits.Pi.map_π_assoc,
          Limits.Pi.lift_π_assoc]
        exact congrArg (_ ≫ ·) ((Functor.whiskerRight (NatTrans.prod (NatTrans.op τ.unop)
          (𝟙 Y)) (Functor.uncurry.obj Map)).naturality _) }
  map_id X := NatTrans.ext (funext fun n ↦ Limits.Pi.hom_ext _ _ fun d ↦ by
    refine Eq.trans ?_ (Category.id_comp _).symm
    simp only [Functor.comp_obj, Functor.prod_obj, Functor.op_obj, Functor.uncurry_obj_obj,
      unop_id, NatTrans.op_id, Functor.whiskerRight_app, Functor.uncurry_obj_map,
      NatTrans.prod_app_fst, NatTrans.id_app, Functor.map_id, NatTrans.prod_app_snd,
      Category.comp_id, Limits.Pi.map_id]
    exact Category.id_comp _)
  map_comp τ τ' := NatTrans.ext (funext fun n ↦ Limits.Pi.hom_ext _ _ fun d ↦ by
    refine Eq.trans ?_ (congrArg (· ≫ _) (NatTrans.comp_app _ _ n)).symm
    simp only [Functor.comp_obj, Functor.prod_obj, Functor.op_obj, Functor.uncurry_obj_obj,
      unop_comp, NatTrans.op_comp, Functor.whiskerRight_app, Functor.uncurry_obj_map,
      NatTrans.prod_app_fst, NatTrans.comp_app, NatTrans.op_app, Functor.map_comp,
      NatTrans.prod_app_snd, NatTrans.id_app, Functor.map_id, Category.comp_id]
    exact congrArg (· ≫ _) (Limits.Pi.map_comp_map _ _).symm)

end CosimplicialObject

namespace Functor

/-- The two-sided cobar construction `Ω_I(X, Y) = Tot Ω^•_I(X, Y)`, Dugger's homotopical
refinement of `F_I(X, Y)`, for a cotensor `P : sSetᵒᵖ × N → N`.
See more: Dugger, A primer on homotopy colimits, §12, unnumbered (Remark 12.2).
Catalogue: ht-def-two-sided-cobar-construction. -/
noncomputable def twoSidedCobarTotalization [HasProducts.{w} N] (P : SSet.{v}ᵒᵖ ⥤ N ⥤ N)
    (Map : Vᵒᵖ ⥤ M ⥤ N) (X : I ⥤ V) (Y : I ⥤ M)
    [HasEnd (functorCotensorProductDiagram P SSet.stdSimplex
      (CosimplicialObject.twoSidedCobar Map X Y))] : N :=
  CosimplicialObject.totalization P (CosimplicialObject.twoSidedCobar Map X Y)

/-- The left `K`-module `k ↦ Ω_I(X_k, Y)` of an `I`–`K` bimodule `X` and a left `I`-module `Y`.
See more: Dugger, A primer on homotopy colimits, §12, unnumbered (Remark 12.2).
Catalogue: ht-def-two-sided-cobar-construction. -/
noncomputable def twoSidedCobarBimodule [HasProducts.{w} N]
    [∀ F : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ N, HasEnd F] (P : SSet.{v}ᵒᵖ ⥤ N ⥤ N)
    (Map : Vᵒᵖ ⥤ M ⥤ N) (X : I × Kᵒᵖ ⥤ V) (Y : I ⥤ M) : K ⥤ N :=
  (Functor.curry.obj (Prod.swap Kᵒᵖ I ⋙ X)).rightOp ⋙
    CosimplicialObject.twoSidedCobarFunctor Map Y ⋙
    (Functor.whiskeringLeft SimplexCategory N N ⋙
      Functor.whiskeringRight SimplexCategoryᵒᵖ (N ⥤ N) (SimplexCategory ⥤ N)) ⋙
    (evaluation _ _).obj (SSet.stdSimplex.op ⋙ P) ⋙ endFunctor SimplexCategory N

/-- The left `I`-module `RY = Ω_I(I, Y)`, `j ↦ Tot [n ↦ ∏_{i₀ → ⋯ → iₙ} Y(iₙ)^{I(j, i₀)}]`,
dual to `QX = B(I, I, X)`: the cobar construction of the tautological bimodule against `Y`, with
`Map(S, y) = ∏_S y` (`piConst`).
See more: Dugger, A primer on homotopy colimits, p. 50, prose (dual of the construction X ↦ QX).
Catalogue: ht-con-the-diagram-ry-dual-to-qx. -/
noncomputable def cobarReplacement [HasProducts.{w} M]
    [∀ F : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasEnd F] (P : SSet.{v}ᵒᵖ ⥤ M ⥤ M)
    (Y : I ⥤ M) : I ⥤ M :=
  twoSidedCobarBimodule P piConst.flip (tautologicalBimodule I) Y

/-- The relative homotopy limit `holim_{I→J} X = lim_{I→J}(RX)`, the right Kan extension of
`RX` along `α : I → J`.
See more: Dugger, A primer on homotopy colimits, §12.6, unnumbered.
Catalogue: ht-con-relative-homotopy-limit-holim-i-j. -/
noncomputable def relativeHolim [HasProducts.{w} M]
    [∀ F : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasEnd F] (P : SSet.{v}ᵒᵖ ⥤ M ⥤ M)
    (α : I ⥤ K) (X : I ⥤ M) [α.HasRightKanExtension (cobarReplacement P X)] : K ⥤ M :=
  α.rightKanExtension (cobarReplacement P X)

end Functor

end CategoryTheory

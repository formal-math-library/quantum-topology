import Canon.CategoryTheory.Limits.FunctorTensorProduct
import Canon.AlgebraicTopology.HomotopyColimit.EnrichedBar
import Mathlib.CategoryTheory.SingleObj
/-!
# Realization and the two-sided bar construction

The realization of a simplicial object and the totalization of a cosimplicial object are given for
any tensor and cotensor with simplicial sets.  The two-sided simplicial bar construction is made a
functor of its two arguments, and its realization is mapped to the one with constant weight.  The
bar resolution of a functor and the classifying space of a discrete group are given by bar
constructions.
-/

universe w v u u₁ u₂ v₁ v₂

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace CategoryTheory

variable {M : Type u₂} [Category.{v₂} M]

/-- The geometric realization `|X| = Δ• ⊗_{Δᵒᵖ} X = ∫^{[n]} T(Δⁿ, Xₙ)` of a simplicial object `X` of
`M`, the functor tensor product of `X` with the Yoneda embedding `Δ• : Δ ⥤ sSet`, for a tensor
bifunctor `T : sSet × M → M`.
Original citation: Riehl, Categorical Homotopy Theory, Example 4.1.6.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §7,
prose before Definition 7.8; Goerss–Schemmerhorn, Model Categories and Simplicial Methods,
arXiv:math/0609537, Definition 5.7; Riehl–Verity, The theory and practice of Reedy categories,
arXiv:1304.6871.
Catalogue: ht-def-geometric-realization-of-a-simplicial-object-2. -/
noncomputable def SimplicialObject.realization (T : SSet.{v} ⥤ M ⥤ M) (X : SimplicialObject M)
    [HasCoend (functorTensorProductDiagram T (unopUnop SimplexCategory ⋙ SSet.stdSimplex) X)] :
    M :=
  functorTensorProduct T (unopUnop SimplexCategory ⋙ SSet.stdSimplex) X

/-- The totalization `Tot X = {Δ•, X}_Δ = ∫_{[n]} P(Δⁿ, Xⁿ)` of a cosimplicial object `X` of `M`,
the functor cotensor product of the Yoneda embedding `Δ• : Δ ⥤ sSet` with `X`, for a cotensor
bifunctor `P : sSetᵒᵖ × M → M`.
Original citation: Riehl, Categorical Homotopy Theory, Example 4.3.1.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 19.6; Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871; Rezk,
Notes on the Hopkins–Miller theorem.
Catalogue: ht-def-totalization-of-a-cosimplicial-object. -/
noncomputable def CosimplicialObject.totalization (P : SSet.{v}ᵒᵖ ⥤ M ⥤ M)
    (X : CosimplicialObject M) [HasEnd (functorCotensorProductDiagram P SSet.stdSimplex X)] : M :=
  functorCotensorProduct P SSet.stdSimplex X

variable {V : Type u₁} [Category.{v₁} V] {D : Type w} [SmallCategory D]

namespace SimplicialObject

/-- The map `B_•(G, D, F) ⟶ B_•(G', D, F')` induced by `α : G ⟶ G'` and `β : F ⟶ F'`: on the
summand `d⃗` it is `T(α_{dₙ}, β_{d₀})`.
Original citation: Riehl, Categorical Homotopy Theory, Example 4.2.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 9.3, (9.6), Lemmas 9.7 and 9.9.
Catalogue: ht-not-the-functor-b-d-d-f. -/
noncomputable def twoSidedBarMap [HasCoproducts.{w} M] (T : V ⥤ M ⥤ M) {G G' : Dᵒᵖ ⥤ V}
    {F F' : D ⥤ M} (α : G ⟶ G') (β : F ⟶ F') : twoSidedBar T G F ⟶ twoSidedBar T G' F' where
  app n := Limits.Sigma.map fun d ↦
    (Functor.whiskerRight (NatTrans.prod α β) (Functor.uncurry.obj T)).app
      (op (d.obj (Fin.last _)), d.obj 0)
  naturality n m θ := Limits.Sigma.hom_ext _ _ fun d ↦ by
    dsimp only [twoSidedBar]
    rw [Limits.Sigma.ι_desc_assoc, Category.assoc, Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc,
      Limits.Sigma.ι_desc, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _)
      ((Functor.whiskerRight (NatTrans.prod α β) (Functor.uncurry.obj T)).naturality _)

/-- The two-sided simplicial bar construction as a functor `(G, F) ↦ B_•(G, D, F)`.
Original citation: Riehl, Categorical Homotopy Theory, Example 4.2.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 9.3, (9.6), Lemmas 9.7 and 9.9.
Catalogue: ht-not-the-functor-b-d-d-f. -/
noncomputable def twoSidedBarFunctor [HasCoproducts.{w} M] (T : V ⥤ M ⥤ M) :
    (Dᵒᵖ ⥤ V) × (D ⥤ M) ⥤ SimplicialObject M where
  obj p := twoSidedBar T p.1 p.2
  map f := twoSidedBarMap T f.1 f.2
  map_id p := NatTrans.ext (funext fun n ↦ Limits.Sigma.hom_ext _ _ fun d ↦ by
    simp only [Functor.comp_obj, Functor.prod_obj, Functor.uncurry_obj_obj, twoSidedBarMap,
      prod_id_fst, prod_id_snd, Functor.whiskerRight_app, Functor.uncurry_obj_map,
      NatTrans.prod_app_fst, NatTrans.id_app, Functor.map_id, NatTrans.prod_app_snd,
      Category.comp_id, Limits.Sigma.map_id]
    rfl)
  map_comp f g := NatTrans.ext (funext fun n ↦
    (congrArg Limits.Sigma.map (funext fun d : ComposableArrows D n.unop.len ↦
      (Functor.uncurry.obj T).map_comp
        (Prod.mkHom (f.1.app (op (d.obj (Fin.last _)))) (f.2.app (d.obj 0)))
        (Prod.mkHom (g.1.app (op (d.obj (Fin.last _)))) (g.2.app (d.obj 0))))).trans
    (Limits.Sigma.map_comp_map
      (fun d : ComposableArrows D n.unop.len ↦ (Functor.whiskerRight (NatTrans.prod f.1 f.2)
        (Functor.uncurry.obj T)).app (op (d.obj (Fin.last _)), d.obj 0))
      (fun d : ComposableArrows D n.unop.len ↦ (Functor.whiskerRight (NatTrans.prod g.1 g.2)
        (Functor.uncurry.obj T)).app (op (d.obj (Fin.last _)), d.obj 0))).symm)

/-- The comparison map `B(G, D, F) = Δ• ⊗_{Δᵒᵖ} B_• ⟶ ∗ ⊗_{Δᵒᵖ} B_•` from the bar construction
(a weighted colimit of `B_•(G, D, F)`) to the corresponding conical colimit, induced by the unique
natural transformation `Δ• ⇒ ∗` to the cosimplicial object constant at the terminal object. When
`T(∗, −) ≅ 𝟭` the target is `colim B_• = G ⊗_D F` (a characterisation).
Original citation: Riehl, Categorical Homotopy Theory, §4.2.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Lemma 12.4.
Catalogue: ht-con-comparison-map-from-a-weighted-colimit-to-the-corresponding. -/
noncomputable def twoSidedBarComparison [HasCoproducts.{w} M] [HasTerminal V] (T : V ⥤ M ⥤ M)
    (Δ' : CosimplicialObject V) (G : Dᵒᵖ ⥤ V) (F : D ⥤ M)
    [HasCoend (twoSidedBar T G F ⋙ T.flip ⋙ (Functor.whiskeringLeft SimplexCategory V M).obj Δ')]
    [HasCoend (twoSidedBar T G F ⋙ T.flip ⋙ (Functor.whiskeringLeft SimplexCategory V M).obj
      ((Functor.const SimplexCategory).obj (⊤_ V)))] :
    twoSidedBarRealization T Δ' G F ⟶
      twoSidedBarRealization T ((Functor.const SimplexCategory).obj (⊤_ V)) G F :=
  coend.map (Functor.whiskerLeft (twoSidedBar T G F ⋙ T.flip)
    ((Functor.whiskeringLeft SimplexCategory V M).map
      { app _ := terminal.from _, naturality _ _ _ := terminal.hom_ext _ _ }))

/-- The bar resolution `B(D, D, −) : M^D ⥤ M^D`, `F ↦ (d ↦ B(D(−, d), D, F))`, the hom-sets
`D(−, d)` regarded as discrete simplicial sets and `Δ•` the Yoneda embedding; functorial in `d`
through the Yoneda embedding and in `F`.
Original citation: Riehl, Categorical Homotopy Theory, Example 4.2.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 9.3, (9.6), Lemmas 9.7 and 9.9.
Catalogue: ht-not-the-functor-b-d-d-f. -/
noncomputable def barResolution [HasCoproducts.{w} M]
    [∀ H : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasCoend H] (T : SSet.{w} ⥤ M ⥤ M) :
    (D ⥤ M) ⥤ D ⥤ M :=
  Functor.flip (Functor.curry.obj
    ((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const (Type w))).prod
        (𝟭 (D ⥤ M)) ⋙ twoSidedBarFunctor T ⋙ (Functor.whiskeringRight _ _ _).obj
        (T.flip ⋙ (Functor.whiskeringLeft SimplexCategory SSet.{w} M).obj SSet.stdSimplex) ⋙
      coendFunctor SimplexCategory M))

end SimplicialObject

/-- The classifying space `BG = B(∗, G, ∗) = |B_•(∗, G, ∗)|` of a (discrete) group `G` regarded as
the one-object category `SingleObj G` (made small in `Type u` by `AsSmall`): `B_n(∗, G, ∗) = Gⁿ`
(strings of `n` composable arrows), realized in `Top` with `T = ×` and `Δ•` the topological
simplices. Distinct from `TopCat.classifyingSpace` (May's `|E_•G / G|` of a topological group).
Original citation: Riehl, Categorical Homotopy Theory, Example 4.2.4.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
§A.2, first paragraph; Cohen, Bundles, Homotopy, and Manifolds; Cohen, Bundles, Manifolds, and
Homotopy.
See more: Lurie, Higher algebra, Notation 6.1.4.1.
Original citation: Milne, Class Field Theory.
See more: Weibel, The K-book, Chapter IV, Example 3.1.3; Definition 3.1.4; Cohen, Bundles, Homotopy,
and Manifolds; Cohen, Bundles, Manifolds, and Homotopy.
See more: Lurie, Higher topos theory, Preface, prose.
Catalogue: ht-def-classifying-space-of-a-group. -/
noncomputable def SingleObj.classifyingSpace (G : Type u) [Group G] : TopCat.{u} :=
  SimplicialObject.twoSidedBarRealization (curriedTensor TopCat.{u}).flip SimplexCategory.toTop
    ((Functor.const (AsSmall.{u} (SingleObj G))ᵒᵖ).obj (TopCat.of PUnit))
    ((Functor.const (AsSmall.{u} (SingleObj G))).obj (TopCat.of PUnit))

end CategoryTheory

import Canon.AlgebraicTopology.ModelCategory.Diagram
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.CategoryTheory.Widesubcategory

universe w v u v₁ u₁

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

namespace CategoryTheory.Limits

/-- A morphism `f : d ⟶ d'` acts on a copower diagram of types by reindexing the summands along
`W(f)`, keeping the point of `A`: `(s, a) ↦ (W(f)(s), a)`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem copowerDiagram_map_ι_types {D : Type u₁} [Category.{v₁} D] (W : D ⥤ Type w)
    (A : Type w) {d d' : D} (f : d ⟶ d') (s : W.obj d) (a : A) :
    (copowerDiagram W A).map f (Sigma.ι (fun _ : W.obj d => A) s a) =
      Sigma.ι (fun _ : W.obj d' => A) (W.map f s) a := by
  have h : Sigma.ι (fun _ : W.obj d => A) s ≫ (copowerDiagram W A).map f =
      Sigma.ι (fun _ : W.obj d' => A) (W.map f s) :=
    (Sigma.ι_comp_map' (f := fun _ : W.obj d => A) (g := fun _ : W.obj d' => A) (W.map f)
      (fun _ => 𝟙 A) s).trans (Category.id_comp _)
  exact ConcreteCategory.congr_hom h a

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] {D : Type u₁} [Category.{w} D]

/-- The Yoneda bijection for the copower of a representable: maps `D(d, -) · A ⟶ X` correspond
to maps `A ⟶ X(d)`, by restriction to the summand of `𝟙 d`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3; Perrone–Tholen, Kan
extensions are partial colimits, arXiv:2101.04531, Proposition 4.14.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
noncomputable def copowerCoyonedaHomEquiv (d : D) (A : C) (X : D ⥤ C) :
    (copowerDiagram (coyoneda.obj (op d)) A ⟶ X) ≃ (A ⟶ X.obj d) where
  toFun α := Sigma.ι (fun _ : d ⟶ d => A) (𝟙 d) ≫ α.app d
  invFun φ :=
    { app := fun d' => Sigma.desc fun f : d ⟶ d' => φ ≫ X.map f
      naturality := fun d' d'' g => Sigma.hom_ext _ _ fun f => by
        simp only [Functor.flip_obj_obj, yoneda_obj_obj, copowerDiagram_obj, copowerDiagram_map,
          Functor.flip_obj_map, yoneda_map_app, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
          Sigma.ι_comp_map'_assoc, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app, Functor.map_comp,
          Category.id_comp, colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Category.assoc] }
  left_inv α := by
    refine NatTrans.ext (funext fun d' => Sigma.hom_ext _ _ fun f => ?_)
    have h₁ : Sigma.ι (fun _ : d ⟶ d => A) (𝟙 d) ≫
        (copowerDiagram (coyoneda.obj (op d)) A).map f = Sigma.ι (fun _ : d ⟶ d' => A) f := by
      refine (Sigma.ι_comp_map' (f := fun _ : d ⟶ d => A) (g := fun _ : d ⟶ d' => A)
        ((coyoneda.obj (op d)).map f) (fun _ => 𝟙 A) (𝟙 d)).trans ?_
      rw [Category.id_comp]
      exact congrArg (Sigma.ι (fun _ : d ⟶ d' => A)) (Category.id_comp f)
    have h₃ : Sigma.ι (fun _ : d ⟶ d' => A) f ≫ α.app d' =
        Sigma.ι (fun _ : d ⟶ d => A) (𝟙 d) ≫ α.app d ≫ X.map f :=
      (h₁ =≫ α.app d').symm.trans
        ((Category.assoc _ _ _).trans (Sigma.ι (fun _ : d ⟶ d => A) (𝟙 d) ≫= α.naturality f))
    refine Eq.trans ?_ h₃.symm
    simp only [Sigma.ι_desc]
    exact Category.assoc _ _ _
  right_inv φ := by
    simp only [Functor.flip_obj_obj, yoneda_obj_obj, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app,
      Functor.map_id, Category.comp_id]

/-- Maps out of the copower `D(d, -) · A` of a representable are maps `A ⟶ X(d)`, the bijection
being restriction to the summand of `𝟙 d`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3; Perrone–Tholen, Kan
extensions are partial colimits, arXiv:2101.04531, Proposition 4.14.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem exists_copowerCoyoneda_homEquiv (d : D) (A : C) (X : D ⥤ C) :
    ∃ e : (copowerDiagram (coyoneda.obj (op d)) A ⟶ X) ≃ (A ⟶ X.obj d),
      ∀ α, e α = Sigma.ι (fun _ : d ⟶ d => A) (𝟙 d) ≫ α.app d :=
  ⟨copowerCoyonedaHomEquiv d A X, fun _ => rfl⟩

/-- The copower diagram `W · A` is Mathlib's copower `sigmaConst.obj A : Type w ⥤ C` precomposed
with the weight `W`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem copowerDiagram_eq_comp_sigmaConst {D : Type u₁} [Category.{v₁} D] (W : D ⥤ Type w)
    (A : C) : copowerDiagram W A = W ⋙ sigmaConst.obj A :=
  rfl

/-- The copower diagram by the empty weight is the initial diagram.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
noncomputable def isInitialCopowerDiagramConstPEmpty (D : Type u₁) [Category.{v₁} D] (A : C) :
    IsInitial (copowerDiagram ((Functor.const D).obj PEmpty.{w + 1}) A) :=
  IsInitial.ofUniqueHom
    (fun _ => { app := fun _ => Sigma.desc fun s => s.elim
                naturality := fun _ _ _ => Sigma.hom_ext _ _ fun s => s.elim })
    (fun _ _ => NatTrans.ext (funext fun _ => Sigma.hom_ext _ _ fun s => s.elim))

/-- The copower diagram by the empty weight is initial (the propositional form of
`isInitialCopowerDiagramConstPEmpty`).
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem nonempty_isInitial_copowerDiagram_const_pEmpty (D : Type u₁) [Category.{v₁} D]
    (A : C) : Nonempty (IsInitial (copowerDiagram ((Functor.const D).obj PEmpty.{w + 1}) A)) :=
  ⟨isInitialCopowerDiagramConstPEmpty D A⟩

end CategoryTheory.Limits

namespace HomotopicalAlgebra

/-- The Yoneda step of Riehl's decomposition of `N(D / -)`: maps of diagrams out of the target
`D(d, -) · Δⁿ` of a simplicial projective cell are the `n`-simplices of `X(d)`, the simplex of
`α` being the image under `α` of the summand of `𝟙 d`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem exists_homEquiv_copowerCoyoneda_stdSimplex {D : Type u₁} [Category.{w} D] (d : D)
    (n : ℕ) (X : D ⥤ SSet.{w}) :
    ∃ e : (copowerDiagram (coyoneda.obj (op d)) (Δ[n] : SSet.{w}) ⟶ X) ≃ (X.obj d) _⦋n⦌,
      ∀ α, e α = SSet.yonedaEquiv
        (Sigma.ι (fun _ : d ⟶ d => (Δ[n] : SSet.{w})) (𝟙 d) ≫ α.app d) :=
  ⟨(copowerCoyonedaHomEquiv d _ X).trans SSet.yonedaEquiv, fun _ => rfl⟩

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] {D : Type u₁} [Category.{w} D]
  (J : Type*) [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]

/-- A map with a cellular decomposition indexed by `J` is a transfinite composite of shape `J` of
pushouts of coproducts of the projective cells `D(d, -) · g i`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1; Riehl–Verity, The theory and practice of Reedy categories,
arXiv:1304.6871, Definition 5.4; Athorne, The coalgebraic structure of cell complexes,
arXiv:1202.6034.
Catalogue: ht-def-cellular-decomposition. -/
theorem ProjectiveCellularDecomposition.mem_transfiniteCompositionsOfShape {ι : Type*}
    {A B : ι → C} (g : (i : ι) → A i ⟶ B i) {X Y : D ⥤ C} {f : X ⟶ Y}
    (c : ProjectiveCellularDecomposition J g f) :
    (MorphismProperty.coproducts.{w} (MorphismProperty.ofHoms (projectiveCell (D := D) g))
      ).pushouts.transfiniteCompositionsOfShape J f :=
  ⟨c.transfiniteCompositionOfShape (projectiveCell g)⟩

/-- The component at `d'` of the projective cell `D(d, -) · g i` is the coproduct, over the maps
`d ⟶ d'`, of copies of `g i`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1; Riehl–Verity, The theory and practice of Reedy categories,
arXiv:1304.6871, Definition 5.4; Athorne, The coalgebraic structure of cell complexes,
arXiv:1202.6034.
Catalogue: ht-def-cellular-decomposition. -/
theorem projectiveCell_app {ι : Type*} {A B : ι → C} (g : (i : ι) → A i ⟶ B i) (d d' : D)
    (i : ι) : (projectiveCell g (d, i)).app d' = Limits.Sigma.map fun _ : d ⟶ d' => g i :=
  rfl

attribute [local instance] IsFiltered.isConnected in
/-- An identity map of diagrams `D ⥤ sSet` has a cellular decomposition indexed by `ℕ`: the
constant sequence, attaching no cells at any step.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1.
Catalogue: ht-def-cellular-decomposition. -/
theorem nonempty_sSetCellularDecomposition_id (X : D ⥤ SSet.{w}) :
    Nonempty (SSetCellularDecomposition ℕ (𝟙 X)) :=
  ⟨{ F := (Functor.const ℕ).obj X
     isoBot := Iso.refl _
     incl := 𝟙 _
     isColimit := isColimitConstCocone ℕ X
     attachCells := fun _ _ =>
      { ι := PEmpty
        π := PEmpty.elim
        cofan₁ := Cofan.mk (⊥_ _) fun i => i.elim
        cofan₂ := Cofan.mk (⊥_ _) fun i => i.elim
        isColimit₁ := Cofan.IsColimit.mk _ (fun _ => initial.to _) (fun _ i => i.elim)
          (fun _ _ _ => initial.hom_ext _ _)
        isColimit₂ := Cofan.IsColimit.mk _ (fun _ => initial.to _) (fun _ i => i.elim)
          (fun _ _ _ => initial.hom_ext _ _)
        m := 𝟙 _
        hm := fun i => i.elim
        g₁ := initial.to X
        g₂ := initial.to X
        isPushout := IsPushout.id_vert _ } }⟩

variable (I : Type u₁) [Category.{v₁} I] (M : Type u) [Category.{v} M]
  [CategoryWithWeakEquivalences M]

/-- A map of diagrams that is a weak equivalence at every object becomes an isomorphism in
`Ho(M^I)`.
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
theorem DiagramHomotopyCategory.isIso_Q_map {X Y : I ⥤ M} (f : X ⟶ Y)
    (hf : ∀ i, weakEquivalences M (f.app i)) : IsIso ((DiagramHomotopyCategory.Q I M).map f) :=
  ((weakEquivalences M).functorCategory I).Q_inverts f hf

/-- Evaluation at an object `i` descends to a functor `Ho(M^I) ⥤ Ho(M)`: objectwise weak
equivalences are in particular weak equivalences at `i`.
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
theorem DiagramHomotopyCategory.exists_lift_evaluation (i : I) :
    ∃ F : DiagramHomotopyCategory I M ⥤ (weakEquivalences M).Localization,
      DiagramHomotopyCategory.Q I M ⋙ F = (evaluation I M).obj i ⋙ (weakEquivalences M).Q := by
  have h : ((weakEquivalences M).functorCategory I).IsInvertedBy
      ((evaluation I M).obj i ⋙ (weakEquivalences M).Q) := fun _ _ f hf =>
    (weakEquivalences M).Q_inverts (f.app i) (hf i)
  exact ⟨Localization.Construction.lift _ h, Localization.Construction.fac _ h⟩

/-- For the empty indexing category, `Ho(M^∅)` is trivial: any two objects are isomorphic.
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
theorem DiagramHomotopyCategory.nonempty_iso_of_pEmpty
    (X Y : DiagramHomotopyCategory (Discrete.{w} PEmpty) M) : Nonempty (X ≅ Y) := by
  let Q := DiagramHomotopyCategory.Q (Discrete.{w} PEmpty) M
  have := Localization.essSurj Q ((weakEquivalences M).functorCategory (Discrete.{w} PEmpty))
  exact ⟨(Q.objObjPreimageIso X).symm ≪≫ Q.mapIso (Functor.emptyExt _ _) ≪≫
    Q.objObjPreimageIso Y⟩

end HomotopicalAlgebra

section SourceRows

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

/-- The summand `s` of `W(d) · A` goes to the summand `W(f)(s)` of `W(d') · A` under the action
of `f : d ⟶ d'` (plumbing for `copowerDiagramHomEquiv`).
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem CategoryTheory.Limits.ι_copowerDiagram_map {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] {D : Type u₁} [Category.{v₁} D] (W : D ⥤ Type w) (A : C) {d d' : D}
    (f : d ⟶ d') (s : W.obj d) :
    Sigma.ι (fun _ : W.obj d => A) s ≫ (copowerDiagram W A).map f =
      Sigma.ι (fun _ : W.obj d' => A) (W.map f s) :=
  (Sigma.ι_comp_map' (f := fun _ : W.obj d => A) (g := fun _ : W.obj d' => A) (W.map f)
    (fun _ => 𝟙 A) s).trans (Category.id_comp _)

/-- The summand of `f : d ⟶ d'` of the projective cell `D(d, -) · g i` at `d'` is `g i`
(plumbing for `projectiveCell_mem_llp` and `projectiveCell_app_ι_types`).
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1; Riehl–Verity, The theory and practice of Reedy categories,
arXiv:1304.6871, Definition 5.4; Athorne, The coalgebraic structure of cell complexes,
arXiv:1202.6034.
Catalogue: ht-def-cellular-decomposition. -/
theorem HomotopicalAlgebra.ι_projectiveCell_app {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] {D : Type u₁} [Category.{w} D] {ι : Type*} {A B : ι → C}
    (g : (i : ι) → A i ⟶ B i) (d d' : D) (i : ι) (f : d ⟶ d') :
    Sigma.ι (fun _ : d ⟶ d' => A i) f ≫ (projectiveCell g (d, i)).app d' =
      g i ≫ Sigma.ι (fun _ : d ⟶ d' => B i) f :=
  Sigma.ι_map (fun _ : d ⟶ d' => g i) f

/-- Maps out of a copower diagram `W · A` are the families `A ⟶ X(d)` indexed by `W(d)` that are
natural in `d`: `Hom_{M^D}(W · A, X) ≅ Hom_{Set^D}(W, M(A, X(-)))`, the natural transformations
`W ⟶ M(A, X(-))` being written out as compatible families (this avoids a universe lift when the
hom-sets of `M` and the weight live in different universes).
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3; Perrone–Tholen, Kan
extensions are partial colimits, arXiv:2101.04531, Proposition 4.14.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
noncomputable def CategoryTheory.Limits.copowerDiagramHomEquiv {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] {D : Type u₁} [Category.{v₁} D] (W : D ⥤ Type w) (A : C)
    (X : D ⥤ C) :
    (copowerDiagram W A ⟶ X) ≃
      {φ : ∀ d, W.obj d → (A ⟶ X.obj d) //
        ∀ ⦃d d' : D⦄ (f : d ⟶ d') (s : W.obj d), φ d' (W.map f s) = φ d s ≫ X.map f} where
  toFun α := ⟨fun d s => Sigma.ι (fun _ : W.obj d => A) s ≫ α.app d, fun d d' f s =>
    calc Sigma.ι (fun _ : W.obj d' => A) (W.map f s) ≫ α.app d'
        = (Sigma.ι (fun _ : W.obj d => A) s ≫ (copowerDiagram W A).map f) ≫ α.app d' :=
          (ι_copowerDiagram_map W A f s =≫ α.app d').symm
      _ = Sigma.ι (fun _ : W.obj d => A) s ≫ (copowerDiagram W A).map f ≫ α.app d' :=
          Category.assoc _ _ _
      _ = Sigma.ι (fun _ : W.obj d => A) s ≫ α.app d ≫ X.map f :=
          Sigma.ι (fun _ : W.obj d => A) s ≫= α.naturality f
      _ = (Sigma.ι (fun _ : W.obj d => A) s ≫ α.app d) ≫ X.map f :=
          (Category.assoc _ _ _).symm⟩
  invFun φ :=
    { app := fun d => Sigma.desc (φ.1 d)
      naturality := fun d d' f => Sigma.hom_ext _ _ fun s =>
        calc Sigma.ι (fun _ : W.obj d => A) s ≫
              ((copowerDiagram W A).map f ≫ Sigma.desc (φ.1 d'))
            = (Sigma.ι (fun _ : W.obj d => A) s ≫ (copowerDiagram W A).map f) ≫
                Sigma.desc (φ.1 d') := (Category.assoc _ _ _).symm
          _ = Sigma.ι (fun _ : W.obj d' => A) (W.map f s) ≫ Sigma.desc (φ.1 d') :=
              ι_copowerDiagram_map W A f s =≫ _
          _ = φ.1 d' (W.map f s) := Sigma.ι_desc _ _
          _ = φ.1 d s ≫ X.map f := φ.2 f s
          _ = (Sigma.ι (fun _ : W.obj d => A) s ≫ Sigma.desc (φ.1 d)) ≫ X.map f :=
              (Sigma.ι_desc _ _ =≫ X.map f).symm
          _ = Sigma.ι (fun _ : W.obj d => A) s ≫ (Sigma.desc (φ.1 d) ≫ X.map f) :=
              Category.assoc _ _ _ }
  left_inv α := NatTrans.ext (funext fun d => Sigma.hom_ext _ _ fun s => by simp)
  right_inv φ := Subtype.ext (funext fun d => funext fun s => by simp)

/-- The weighted-colimit property of `W · A`: maps `W · A ⟶ X` correspond to natural families
`W(d) → M(A, X(d))`, the map `α` going to its restrictions to the summands.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3; Perrone–Tholen, Kan
extensions are partial colimits, arXiv:2101.04531, Proposition 4.14.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem CategoryTheory.Limits.exists_copowerDiagramHomEquiv {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] {D : Type u₁} [Category.{v₁} D] (W : D ⥤ Type w) (A : C)
    (X : D ⥤ C) :
    ∃ e : (copowerDiagram W A ⟶ X) ≃
      {φ : ∀ d, W.obj d → (A ⟶ X.obj d) //
        ∀ ⦃d d' : D⦄ (f : d ⟶ d') (s : W.obj d), φ d' (W.map f s) = φ d s ≫ X.map f},
      ∀ α d s, (e α).1 d s = Sigma.ι (fun _ : W.obj d => A) s ≫ α.app d :=
  ⟨copowerDiagramHomEquiv W A X, fun _ _ _ => rfl⟩

/-- A map `g : A ⟶ B` of types acts on `W · A ⟶ W · B` summandwise: `(s, a) ↦ (s, g a)`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem CategoryTheory.Limits.copowerDiagramFunctor_map_app_ι_types {D : Type u₁}
    [Category.{v₁} D] (W : D ⥤ Type w) {A B : Type w} (g : A ⟶ B) (d : D) (s : W.obj d)
    (a : A) :
    (((copowerDiagramFunctor D).obj W).map g).app d (Sigma.ι (fun _ : W.obj d => A) s a) =
      Sigma.ι (fun _ : W.obj d => B) s (g a) := by
  have h : Sigma.ι (fun _ : W.obj d => A) s ≫ (((copowerDiagramFunctor D).obj W).map g).app d =
      g ≫ Sigma.ι (fun _ : W.obj d => B) s :=
    Sigma.ι_map (fun _ : W.obj d => g) s
  exact ConcreteCategory.congr_hom h a

/-- The representable copower `D(0, -) · Bool` over `D = Fin 2` (the arrow `0 ⟶ 1`), `M = Type`:
its value at `1` has the point `(0 ⟶ 1, true)`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem CategoryTheory.Limits.nonempty_copowerDiagram_coyoneda_finTwo :
    Nonempty ((copowerDiagram (coyoneda.obj (op (0 : Fin 2))) Bool).obj 1) :=
  ⟨Sigma.ι (fun _ : (0 : Fin 2) ⟶ 1 => Bool) (homOfLE (by decide)) true⟩

/-- The representable copower `D(1, -) · Bool` over `D = Fin 2` is empty at `0`: there is no
map `1 ⟶ 0`, so the copower has no summand there (the reindexing runs along `D(1, -)`).
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem CategoryTheory.Limits.isEmpty_copowerDiagram_coyoneda_finTwo :
    IsEmpty ((copowerDiagram (coyoneda.obj (op (1 : Fin 2))) Bool).obj 0) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨j, _⟩ := (Types.coproductIso (fun _ : (1 : Fin 2) ⟶ 0 => Bool)).hom x
  exact absurd (leOfHom j) (by decide)

/-- A generating map `D(d, -) · j` of `sSet^D` at `D = Fin 2`, `d = 0`, `j = ∂Δ¹ ↪ Δ¹`: its
component at `1` is the coproduct, over the maps `0 ⟶ 1`, of copies of `∂Δ¹ ↪ Δ¹`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem HomotopicalAlgebra.projectiveCell_boundary_finTwo_app :
    (((copowerDiagramFunctor (Fin 2)).obj (coyoneda.obj (op (0 : Fin 2)))).map
        (SSet.boundary.{0} 1).ι).app 1 =
      Limits.Sigma.map fun _ : (0 : Fin 2) ⟶ 1 => (SSet.boundary.{0} 1).ι :=
  rfl

/-- The wide subcategory `Δ→` of monomorphisms of the simplex category.
Original citation: Riehl, Categorical Homotopy Theory, Example 11.5.6.
See more: Ebert–Randal-Williams, Semi-simplicial spaces, arXiv:1705.03774, Definition 1.1;
Ananthakrishna–Conway–Ergen–Kosanović–Kremer–Nonino–Powell–Ray–Ruppik, Topological manifolds,
Definition 16.1.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
abbrev HomotopicalAlgebra.SimplexMono :=
  WideSubcategory (MorphismProperty.monomorphisms SimplexCategory)

/-- The projective cell `Δ→([n], -) · ∂Δⁿ ⟶ Δ→([n], -) · Δⁿ` of `sSet^{Δ→}`: copowers of a
representable of the subcategory of monomorphisms of `Δ` with `∂Δⁿ ↪ Δⁿ`.
Original citation: Riehl, Categorical Homotopy Theory, Example 11.5.6.
See more: Ebert–Randal-Williams, Semi-simplicial spaces, arXiv:1705.03774, Definition 1.1;
Ananthakrishna–Conway–Ergen–Kosanović–Kremer–Nonino–Powell–Ray–Ruppik, Topological manifolds,
Definition 16.1.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
noncomputable def HomotopicalAlgebra.simplexMonoCell (n : ℕ) :
    copowerDiagram (coyoneda.obj (op (⟨⦋n⦌⟩ : SimplexMono))) (∂Δ[n] : SSet.{0}) ⟶
      copowerDiagram (coyoneda.obj (op (⟨⦋n⦌⟩ : SimplexMono))) (Δ[n] : SSet.{0}) :=
  projectiveCell (fun k : ℕ ↦ (SSet.boundary.{0} k).ι) ((⟨⦋n⦌⟩ : SimplexMono), n)

/-- A projective cell `D(d, -) · g i` in `Type`-valued diagrams sends the point `(f, a)` of the
summand of `f : d ⟶ d'` to `(f, g i a)`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1.
Catalogue: ht-def-cellular-decomposition. -/
theorem HomotopicalAlgebra.projectiveCell_app_ι_types {D : Type w} [Category.{w} D]
    {ι : Type*} {A B : ι → Type w} (g : (i : ι) → A i ⟶ B i) (d d' : D) (i : ι)
    (f : d ⟶ d') (a : A i) :
    (projectiveCell g (d, i)).app d' (Sigma.ι (fun _ : d ⟶ d' => A i) f a) =
      Sigma.ι (fun _ : d ⟶ d' => B i) f (g i a) := by
  exact ConcreteCategory.congr_hom (ι_projectiveCell_app g d d' i f) a

/-- A projective cell `D(d, -) · g` of a cofibration `g` of a model category lifts against every
map of diagrams that is objectwise a trivial fibration (Riehl, Lemma 11.5.4): the lifting problem
is the one of `g` at `d`, by the Yoneda bijection `copowerCoyonedaHomEquiv`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1.
Catalogue: ht-def-cellular-decomposition. -/
theorem HomotopicalAlgebra.projectiveCell_mem_llp {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [ModelCategory C] {D : Type u₁} [Category.{w} D] {ι : Type*}
    {A B : ι → C} (g : (i : ι) → A i ⟶ B i) (hg : ∀ i, Cofibration (g i)) (p : D × ι) :
    ((trivialFibrations C).functorCategory D).llp (projectiveCell g p) := by
  obtain ⟨d, i⟩ := p
  intro X Y q hq
  have := hg i
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff (f := q.app d)).1 (hq d)
  have hl := ModelCategory.cm4b (g i) (q.app d)
  refine ⟨fun {u v} sq => ?_⟩
  have sq' : CommSq (Sigma.ι (fun _ : d ⟶ d => A i) (𝟙 d) ≫ u.app d) (g i) (q.app d)
      (Sigma.ι (fun _ : d ⟶ d => B i) (𝟙 d) ≫ v.app d) := ⟨by
    have w := Sigma.ι (fun _ : d ⟶ d => A i) (𝟙 d) ≫= congrArg (fun t => NatTrans.app t d) sq.w
    simp only [NatTrans.comp_app] at w
    exact calc (Sigma.ι (fun _ : d ⟶ d => A i) (𝟙 d) ≫ u.app d) ≫ q.app d
        = Sigma.ι (fun _ : d ⟶ d => A i) (𝟙 d) ≫ (projectiveCell g (d, i)).app d ≫ v.app d :=
          (Category.assoc _ _ _).trans w
      _ = (Sigma.ι (fun _ : d ⟶ d => A i) (𝟙 d) ≫ (projectiveCell g (d, i)).app d) ≫ v.app d :=
          (Category.assoc _ _ _).symm
      _ = (g i ≫ Sigma.ι (fun _ : d ⟶ d => B i) (𝟙 d)) ≫ v.app d :=
          ι_projectiveCell_app g d d i (𝟙 d) =≫ v.app d
      _ = g i ≫ Sigma.ι (fun _ : d ⟶ d => B i) (𝟙 d) ≫ v.app d := Category.assoc _ _ _⟩
  obtain ⟨l'⟩ := (hl.sq_hasLift sq').exists_lift
  let l := (copowerCoyonedaHomEquiv d (B i) X).symm l'.l
  have hl' : Sigma.ι (fun _ : d ⟶ d => B i) (𝟙 d) ≫ l.app d = l'.l :=
    (copowerCoyonedaHomEquiv d (B i) X).apply_symm_apply l'.l
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply (copowerCoyonedaHomEquiv d (A i) X).injective
    show Sigma.ι (fun _ : d ⟶ d => A i) (𝟙 d) ≫ (projectiveCell g (d, i) ≫ l).app d =
      Sigma.ι (fun _ : d ⟶ d => A i) (𝟙 d) ≫ u.app d
    exact calc Sigma.ι (fun _ : d ⟶ d => A i) (𝟙 d) ≫ (projectiveCell g (d, i) ≫ l).app d
        = Sigma.ι (fun _ : d ⟶ d => A i) (𝟙 d) ≫ (projectiveCell g (d, i)).app d ≫ l.app d :=
          Sigma.ι (fun _ : d ⟶ d => A i) (𝟙 d) ≫= NatTrans.comp_app _ _ d
      _ = (Sigma.ι (fun _ : d ⟶ d => A i) (𝟙 d) ≫ (projectiveCell g (d, i)).app d) ≫ l.app d :=
          (Category.assoc _ _ _).symm
      _ = (g i ≫ Sigma.ι (fun _ : d ⟶ d => B i) (𝟙 d)) ≫ l.app d :=
          ι_projectiveCell_app g d d i (𝟙 d) =≫ l.app d
      _ = g i ≫ Sigma.ι (fun _ : d ⟶ d => B i) (𝟙 d) ≫ l.app d := Category.assoc _ _ _
      _ = g i ≫ l'.l := g i ≫= hl'
      _ = Sigma.ι (fun _ : d ⟶ d => A i) (𝟙 d) ≫ u.app d := l'.fac_left
  · apply (copowerCoyonedaHomEquiv d (B i) Y).injective
    show Sigma.ι (fun _ : d ⟶ d => B i) (𝟙 d) ≫ (l ≫ q).app d =
      Sigma.ι (fun _ : d ⟶ d => B i) (𝟙 d) ≫ v.app d
    exact calc Sigma.ι (fun _ : d ⟶ d => B i) (𝟙 d) ≫ (l ≫ q).app d
        = Sigma.ι (fun _ : d ⟶ d => B i) (𝟙 d) ≫ l.app d ≫ q.app d :=
          Sigma.ι (fun _ : d ⟶ d => B i) (𝟙 d) ≫= NatTrans.comp_app _ _ d
      _ = (Sigma.ι (fun _ : d ⟶ d => B i) (𝟙 d) ≫ l.app d) ≫ q.app d :=
          (Category.assoc _ _ _).symm
      _ = l'.l ≫ q.app d := hl' =≫ q.app d
      _ = Sigma.ι (fun _ : d ⟶ d => B i) (𝟙 d) ≫ v.app d := l'.fac_right

/-- A map with a cellular decomposition indexed by `J` is a transfinite composite of pushouts of
coproducts of projective cells; and if each `g i` is a cofibration of the model category `M`, it
is a projective cofibration of `M^D`: it lifts against every objectwise trivial fibration.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1; Riehl–Verity, The theory and practice of Reedy categories,
arXiv:1304.6871, Definition 5.4; Athorne, The coalgebraic structure of cell complexes,
arXiv:1202.6034.
Catalogue: ht-def-cellular-decomposition. -/
theorem HomotopicalAlgebra.ProjectiveCellularDecomposition.transfinite_and_llp {C : Type u}
    [Category.{v} C] [HasCoproducts.{w} C] [ModelCategory C] {D : Type u₁} [Category.{w} D]
    (J : Type*) [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J] {ι : Type*}
    {A B : ι → C} (g : (i : ι) → A i ⟶ B i) (hg : ∀ i, Cofibration (g i)) {X Y : D ⥤ C}
    {f : X ⟶ Y} (c : ProjectiveCellularDecomposition J g f) :
    (MorphismProperty.coproducts.{w} (MorphismProperty.ofHoms (projectiveCell (D := D) g))
      ).pushouts.transfiniteCompositionsOfShape J f ∧
      ((trivialFibrations C).functorCategory D).llp f := by
  have h1 := ProjectiveCellularDecomposition.mem_transfiniteCompositionsOfShape J g c
  refine ⟨h1, ?_⟩
  have hcell : MorphismProperty.ofHoms (projectiveCell (D := D) g) ≤
      ((trivialFibrations C).functorCategory D).llp := by
    rintro _ _ _ ⟨p⟩
    exact projectiveCell_mem_llp g hg p
  have hL : (MorphismProperty.coproducts.{w}
      (MorphismProperty.ofHoms (projectiveCell (D := D) g))).pushouts ≤
      ((trivialFibrations C).functorCategory D).llp :=
    (MorphismProperty.pushouts_monotone ((MorphismProperty.coproducts_monotone hcell).trans
      (MorphismProperty.coproducts_le (W := ((trivialFibrations C).functorCategory D).llp)))).trans
      (MorphismProperty.pushouts_le (P := ((trivialFibrations C).functorCategory D).llp))
  exact ((MorphismProperty.transfiniteCompositionsOfShape_monotone (J := J) hL).trans
    (MorphismProperty.transfiniteCompositionsOfShape_le
      (W := ((trivialFibrations C).functorCategory D).llp) (J := J))) _ h1

/-- A projective cell `D(d, -) · g i` is obtained from its source by attaching the one cell
`D(d, -) · g i` along the identity.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1; Riehl–Verity, The theory and practice of Reedy categories,
arXiv:1304.6871, Definition 5.4; Athorne, The coalgebraic structure of cell complexes,
arXiv:1202.6034.
Catalogue: ht-def-cellular-decomposition. -/
noncomputable def HomotopicalAlgebra.projectiveCellAttachCells {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] {D : Type u₁} [Category.{w} D] {ι : Type*} {A B : ι → C}
    (g : (i : ι) → A i ⟶ B i) (p : D × ι) :
    AttachCells.{w} (projectiveCell (D := D) g) (projectiveCell g p) where
  ι := PUnit.{w + 1}
  π _ := p
  cofan₁ := Cofan.mk (copowerDiagram (coyoneda.obj (op p.1)) (A p.2)) fun _ => 𝟙 _
  cofan₂ := Cofan.mk (copowerDiagram (coyoneda.obj (op p.1)) (B p.2)) fun _ => 𝟙 _
  isColimit₁ := Cofan.IsColimit.mk _ (fun t => t.inj PUnit.unit)
    (fun t j => by cases j; simp) (fun t m hm => by simpa using hm PUnit.unit)
  isColimit₂ := Cofan.IsColimit.mk _ (fun t => t.inj PUnit.unit)
    (fun t j => by cases j; simp) (fun t m hm => by simpa using hm PUnit.unit)
  m := projectiveCell g p
  hm _ := by simp
  g₁ := 𝟙 _
  g₂ := 𝟙 _
  isPushout := IsPushout.id_horiz _

/-- A projective cell `D(d, -) · g i` has a cellular decomposition indexed by `Fin 2`: the two
stages source and target, attaching exactly the one cell `D(d, -) · g i` at the step `0 → 1`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1; Riehl–Verity, The theory and practice of Reedy categories,
arXiv:1304.6871, Definition 5.4; Athorne, The coalgebraic structure of cell complexes,
arXiv:1202.6034.
Catalogue: ht-def-cellular-decomposition. -/
noncomputable def HomotopicalAlgebra.ProjectiveCellularDecomposition.ofProjectiveCell
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] {D : Type u₁} [Category.{w} D]
    {ι : Type*} {A B : ι → C} (g : (i : ι) → A i ⟶ B i) (p : D × ι) :
    ProjectiveCellularDecomposition (Fin 2) g (projectiveCell g p) where
  toTransfiniteCompositionOfShape :=
    TransfiniteCompositionOfShape.ofComposableArrows (ComposableArrows.mk₁ (projectiveCell g p))
  attachCells j hj := by
    have key : ∀ (k : Fin 2) (h : j ≤ k), j < k →
        AttachCells.{w} (projectiveCell (D := D) g)
          ((ComposableArrows.mk₁ (projectiveCell g p)).map (homOfLE h)) := by
      intro k h hlt
      match j, k, h, hlt with
      | ⟨0, _⟩, ⟨1, _⟩, _, _ => exact projectiveCellAttachCells g p
      | ⟨0, _⟩, ⟨0, _⟩, _, hlt => exact absurd hlt (lt_irrefl _)
      | ⟨1, _⟩, ⟨0, _⟩, h, _ => exact absurd (Fin.le_def.1 h) (Nat.not_succ_le_zero 0)
      | ⟨1, _⟩, ⟨1, _⟩, _, hlt => exact absurd hlt (lt_irrefl _)
      | ⟨n + 2, hn⟩, _, _, _ => exact absurd hn (by omega)
      | _, ⟨n + 2, hn⟩, _, _ => exact absurd hn (by omega)
    exact key _ _ (Order.lt_succ_of_not_isMax hj)

/-- A cellular decomposition of diagrams `Fin 2 ⥤ sSet` at a point where its content shows: the
projective cell `D(0, -) · ∂Δ¹ ⟶ D(0, -) · Δ¹` is decomposed by attaching one `1`-cell at `0`;
it is neither an identity nor a map out of the initial diagram.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1; Riehl–Verity, The theory and practice of Reedy categories,
arXiv:1304.6871, Definition 5.4; Athorne, The coalgebraic structure of cell complexes,
arXiv:1202.6034.
Catalogue: ht-def-cellular-decomposition. -/
theorem HomotopicalAlgebra.nonempty_sSetCellularDecomposition_projectiveCell_finTwo :
    Nonempty (SSetCellularDecomposition (Fin 2)
      (projectiveCell (D := Fin 2) (fun n : ℕ ↦ (SSet.boundary.{0} n).ι) ((0 : Fin 2), 1))) :=
  ⟨ProjectiveCellularDecomposition.ofProjectiveCell _ _⟩

/-- `Q : M^I ⥤ Ho(M^I)` is a localisation of the functor category `I ⥤ M` at the objectwise
weak equivalences.
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
theorem HomotopicalAlgebra.DiagramHomotopyCategory.isLocalization_Q (I : Type u₁)
    [Category.{v₁} I] (M : Type u) [Category.{v} M] [CategoryWithWeakEquivalences M] :
    (DiagramHomotopyCategory.Q I M).IsLocalization ((weakEquivalences M).functorCategory I) :=
  inferInstance

/-- When `I ⥤ M` carries a model structure (projective, injective, or any other) whose weak
equivalences are the objectwise ones, `Ho(M^I)` is equivalent to the homotopy category of that
model category, that is to any localisation `L` of `I ⥤ M` at its weak equivalences.
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
theorem HomotopicalAlgebra.DiagramHomotopyCategory.nonempty_equivalence_of_modelCategory
    (I : Type u₁) [Category.{v₁} I] (M : Type u) [Category.{v} M]
    [CategoryWithWeakEquivalences M] [ModelCategory (I ⥤ M)]
    (h : weakEquivalences (I ⥤ M) = (weakEquivalences M).functorCategory I)
    {H : Type*} [Category H] (L : (I ⥤ M) ⥤ H)
    (hL : L.IsLocalization (weakEquivalences (I ⥤ M))) :
    Nonempty (DiagramHomotopyCategory I M ≌ H) := by
  rw [h] at hL
  have := hL
  exact ⟨Localization.uniq (DiagramHomotopyCategory.Q I M) L
    ((weakEquivalences M).functorCategory I)⟩

/-- The copower of the representable `Δ→([1], -)` of the wide subcategory `Δ→` of monomorphisms of
`Δ` with `∂Δ¹ ↪ Δ¹`: the cell `Δ→([1], -) · ∂Δ¹ ⟶ Δ→([1], -) · Δ¹` of `sSet^{Δ→}` that Riehl's
Example 11.5.6 attaches at its second step.
Original citation: Riehl, Categorical Homotopy Theory, Example 11.5.6.
See more: Ebert–Randal-Williams, Semi-simplicial spaces, arXiv:1705.03774, Definition 1.1;
Ananthakrishna–Conway–Ergen–Kosanović–Kremer–Nonino–Powell–Ray–Ruppik, Topological manifolds,
Definition 16.1.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
noncomputable def HomotopicalAlgebra.simplexMonoCellOne :
    copowerDiagram (coyoneda.obj (op (⟨⦋1⦌⟩ : SimplexMono))) (∂Δ[1] : SSet.{0}) ⟶
      copowerDiagram (coyoneda.obj (op (⟨⦋1⦌⟩ : SimplexMono))) (Δ[1] : SSet.{0}) :=
  simplexMonoCell 1

/-- The component at `[1]` of the cell `Δ→([1], -) · (∂Δ¹ ↪ Δ¹)` is the coproduct, over the
monomorphisms `[1] ⟶ [1]`, of copies of `∂Δ¹ ↪ Δ¹`.
Original citation: Riehl, Categorical Homotopy Theory, Example 11.5.6.
See more: Ebert–Randal-Williams, Semi-simplicial spaces, arXiv:1705.03774, Definition 1.1;
Ananthakrishna–Conway–Ergen–Kosanović–Kremer–Nonino–Powell–Ray–Ruppik, Topological manifolds,
Definition 16.1.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem HomotopicalAlgebra.simplexMonoCellOne_app_one :
    HomotopicalAlgebra.simplexMonoCellOne.app (⟨⦋1⦌⟩ : SimplexMono) =
      Limits.Sigma.map fun _ : (⟨⦋1⦌⟩ : SimplexMono) ⟶ ⟨⦋1⦌⟩ => (SSet.boundary.{0} 1).ι :=
  rfl

/-- The copower bifunctor applied to the representable `D(0, -)` over `D = Fin 2` and to the map
`not : Bool ⟶ Bool` sends the point `(0 ⟶ 1, true)` of the summand of `0 ⟶ 1` to
`(0 ⟶ 1, false)`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem CategoryTheory.Limits.copowerDiagramFunctor_map_not_app_one :
    (((copowerDiagramFunctor (Fin 2)).obj (coyoneda.obj (op (0 : Fin 2)))).map
        (TypeCat.ofHom (fun b : Bool => !b))).app 1
        (Sigma.ι (fun _ : (0 : Fin 2) ⟶ 1 => Bool) (homOfLE (by decide)) true) =
      Sigma.ι (fun _ : (0 : Fin 2) ⟶ 1 => Bool) (homOfLE (by decide)) false :=
  copowerDiagramFunctor_map_app_ι_types _ _ _ _ _

/-- In the representable copower `D(0, -) · Bool` over `D = Fin 2`, the arrow `0 ⟶ 1` sends the
point `(𝟙 0, true)` to the point `(0 ⟶ 1, true)`: it reindexes the summand along `D(0, 0 ⟶ 1)`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem CategoryTheory.Limits.copowerDiagram_coyoneda_finTwo_map_ι_id :
    (copowerDiagram (coyoneda.obj (op (0 : Fin 2))) Bool).map (homOfLE (by decide))
        (Sigma.ι (fun _ : (0 : Fin 2) ⟶ 0 => Bool) (𝟙 (0 : Fin 2)) true) =
      Sigma.ι (fun _ : (0 : Fin 2) ⟶ 1 => Bool) (homOfLE (by decide)) true :=
  copowerDiagram_map_ι_types _ _ _ _ _

/-- The projective cell `D(0, -) · not` over `D = Fin 2`, for the one map `not : Bool ⟶ Bool`,
sends the point `(0 ⟶ 1, true)` of its component at `1` to `(0 ⟶ 1, false)`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1; Riehl–Verity, The theory and practice of Reedy categories,
arXiv:1304.6871, Definition 5.4; Athorne, The coalgebraic structure of cell complexes,
arXiv:1202.6034.
Catalogue: ht-def-cellular-decomposition. -/
theorem HomotopicalAlgebra.projectiveCell_not_finTwo_app_one :
    (projectiveCell (D := Fin 2) (A := fun _ : Unit => Bool) (B := fun _ : Unit => Bool)
        (fun _ => TypeCat.ofHom (fun b : Bool => !b)) ((0 : Fin 2), ())).app 1
        (Sigma.ι (fun _ : (0 : Fin 2) ⟶ 1 => Bool) (homOfLE (by decide)) true) =
      Sigma.ι (fun _ : (0 : Fin 2) ⟶ 1 => Bool) (homOfLE (by decide)) false :=
  projectiveCell_app_ι_types _ _ _ _ _ _

/-- The cellular decomposition of the projective cell `D(0, -) · not` over `D = Fin 2` has as its
stage `1` the target `D(0, -) · Bool` of the cell.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1; Riehl–Verity, The theory and practice of Reedy categories,
arXiv:1304.6871, Definition 5.4; Athorne, The coalgebraic structure of cell complexes,
arXiv:1202.6034.
Catalogue: ht-def-cellular-decomposition. -/
theorem HomotopicalAlgebra.ProjectiveCellularDecomposition.ofProjectiveCell_not_F_obj_one :
    (ProjectiveCellularDecomposition.ofProjectiveCell (D := Fin 2) (A := fun _ : Unit => Bool)
        (B := fun _ : Unit => Bool) (fun _ => TypeCat.ofHom (fun b : Bool => !b))
        ((0 : Fin 2), ()) :
        ProjectiveCellularDecomposition (Fin 2) (A := fun _ : Unit => Bool)
          (B := fun _ : Unit => Bool) (fun _ => TypeCat.ofHom (fun b : Bool => !b))
          (projectiveCell (D := Fin 2) (A := fun _ : Unit => Bool) (B := fun _ : Unit => Bool)
            (fun _ => TypeCat.ofHom (fun b : Bool => !b)) ((0 : Fin 2), ()))).F.obj 1 =
      copowerDiagram (coyoneda.obj (op (0 : Fin 2))) Bool :=
  rfl

/-- The cellular decomposition of the projective cell `D(0, -) · ∂Δ¹ ⟶ D(0, -) · Δ¹` of
`sSet^{Fin 2}` has as its stage `1` the target `D(0, -) · Δ¹`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1; Riehl–Verity, The theory and practice of Reedy categories,
arXiv:1304.6871, Definition 5.4; Athorne, The coalgebraic structure of cell complexes,
arXiv:1202.6034.
Catalogue: ht-def-cellular-decomposition. -/
theorem HomotopicalAlgebra.sSetCellularDecomposition_boundary_finTwo_F_obj_one :
    (ProjectiveCellularDecomposition.ofProjectiveCell (D := Fin 2)
        (fun n : ℕ ↦ (SSet.boundary.{0} n).ι) ((0 : Fin 2), 1) :
        SSetCellularDecomposition (Fin 2)
          (projectiveCell (D := Fin 2) (fun n : ℕ ↦ (SSet.boundary.{0} n).ι)
            ((0 : Fin 2), 1))).F.obj 1 =
      copowerDiagram (coyoneda.obj (op (0 : Fin 2))) (Δ[1] : SSet.{0}) :=
  rfl

/-- The order `0 < 1` with every arrow a weak equivalence: a category with weak equivalences in
which `0 ⟶ 1` is a weak equivalence that is not an isomorphism (test data for `Ho(M^I)`).
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
abbrev HomotopicalAlgebra.finTwoAllWeakEquivalences : CategoryWithWeakEquivalences (Fin 2) :=
  ⟨⊤⟩

/-- The constant map of diagrams `const 0 ⟶ const 1` of `Discrete PUnit ⥤ Fin 2` (test data).
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
abbrev HomotopicalAlgebra.finTwoConstArrow :
    (Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2) ⟶
      (Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2) :=
  (Functor.const (Discrete PUnit.{1})).map (homOfLE (by decide))

/-- When every arrow of `Fin 2` is a weak equivalence, the localisation functor
`Q : M^I ⥤ Ho(M^I)` sends the map `const 0 ⟶ const 1`, which is not an isomorphism of diagrams,
to an isomorphism.
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
theorem HomotopicalAlgebra.DiagramHomotopyCategory.isIso_Q_map_finTwoConstArrow :
    letI : CategoryWithWeakEquivalences (Fin 2) := finTwoAllWeakEquivalences
    IsIso ((DiagramHomotopyCategory.Q (Discrete PUnit.{1}) (Fin 2)).map finTwoConstArrow) := by
  let _ : CategoryWithWeakEquivalences (Fin 2) := finTwoAllWeakEquivalences
  exact DiagramHomotopyCategory.isIso_Q_map _ _ finTwoConstArrow fun _ => trivial

/-- In `Ho(M^I)` for `M = Fin 2` with every arrow a weak equivalence, the image of
`const 0 ⟶ const 1` has an inverse `Q(const 1) ⟶ Q(const 0)`, an arrow with no counterpart in
`M^I`.
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
theorem HomotopicalAlgebra.DiagramHomotopyCategory.Q_map_finTwoConstArrow_comp_inv :
    letI : CategoryWithWeakEquivalences (Fin 2) := finTwoAllWeakEquivalences
    haveI : IsIso ((DiagramHomotopyCategory.Q (Discrete PUnit.{1}) (Fin 2)).map
      finTwoConstArrow) := DiagramHomotopyCategory.isIso_Q_map_finTwoConstArrow
    (DiagramHomotopyCategory.Q (Discrete PUnit.{1}) (Fin 2)).map finTwoConstArrow ≫
        inv ((DiagramHomotopyCategory.Q (Discrete PUnit.{1}) (Fin 2)).map finTwoConstArrow) =
      𝟙 ((DiagramHomotopyCategory.Q (Discrete PUnit.{1}) (Fin 2)).obj
        ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2))) := by
  let _ : CategoryWithWeakEquivalences (Fin 2) := finTwoAllWeakEquivalences
  have _ : IsIso ((DiagramHomotopyCategory.Q (Discrete PUnit.{1}) (Fin 2)).map
      finTwoConstArrow) := DiagramHomotopyCategory.isIso_Q_map_finTwoConstArrow
  exact IsIso.hom_inv_id _

/-- The arrow decorations of Riehl in a model category: a tilde (`WeakEquivalence f`) marks
exactly the maps of the class of weak equivalences, and every map has the two displayed
factorisations, a tailed tilde arrow (trivial cofibration) followed by an arrow with an extra tip
(fibration), and a tailed arrow (cofibration) followed by a tilde arrow with an extra tip (trivial
fibration).
Original citation: Riehl, Categorical Homotopy Theory, p. 139.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.1.2.
Catalogue: ht-not-diagrammatic-decorations-for-weak-equivalences-cofibrations. -/
theorem HomotopicalAlgebra.weakEquivalence_decorations {C : Type u} [Category.{v} C]
    [ModelCategory C] {X Y : C} (f : X ⟶ Y) :
    (WeakEquivalence f ↔ weakEquivalences C f) ∧
    (∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧ Cofibration i ∧ WeakEquivalence i ∧
      Fibration p) ∧
    (∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧ Cofibration i ∧ Fibration p ∧
      WeakEquivalence p) := by
  refine ⟨HomotopicalAlgebra.weakEquivalence_iff f, ?_, ?_⟩
  · let h := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) f
    obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff h.i).1 h.hi
    exact ⟨h.Z, h.i, h.p, h.fac, hc, hw, (fibration_iff h.p).2 h.hp⟩
  · let h := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) f
    obtain ⟨hf, hw⟩ := (mem_trivialFibrations_iff h.p).1 h.hp
    exact ⟨h.Z, h.i, h.p, h.fac, (cofibration_iff h.i).2 h.hi, hf, hw⟩

end SourceRows

section CopowerColimits

universe v₂ u₂

/-- For a fixed index type `S`, the copower `A ↦ S · A = ∐_S A` sends a colimit cocone of `M` to a
colimit cocone: a cocone over `S · K` is an `S`-indexed family of cocones over `K` (plumbing for
`copowerDiagramFunctor_preservesColimits_each_variable`).
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
noncomputable def CategoryTheory.Limits.isColimitSigmaConstEvaluationMapCocone {C : Type u}
    [Category.{v} C] [HasCoproducts.{w} C] (S : Type w) {J : Type u₂} [Category.{v₂} J]
    {K : J ⥤ C} {c : Cocone K} (hc : IsColimit c) :
    IsColimit ((sigmaConst ⋙ (evaluation (Type w) C).obj S).mapCocone c) where
  desc s := Sigma.desc fun k => hc.desc
    { pt := s.pt
      ι :=
        { app := fun j => Sigma.ι (fun _ : S => K.obj j) k ≫ s.ι.app j
          naturality := fun j j' f => by
            have h := Sigma.ι (fun _ : S => K.obj j) k ≫= s.w f
            simpa using h } }
  fac s j := Sigma.hom_ext _ _ fun k => by simp
  uniq s m hm := Sigma.hom_ext _ _ fun k => by
    rw [Sigma.ι_desc]
    refine hc.hom_ext fun j => ?_
    have h := Sigma.ι (fun _ : S => K.obj j) k ≫= hm j
    simpa using h

/-- The copower bifunctor `Set^D × M → M^D` preserves colimits in each variable: for a fixed
weight `W`, `A ↦ W · A` preserves every colimit that exists in `M`; for a fixed object `A`,
`W ↦ W · A` preserves the small colimits of `Set^D` (those indexed by `w`-small categories, `w`
the universe of the weights).
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
theorem CategoryTheory.Limits.copowerDiagramFunctor_preservesColimits_each_variable
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] {D : Type u₁} [Category.{v₁} D] :
    (∀ W : D ⥤ Type w,
      PreservesColimitsOfSize.{v₂, u₂} ((copowerDiagramFunctor (C := C) D).obj W)) ∧
    (∀ A : C, PreservesColimitsOfSize.{w, w} ((copowerDiagramFunctor D).flip.obj A)) := by
  refine ⟨fun W => ⟨fun {J} _ => ⟨fun {K} => ?_⟩⟩, fun A => ⟨fun {J} _ => ⟨fun {K} => ?_⟩⟩⟩
  · refine preservesColimit_of_evaluation _ K fun d => ⟨fun {c} hc => ⟨?_⟩⟩
    exact isColimitSigmaConstEvaluationMapCocone (W.obj d) hc
  · refine preservesColimit_of_evaluation _ K fun d => ?_
    exact (inferInstance : PreservesColimit K ((evaluation D (Type w)).obj d ⋙ sigmaConst.obj A))

end CopowerColimits

section MonoDecomposition

/-- Attaching cells is carried along the constant-diagram functor `M ⥤ M^{*}` over the terminal
category, which preserves colimits (plumbing for
`nonempty_sSetCellularDecomposition_const_of_mono`).
Original citation: Riehl, Categorical Homotopy Theory, Example 12.5.7.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4
and §6; Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.1.9.
Catalogue: ht-def-cellular-decomposition. -/
noncomputable def HomotopicalAlgebra.AttachCells.mapConstPUnit {C : Type u} [Category.{v} C]
    {α : Type*} {A B : α → C} {g : (a : α) → A a ⟶ B a} {X₁ X₂ : C} {f : X₁ ⟶ X₂}
    (c : AttachCells.{w} g f) :
    AttachCells.{w} (fun a => (Functor.const (Discrete PUnit.{1})).map (g a))
      ((Functor.const (Discrete PUnit.{1})).map f) where
  ι := c.ι
  π := c.π
  cofan₁ := Cofan.mk _ fun i => (Functor.const (Discrete PUnit.{1})).map (c.cofan₁.inj i)
  cofan₂ := Cofan.mk _ fun i => (Functor.const (Discrete PUnit.{1})).map (c.cofan₂.inj i)
  isColimit₁ := isColimitCofanMkObjOfIsColimit (Functor.const (Discrete PUnit.{1})) _ _
    (IsColimit.ofIsoColimit c.isColimit₁ (Cofan.ext (Iso.refl _) fun _ => by simp))
  isColimit₂ := isColimitCofanMkObjOfIsColimit (Functor.const (Discrete PUnit.{1})) _ _
    (IsColimit.ofIsoColimit c.isColimit₂ (Cofan.ext (Iso.refl _) fun _ => by simp))
  m := (Functor.const (Discrete PUnit.{1})).map c.m
  hm i := by
    show (Functor.const (Discrete PUnit.{1})).map (c.cofan₁.inj i) ≫
        (Functor.const (Discrete PUnit.{1})).map c.m =
      (Functor.const (Discrete PUnit.{1})).map (g (c.π i)) ≫
        (Functor.const (Discrete PUnit.{1})).map (c.cofan₂.inj i)
    rw [← Functor.map_comp, ← Functor.map_comp, c.hm]
  g₁ := (Functor.const (Discrete PUnit.{1})).map c.g₁
  g₂ := (Functor.const (Discrete PUnit.{1})).map c.g₂
  isPushout := Functor.map_isPushout (Functor.const (Discrete PUnit.{1})) c.isPushout

/-- A relative cell complex indexed by `ℕ` is carried along the constant-diagram functor
`M ⥤ M^{*}` over the terminal category (plumbing for
`nonempty_sSetCellularDecomposition_const_of_mono`).
Original citation: Riehl, Categorical Homotopy Theory, Example 12.5.7.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4
and §6; Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.1.9.
Catalogue: ht-def-cellular-decomposition. -/
noncomputable def HomotopicalAlgebra.RelativeCellComplex.mapConstPUnit {C : Type u}
    [Category.{v} C] {α : ℕ → Type*} {A B : (j : ℕ) → α j → C}
    {basicCell : (j : ℕ) → (i : α j) → A j i ⟶ B j i} {X Y : C} {f : X ⟶ Y}
    (c : RelativeCellComplex.{w} basicCell f) :
    RelativeCellComplex.{w} (fun j i => (Functor.const (Discrete PUnit.{1})).map (basicCell j i))
      ((Functor.const (Discrete PUnit.{1})).map f) where
  F := c.F ⋙ Functor.const (Discrete PUnit.{1})
  isoBot := (Functor.const (Discrete PUnit.{1})).mapIso c.isoBot
  incl :=
    { app := fun j => (Functor.const (Discrete PUnit.{1})).map (c.incl.app j)
      naturality := fun j j' φ => by
        rw [Functor.comp_map, ← Functor.map_comp, c.incl.naturality φ]
        simp }
  isColimit := IsColimit.ofIsoColimit (isColimitOfPreserves (Functor.const (Discrete PUnit.{1}))
    c.isColimit) (Cocone.ext (Iso.refl _) fun _ => by simp)
  fac := by
    show (Functor.const (Discrete PUnit.{1})).map c.isoBot.inv ≫
      (Functor.const (Discrete PUnit.{1})).map (c.incl.app ⊥) = _
    rw [← Functor.map_comp, c.fac]
  attachCells j hj := AttachCells.mapConstPUnit (c.attachCells j hj)

/-- Over the terminal category, the constant diagram at `X` is the copower `D(*, -) · X` of the
representable: the summand of `𝟙 *` is the whole coproduct.
Original citation: Riehl, Categorical Homotopy Theory, Example 12.5.7.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4
and §6; Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.1.9.
Catalogue: ht-def-cellular-decomposition. -/
noncomputable def HomotopicalAlgebra.constIsoCopowerDiagramPUnit {C : Type u} [Category.{v} C]
    [HasCoproducts.{0} C] (X : C) :
    (Functor.const (Discrete PUnit.{1})).obj X ≅
      copowerDiagram (coyoneda.obj (op (⟨PUnit.unit⟩ : Discrete PUnit.{1}))) X :=
  Discrete.natIso fun _ =>
    { hom := Sigma.ι (fun _ : (⟨PUnit.unit⟩ : Discrete PUnit.{1}) ⟶ ⟨PUnit.unit⟩ => X) (𝟙 _)
      inv := Sigma.desc fun _ => 𝟙 X
      hom_inv_id := Sigma.ι_desc _ _
      inv_hom_id := Sigma.hom_ext _ _ fun f => by
        have hf : f = 𝟙 _ := rfl
        subst hf
        simp }

/-- Over the terminal category, the constant diagram of a map `g i` is, as an arrow, the projective
cell `D(*, -) · g i` (plumbing for `nonempty_sSetCellularDecomposition_const_of_mono`).
Original citation: Riehl, Categorical Homotopy Theory, Example 12.5.7.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4
and §6; Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.1.9.
Catalogue: ht-def-cellular-decomposition. -/
noncomputable def HomotopicalAlgebra.constArrowIsoProjectiveCellPUnit {C : Type u}
    [Category.{v} C] [HasCoproducts.{0} C] {ι : Type*} {A B : ι → C} (g : (i : ι) → A i ⟶ B i)
    (i : ι) :
    Arrow.mk ((Functor.const (Discrete PUnit.{1})).map (g i)) ≅
      Arrow.mk (projectiveCell (D := Discrete PUnit.{1}) g (⟨PUnit.unit⟩, i)) :=
  Arrow.isoMk (constIsoCopowerDiagramPUnit (A i)) (constIsoCopowerDiagramPUnit (B i)) (by
    ext ⟨⟨⟩⟩
    exact ι_projectiveCell_app g _ _ i (𝟙 _))

/-- Riehl's canonical cellular decomposition of a monomorphism `i : A ⟶ B` of simplicial sets
(Example 12.5.7), `A = A₋₁ → A₀ → A₁ → ⋯ → B`, `Aₙ` containing `A` and every `n`-simplex of `B`:
over the terminal category `D = *` (where `D(*, -) · g = g`) it is a cellular decomposition of
`i` indexed by `ℕ`, built from Mathlib's skeletal cell structure
`SSet.relativeCellComplexOfMono`.
Original citation: Riehl, Categorical Homotopy Theory, Example 12.5.7.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4
and §6; Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.1.9.
Catalogue: ht-def-cellular-decomposition. -/
theorem HomotopicalAlgebra.nonempty_sSetCellularDecomposition_const_of_mono :
    ∀ {A B : SSet.{0}} (i : A ⟶ B) [Mono i], Nonempty (HomotopicalAlgebra.SSetCellularDecomposition
      (D := Discrete PUnit.{1}) ℕ ((Functor.const (Discrete PUnit.{1})).map i)) := by
  intro A B i _
  let c := RelativeCellComplex.mapConstPUnit (SSet.relativeCellComplexOfMono i)
  exact ⟨{ toTransfiniteCompositionOfShape := c.toTransfiniteCompositionOfShape
           attachCells := fun j hj => (c.attachCells j hj).reindexCellTypes
            (projectiveCell (D := Discrete PUnit.{1}) (fun n : ℕ ↦ (SSet.boundary.{0} n).ι))
            (fun _ => ((⟨PUnit.unit⟩ : Discrete PUnit.{1}), j))
            (fun _ => constArrowIsoProjectiveCellPUnit (fun n : ℕ ↦ (SSet.boundary.{0} n).ι) j) }⟩

/-- The canonical cellular decomposition of the monomorphism `∂Δ² ↪ Δ²` (Riehl's example, at
a monomorphism whose target has a simplex outside its source): over the terminal category it is a
cellular decomposition indexed by `ℕ`, attaching the one nondegenerate `2`-simplex of `Δ²`.
Original citation: Riehl, Categorical Homotopy Theory, Example 12.5.7.
See more: Riehl–Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 5.4
and §6; Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.1.9.
Catalogue: ht-def-cellular-decomposition. -/
theorem HomotopicalAlgebra.nonempty_sSetCellularDecomposition_const_boundary_two :
    Nonempty (HomotopicalAlgebra.SSetCellularDecomposition (D := Discrete PUnit.{1}) ℕ
      ((Functor.const (Discrete PUnit.{1})).map (SSet.boundary.{0} 2).ι)) :=
  nonempty_sSetCellularDecomposition_const_of_mono _

end MonoDecomposition

section WiderRows

/-- The one map `Bool ⟶ Unit` of `Type`, indexed by `Unit`. It is a cell that is not injective,
so it is not one of Riehl's boundary inclusions `∂Δⁿ ↪ Δⁿ`. This is an example for the wider definition
`ProjectiveCellularDecomposition`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1.
Catalogue: ht-def-cellular-decomposition. -/
def HomotopicalAlgebra.boolToUnitCell : (_ : Unit) → ((Bool : Type) ⟶ (Unit : Type)) :=
  fun _ => TypeCat.ofHom fun _ => ()

/-- A cellular decomposition of diagrams `Fin 2 ⥤ Type` with respect to the cell `Bool ⟶ Unit`.
It decomposes the projective cell `D(0, -) · (Bool ⟶ Unit)` by attaching that one cell. It lies
outside Riehl's class: the ambient category is `Type`, not `sSet`, and the cell is not a boundary
inclusion.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1.
Catalogue: ht-def-cellular-decomposition. -/
noncomputable def HomotopicalAlgebra.boolCellDecomposition :
    ProjectiveCellularDecomposition (Fin 2) HomotopicalAlgebra.boolToUnitCell
      (projectiveCell (D := Fin 2) HomotopicalAlgebra.boolToUnitCell ((0 : Fin 2), ())) :=
  ProjectiveCellularDecomposition.ofProjectiveCell _ _

/-- The witness `boolCellDecomposition` is outside Riehl's class. Its first inclusion
`F(⊥) ⟶ Y` is not injective at the object `0`: the points `(𝟙 0, true)` and `(𝟙 0, false)` both
go to `(𝟙 0, ())`. A decomposition in `sSet` that attaches boundary inclusions `∂Δⁿ ↪ Δⁿ` has
monomorphisms as all its inclusions, so it cannot do this.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1.
Catalogue: ht-def-cellular-decomposition. -/
theorem HomotopicalAlgebra.not_injective_boolCellDecomposition_incl_bot :
    ¬ Function.Injective
      (NatTrans.app (HomotopicalAlgebra.boolCellDecomposition.incl.app ⊥) (0 : Fin 2)) := by
  intro h
  let c := HomotopicalAlgebra.boolCellDecomposition
  have hfac : ∀ x, NatTrans.app (c.incl.app ⊥) (0 : Fin 2) (c.isoBot.inv.app (0 : Fin 2) x) =
      (projectiveCell (D := Fin 2) HomotopicalAlgebra.boolToUnitCell ((0 : Fin 2), ())).app 0 x :=
    fun x => ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app t (0 : Fin 2)) c.fac) x
  have hback : ∀ y, c.isoBot.hom.app (0 : Fin 2) (c.isoBot.inv.app (0 : Fin 2) y) = y := fun y =>
    ConcreteCategory.congr_hom (c.isoBot.inv_hom_id_app (0 : Fin 2)) y
  have hinj : Function.Injective (c.isoBot.inv.app (0 : Fin 2)) := fun a b hab =>
    (hback a).symm.trans ((congrArg (c.isoBot.hom.app (0 : Fin 2)) hab).trans (hback b))
  have hcell := (projectiveCell_app_ι_types HomotopicalAlgebra.boolToUnitCell (0 : Fin 2) 0 ()
      (𝟙 0) true).trans (projectiveCell_app_ι_types HomotopicalAlgebra.boolToUnitCell (0 : Fin 2)
        0 () (𝟙 0) false).symm
  have hx := h ((hfac _).trans (hcell.trans (hfac _).symm))
  have key : ∀ b : Bool, (Types.coproductIso (fun _ : (0 : Fin 2) ⟶ 0 => Bool)).hom
      (Sigma.ι (fun _ : (0 : Fin 2) ⟶ 0 => Bool) (𝟙 0) b) = ⟨𝟙 0, b⟩ := fun b =>
    ConcreteCategory.congr_hom
      (Types.coproductIso_ι_comp_hom (fun _ : (0 : Fin 2) ⟶ 0 => Bool) (𝟙 0)) b
  have hcontra := (key true).symm.trans
    ((congrArg (Types.coproductIso (fun _ : (0 : Fin 2) ⟶ 0 => Bool)).hom (hinj hx)).trans
      (key false))
  simp at hcontra

/-- The category `Discrete Bool`, with its arrows (identities only) as weak equivalences. It has
no initial object, so it is not a model category. This is an example for the general form of
`DiagramHomotopyCategory`. It is a local instance of this section alone.
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
local instance HomotopicalAlgebra.discreteBoolWeakEquivalences :
    CategoryWithWeakEquivalences (Discrete Bool) :=
  ⟨⊤⟩

/-- The object `Q(const true)` of `Ho(M^I)`, for `I = Fin 2` (the arrow `0 → 1`, the shape of
Dugger's own example) and `M = Discrete Bool`. Here `M` is a category with weak equivalences but
not a model category.
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
noncomputable def HomotopicalAlgebra.discreteBoolHoTrue :
    DiagramHomotopyCategory (Fin 2) (Discrete Bool) :=
  (DiagramHomotopyCategory.Q (Fin 2) (Discrete Bool)).obj ((Functor.const (Fin 2)).obj ⟨true⟩)

/-- The witness `discreteBoolHoTrue` lies over an `M` outside Dugger's class. No object of
`Ho(M^{Fin 2})` maps both to it and to `Q(const false)`. If `M` were a model category, it would
have an initial object `∅`, and `Q(const ∅)` would map to both. The proof evaluates at `0`, which
descends to a functor `Ho(M^{Fin 2}) ⥤ Discrete Bool`.
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
theorem HomotopicalAlgebra.DiagramHomotopyCategory.not_exists_span_discreteBoolHoTrue :
    ¬ ∃ X : DiagramHomotopyCategory (Fin 2) (Discrete Bool),
      Nonempty (X ⟶ HomotopicalAlgebra.discreteBoolHoTrue) ∧
        Nonempty (X ⟶ (DiagramHomotopyCategory.Q (Fin 2) (Discrete Bool)).obj
          ((Functor.const (Fin 2)).obj ⟨false⟩)) := by
  rintro ⟨X, ⟨a⟩, ⟨b⟩⟩
  have hL : ((weakEquivalences (Discrete Bool)).functorCategory (Fin 2)).IsInvertedBy
      ((evaluation (Fin 2) (Discrete Bool)).obj 0) := fun _ _ _ _ => inferInstance
  let L := Localization.Construction.lift _ hL
  have ha : (L.obj X).as = true := Discrete.eq_of_hom (L.map a)
  have hb : (L.obj X).as = false := Discrete.eq_of_hom (L.map b)
  exact absurd (ha.symm.trans hb) (by decide)

end WiderRows

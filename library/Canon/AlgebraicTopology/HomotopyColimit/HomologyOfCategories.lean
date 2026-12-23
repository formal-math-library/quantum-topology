import Canon.Topology.Homotopy.HomotopyGroup
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.EilenbergSteenrod
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Functor.Currying

universe u v w

open CategoryTheory Limits Opposite

namespace CategoryTheory.Functor

variable {I : Type u} [SmallCategory I] {C : Type w} [Category.{v} C]

/-- The simplicial object `[n] ↦ ∐_{i₀ ← i₁ ← ⋯ ← iₙ} B(i₀, iₙ)` of a functor
`B : Iᵒᵖ × I ⥤ C`, chains being `n`-simplices of the nerve of `Iᵒᵖ`; a simplicial operator
`θ` sends the summand of a chain `σ` to that of `σ ∘ θ` through `B(σ₀ → σ_{θ0}, σ_n → σ_{θm})`.
With `B(i, k) = D k` it is Dugger's simplicial replacement of `D`; with `B(i, k) = F_i(D k)` the
bar resolution.
See more: Dugger, *A primer on homotopy colimits*, §17.1, unnumbered.
Catalogue: ht-def-homology-of-a-small-category. -/
noncomputable def simplicialCoendReplacement [HasCoproducts.{u} C] (B : Iᵒᵖ × I ⥤ C) :
    SimplicialObject C where
  obj n := ∐ fun σ : ComposableArrows Iᵒᵖ n.unop.len =>
    B.obj (σ.obj 0, (σ.obj (Fin.last _)).unop)
  map {n m} θ := Sigma.map' (fun σ => θ.unop.toOrderHom.monotone.functor ⋙ σ) fun σ =>
    B.map (Prod.mkHom (σ.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))
      (σ.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last _))))).unop)
  map_id n := by
    refine Sigma.hom_ext _ _ fun σ => ?_
    simp only [Sigma.ι_comp_map', Category.comp_id]
    refine (congrArg (· ≫ _) ((congrArg B.map (Prod.hom_ext ?_ ?_)).trans (B.map_id _))).trans
      (Category.id_comp _)
    · exact (congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_id _)
    · exact congrArg Quiver.Hom.unop ((congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_id _))
  map_comp θ₁ θ₂ := by
    refine Sigma.hom_ext _ _ fun σ => ?_
    simp only [Sigma.ι_comp_map', Sigma.ι_comp_map'_assoc]
    rw [← Category.assoc, ← B.map_comp]
    refine congrArg (fun f => B.map f ≫ _) (Prod.hom_ext ?_ ?_)
    · simp only [prod_comp_fst, Functor.comp_map, ← Functor.map_comp]
      all_goals rfl
    · simp only [prod_comp_snd, Functor.comp_map]
      exact congrArg Quiver.Hom.unop ((congrArg σ.map (Subsingleton.elim _ _)).trans
        (σ.map_comp _ _))

/-- The simplicial replacement of a diagram `D : I ⥤ C` in a category with coproducts:
`[n] ↦ ∐_{i₀ ← i₁ ← ⋯ ← iₙ} D(iₙ)`, the face `d_k` omitting `i_k` (for `k = n` through
`D(iₙ → iₙ₋₁)`).
See more: Dugger, *A primer on homotopy colimits*, §17.1, unnumbered.
Catalogue: ht-def-homology-of-a-small-category. -/
noncomputable abbrev simplicialReplacement [HasCoproducts.{u} C] (D : I ⥤ C) :
    SimplicialObject C :=
  simplicialCoendReplacement (Prod.snd Iᵒᵖ I ⋙ D)

/-- The cosimplicial replacement of `D : I ⥤ C` in a category with products:
`[n] ↦ ∏_{i₀ → i₁ → ⋯ → iₙ} D(iₙ)`; a cosimplicial operator `θ : [m] → [n]` has `σ`-component
the projection to `σ ∘ θ` followed by `D(i_{θm} → iₙ)`.
See more: Dugger, *A primer on homotopy colimits*, §17.1, unnumbered.
Catalogue: ht-def-cohomology-of-a-small-category. -/
noncomputable def cosimplicialReplacement [HasProducts.{u} C] (D : I ⥤ C) :
    CosimplicialObject C where
  obj n := ∏ᶜ fun σ : ComposableArrows I n.len => D.obj (σ.obj (Fin.last _))
  map {m n} θ := Pi.map' (fun σ => θ.toOrderHom.monotone.functor ⋙ σ) fun σ =>
    D.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last _)))))
  map_id n := by
    refine Pi.hom_ext _ _ fun σ => ?_
    simp only [Pi.map'_comp_π, Category.id_comp]
    refine (congrArg (_ ≫ ·) ((congrArg D.map ?_).trans (D.map_id _))).trans (Category.comp_id _)
    exact (congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_id _)
  map_comp θ₁ θ₂ := by
    refine Pi.hom_ext _ _ fun σ => ?_
    simp only [Category.assoc, Pi.map'_comp_π, Pi.map'_comp_π_assoc]
    rw [← D.map_comp]
    simp only [Functor.comp_map, ← Functor.map_comp]
    all_goals rfl

variable {A : Type w} [Category.{v} A]

/-- The free diagrams `F_i(a) = ∐_{I(i, -)} a` as a functor of `i ∈ Iᵒᵖ` and `a ∈ A`: the left
adjoint of evaluation at `i` (objectwise Mathlib's `evaluationLeftAdjoint A i`), a morphism
`i ⟶ j` inducing `F_j(a) ⟶ F_i(a)` by precomposition.
See more: Dugger, *A primer on homotopy colimits*, §17.5, unnumbered.
Catalogue: ht-con-bar-resolution-of-a-diagram-by-free-diagrams-computing-h-i-d. -/
noncomputable def freeDiagrams [HasCoproducts.{u} A] : Iᵒᵖ ⥤ A ⥤ I ⥤ A :=
  coyoneda ⋙ whiskeringLeft I (Type u) A ⋙ (whiskeringLeft A (Type u ⥤ A) (I ⥤ A)).obj sigmaConst

/-- The augmentation `∐_{i₀} F_{i₀}(D i₀) ⟶ D` of the bar resolution, on the summand of `i`
the counit `F_i(D i) ⟶ D` sending the copy of `D i` indexed by `h : i ⟶ t` along `D h`.
See more: Dugger, *A primer on homotopy colimits*, §17.5, unnumbered.
Catalogue: ht-con-bar-resolution-of-a-diagram-by-free-diagrams-computing-h-i-d. -/
noncomputable def barAugmentation [HasCoproducts.{u} A] (D : I ⥤ A) :
    (simplicialCoendReplacement
      (uncurry.obj (freeDiagrams ⋙ (whiskeringLeft I A (I ⥤ A)).obj D))).obj
        (op (SimplexCategory.mk 0)) ⟶ D :=
  Sigma.desc fun σ =>
    { app := fun t => Sigma.desc fun h => D.map h
      naturality := fun t t' g => Sigma.hom_ext _ _ fun h => by
        simp only [Nat.reduceAdd, Fin.isValue, Fin.reduceLast, flip_obj_obj, yoneda_obj_obj,
          freeDiagrams, uncurry_obj_obj, comp_obj, whiskeringLeft_obj_obj, sigmaConst_obj_obj,
          comp_map, flip_obj_map, yoneda_map_app, sigmaConst_obj_map, TypeCat.hom_ofHom,
          TypeCat.Fun.coe_mk, Sigma.ι_comp_map'_assoc, colimit.ι_desc, Cofan.mk_pt,
          Cofan.mk_ι_app, map_comp, Category.id_comp, colimit.ι_desc_assoc,
          Discrete.functor_obj_eq_as] }

/-- The bar resolution of `D : I ⥤ A` by free diagrams: the augmented simplicial object
`D ← ∐_{i₀} F_{i₀}(D i₀) ⇇ ∐_{i₀ ← i₁} F_{i₀}(D i₁) ⋯`, level `n` being
`∐_{i₀ ← ⋯ ← iₙ} F_{i₀}(D iₙ)`, augmented by `barAugmentation`.
See more: Dugger, *A primer on homotopy colimits*, §17.5, unnumbered.
Catalogue: ht-con-bar-resolution-of-a-diagram-by-free-diagrams-computing-h-i-d. -/
noncomputable def barResolution [HasCoproducts.{u} A] (D : I ⥤ A) :
    SimplicialObject.Augmented (I ⥤ A) :=
  (simplicialCoendReplacement
      (uncurry.obj (freeDiagrams ⋙ (whiskeringLeft I A (I ⥤ A)).obj D))).augment D
    (barAugmentation D)
    (fun n g₁ g₂ => by
      refine Sigma.hom_ext _ _ fun σ => ?_
      dsimp only [simplicialCoendReplacement, barAugmentation]
      simp only [Sigma.ι_comp_map'_assoc, Sigma.ι_desc]
      ext t
      refine Sigma.hom_ext _ _ fun h => ?_
      simp only [flip_obj_obj, yoneda_obj_obj, freeDiagrams, uncurry_obj_obj, comp_obj,
        whiskeringLeft_obj_obj, Nat.reduceAdd, Quiver.Hom.unop_op, Fin.isValue,
        Monotone.functor_obj, Fin.reduceLast, homOfLE_leOfHom, uncurry_obj_map, comp_map,
        whiskeringLeft_obj_map, whiskerLeft_twice, NatTrans.comp_app, associator_inv_app,
        whiskerLeft_app, associator_hom_app, Category.comp_id, Category.id_comp,
        Category.assoc, sigmaConst_obj_obj, whiskeringLeft_map_app_app, flip_map_app,
        yoneda_obj_map, sigmaConst_obj_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
        sigmaConst_map_app, Sigma.ι_comp_map'_assoc, Sigma.ι_map_assoc, colimit.ι_desc,
        Cofan.mk_pt, Cofan.mk_ι_app, ← map_comp]
      simp only [← Category.assoc, ← unop_comp, ← Functor.map_comp]
      all_goals exact congrArg (fun f => D.map ((σ.map f).unop ≫ h)) (Subsingleton.elim _ _))

variable [Abelian A]

/-- The homology `H_p(I; D)` of a small category `I` with coefficients in `D : I ⥤ A`: the `p`-th
homology of the alternating face map complex of the simplicial replacement of `D`.
See more: Dugger, *A primer on homotopy colimits*, §17.1, unnumbered.
Catalogue: ht-def-homology-of-a-small-category. -/
noncomputable def categoryHomology [HasCoproducts.{u} A] (D : I ⥤ A) (p : ℕ) : A :=
  ((AlgebraicTopology.alternatingFaceMapComplex A).obj D.simplicialReplacement).homology p

/-- The cohomology `H^p(I; D)` of a small category `I` with coefficients in `D : I ⥤ A`: the
`p`-th cohomology of the alternating coface map complex of the cosimplicial replacement of `D`.
See more: Dugger, *A primer on homotopy colimits*, §17.1, unnumbered.
Catalogue: ht-def-cohomology-of-a-small-category. -/
noncomputable def categoryCohomology [HasProducts.{u} A] (D : I ⥤ A) (p : ℕ) : A :=
  ((AlgebraicTopology.alternatingCofaceMapComplex A).obj D.cosimplicialReplacement).homology p

/-- `colim^p D` for the higher colimit `H_p(I; D)`.
See more: Dugger, *A primer on homotopy colimits*, §17.1, unnumbered.
Catalogue: ht-not-notation-lim-p-colim-p-for-higher-co-homology-of-a-category. -/
scoped notation "colim^" p:max D:max => categoryHomology D p

/-- `lim^p D` for the higher limit `H^p(I; D)`.
See more: Dugger, *A primer on homotopy colimits*, §17.1, unnumbered.
Catalogue: ht-not-notation-lim-p-colim-p-for-higher-co-homology-of-a-category. -/
scoped notation "lim^" p:max D:max => categoryCohomology D p

/-- The `I`-diagram `E_q(D) : i ↦ E_q(D i)` of a diagram of spaces `D` and an
Eilenberg–Steenrod homology (pre)theory `h`, the coefficients of the Bousfield–Kan spectral
sequence for `E_*(hocolim D)`.
See more: Dugger, *A primer on homotopy colimits*, §18.2, unnumbered.
Catalogue: ht-con-diagrams-of-homology-cohomology-groups-attached-to-a-diagram. -/
abbrev homologyDiagram {E : Type*} [Category* E] [HasZeroMorphisms E] {ι : Type*}
    {c : ComplexShape ι} (D : I ⥤ TopCat.{w}) (h : TopPair.HomologyPretheory.{w} E c) (q : ι) :
    I ⥤ E :=
  D ⋙ h.H q

/-- The `Iᵒᵖ`-diagram `i ↦ F(D i)`, that is `D.op ⋙ F`, of a diagram of spaces `D`. The type
accepts an arbitrary functor `F : TopCatᵒᵖ ⥤ E` (constant ones included), with no
cohomology-theory hypothesis and no degree `q`, unlike `homologyDiagram`, which takes a
`HomologyPretheory`. It is intended for `F` the degree-`q` functor `E^q` of a cohomology
theory, when it gives `E^q(D) : i ↦ E^q(D i)`.
See more: Dugger, *A primer on homotopy colimits*, §18.2, unnumbered.
Catalogue: ht-con-diagrams-of-homology-cohomology-groups-attached-to-a-diagram. -/
abbrev cohomologyDiagram {E : Type*} [Category* E] (D : I ⥤ TopCat.{w})
    (F : TopCat.{w}ᵒᵖ ⥤ E) : Iᵒᵖ ⥤ E :=
  D.op ⋙ F

end CategoryTheory.Functor

/-- The cohomology `H^p(π_q X)` of a cosimplicial based space `X` (`q = n + 2`): the `p`-th
cohomology of the alternating coface complex of the cosimplicial abelian group `π_q(X^•, *)`.
See more: Dugger, *A primer on homotopy colimits*, §18.10, unnumbered.
Catalogue: ht-con-cohomology-groups-h-p-q-x-of-a-cosimplicial-pointed-space. -/
noncomputable def CategoryTheory.CosimplicialObject.homotopyCohomology {n : ℕ}
    (π : PointedTopCat.HomotopyGroupFunctor.{u} n) (X : CosimplicialObject PointedTopCat.{u})
    (p : ℕ) : AddCommGrpCat.{u} :=
  ((AlgebraicTopology.alternatingCofaceMapComplex _).obj
    (((CosimplicialObject.whiskering _ _).obj π.functor).obj X)).homology p

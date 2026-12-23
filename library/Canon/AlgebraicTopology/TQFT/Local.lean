import Canon.Geometry.Manifold.Bordism.Local.Axioms

open CategoryTheory Limits Opposite MonoidalCategory Simplicial SmoothMultisimplicialPresheaf

noncomputable section

namespace CategoryTheory

namespace SmoothMultisimplicialPresheaf

variable {d : ℕ}
  (R : GlobularFibrantReplacement CartesianSpace.goodOpenCover d)

/-- `Y ↦ Fun⊗(Y, C)`, the globular functor object as a functor, contravariant in `Y`.
See more: Grady–Pavlov, Extended field theories are local, Definition 7.2.2.
Catalogue: qt-def-functorial-field-theory. -/
def globularFunctorObjectFunctor (C : SmoothMultisimplicialPresheaf (Fin d)) :
    (SmoothMultisimplicialPresheaf (Fin d))ᵒᵖ ⥤ SmoothMultisimplicialPresheaf (Fin d) :=
  (R.obj ⋙ thetaPushforward).op ⋙ SmoothGammaPresheaf.internalHom (Theta d)ᵒᵖ ⋙
    (evaluation _ _).obj (thetaPushforward.obj (R.obj.obj C)) ⋙
      (Functor.whiskeringLeft _ _ _).obj thetaComparison

end SmoothMultisimplicialPresheaf

namespace SimplicialPresheaf

variable {J : Type} [SmallCategory J] (X Y : J ⥤ SSet.{0})

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

/-- An `n`-simplex `σ` of `Map(X, Y)` on `n`-simplices at `j`: `X(j)_n → Y(j)_n`, `x ↦ σ(x, ι_n)`.
See more: Grady–Pavlov, Extended field theories are local, §7.3, unnumbered, prose.
Catalogue: qt-con-comparison-map-from-mapping-spaces-of-sheaves-to-mapping-spa. -/
def mappingSpaceEval {n : SimplexCategoryᵒᵖ} (σ : (mappingSpace X Y).obj n) (j : J) :
    (X.obj j).obj n ⟶ (Y.obj j).obj n :=
  ((Enriched.FunctorCategory.enrichedHomπ SSet.{0} X Y j).app n σ).app n (𝟙 _)

/-- Evaluation is natural in the simplicial degree.
See more: Grady–Pavlov, Extended field theories are local, §7.3, unnumbered, prose.
Catalogue: qt-con-comparison-map-from-mapping-spaces-of-sheaves-to-mapping-spa. -/
theorem mappingSpaceEval_map {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n')
    (σ : (mappingSpace X Y).obj n) (j : J) :
    (X.obj j).map θ ≫ mappingSpaceEval X Y ((mappingSpace X Y).map θ σ) j =
      mappingSpaceEval X Y σ j ≫ (Y.obj j).map θ := by
  have h := ConcreteCategory.congr_hom
    ((Enriched.FunctorCategory.enrichedHomπ SSet.{0} X Y j).naturality θ) σ
  have h2 := ((Enriched.FunctorCategory.enrichedHomπ SSet.{0} X Y j).app n σ).naturality θ (𝟙 _)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  unfold mappingSpaceEval
  erw [h]
  refine Eq.trans ?_ h2
  congr 1

/-- Evaluation is natural in the index `j` (the end condition).
See more: Grady–Pavlov, Extended field theories are local, §7.3, unnumbered, prose.
Catalogue: qt-con-comparison-map-from-mapping-spaces-of-sheaves-to-mapping-spa. -/
theorem mappingSpaceEval_naturality {n : SimplexCategoryᵒᵖ} (σ : (mappingSpace X Y).obj n)
    {j j' : J} (f : j ⟶ j') :
    (X.map f).app n ≫ mappingSpaceEval X Y σ j' = mappingSpaceEval X Y σ j ≫ (Y.map f).app n := by
  have h := Functor.HomObj.congr_app (ConcreteCategory.congr_hom (congrArg
    (fun g => NatTrans.app g n) (Enriched.FunctorCategory.enrichedHom_condition SSet.{0} X Y f)) σ)
      n (𝟙 _)
  unfold mappingSpaceEval
  exact h.symm

/-- Postcomposition `Map(X, Y) ⟶ Map(X, Y')` with `h` is `h(j) ∘ −` at every `j`.
See more: Grady–Pavlov, Extended field theories are local, §7.3, unnumbered, prose.
Catalogue: qt-con-comparison-map-from-mapping-spaces-of-sheaves-to-mapping-spa. -/
theorem postcomp_π {Y' : J ⥤ SSet.{0}} (h : Y ⟶ Y') (j : J) :
    ((eHomFunctor SSet.{0} (J ⥤ SSet.{0})).obj (op X)).map h ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} X Y' j =
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} X Y j ≫
        eHomWhiskerLeft SSet.{0} (X.obj j) (h.app j) := by
  change ((ρ_ _).inv ≫ _ ◁ Enriched.FunctorCategory.homEquiv SSet.{0} h ≫
    Enriched.FunctorCategory.enrichedComp SSet.{0} X Y Y') ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{0} X Y' j = _
  rw [Category.assoc, Category.assoc]
  erw [Enriched.FunctorCategory.enrichedComp_π]
  erw [MonoidalCategory.whiskerLeft_comp_tensorHom_assoc]
  erw [Enriched.FunctorCategory.homEquiv_apply_π]
  erw [MonoidalCategory.tensorHom_def_assoc, rightUnitor_inv_naturality_assoc]
  rfl

/-- Evaluation of a postcomposite: `(h ∘ σ)(j) = h(j) ∘ σ(j)`.
See more: Grady–Pavlov, Extended field theories are local, §7.3, unnumbered, prose.
Catalogue: qt-con-comparison-map-from-mapping-spaces-of-sheaves-to-mapping-spa. -/
theorem mappingSpaceEval_postcomp {n : SimplexCategoryᵒᵖ} (σ : (mappingSpace X Y).obj n)
    {Y' : J ⥤ SSet.{0}} (h : Y ⟶ Y') (j : J) :
    mappingSpaceEval X Y' (((eHomFunctor SSet.{0} (J ⥤ SSet.{0})).obj (op X)).map h |>.app n σ) j =
      mappingSpaceEval X Y σ j ≫ (h.app j).app n := by
  have h3 := Functor.HomObj.congr_app
    (ConcreteCategory.congr_hom (congrArg (fun g => NatTrans.app g n) (postcomp_π X Y h j)) σ)
      n (𝟙 _)
  exact h3

end SimplicialPresheaf

namespace GammaObject

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

/-- `B∫` on `PSh_Δ(Cart × Γ)` by the formula `B∫X = hocolim_{[n] ∈ Δᵒᵖ} X(Δ^n)`, levelwise in
`Γ`, the homotopy colimit modelled by the diagonal `[n] ↦ X(Δ^n)_n`.
See more: Grady–Pavlov, Extended field theories are local, Definition 7.2.6.
Catalogue: qt-def-classifying-space-of-field-theories. -/
def shape : (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) ⥤ FinPointed ⥤ SSet.{0} :=
  Functor.curry ⋙ flipFunctor _ _ _ ⋙ (Functor.whiskeringRight _ _ _).obj SmoothSSet.singular.{0}

/-- `W ↦ (⟨k⟩ ↦ W(− ∧ ⟨k⟩))`, the smash shift of a Γ-object.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.2.3, p. 9.
Catalogue: qt-con-multiplication-map-on-the-classifying-gamma-space-from-the-n. -/
def smashShift (C : Type*) [Category C] : (FinPointed ⥤ C) ⥤ FinPointed ⥤ FinPointed ⥤ C :=
  (Functor.whiskeringLeft _ _ _).obj (Prod.swap _ _ ⋙ FinPointed.smash) ⋙ Functor.curry

/-- `Y ↦ (⟨k⟩ ↦ Y(−, − ∧ ⟨k⟩))`, the smash shift of a presheaf on `Cart × Γ`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 2.2.3, p. 9.
Catalogue: qt-con-comparison-map-from-mapping-spaces-of-sheaves-to-mapping-spa. -/
def cartSmashShift (C : Type*) [Category C] :
    (CartesianSpaceᵒᵖ × FinPointed ⥤ C) ⥤ FinPointed ⥤ CartesianSpaceᵒᵖ × FinPointed ⥤ C :=
  (Functor.whiskeringLeft _ _ _).obj (Functor.prod' (Prod.snd _ _ ⋙ Prod.fst _ _)
    (Functor.prod' (Prod.snd _ _ ⋙ Prod.snd _ _) (Prod.fst _ _) ⋙ FinPointed.smash)) ⋙
      Functor.curry

/-- The internal-hom Γ-space `⟨k⟩ ↦ Map(A, W(− ∧ ⟨k⟩))`, functorial in `W`.
See more: Grady–Pavlov, Extended field theories are local, §7.3, unnumbered, prose.
Catalogue: qt-con-multiplication-map-on-the-classifying-gamma-space-from-the-n. -/
def internalHom (A : FinPointed ⥤ SSet.{0}) : (FinPointed ⥤ SSet.{0}) ⥤ FinPointed ⥤ SSet.{0} :=
  smashShift SSet.{0} ⋙
    (Functor.whiskeringRight _ _ _).obj ((eHomFunctor SSet.{0} (FinPointed ⥤ SSet.{0})).obj (op A))

/-- The internal-hom Γ-space `Hom(X, Y)(ℝ⁰) : ⟨k⟩ ↦ Map(X, Y(−, − ∧ ⟨k⟩))`, functorial in `Y`.
See more: Grady–Pavlov, Extended field theories are local, §7.3, unnumbered, prose.
Catalogue: qt-con-comparison-map-from-mapping-spaces-of-sheaves-to-mapping-spa. -/
def cartInternalHom (X : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) :
    (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) ⥤ FinPointed ⥤ SSet.{0} :=
  cartSmashShift SSet.{0} ⋙ (Functor.whiskeringRight _ _ _).obj
    ((eHomFunctor SSet.{0} (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0})).obj (op X))

variable (X Y : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0})

/-- The component of `Map(X, Y) → Map(B∫X, B∫Y)` at `⟨k⟩`: on `n`-simplices, `σ` acts on
`X(Δ^n, ⟨k⟩)_n` by evaluation.
See more: Grady–Pavlov, Extended field theories are local, §7.3, unnumbered, prose.
Catalogue: qt-con-comparison-map-from-mapping-spaces-of-sheaves-to-mapping-spa. -/
def mappingSpaceShapeApp (k : FinPointed) :
    Functor.HomObj ((shape.obj X).obj k) ((shape.obj Y).obj k)
      (SimplicialPresheaf.mappingSpace X Y) where
  app n σ := SimplicialPresheaf.mappingSpaceEval X Y σ
    (op (ExtendedSimplex.cosimplicial.obj n.unop), k)
  naturality {n n'} θ σ := by
    let f : ((op (ExtendedSimplex.cosimplicial.obj n.unop), k) : CartesianSpaceᵒᵖ × FinPointed) ⟶
      (op (ExtendedSimplex.cosimplicial.obj n'.unop), k) :=
      ((ExtendedSimplex.cosimplicial.map θ.unop).op, 𝟙 k)
    change ((X.map f).app n ≫ (X.obj _).map θ) ≫ _ = _ ≫ ((Y.map f).app n ≫ (Y.obj _).map θ)
    rw [Category.assoc, SimplicialPresheaf.mappingSpaceEval_map, ← Category.assoc,
      SimplicialPresheaf.mappingSpaceEval_naturality, Category.assoc]

/-- `Map(X, Y) → Map(B∫X, B∫Y)`: an `n`-simplex `σ` goes to `B∫σ`, objectwise in `[p]` the
composition `X(Δ^p) × Δ[n] → Y(Δ^p)`.
See more: Grady–Pavlov, Extended field theories are local, §7.3, unnumbered, prose.
Catalogue: qt-con-comparison-map-from-mapping-spaces-of-sheaves-to-mapping-spa. -/
def mappingSpaceShape :
    SimplicialPresheaf.mappingSpace X Y ⟶
      SimplicialPresheaf.mappingSpace (shape.obj X) (shape.obj Y) :=
  end_.lift (fun k => (Functor.functorHomEquiv _ _ _).symm (mappingSpaceShapeApp X Y k))
    fun k k' g => by
      ext n σ
      apply Functor.functorHom_ext
      intro p f
      exact (SimplicialPresheaf.mappingSpaceEval_naturality X Y _ ((𝟙 _, g) :
        ((op (ExtendedSimplex.cosimplicial.obj p.unop), k) : CartesianSpaceᵒᵖ × FinPointed) ⟶
          (op (ExtendedSimplex.cosimplicial.obj p.unop), k'))).symm

/-- The comparison `ι : Hom(X, Y)(ℝ⁰) → Hom(B∫X, B∫Y)`, a morphism of Γ-spaces: at `⟨k⟩` it is
`Map(X, Y(−, − ∧ ⟨k⟩)) → Map(B∫X, B∫(Y(−, − ∧ ⟨k⟩)))`, `σ ↦ B∫σ`, where
`B∫(Y(−, − ∧ ⟨k⟩))` is `(B∫Y)(− ∧ ⟨k⟩)` objectwise (`B∫` acts levelwise in `Γ`).
See more: Grady–Pavlov, Extended field theories are local, §7.3, unnumbered, prose.
Catalogue: qt-con-comparison-map-from-mapping-spaces-of-sheaves-to-mapping-spa. -/
def shapeComparison : (cartInternalHom X).obj Y ⟶ (cartSmashShift SSet.{0}).obj Y ⋙ shape ⋙
    (eHomFunctor SSet.{0} (FinPointed ⥤ SSet.{0})).obj (op (shape.obj X)) where
  app k := mappingSpaceShape X (((cartSmashShift SSet.{0}).obj Y).obj k)
  naturality _ _ g := by
    have eval : ∀ (Z : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) {n : SimplexCategoryᵒᵖ}
        (σ : (SimplicialPresheaf.mappingSpace X Z).obj n) (k : FinPointed),
        SimplicialPresheaf.mappingSpaceEval _ _ ((mappingSpaceShape X Z).app n σ) k =
          SimplicialPresheaf.mappingSpaceEval X Z σ
            (op (ExtendedSimplex.cosimplicial.obj n.unop), k) := by
      intro Z n σ k
      have h := ConcreteCategory.congr_hom (congrArg (fun g => NatTrans.app g n)
        (show mappingSpaceShape X Z ≫ end_.π _ k =
          (Functor.functorHomEquiv _ _ _).symm (mappingSpaceShapeApp X Z k) from
            end_.lift_π _ _ k)) σ
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      unfold SimplicialPresheaf.mappingSpaceEval
      erw [h]
      change SimplicialPresheaf.mappingSpaceEval X Z
        ((SimplicialPresheaf.mappingSpace X Z).map (𝟙 n) σ) _ = _
      rw [CategoryTheory.Functor.map_id]
      rfl
    have nat : ∀ {Z Z' : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}} (h : Z ⟶ Z'),
        mappingSpaceShape X Z ≫
          ((eHomFunctor SSet.{0} (FinPointed ⥤ SSet.{0})).obj (op (shape.obj X))).map
            (shape.map h) =
          ((eHomFunctor SSet.{0} (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0})).obj (op X)).map h ≫
            mappingSpaceShape X Z' := by
      intro Z Z' h
      apply end_.hom_ext
      intro k
      apply (Functor.functorHomEquiv _ _ _).injective
      refine Functor.HomObj.ext (funext fun n => funext fun σ => ?_)
      change SimplicialPresheaf.mappingSpaceEval _ _
          ((((eHomFunctor SSet.{0} (FinPointed ⥤ SSet.{0})).obj (op (shape.obj X))).map
            (shape.map h)).app n ((mappingSpaceShape X Z).app n σ)) k =
        SimplicialPresheaf.mappingSpaceEval _ _ ((mappingSpaceShape X Z').app n
          ((((eHomFunctor SSet.{0} (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0})).obj (op X)).map
            h).app n σ)) k
      rw [SimplicialPresheaf.mappingSpaceEval_postcomp, eval]
      erw [eval, SimplicialPresheaf.mappingSpaceEval_postcomp]
      rfl
    exact (nat (((cartSmashShift SSet.{0}).obj Y).map g)).symm

/-- `m_n : Hom(A, W(− ∧ ⟨n⟩)) → Hom(A, W(− ∧ ⟨1⟩))`, a morphism of Γ-spaces: postcomposition
with the `n`-fold product `W(id ∧ φ_⟨n⟩)`, for `W = B∫FFT×` with `W^{×n} ≃ W(− ∧ ⟨n⟩)` (Segal)
and `W(− ∧ ⟨1⟩) ≅ W`.
See more: Grady–Pavlov, Extended field theories are local, §7.3, unnumbered, prose.
Catalogue: qt-con-multiplication-map-on-the-classifying-gamma-space-from-the-n. -/
def foldMultiplication (A W : FinPointed ⥤ SSet.{0}) (n : ℕ) :
    (internalHom A).obj (((smashShift SSet.{0}).obj W).obj (FinPointed.of n)) ⟶
      (internalHom A).obj (((smashShift SSet.{0}).obj W).obj (FinPointed.of 1)) :=
  (internalHom A).map (((smashShift SSet.{0}).obj W).map (FinPointed.fold n))

end GammaObject

end CategoryTheory

namespace StructuredManifoldSite

variable {S : StructuredManifoldSite} {d : ℕ}
  (R : GlobularFibrantReplacement CartesianSpace.goodOpenCover d) {j₀ : S.CartesianEmbedding}
  (Bord : S.SmoothBordismCategory d j₀) (C : SmoothMultisimplicialPresheaf (Fin d))

/-- `S ↦ FFT_{d,T}(S) = Fun⊗(Bord^S_d, T)`, contravariant in the geometric structure `S`.
See more: Grady–Pavlov, Extended field theories are local, Definition 7.2.2.
Catalogue: qt-def-functorial-field-theory. -/
def fieldTheoryFunctor : (S.GeometricStructure d)ᵒᵖ ⥤ SmoothMultisimplicialPresheaf (Fin d) :=
  Bord.toFunctor.op ⋙ globularFunctorObjectFunctor R C

/-- `FFT×_{d,T}(S) = Fun⊗(Bord^S_d, T)×`: the fibrant replacement evaluated at `([0], …, [0])`.
See more: Grady–Pavlov, Extended field theories are local, Definition 7.2.2.
Catalogue: qt-def-functorial-field-theory. -/
def fieldTheoryCoreFunctor :
    (S.GeometricStructure d)ᵒᵖ ⥤ CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0} :=
  fieldTheoryFunctor R Bord C ⋙ R.obj ⋙
    Multisimplex.evalZero (A := CartesianSpaceᵒᵖ × FinPointed) Set.univ ⋙
      (Functor.whiskeringLeft _ _ _).obj
        (Prod.sectL _ (op fun i : ↥(Set.univ : Set (Fin d))ᶜ => (i.2 (Set.mem_univ i.1)).elim))

/-- A `d`-dimensional functorial field theory with structure `Z` and target `C`: a vertex of
`FFT×_{d,T}(Z)(ℝ⁰, ⟨1⟩)`, where `FFT×_{d,T}(Z)` is the value at `0 ∈ Δ^{×d}` of a fibrant replacement
of the globular functor object `Fun⊗(Bord^Z_d, C)`.

This is narrower than the source, whose test spaces form any site `StCart` of structured Cartesian
spaces: here they are the plain Cartesian spaces.

See more: grady-pavlov-extended-field-theories-local p.58
See more: grady-pavlov-extended-field-theories-local p.58
Convention: `R` is any fibrant replacement functor of the globular model structure and `Bord` any bordism category satisfying (A1)–(A3); the site `StCart` of test spaces is `Cart`, the main case. -/
def FunctorialFieldTheory (Z : S.GeometricStructure d) : Type :=
  (((fieldTheoryCoreFunctor R Bord C).obj (op Z)).obj
    (op (ExtendedSimplex.cartesianSpace 0), FinPointed.of 1)).obj (op ⦋0⦌)

/-- `FFT×_{d,T,F} : Manᵒᵖ → PSh_Δ(StCart × Γ)`, `X ↦ FFT×_{d,T}(F(X))`, for
`F : Man → PSh_Δ(FEmb_d)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 7.2.5.
Catalogue: qt-def-field-theory-functor-associated-to-an-infinity-cosheaf. -/
def cosheafFieldTheoryFunctor (F : SmallSmoothManifoldCat ⥤ S.GeometricStructure d) :
    SmallSmoothManifoldCatᵒᵖ ⥤ CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0} :=
  F.op ⋙ fieldTheoryCoreFunctor R Bord C

/-- The classifying Γ-space `B∫FFT×_{d,T,F} = hocolim_{[n] ∈ Δᵒᵖ} FFT×_{d,T,F}(Δ^n)(ℝ⁰)`, with
`Δ^n` realised in `Man` by `j`.
See more: Grady–Pavlov, Extended field theories are local, Definition 7.2.6.
Catalogue: qt-def-classifying-space-of-field-theories. -/
def classifyingGammaSpace (F : SmallSmoothManifoldCat ⥤ S.GeometricStructure d)
    (j : S.CartesianEmbedding) : FinPointed ⥤ SSet.{0} :=
  GammaObject.shape.obj (Functor.uncurry.obj (j.realise.op ⋙
    cosheafFieldTheoryFunctor R Bord C F ⋙
      (Functor.whiskeringLeft _ _ _).obj (Prod.sectR (op (ExtendedSimplex.cartesianSpace 0)) _)))

/-- The core presheaf `C×_d : FEmb_dᵒᵖ → PSh_Δ(Cart × Γ)`, `(W → U) ↦ Fun⊗(Bord^{W→U}_d, C)×`: the
core of the globular functor object out of the bordisms with the geometric structure represented by
`W → U`, a morphism of `FEmb_d` acting by precomposition.

The fibrant replacement functor `R` is an argument, of which the library constructs no example yet.
So no value of this presheaf has been computed.

See more: grady-pavlov-geometric-cobordism-hypothesis p.3
See more: grady-pavlov-geometric-cobordism-hypothesis p.24
See more: grady-pavlov-geometric-cobordism-hypothesis p.3
Convention: `R` is any fibrant replacement functor of the globular model structure, by which the derived evaluation at `0 ∈ Δ^{×d}` is computed, and `Bord` any bordism category satisfying (A1)–(A3); `C` is not required to have duals, which the formula does not use. -/
def corePresheaf : (S.FEmb d)ᵒᵖ ⥤ CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0} :=
  (representableStructure S d).op ⋙ fieldTheoryCoreFunctor R Bord C

end StructuredManifoldSite

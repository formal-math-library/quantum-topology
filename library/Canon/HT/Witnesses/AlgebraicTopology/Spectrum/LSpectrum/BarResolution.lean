import Canon.AlgebraicTopology.Spectrum.LSpectrum.BarResolution
import Mathlib.CategoryTheory.Monoidal.Closed.Types

universe v u

open CategoryTheory Limits MonoidalCategory

namespace HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.BarResolution

section General

variable {C : Type u} [Category.{v} C] [HasColimitsOfShape SimplexCategoryᵒᵖ C]
  (T : Monad C) [PreservesColimitsOfShape SimplexCategoryᵒᵖ T.toFunctor]

/-- The comparison `T (colim E) ⟶ colim (T E)` at one simplicial `T`-algebra `E`: the inverse of
the canonical `colim (T E) ⟶ T (colim E)`, an isomorphism as `T` preserves the colimit. -/
noncomputable def kappa (E : SimplicialObject T.Algebra) :
    T.obj (colimit (E ⋙ T.forget)) ⟶ colimit (E ⋙ T.forget ⋙ T.toFunctor) :=
  (preservesColimitIso T.toFunctor (E ⋙ T.forget)).hom

@[reassoc]
theorem map_ι_kappa (E : SimplicialObject T.Algebra) (j : SimplexCategoryᵒᵖ) :
    T.map (colimit.ι (E ⋙ T.forget) j) ≫ kappa T E = colimit.ι (E ⋙ T.forget ⋙ T.toFunctor) j :=
  ι_preservesColimitIso_hom _ _ _

variable {T} in
/-- Maps out of `T (colim E)` are determined on the images `T ι_j` of the colimit inclusions. -/
theorem hom_ext_map {E : SimplicialObject T.Algebra} {X : C}
    {f g : T.obj (colimit (E ⋙ T.forget)) ⟶ X}
    (h : ∀ j, T.map (colimit.ι (E ⋙ T.forget) j) ≫ f = T.map (colimit.ι (E ⋙ T.forget) j) ≫ g) :
    f = g :=
  (isColimitOfPreserves T.toFunctor (colimit.isColimit _)).hom_ext h

variable {T} in
/-- Maps out of `T T (colim E)` are determined on the images `T T ι_j`. -/
theorem hom_ext_map_map {E : SimplicialObject T.Algebra} {X : C}
    {f g : T.obj (T.obj (colimit (E ⋙ T.forget))) ⟶ X}
    (h : ∀ j, T.map (T.map (colimit.ι (E ⋙ T.forget) j)) ≫ f =
      T.map (T.map (colimit.ι (E ⋙ T.forget) j)) ≫ g) : f = g :=
  (isColimitOfPreserves (T.toFunctor ⋙ T.toFunctor) (colimit.isColimit _)).hom_ext h

/-- The canonical comparison `κ_E : T (colim E) ⟶ colim (T E)` of a monad whose functor preserves
colimits of shape `Δᵒᵖ` (an isomorphism), natural in the simplicial `T`-algebra `E`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, eq.
(8.5). -/
noncomputable def colimComparison :
    ((SimplicialObject.whiskering _ _).obj T.forget ⋙ colim) ⋙ T.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (T.forget ⋙ T.toFunctor) ⋙ colim where
  app E := kappa T E
  naturality E E' f := by
    change T.map (colimMap (Functor.whiskerRight f T.forget)) ≫ kappa T E' =
      kappa T E ≫ colimMap (Functor.whiskerRight f (T.forget ⋙ T.toFunctor))
    apply hom_ext_map
    intro j
    rw [← T.map_comp_assoc, ι_colimMap, T.map_comp_assoc, map_ι_kappa, map_ι_kappa_assoc,
      ι_colimMap]
    rfl

/-- The levelwise structure maps `ξ_q : T E_q ⟶ E_q` of a simplicial `T`-algebra. -/
def levelwiseAction (E : SimplicialObject T.Algebra) :
    E ⋙ T.forget ⋙ T.toFunctor ⟶ E ⋙ T.forget where
  app j := (E.obj j).a
  naturality _ _ f := (E.map f).h

omit [HasColimitsOfShape SimplexCategoryᵒᵖ C]
  [PreservesColimitsOfShape SimplexCategoryᵒᵖ T.toFunctor] in
@[reassoc]
theorem levelwiseAction_unit (E : SimplicialObject T.Algebra) (j : SimplexCategoryᵒᵖ) :
    T.η.app ((E ⋙ T.forget).obj j) ≫ (levelwiseAction T E).app j = 𝟙 _ :=
  (E.obj j).unit

omit [HasColimitsOfShape SimplexCategoryᵒᵖ C]
  [PreservesColimitsOfShape SimplexCategoryᵒᵖ T.toFunctor] in
@[reassoc]
theorem levelwiseAction_assoc (E : SimplicialObject T.Algebra) (j : SimplexCategoryᵒᵖ) :
    T.μ.app ((E ⋙ T.forget).obj j) ≫ (levelwiseAction T E).app j =
      T.map ((levelwiseAction T E).app j) ≫ (levelwiseAction T E).app j :=
  (E.obj j).assoc

omit [HasColimitsOfShape SimplexCategoryᵒᵖ C]
  [PreservesColimitsOfShape SimplexCategoryᵒᵖ T.toFunctor] in
@[reassoc]
theorem levelwiseAction_hom {E E' : SimplicialObject T.Algebra} (f : E ⟶ E')
    (j : SimplexCategoryᵒᵖ) :
    T.map ((Functor.whiskerRight f T.forget).app j) ≫ (levelwiseAction T E').app j =
      (levelwiseAction T E).app j ≫ (Functor.whiskerRight f T.forget).app j :=
  (f.app j).h

/-- The realized structure map `T (colim E) ⟶ colim (T E) ⟶ colim E`: the comparison `κ`, then
the colimit of the levelwise structure maps. -/
noncomputable def colimAlgebraMap (E : SimplicialObject T.Algebra) :
    T.obj (colimit (E ⋙ T.forget)) ⟶ colimit (E ⋙ T.forget) :=
  kappa T E ≫ colimMap (levelwiseAction T E)

@[reassoc]
theorem map_ι_colimAlgebraMap (E : SimplicialObject T.Algebra) (j : SimplexCategoryᵒᵖ) :
    T.map (colimit.ι (E ⋙ T.forget) j) ≫ colimAlgebraMap T E =
      (levelwiseAction T E).app j ≫ colimit.ι (E ⋙ T.forget) j := by
  rw [colimAlgebraMap, map_ι_kappa_assoc, ι_colimMap]

/-- The colimit of a simplicial `T`-algebra, with the realized structure map. -/
noncomputable def colimAlgebra (E : SimplicialObject T.Algebra) : T.Algebra where
  A := colimit (E ⋙ T.forget)
  a := colimAlgebraMap T E
  unit := by
    apply colimit.hom_ext
    intro j
    rw [T.unit_naturality_assoc, map_ι_colimAlgebraMap, ← Category.assoc,
      levelwiseAction_unit]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  assoc := by
    apply hom_ext_map_map
    intro j
    rw [T.mu_naturality_assoc, map_ι_colimAlgebraMap, ← T.map_comp_assoc,
      map_ι_colimAlgebraMap, T.map_comp_assoc, map_ι_colimAlgebraMap, ← Category.assoc,
      levelwiseAction_assoc, Category.assoc]

/-- Realization of simplicial `T`-algebras: `E ↦ colim E` with the realized structure map. -/
noncomputable def colimAlgebraFunctor : SimplicialObject T.Algebra ⥤ T.Algebra where
  obj := colimAlgebra T
  map {E E'} f :=
    { f := colimMap (Functor.whiskerRight f T.forget)
      h := by
        change T.map (colimMap (Functor.whiskerRight f T.forget)) ≫ colimAlgebraMap T E' =
          colimAlgebraMap T E ≫ colimMap (Functor.whiskerRight f T.forget)
        apply hom_ext_map
        intro j
        rw [← T.map_comp_assoc, ι_colimMap, T.map_comp_assoc, map_ι_colimAlgebraMap,
          map_ι_colimAlgebraMap_assoc, ι_colimMap, levelwiseAction_hom_assoc] }
  map_id E := by
    ext
    apply colimit.hom_ext
    intro j
    simp [colimAlgebra]
  map_comp f g := by
    ext
    apply colimit.hom_ext
    intro j
    simp [colimAlgebra]
    exact Category.assoc _ _ _

/-- For a monad whose functor preserves colimits of shape `Δᵒᵖ`, the colimit realization lifts
to simplicial `T`-algebras relative to the canonical comparison `κ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, eq.
(8.5). -/
noncomputable def colimRealization : T.AlgebraRealization colim (colimComparison T) where
  η_κ E := by
    change T.η.app (colimit (E ⋙ T.forget)) ≫ kappa T E = _
    apply colimit.hom_ext
    intro j
    rw [T.unit_naturality_assoc, map_ι_kappa]
    erw [ι_colimMap]
    simp
    erw [Category.id_comp]
    rfl
  μ_κ E := by
    change T.μ.app (colimit (E ⋙ T.forget)) ≫ kappa T E =
      T.map (kappa T E) ≫ kappa T (E ⋙ T.forget ⋙ T.free) ≫ _
    apply hom_ext_map_map
    intro j
    rw [T.mu_naturality_assoc, map_ι_kappa, ← T.map_comp_assoc, map_ι_kappa]
    erw [map_ι_kappa_assoc T (E ⋙ T.forget ⋙ T.free) j, colim_map, ι_colimMap]
    simp
    rfl
  functor := colimAlgebraFunctor T
  iso := Iso.refl _
  a_eq E := by
    have h : colim.map (((SimplicialObject.whiskering _ _).map
        (Functor.whiskerRight T.adj.counit T.forget)).app E) = colimMap (levelwiseAction T E) := by
      apply colimit.hom_ext
      intro j
      erw [colim_map, ι_colimMap, ι_colimMap]
      simp [levelwiseAction]
      rfl
    change colimAlgebraMap T E = T.map (𝟙 (colimit (E ⋙ T.forget))) ≫ kappa T E ≫
      colim.map _ ≫ 𝟙 (colimit (E ⋙ T.forget))
    rw [T.map_id, Category.id_comp]
    erw [Category.comp_id]
    exact (congrArg (kappa T E ≫ ·) h).symm

end General

section Writer

variable (M : Type u) [Monoid M]

/-- The writer monad `M × –` on types of a monoid `M` (its algebras are the `M`-sets). -/
def writer : Monad (Type u) where
  toFunctor := tensorLeft M
  η :=
    { app X := TypeCat.ofHom (fun x => ((1 : M), x) : X → M × X)
      naturality _ _ _ := rfl }
  μ :=
    { app X := TypeCat.ofHom (fun p => (p.1 * p.2.1, p.2.2) : M × (M × X) → M × X)
      naturality _ _ _ := rfl }
  assoc X := by
    ext ⟨m, n, p, x⟩
    exact congrArg (·, x) (mul_assoc m n p).symm
  left_unit X := by
    ext ⟨m, x⟩
    exact congrArg (·, x) (one_mul m)
  right_unit X := by
    ext ⟨m, x⟩
    exact congrArg (·, x) (mul_one m)

instance : PreservesColimitsOfShape SimplexCategoryᵒᵖ (writer M).toFunctor :=
  have := (Types.tensorProductAdjunction M).leftAdjoint_preservesColimits.{0, 0}
  inferInstanceAs (PreservesColimitsOfShape SimplexCategoryᵒᵖ (tensorLeft M))

/-- Realization of simplicial `M`-sets: `π₀ = colim` over `Δᵒᵖ` of the underlying simplicial
set, with the action `M × π₀ E ≅ π₀ (M × E) ⟶ π₀ E` of the canonical comparison. -/
noncomputable def writerRealization :
    (writer M).AlgebraRealization colim (colimComparison (writer M)) :=
  colimRealization _

end Writer

/-- The model: the realization `π₀ = colim` over `Δᵒᵖ` lifted to simplicial `ℤ`-sets (algebras of
the writer monad `Multiplicative ℤ × –` on types), relative to the canonical comparison
`ℤ × π₀ E ≅ π₀ (ℤ × E)`; the discrete analogue of EKMM's realization of simplicial algebras.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, eq. (8.5);
Rezk, Notes on the Hopkins–Miller theorem. Catalogue:
ht-def-the-functor-u-monadic-bar-resolution-of-a-ring-spectrum -/
noncomputable def intSetRealization :
    (writer (Multiplicative ℤ)).AlgebraRealization colim
      (colimComparison (writer (Multiplicative ℤ))) :=
  writerRealization _

end HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.BarResolution

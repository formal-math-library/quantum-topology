import Canon.InfinityCat.MappingFibration
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.Existence
import Canon.Lemmas.InfinityCat.CommaInitialOverSource

/-!
# Derivations as arrows into square-zero triangles

A derivation of `f : A ⟶ B` into `M` gives an arrow from the triangle `A ⟶ B ⟶ B` to the
square-zero triangle of `(B, M)`, naturally in the map and the module.  A cotangent complex gives
an arrow that is initial over its source among all arrows into square-zero triangles.

## Main definitions and results

* `DerivedGeometry.Cotangent.derivationArrows`: the natural arrow of a derivation.
* `DerivedGeometry.Cotangent.isStronglyInitial_toTrianglesUnder`: a cotangent complex is initial
  under the triangle of its map.
* `DerivedGeometry.Cotangent.isInitialOver_derivationArrows`: it is initial over its source for a
  cotangent complex.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism InfinityCat

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable (k : Type u) [CommRing k]

/-- The triangle `A ⟶ B ⟶ B` of a map of animated algebras, naturally in the map. -/
def mapTriangle : animatedAlgebraMaps k ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k) :=
  (ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k) ≫
    (pre (SSet.stdSimplex.σ 1)).app _

/-- Pairs with an arrow from a triangle to their square-zero triangle. -/
abbrev triangleArrows : SSet.{u + 1} :=
  pullback (squareZeroTriangle k)
    (arrowTarget ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)))

/-- The source of an arrow to a square-zero triangle. -/
abbrev arrowsBase : triangleArrows k ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k) :=
  pullback.snd _ _ ≫ arrowSource _

variable {k} {f : (animatedAlgebraMaps k) _⦋0⦌} {T : SSet.{u + 1}}

/-- The triangle of a map. -/
theorem mapTriangle_app (f : (animatedAlgebraMaps k) _⦋0⦌) :
    (mapTriangle k).app _ f = SSet.diagramVertex (topTriangle f) := by
  rw [mapTriangle, NatTrans.comp_app_apply, topTriangle, mapHom,
    ← SSet.homOfVertex_pre_app_vertex, SSet.diagramVertex_homOfVertex_eq]

/-- A family of diagrams on the prism as a family of arrows of triangles. -/
def arrowsOfPrism (G : prism ⊗ T ⟶ algebraPresheaves k) :
    T ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k)) :=
  curry (curry ((α_ _ _ _).inv ≫ G))

/-- The ends of the arrows are the rows. -/
theorem arrowsOfPrism_evalAt (G : prism ⊗ T ⟶ algebraPresheaves k) (i : Fin 2) :
    arrowsOfPrism G ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i) =
      curry (row i ▷ T ≫ G) := by
  rw [InfinityCat.comp_evalAt, arrowsOfPrism, uncurry_curry, ← curry_natural_left]
  rfl

variable (k)

/-- The diagram on the prism of the derivations. -/
def derivationPrism : prism ⊗ (derivations k : SSet.{u + 1}) ⟶ algebraPresheaves k :=
  collapse ▷ _ ≫ uncurry ((derivations k).ι ≫ derivationData.diagram k)

/-- The top row of a derivation is the triangle of its map. -/
theorem curry_row_zero_derivationPrism :
    curry (row 0 ▷ _ ≫ derivationPrism k) = derivations.toMap k ≫ mapTriangle k := by
  have h : (derivations k).ι ≫ derivationData.diagram k ≫
      (pre DerivationShape.sourceTriangle).app _ = (derivations k).ι ≫ derivationData.map k ≫
        (pre (SSet.stdSimplex.σ 1)).app _ :=
    comp_equalizer _ ((Subfunctor.range_ι _).le.trans (inf_le_right.trans inf_le_left))
  rw [derivationPrism, ← comp_whiskerRight_assoc, row_zero_collapse, ← uncurry_pre_app,
    curry_uncurry, Category.assoc, h]
  rfl

/-- The bottom row of a derivation is the square-zero triangle of its pair. -/
theorem curry_row_one_derivationPrism :
    curry (row 1 ▷ _ ≫ derivationPrism k) = derivations.toPair k ≫ squareZeroTriangle k := by
  have h : (derivations k).ι ≫ derivationData.diagram k ≫
      (pre DerivationShape.extensionTriangle).app _ =
        (derivations k).ι ≫ derivationData.pair k ≫ squareZeroTriangle k :=
    comp_equalizer _ ((Subfunctor.range_ι _).le.trans
      (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  rw [derivationPrism, ← comp_whiskerRight_assoc, row_one_collapse, ← uncurry_pre_app,
    curry_uncurry, Category.assoc, h]
  rfl

/-- The arrow from the triangle of the map of a derivation to the triangle of its pair. -/
def derivationArrows : (derivations k : SSet.{u + 1}) ⟶ triangleArrows k :=
  pullback.lift (f := squareZeroTriangle k) (g := arrowTarget _) (derivations.toPair k)
    (arrowsOfPrism (derivationPrism k))
    (by exact ((arrowsOfPrism_evalAt _ 1).trans (curry_row_one_derivationPrism k)).symm)

theorem derivationArrows_fst :
    derivationArrows k ≫ pullback.fst _ _ = derivations.toPair k :=
  pullback.lift_fst _ _ _

theorem derivationArrows_base :
    derivationArrows k ≫ arrowsBase k = derivations.toMap k ≫ mapTriangle k := by
  refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
  exact (arrowsOfPrism_evalAt _ 0).trans (curry_row_zero_derivationPrism k)

variable {k}

/-- The arrows of a family under the triangle are its diagram. -/
theorem comp_fst_eq_arrowsOfPrism (e : T ⟶ trianglesUnder f) :
    e ≫ pullback.fst _ _ = arrowsOfPrism (prismFamily e) := by
  refine uncurry_injective (uncurry_injective ?_)
  rw [arrowsOfPrism, uncurry_curry, uncurry_curry, prismFamily, underObjects.homotopy,
    uncurry_natural_left (f := lift _ _)]
  rfl

/-- The derivations of a map among the objects under its triangle. -/
theorem exists_toTrianglesUnder (f : (animatedAlgebraMaps k) _⦋0⦌) :
    ∃ R : (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1}) ⟶ trianglesUnder f,
      R ≫ underToArrowsInto (squareZeroTriangle k) _ =
          (InfinityCat.fibre (derivations.toMap k) f).ι ≫ derivationArrows k ∧
        ∀ {T : SSet.{u + 1}}
          (g : T ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1})),
          pairOf (g ≫ R) = fibrePair g ∧
            prismFamily (g ≫ R) = collapse ▷ T ≫ fibreDiagram g := by
  obtain ⟨R, -, hp, hd⟩ := exists_rigid_of_derivation (f := f) (𝟙 _)
  refine ⟨R, pullback.hom_ext ?_ ?_, fun {T} g => ⟨?_, ?_⟩⟩
  · rw [Category.assoc, Category.assoc, derivationArrows_fst]
    refine (congrArg (R ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
    refine hp.trans ?_
    rw [fibrePair, Category.id_comp, fibreι, Category.assoc]
    rfl
  · rw [Category.assoc, Category.assoc]
    refine (congrArg (R ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
    refine Eq.trans ?_ (congrArg ((InfinityCat.fibre (derivations.toMap k) f).ι ≫ ·)
      (pullback.lift_snd (derivations.toPair k) (arrowsOfPrism (derivationPrism k)) _).symm)
    rw [comp_fst_eq_arrowsOfPrism, arrowsOfPrism, arrowsOfPrism, ← curry_natural_left,
      ← curry_natural_left, hd, derivationPrism, fibreDiagram, Category.id_comp]
    refine congrArg (fun φ => curry (curry φ)) ?_
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, ← uncurry_natural_left,
      fibreι, Category.assoc]
  · rw [pairOf, Category.assoc]
    exact (congrArg (g ≫ ·) hp).trans (by rw [fibrePair, fibrePair, Category.id_comp])
  · rw [prismFamily_comp, hd, whisker_exchange_assoc, fibreDiagram, fibreDiagram,
      ← uncurry_natural_left, Category.id_comp]

/-- A cotangent complex is initial among the objects under the triangle of its map, if there is
an initial one. -/
theorem isStronglyInitial_toTrianglesUnder {x : (trianglesUnder f) _⦋0⦌} (hx : IsStronglyInitial x)
    {R : (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1}) ⟶ trianglesUnder f}
    (hR : ∀ {T : SSet.{u + 1}}
      (g : T ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1})),
      pairOf (g ≫ R) = fibrePair g ∧ prismFamily (g ≫ R) = collapse ▷ T ≫ fibreDiagram g)
    {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d) :
    IsStronglyInitial (R.app _ d) := by
  obtain ⟨e, rfl⟩ : ∃ e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f, SSet.yonedaEquiv e = x :=
    ⟨_, SSet.yonedaEquiv.apply_symm_apply x⟩
  obtain ⟨r, hr, hinit⟩ := exists_rigid_of_isStronglyInitial e hx
  obtain ⟨g, hgp, hgd⟩ := exists_derivation_of_rigid r hr
  have hgR : g ≫ R = r := eq_of_rigid hr hgp hgd (hR g).1 (hR g).2
  have hg : R.app _ (SSet.yonedaEquiv g) = SSet.yonedaEquiv r := by
    rw [← SSet.yonedaEquiv_comp, hgR]
  have : SSet.Quasicategory (trianglesUnder f) := underObjects.quasicategory _ _
  obtain ⟨c, ⟨I⟩⟩ :=
    (isCotangentComplex_of_rigid hr hinit hgp hgd).exists_invStruct (y := d) hd
  have h : IsStronglyInitial (R.app _ (SSet.yonedaEquiv g)) := hg.symm ▸ hinit
  exact h.of_invStruct (I.map R)

/-- **A cotangent complex is initial among the arrows into square-zero triangles.** -/
theorem isInitialOver_derivationArrows
    (hu : ∀ U, ∃ x : (underObjects (squareZeroTriangle k) U) _⦋0⦌, IsStronglyInitial x)
    {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d) :
    IsInitialOver (arrowsBase k) ((derivationArrows k).app _ d.1) := by
  obtain ⟨x, hx⟩ := hu (SSet.diagramVertex (topTriangle f))
  obtain ⟨R, hR, hRg⟩ := exists_toTrianglesUnder f
  refine (congrArg (IsInitialOver _) ?_).mp (isInitialOver_source_of_isStronglyInitial
    (squareZeroTriangle k) (isStronglyInitial_toTrianglesUnder hx hRg hd))
  exact congrArg (fun φ => φ.app _ d) hR

end DerivedGeometry.Cotangent

import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.Assembly
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentQuasiSmooth
import Canon.DerivedGeometry.SchematicMap
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.Laft.FibreProduct
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelDiagram
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsRestriction
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsSections
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.SmallSections
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.CategoryTheory.Category.ULift

/-!
# Support conditions on global complete intersection stacks from their stack-level inputs

On the fibre product of quasi-compact stacks the levels of one affine atlas, indexed by the
semisimplices, are a small diagram of smooth points.  On a quasi-smooth stack with smooth descent,
the two clauses on ind-coherent sheaves with prescribed support follow from descent of arrows
along such a diagram, compact values and detection.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.exists_atlas_levels_fibreProduct`: the atlas and its levels.
* `DerivedGeometry.Prestack.exists_isIndCompletion_of_diagram`: both clauses from the inputs along
  a small diagram.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open Limits (pushout)
open SSet (edgeClass)
open scoped Cardinal

attribute [local instance] uliftCategory

noncomputable section

namespace DerivedGeometry

namespace tuplePower

/-- A semisimplex as the finite set of its vertices, a face as an injection. -/
def semiIndex : ULift.{u + 1} SemiSimplexCategory ⥤ InjectiveIndex.{u} where
  obj n := pointIndex
    (FintypeCat.ofSimplex.obj (SemiSimplexCategory.toSimplexCategory.obj n.down))
  map f := pointIndexHom
    (FintypeCat.ofSimplex.map (SemiSimplexCategory.toSimplexCategory.map f))
    (SemiSimplexCategory.homEquiv f).injective

/-- The map of nerves of `semiIndex`. -/
def semiLevels : (nerve (ULift.{u + 1} SemiSimplexCategory) : SSet.{u + 1}) ⟶
    nerve InjectiveIndex.{u} where
  app _ := ↾fun s => s ⋙ semiIndex
  naturality _ _ _ := rfl

end tuplePower

namespace Prestack

open tuplePower (Index InjectiveIndex SmallIndex injectiveMaps pointIndex pointIndexHom)

variable {k : Type u} [Field k] [CharZero k]

/-- **An atlas of a fibre product by one affine, and its levels**: the fibre product of
quasi-compact Artin stacks with affine diagonal, locally almost of finite type, is one, with an
atlas by one affine, and the levels of that affine are a diagram of smooth points with admissible
rings and smooth arrows. -/
theorem exists_atlas_levels_fibreProduct {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)
    (hX : IsArtinStack X) (hU : IsArtinStack U) (hV : IsArtinStack V)
    {x : PUnit.{u + 2} → X.points _⦋0⦌} (hx : IsSmoothAtlas X x)
    {y : PUnit.{u + 2} → U.points _⦋0⦌} (hy : IsSmoothAtlas U y)
    (hXl : IsLocallyAlmostOfFiniteType X) (hUl : IsLocallyAlmostOfFiniteType U)
    (hVl : IsLocallyAlmostOfFiniteType V)
    {Y : Prestack k} (hY : Y.obj = pathFibreProduct f.hom g.hom) :
    IsArtinStack Y ∧ IsLocallyAlmostOfFiniteType Y ∧ ∃ y₀ : Y.points _⦋0⦌, IsSmoothAtlas Y (fun _ : PUnit.{u + 2} => y₀) ∧
      ∃ (c : ∀ S : Index, ((tuplePower (altSlice.forget (SSet.const y₀ : Δ[0] ⟶ Y.points))).obj
          (op S.1)) _⦋0⦌)
        (L : (nerve SmallIndex.{u} : SSet.{u + 1}) ⟶ Y.points)
        (j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))
        (R : FintypeCat.{0} ⥤ CommRingCat.{u}) (d : ℕ),
        (∀ S, IsStronglyInitial (c S)) ∧
        (∀ S : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm S) =
          ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _
            (c (AsSmall.down.obj S))) ∧
        (∀ {S T : SmallIndex.{u}} (φ : S ⟶ T),
          ∃ l : Edge (c (AsSmall.down.obj S))
              (((tuplePower (altSlice.forget (SSet.const y₀ : Δ[0] ⟶ Y.points))).map
                (AsSmall.down.map φ).hom.op).app _ (c (AsSmall.down.obj T))),
            L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
              ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _ l.edge) ∧
        AreNaturallyEquivalent (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ L)
          (j ≫ (smoothPoints Y).ι ≫ dgPoints.point Y) ∧
        SupportConditions.IsAdmissible R d ∧
        (R.map (FintypeCat.vertex (1 : FintypeCat.of (Fin 2)))).hom.Smooth ∧
        ∃ ρ : ∀ (S : FintypeCat.{0}) [Nonempty S], R.obj S ≃+*
            (algebraOf ((smoothPoints.algebra Y).app _
              (j.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex S))))).1.zeroHomology,
          ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
            (hg : Function.Injective g)
            (φ : (algebraOf ((smoothPoints.algebra Y).app _
                (j.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex S))))).1 ⟶
              (algebraOf ((smoothPoints.algebra Y).app _
                (j.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex T))))).1),
            (algebraEdge φ).edge = (smoothPoints.algebra Y).app _
                (j.app _ (nerve.edgeMk (pointIndexHom g hg)).edge) →
              ∀ r, ρ T (R.map g r) = CommDGAlgCat.zeroHomologyMap φ (ρ S r) := by
  obtain rfl : Y = fibreProduct f g := ObjectProperty.FullSubcategory.ext hY
  obtain ⟨w, hw⟩ := exists_isSmoothAtlas_fibreProduct f g hx hy hV.2.1
  let y₀ := w (PUnit.unit, PUnit.unit)
  have hatlas : IsSmoothAtlas (fibreProduct f g) (fun _ : PUnit.{u + 2} => y₀) :=
    ⟨fun _ => hw.1 _, fun a p =>
      let ⟨⟨⟨⟩, ⟨⟩⟩, h⟩ := hw.2 a p
      ⟨PUnit.unit, h⟩⟩
  have hlaft := isLocallyAlmostOfFiniteType_fibreProduct f g hXl hUl hVl
  exact ⟨isArtinStack_fibreProduct f g hX hU hV, hlaft, y₀, hatlas,
    exists_levelDiagram (isEquivalence_toAnimated k) (hw.1 _)
      (finiteType_pointRing_of_isSmoothPoint (hlaft.2 0) (hw.1 _))⟩

/-- **Support conditions on a quasi-smooth stack from the inputs along a small diagram**: where
sheaves descend along smooth maps, a fibrewise Ind-completion of the supported coherent modules
exists and its sections are the Ind-completion of the supported coherent sheaves, as soon as arrows
between sections descend along the base changes of the diagram and restrictions of coherent sheaves
are compact and detect zero. -/
theorem exists_isIndCompletion_of_diagram {Y : Prestack k} (hY : IsQuasiSmoothStack Y)
    (hΔ : HasAffineDiagonal Y.proj)
    (hsm : InfinityCat.IsEquivalence (diagramRestriction Y (smoothAffinesSmoothMaps Y).ι))
    {N : SupportCondition Y} (hN : IsConicalSupportCondition Y N)
    {B : Type (u + 1)} [Category.{0} B] [Small.{u} B]
    (j : (nerve B : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))
    (hinputs : ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
      (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
      IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i →
      (∀ (l : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
        (c : cylinderCone (nerve B : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))
        (γ₀ : ι₀ ≫ pushout.inr _ _ ≫ c = SSet.const l)
        (γ₁ : ι₁ ≫ pushout.inr _ _ ≫ c = cylinderCone.base _ ≫ c)
        (δ : nerve B ⊗ Δ[1] ⟶ (smoothPoints Y : SSet.{u + 1})) (δ₀ : ι₀ ≫ δ = j)
        (δ₁ : ι₁ ≫ δ = cylinderCone.base _ ≫ c),
        (∀ (x : (nerve B : SSet.{u + 1}) _⦋0⦌) (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
          (p₁ : hoObj ((smoothPoints Y).ι.app _
            ((SSet.const l : (nerve B : SSet.{u + 1}) ⟶
              (smoothPoints Y : SSet.{u + 1})).app _ x)) ⟶ hoObj z)
          (p₂ : hoObj ((smoothPoints Y).ι.app _ (j.app _ x)) ⟶ hoObj z),
          ∃! t : hoObj ((smoothPoints Y).ι.app _ ((cylinderCone.base _ ≫ c).app _ x)) ⟶ hoObj z,
            edgeClass ((MapEdge.component (pushout.inr _ _ ≫ c) γ₀ γ₁ x).map
                (smoothPoints Y).ι) ≫ t = p₁ ∧
              edgeClass ((MapEdge.component δ δ₀ δ₁ x).map (smoothPoints Y).ι) ≫ t = p₂) →
        ∀ A A' : (smoothPoints Y : SSet.{u + 1}) ⟶ Z, A ≫ q = 𝟙 _ → A' ≫ q = 𝟙 _ →
          (∀ e, IsCoCartesianEdge q (A.app _ e)) → (∀ e, IsCoCartesianEdge q (A'.app _ e)) →
            IsLocalAlong (Over.homMk (cylinderCone.base _) rfl :
                Over.mk (cylinderCone.base _ ≫ c) ⟶ Over.mk c)
              (Over.mk (sectionArrows.proj q A A'))) ∧
      ∀ [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
          SSet.{u + 1})],
      ∀ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
          (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
        Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
            MonoidalClosed.curry (supportedRestriction Y N ≫ i) →
          (∀ a, SSet.IsCardinalCompact.{u} ℵ₀ (Θ.app _ a)) ∧
            ∀ F, (∀ a, Subsingleton (hoObj (Θ.app _ a) ⟶ hoObj F)) →
              IsZeroVertex (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
                SSet.{u + 1}) F) :
    (∃ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
        (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i) ∧
    ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
      (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
      IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i →
      ∃ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
          (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
        Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
            MonoidalClosed.curry (supportedRestriction Y N ≫ i) ∧
          IsIndCompletion.{u} Θ ∧
          ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
            ∃ a, Nonempty (SSet.hoObj (Θ.app (op ⦋0⦌) a) ≅ SSet.hoObj x) := by
  have hy := noetherian_isCoherent_smoothPoints hY
  have := quasicategory_qcoh Y
  have : Quasicategory (supportedCoherent Y N : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  refine exists_isIndCompletion_of_inputs (fun n => small_nerve_obj_of_small B n) j hN
    (fun y => (hy y).1) (descends_smoothPoints Y hsm) (fun y => (hy y).2.2)
    (fun _ _ f φ hφ => tangentClassMap_bijective_of_smoothPoints Y
      (finiteType_zeroHomology_smoothPoints hY.2.1) hY.isQuasiSmoothAlgebra f φ hφ) ?_
  intro Z q i hi _ _ Θ hΘ
  obtain ⟨hdesc, hrest⟩ := hinputs Z q i hi
  obtain ⟨hcpt, horth⟩ := hrest Θ hΘ
  exact ⟨(isFullyFaithful_coCartesianSectionsRestrict_smoothPoints (isEquivalence_toAnimated k)
    hΔ hi.2.1 j hdesc).toQuasicategory, hcpt, horth⟩

end Prestack

end DerivedGeometry

end

import Canon.Bridge.Proofs.InfinityCat.Presheaves.FibrewiseOver
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Proofs.UnitUniversal
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.UnitalLifts.Invertible

/-!
# Points of the affine line and maps from the ground ring to the unit family

The animated algebra of the semifree algebra `k[x]` is the discrete animated algebra of `k[x]`.
So, when dg algebras model animated algebras, the affine line pulled back to dg algebras and the
maps from `k` to the unit family are left fibrations corepresented by the same dg algebra, and
hence equivalent over dg algebras.

## Main results

* `DerivedGeometry.leftFibrations_mapsFromGround`
* `DerivedGeometry.exists_invertible_ofAlgebra_line`
* `DerivedGeometry.exists_isEquivalenceOver_unitGroundMaps_line`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SimplicialCategory SSet InfinityCat
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace SSet.leftFibrations

/-- Left fibrations corepresented by vertices over the same vertex are equivalent over the
base. -/
theorem exists_isEquivalenceOver_of_isStronglyInitial {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : leftFibrations p) (hq : leftFibrations q) {x : X _⦋0⦌}
    (hx : InfinityCat.IsStronglyInitial x) {y : Y _⦋0⦌} (hy : InfinityCat.IsStronglyInitial y)
    (h : p.app _ x = q.app _ y) : ∃ e : X ⟶ Y, InfinityCat.IsEquivalenceOver p q e := by
  obtain ⟨f, hf, hfx⟩ := exists_map_of_isStronglyInitial hq p hx y h.symm
  obtain ⟨g, hg, hgy⟩ := exists_map_of_isStronglyInitial hp q hy x h
  have h₁ : (f ≫ g).app _ x = x := (congrArg (g.app _) hfx).trans hgy
  have h₂ : (g ≫ f).app _ y = y := (congrArg (f.app _) hgy).trans hfx
  obtain ⟨H, H₀, H₁, hH⟩ := exists_homotopy_of_isStronglyInitial hp hx (𝟙 X) (f ≫ g)
    (by rw [Category.id_comp, Category.assoc, hg, hf]) h₁.symm
  obtain ⟨K, K₀, K₁, hK⟩ := exists_homotopy_of_isStronglyInitial hq hy (g ≫ f) (𝟙 Y)
    (by rw [Category.id_comp, Category.assoc, hf, hg]) h₂
  exact ⟨f, hf, g, hg, hp.areNaturallyEquivalentOver H H₀ H₁ hH,
    hq.areNaturallyEquivalentOver K K₀ K₁ hK⟩

end SSet.leftFibrations

namespace DerivedGeometry

/-- Isomorphic functors to Kan complexes give naturally equivalent maps to spaces. -/
theorem areNaturallyEquivalent_spacesOfFunctor {C : Type} [Category.{u} C]
    {F G : Cᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y}
    (e : F ≅ G) : AreNaturallyEquivalent (spacesOfFunctor F) (spacesOfFunctor G) := by
  let D : nerve (ULiftHom.{u + 1}
      (ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y)) ⟶
      SSet.infinityCategoryOfSpaces.{u} :=
    { app := fun d => ↾fun x : ComposableArrows (ULiftHom.{u + 1}
          (ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y)) d.unop.len =>
        CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} _ ⋙ x ⋙ ULiftHom.down)
      naturality := fun d d' g => by
        ext x
        exact CoherentNerve.ofOrderFunctor_comp g.unop.toOrderHom.uliftMap
          (CoherentNerve.down.{u} _ ⋙ x ⋙ ULiftHom.down) }
  exact (CoherentNerve.areNaturallyEquivalent_nerveMap (Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (AsSmall.down (C := Cᵒᵖ)) e) ULiftHom.up)).comp_right D

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The single modules over all semifree algebras form a quasicategory. -/
theorem quasicategory_moduleObjects : SSet.Quasicategory (singleModules k : SSet.{u + 1}) := by
  have := quasicategory_moduleFamily (k := k)
  have : InnerFibration (moduleFamilyToNFin k) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) (moduleFamilyToNFin k)
  exact quasicategory_fibre (moduleFamilyToNFin k) _

/-- The maps from `k` to a family of modules form a left fibration over it. -/
theorem leftFibrations_mapsFromGround {B : SSet.{u + 1}} (σ : B ⟶ singleModules k) :
    SSet.leftFibrations (groundMapsTo σ).hom :=
  have := quasicategory_moduleObjects (k := k)
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ σ)
    (altSlice.leftFibrations_forget _)

/-- The constants, from the points of `k[x]` to the maps into the cycles of `k[x]` with forms. -/
def pointsToLineCycles : pointsFunctor (k := k) (MvPolynomial (Fin 1) k) ⟶
    cyclePoints (polynomialDGAlgebra k 1).1 where
  app b := ObjectProperty.homMk
    { app d := ↾fun φ : b.unop.Ring →ₐ[k] MvPolynomial (Fin 1) k =>
        (tautologicalPoint (⟨1⟩ : PolynomialAlgebraCat k) d).comp φ
      naturality d d' θ := by
        refine ConcreteCategory.hom_ext _ _ fun φ => ?_
        exact AlgHom.ext fun z => Subtype.ext
          (formsAlgMap_constForms (S := (polynomialDGAlgebra k 1).1) θ _).symm }
  naturality b b' f := rfl

theorem isIso_pointsToLineCycles : IsIso (pointsToLineCycles (k := k)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro b
  have : IsIso ((pointsToLineCycles (k := k)).app b).hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    let e := AlgEquiv.ofBijective (tautologicalPoint (⟨1⟩ : PolynomialAlgebraCat k) d)
      (bijective_tautologicalPoint (⟨1⟩ : PolynomialAlgebraCat k) d)
    exact ⟨fun φ φ' h => AlgHom.ext fun z => e.injective (AlgHom.congr_fun h z),
      fun ψ => ⟨e.symm.toAlgHom.comp ψ, AlgHom.ext fun z => e.apply_symm_apply _⟩⟩
  have : IsIso ((ObjectProperty.ι fun Y : SSet.{u} => SSet.KanComplex Y).map
      ((pointsToLineCycles (k := k)).app b)) := this
  exact isIso_of_fully_faithful (ObjectProperty.ι fun Y : SSet.{u} => SSet.KanComplex Y) _

/-- An equivalence between objects of a full subcategory is one there. -/
theorem exists_invertible_restrict {X : SSet.{u}} [SSet.Quasicategory X] {P : Set (X _⦋0⦌)}
    {x y : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌} {x' y' : X _⦋0⦌} (hx : x.1 = x')
    (hy : y.1 = y') (a : SSet.Edge x' y') (ha : X.IsInvertibleEdge a.edge) :
    ∃ e : SSet.Edge x y, Nonempty e.InvStruct := by
  subst hx hy
  have := InfinityCat.quasicategory_fullSubcomplex P
  let e : SSet.Edge x y := SSet.Edge.mk ⟨a.edge, mem_fullSubcomplex_of_edge a
    ((vertex_mem_fullSubcomplex_iff _).1 x.2) ((vertex_mem_fullSubcomplex_iff _).1 y.2)⟩
    (Subtype.ext a.src_eq) (Subtype.ext a.tgt_eq)
  exact ⟨e, ((isInvertibleEdge_iff_edge e).2
    (isInvertibleEdge_restrict (e := e.edge) ha)).nonempty_invStruct⟩

/-- **The animated algebra of the semifree line is the discrete one of `k[x]`.** -/
theorem exists_invertible_ofAlgebra_line :
    ∃ e : SSet.Edge (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k))
        ((toAnimated k).app _ (CoherentNerve.vertexOf (lineAlgebra k))),
      Nonempty e.InvStruct := by
  have := isIso_pointsToLineCycles (k := k)
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := animatedAlgebras.quasicategory k
  let F := pointsFunctor (k := k) (MvPolynomial (Fin 1) k)
  let G := cyclePoints (polynomialDGAlgebra k 1).1
  have h : AreNaturallyEquivalent (spacesOfFunctor F) (spacesOfFunctor G) :=
    areNaturallyEquivalent_spacesOfFunctor (asIso pointsToLineCycles)
  obtain ⟨a, ha⟩ := h.exists_invertible_edge
  exact exists_invertible_restrict rfl ((SSet.diagramVertex_homOfVertex_eq _).symm.trans
    (congrArg diagramVertex (toPresheaves_vertex (CoherentNerve.vertexOf (lineAlgebra k))))) a ha

/-- The affine line pulled back to dg algebras is corepresented by the semifree line. -/
theorem exists_isStronglyInitial_line (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    ∃ y : ((Over.pullback (toAnimated k)).obj (Prestack.Spec
        (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k))).obj).left _⦋0⦌,
      IsStronglyInitial y ∧
        ((Over.pullback (toAnimated k)).obj (Prestack.Spec
          (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k))).obj).hom.app _ y =
            CoherentNerve.vertexOf (lineAlgebra k) := by
  have := animatedAlgebras.quasicategory k
  let A := animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k)
  let Y := Prestack.Spec A
  obtain ⟨e, he⟩ := exists_invertible_ofAlgebra_line (k := k)
  obtain ⟨p, -, hp, hpv, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible Y.2
    (x := Prestack.Spec.identityPoint A) (HomInitial.isStronglyInitial_identity A)
    (Prestack.Spec.proj_identityPoint A) e he
  let z : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(p, CoherentNerve.vertexOf (lineAlgebra k)), hpv⟩
  have hz := Prestack.isStronglyInitial_dgPoint_of_point hT Y (y := z) hp
  let i := (Prestack.isPullback_dgPoints Y).isoPullback
  refine ⟨i.hom.app _ z, (isStronglyInitial_app_iff_of_isIso i.hom z).2 hz, ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (Prestack.isPullback_dgPoints Y).isoPullback_hom_snd (op ⦋0⦌)) z

/-- **Maps from `k` to the unit family are points of the affine line**, when dg algebras model
animated algebras. -/
theorem exists_isEquivalenceOver_unitGroundMaps_line
    (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    ∃ e, InfinityCat.IsEquivalenceOver (groundMapsTo (unitObjectsSection k)).hom
      ((Over.pullback (toAnimated k)).obj (Prestack.Spec
        (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k))).obj).hom e := by
  obtain ⟨x, hx, hxv⟩ := exists_isStronglyInitial_unitGroundMaps (k := k)
  obtain ⟨y, hy, hyv⟩ := exists_isStronglyInitial_line hT
  exact SSet.leftFibrations.exists_isEquivalenceOver_of_isStronglyInitial
    (leftFibrations_mapsFromGround _)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _)
      (Prestack.Spec _).2) hx hy (hxv.trans hyv.symm)

end DerivedGeometry

end

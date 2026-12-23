import Canon.Bridge.Proofs.InfinityCat.BalancedRestriction.FullPart
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictedYonedaDensity
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UniversalLimits
import Canon.Bridge.Proofs.InfinityFoundations.LeftFibrationColimit
import Canon.Lemmas.FurtherTheory.PrestackYoneda.Restriction

/-!
# Left fibrations as colimits of corepresented ones

Let `X` be a left fibration over `S` with a point `x` whose inclusion is left anodyne, such as the
slice under a vertex with its identity.  By the Yoneda lemma maps from `X` to a left fibration `T`
are the points of `T` over the image `s` of `x`.  So `X` corepresents the fibre at `s`.  If a full
part of the left fibrations contains such an `X` for every vertex `s`, every left fibration is the
colimit of the ones of this part over it.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1 and Lemma 5.1.5.3.

## Main results

* `InfinityCat.isExtendedAt_of_isUniversalArrow`: corepresented functors to spaces.
* `InfinityFoundations.exists_isUniversalArrow_leftFibrationFibre`: the Yoneda lemma.
* `InfinityFoundations.isExtendedAt_leftFibrationCategory`: density.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open SimplicialCategory (sHom)
open InfinityCat.KanExtensions (IsExtendedAt)

noncomputable section

namespace InfinityCat

/-- **A corepresented functor to spaces** is extended from every full part that contains the
corepresenting object. -/
theorem isExtendedAt_of_isUniversalArrow {D : SSet.{u + 1}} [Quasicategory D]
    [Quasicategory kanComplexNerve.{u}] {P : D _⦋0⦌ → Prop} {G : D ⟶ kanComplexNerve.{u}}
    (d : (D.fullSubcomplex_o P : SSet.{u + 1}) _⦋0⦌)
    {η : Edge kanComplexNerve.point.{u} (G.app _ ((D.fullSubcomplex_o P).ι.app _ d))}
    (hη : IsUniversalArrow G η) (x : D _⦋0⦌) : IsExtendedAt P G x := by
  obtain ⟨v, hdv, hv, hvη⟩ := exists_isStronglyInitial_of_isUniversalArrow
    (G := (D.fullSubcomplex_o P).ι ≫ G) η (hη.comp_fullyFaithful (FullPart.isFullyFaithful_ι P))
  rw [FullPart.isExtendedAt_iff_commaCone, KanExtensions.commaCone, Category.assoc]
  exact isColimitCylinder_comma_comp
    (fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ) _ _ hdv hv η hvη hη x

end InfinityCat

namespace InfinityFoundations

variable {S : SSet.{u}} (s : S _⦋0⦌)

/-- The fibre of left fibrations at a vertex, as a simplicial functor. -/
abbrev fibreEnrichedFunctor : EnrichedFunctor SSet.{u} (SSet.LFib S)
    (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})) :=
  EnrichedFunctor.comp SSet (pullbackEnrichedFunctor (SSet.const s : Δ[0] ⟶ S))
    pointEnrichedFunctor

/-- A map over `S` from a vertex to a left fibration is a map from the point to the fibre. -/
def mapsToFibre (T : SSet.LFib S) : overSHom (Over.mk (SSet.const s : Δ[0] ⟶ S)) T.obj ⟶
    sHom (kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩) ((fibreEnrichedFunctor s).obj T) where
  app n := ↾fun σ ↦ {
    app := fun m θ ↦ ↾fun p ↦ ⟨(σ.1.app m θ p, p),
      show T.obj.hom.app m (σ.1.app m θ p) = (SSet.const s : Δ[0] ⟶ S).app m p from
        ConcreteCategory.congr_hom (σ.2 m θ) p⟩
    naturality := fun {m k} g θ ↦ by
      ext p
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact ConcreteCategory.congr_hom (σ.1.naturality g θ) p }
  naturality _ _ _ := rfl

instance isIso_mapsToFibre (T : SSet.LFib S) : IsIso (mapsToFibre s T) :=
  have : ∀ n, IsIso ((mapsToFibre s T).app n) := fun n ↦ (isIso_iff_bijective _).2 (by
    refine ⟨fun σ σ' h ↦ ?_, fun τ ↦ ?_⟩
    · refine Subtype.ext (Functor.HomObj.ext (funext₂ fun m θ ↦ ?_))
      ext p
      exact congrArg (fun z ↦ (Functor.HomObj.app z m θ p).1.1) h
    · have hp (m : SimplexCategoryᵒᵖ) (θ) (p : (Δ[0] : SSet.{u}).obj m) :
          (Functor.HomObj.app τ m θ p).1.2 = p :=
        SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
      refine ⟨⟨{
        app := fun m θ ↦ ↾fun p ↦ (Functor.HomObj.app τ m θ p).1.1
        naturality := fun {m k} g θ ↦ by
          ext p
          exact congrArg (fun z ↦ z.1.1) (ConcreteCategory.congr_hom (τ.naturality g θ) p) },
        fun m θ ↦ ?_⟩, ?_⟩
      · ext p
        exact (Functor.HomObj.app τ m θ p).2.trans
          (congrArg ((SSet.const s : Δ[0] ⟶ S).app m) (hp m θ p))
      · refine Functor.HomObj.ext (funext₂ fun m θ ↦ ?_)
        ext p
        exact Subtype.ext (Prod.ext rfl (hp m θ p).symm))
  NatIso.isIso_of_isIso_app _

variable {X : SSet.LFib S} (x : X.obj.left _⦋0⦌)

/-- A point of a left fibration, as a map from the point to its fibre. -/
def fibrePoint : kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩ ⟶
    (fibreEnrichedFunctor (X.obj.hom.app _ x)).obj X :=
  ObjectProperty.homMk (Subfunctor.lift
    (G := fibreProduct (SSet.const (X.obj.hom.app _ x) : Δ[0] ⟶ S) X.obj)
    (lift (SSet.const x) (𝟙 (Δ[0] : SSet.{u}))) (by
      rintro n _ ⟨t, rfl⟩
      exact ConcreteCategory.congr_hom (congr_app (SSet.const_comp x X.obj.hom) n) t))

/-- **The Yoneda lemma for left fibrations.**  A left fibration with a left anodyne point
corepresents the fibre at the image of this point. -/
theorem exists_isUniversalArrow_leftFibrationFibre
    (hx : leftAnodyne (SSet.const x : Δ[0] ⟶ X.obj.left)) :
    ∃ η : Edge kanComplexNerve.point.{u}
      ((leftFibrationFibre (X.obj.hom.app _ x)).app _ (CoherentNerve.vertexOf X)),
      IsUniversalArrow (leftFibrationFibre (X.obj.hom.app _ x)) η := by
  have (P Q : SSet.LFib S) : KanComplex (sHom P Q) :=
    kanComplex_overSHom P.obj Q.obj Q.property
  have (P Q : ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})) :
      KanComplex (sHom P Q) :=
    have : KanComplex Q.obj := Q.property
    inferInstanceAs (KanComplex ((ihom P.obj).obj Q.obj))
  obtain ⟨η, hη⟩ := CoherentNerve.exists_edge_precomposedEdge (fibrePoint x)
  have h := isUniversalArrow_mapOfEnriched (fibreEnrichedFunctor (X.obj.hom.app _ x)) (fibrePoint x)
    (η.ofEq rfl (CoherentNerve.eq_vertexOf_obj ((CoherentNerve.mapOfEnriched
      (fibreEnrichedFunctor _)).app _ (CoherentNerve.vertexOf X))).symm) hη fun T ↦ ?_
  · rw [KanNerveConstColimit.eq_vertexOf kanComplexNerve.point.{u}]
    exact ⟨_, h⟩
  · rw [← Functor.map_comp, HigherCat.Bridge.isWeakEquivalence_iff,
      ← Ulift.isWeakEquivalence_iff_higherCat, Ulift.isWeakEquivalence_map_iff]
    exact isWeakEquivalence_of_trivialFibrations
      (f := overSHomPrecomp (Over.homMk (SSet.const x) (SSet.const_comp _ _) :
        Over.mk (SSet.const (X.obj.hom.app _ x) : Δ[0] ⟶ S) ⟶ X.obj) T.obj ≫ mapsToFibre _ T)
      ((MorphismProperty.cancel_right_of_respectsIso (MorphismProperty.monomorphisms SSet.{u}).rlp
        _ _).2 (FurtherTheory.PrestackYoneda.trivialFibrations_overSHomPrecomp T.property _ hx))

/-- **Density.**  If a full part of the left fibrations over `S` contains for every vertex one with
a left anodyne point over it, every left fibration is the colimit of the ones of the part over
it. -/
theorem isExtendedAt_leftFibrationCategory [Quasicategory (leftFibrationCategory S)]
    {P : (leftFibrationCategory S) _⦋0⦌ → Prop}
    (hP : ∀ s : S _⦋0⦌, ∃ (X : SSet.LFib S) (x : X.obj.left _⦋0⦌), P (CoherentNerve.vertexOf X) ∧
      X.obj.hom.app _ x = s ∧ leftAnodyne (SSet.const x : Δ[0] ⟶ X.obj.left))
    (Z : (leftFibrationCategory S) _⦋0⦌) : IsExtendedAt P (𝟙 _) Z := by
  have : Quasicategory kanComplexNerve.{u} := quasicategory_infinityCategoryOfSpaces
  have : Quasicategory (SimplicialNerve S.LFib) := ‹Quasicategory (leftFibrationCategory S)›
  rw [IsExtendedAt, Category.comp_id, ← isColimitCocone_iff_isColimitCylinder]
  refine isColimitCocone_of_leftFibrationFibre (KanExtensions.ι₁_sliceCylinder P Z) fun s ↦ ?_
  obtain ⟨X, x, hX, rfl, hx⟩ := hP s
  obtain ⟨η, hη⟩ := exists_isUniversalArrow_leftFibrationFibre x hx
  exact isColimitCocone_iff_isColimitCylinder.2
    (isExtendedAt_of_isUniversalArrow ⟨CoherentNerve.vertexOf X, fun i ↦ by
      rwa [show SimplexCategory.const ⦋0⦌ _ i = 𝟙 _ from Subsingleton.elim _ _, op_id,
        Functor.map_id_apply]⟩ hη Z)

end InfinityFoundations

end

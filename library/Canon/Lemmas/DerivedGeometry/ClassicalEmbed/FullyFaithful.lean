import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.SchemeStack
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsFullyFaithful
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ReducedCocone
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints
import Canon.Lemmas.InfinityCat.DiscreteMappingSpace
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration

/-!
# Full faithfulness of the stacks of schemes

If the points of schemes map universally to derived stacks and, on ordinary algebras, by
equivalences, the functor from schemes to prestacks is fully faithful: maps between two of the
stacks are maps of the points on ordinary algebras, and these are the morphisms of schemes.

## Main results

* `DerivedGeometry.bijective_pointsVertex`: maps of points over algebras are morphisms.
* `DerivedGeometry.isFullyFaithfulToPrestacks_of_isEquivalence_schemeOnClassicalPoints`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

section Elements

variable {B : Type (u + 1)} [Category.{u} B] {F G : B ⥤ Type u}

/-- An element over an object equal to a given one is an element over the given one. -/
theorem exists_elementsMk_eq {y : G.Elements} {b : B} (h : y.1 = b) :
    ∃ a, y = G.elementsMk b a := by
  subst h
  exact ⟨y.2, rfl⟩

/-- A map over the base between the nerves of two categories of elements is that of a natural
transformation. -/
theorem exists_nerveMap_map_eq (g : (nerve F.Elements : SSet.{u + 1}) ⟶ nerve G.Elements)
    (hg : g ≫ nerveMap (CategoryOfElements.π G) = nerveMap (CategoryOfElements.π F)) :
    ∃ α : F ⟶ G, nerveMap (CategoryOfElements.map α) = g := by
  have hv : ∀ (b : B) (x : F.obj b), ∃ a,
      g.app (op ⦋0⦌) (nerveEquiv.symm (F.elementsMk b x)) =
        nerveEquiv.symm (G.elementsMk b a) := by
    intro b x
    obtain ⟨y, hy⟩ := nerveEquiv.symm.surjective
      (g.app (op ⦋0⦌) (nerveEquiv.symm (F.elementsMk b x)))
    have h : y.1 = b := congrArg (fun z : ComposableArrows B 0 => z.obj 0)
      ((congrArg ((nerveMap (CategoryOfElements.π G)).app (op ⦋0⦌)) hy).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) _))
    obtain ⟨a, rfl⟩ := exists_elementsMk_eq h
    exact ⟨a, hy.symm⟩
  choose a ha using hv
  let α : F ⟶ G :=
    { app := fun b => ↾(a b)
      naturality := fun b c f => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        let E := nerve.edgeMk (CategoryOfElements.homMk (F.elementsMk b x)
          (F.elementsMk c (F.map f x)) f rfl)
        refine (ReducedPoints.eq_of_elements_edge (f := f) ((E.map g).ofEq (ha b x) (ha c _))
          ?_).symm
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋1⦌)) E.edge).trans
          (nerveMap_app_mk₁ _ _) }
  refine ⟨α, (ReducedPoints.isDiscreteLeftFibration_elements_small G).hom_ext (hg ▸ rfl)
    fun v => ?_⟩
  obtain ⟨⟨b, x⟩, rfl⟩ := nerveEquiv.symm.surjective v
  exact (ComposableArrows.ext₀ rfl).trans (ha b x).symm

end Elements

variable {k : Type u} [CommRing k]

/-- The projection of the affine points of a scheme to their algebras. -/
abbrev schemePointsProj (X : Over (Spec (CommRingCat.of k))) :
    (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements : SSet.{u + 1}) ⟶
      nerve (CommAlgCat.{u} k) :=
  nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X))

variable {X Y : Over (Spec (CommRingCat.of k))}

/-- The map of points of a morphism, as a vertex of the space of maps over algebras. -/
def pointsVertex (f : X ⟶ Y) : (mapOver (schemePointsProj X) (schemePointsProj Y)) _⦋0⦌ :=
  ⟨fst _ _ ≫ nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f)),
    rfl⟩

/-- Maps of points over algebras are the morphisms of schemes. -/
theorem bijective_pointsVertex :
    Function.Bijective (pointsVertex : (X ⟶ Y) → _) := by
  refine ⟨fun f f' h => (bijective_whiskerLeft_algSpec X Y).injective ?_, fun σ => ?_⟩
  · refine NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun (a : _ ⟶ X) => ?_)
    let v : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements : SSet.{u + 1}) _⦋0⦌ :=
      nerveEquiv.symm (Functor.elementsMk _ R.unop.unop a)
    have e := congrArg (fun s => nerveEquiv (s.app (op ⦋0⦌) (v, stdSimplex.obj₀Equiv.symm 0)))
      (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.ext_iff.1 e).2
  · let g := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ σ.1
    have hg : g ≫ schemePointsProj Y = schemePointsProj X := by
      rw [Category.assoc, σ.2, lift_fst_assoc, Category.id_comp]
    obtain ⟨α, hα⟩ := exists_nerveMap_map_eq g hg
    let β : (algSpec (CommRingCat.of k)).op ⋙ yoneda.obj X ⟶
        (algSpec (CommRingCat.of k)).op ⋙ yoneda.obj Y :=
      { app := fun R => α.app R.unop.unop
        naturality := fun _ _ θ => α.naturality θ.unop.unop }
    obtain ⟨f, hf⟩ := (bijective_whiskerLeft_algSpec X Y).surjective β
    have hfα : (Scheme.schemePoints (CommRingCat.of k)).map f = α :=
      NatTrans.ext (funext fun R => NatTrans.congr_app hf (op (op R)))
    refine ⟨f, Subtype.ext ?_⟩
    change fst _ _ ≫ nerveMap (CategoryOfElements.map _) = σ.1
    rw [hfα, hα, ← Category.assoc, comp_lift, Category.comp_id,
      stdSimplex.isTerminalObj₀.hom_ext (fst _ _ ≫ stdSimplex.isTerminalObj₀.from _) (snd _ _),
      lift_fst_snd, Category.id_comp]

/-- **The stacks of schemes are fully faithful.**  If the points of schemes map universally to
derived stacks, by equivalences on ordinary algebras, then the spaces of maps between these
stacks are the sets of morphisms of schemes. -/
theorem isFullyFaithfulToPrestacks_of_isEquivalence_schemeOnClassicalPoints
    (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
    (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    (hcl : ∀ X, InfinityCat.IsEquivalence (schemeOnClassicalPoints (η.app X))) :
    IsFullyFaithfulToPrestacks F := by
  intro X Y
  let W : Over (animatedAlgebras k) := (F.obj Y).obj
  have hW : leftFibrations W.hom := (F.obj Y).property
  -- maps between the stacks are maps out of the points
  have hpre : InfinityCat.IsEquivalence (overSHomPrecomp (η.app X) W) :=
    (hη X).2.2 W hW (hη Y).2.1
  -- the points of the stack over ordinary algebras are those of the scheme
  have sq := isPullback_fibreProduct W.hom (animatedAlgebras.ofAlgebraFunctor k)
  let c := (fibreProduct W.hom (animatedAlgebras.ofAlgebraFunctor k)).ι ≫ snd _ _
  have hc : leftFibrations c := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hW
  have hp : IsDiscreteLeftFibration (schemePointsProj Y) :=
    ReducedPoints.isDiscreteLeftFibration_elements_small _
  have hpl := hp.leftFibrations
  let e : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements : SSet.{u + 1}) ⟶
      (fibreProduct W.hom (animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) :=
    schemeOnClassicalPoints (η.app Y)
  have hec : e ≫ c = schemePointsProj Y := rfl
  obtain ⟨-, g, hg, ⟨-, Ψ, hΨ₀, hΨ₁, hΨ, -⟩, -, Φ, hΦ₀, hΦ₁, hΦ, -⟩ :=
    (show InfinityCat.IsEquivalence e from hcl Y).isEquivalenceOver
      (leftFibrations.isCoCartesianFibration hpl) (leftFibrations.isCoCartesianFibration hc) hec
  rw [Category.id_comp] at hΨ
  have heg : e ≫ g = 𝟙 _ := by
    rw [← hΨ₁, hp.cylinder_eq Ψ hΨ, hΨ₀, ι₁_fst_assoc]
  rw [Category.assoc, hec, hg] at hΦ
  have hw := mapOver.isWeakEquivalence_postcomp (schemePointsProj X) g hg e hec Φ hΦ₀ hΦ₁ hΦ
    Ψ hΨ₀ hΨ₁ hΨ
  have he : HigherCat.IsWeakEquivalence (mapOver.postcomp (schemePointsProj X) e hec) := by
    refine HigherCat.IsWeakEquivalence.of_comp_right hw ?_
    rw [mapOver.postcomp_comp, mapOver.postcomp_id _ _ _ heg]
    exact HigherCat.isWeakEquivalence_of_isIso _
  -- so the space of maps out of the points is the set of morphisms
  let v : ULift.{u + 1} (X ⟶ Y) → (mapOver (schemePointsProj X) (schemePointsProj Y)) _⦋0⦌ :=
    fun f => pointsVertex f.down
  have hS := hp.isIso_sigmaDesc_mapOver v (bijective_pointsVertex.comp Equiv.ulift.bijective)
  let Θ : mapOver (schemePointsProj X) (schemePointsProj Y) ⟶
      overSHom ((schemeOrdinaryPoints k).obj X) W :=
    mapOver.postcomp _ e hec ≫ (mapOverIsoOfIsPullback sq (schemePointsProj X)).hom ≫
      (overSHomIsoMapOver ((schemeOrdinaryPoints k).obj X) W).inv
  have := hpl.kanComplex_mapOver (schemePointsProj X)
  have := leftFibrations.kanComplex_mapOver hc (schemePointsProj X)
  have := leftFibrations.kanComplex_mapOver hW
    (schemePointsProj X ≫ animatedAlgebras.ofAlgebraFunctor k)
  have := kanComplex_overSHom ((schemeOrdinaryPoints k).obj X) W hW
  have : KanComplex (mapOver ((schemeOrdinaryPoints k).obj X).hom W.hom) :=
    leftFibrations.kanComplex_mapOver hW _
  have : IsIso (overSHomIsoMapOver ((schemeOrdinaryPoints k).obj X) W).inv :=
    ⟨_, Iso.inv_hom_id _, Iso.hom_inv_id _⟩
  have hi := isEquivalence_of_isIso (overSHomIsoMapOver ((schemeOrdinaryPoints k).obj X) W).inv
  have hΘ : InfinityCat.IsEquivalence Θ :=
    ((isEquivalence_iff_isWeakEquivalence _).2 he).comp ((isEquivalence_of_isIso _).comp hi)
  let S : (∐ fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}) ⟶
      mapOver (schemePointsProj X) (schemePointsProj Y) :=
    Sigma.desc fun f => (SSet.unitHomEquiv _).symm (v f)
  have : IsIso S := hS
  have := quasicategory_of_iso (asIso S).symm
  have key : (Sigma.desc fun f : ULift.{u + 1} (X ⟶ Y) => eHomEquiv SSet (F.map f.down)) ≫
      overSHomPrecomp (η.app X) W = S ≫ Θ := by
    refine Sigma.hom_ext _ _ fun f => ?_
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc]
    refine (cancel_mono (overSHomIsoMapOver ((schemeOrdinaryPoints k).obj X) W).hom).1 ?_
    simp only [Θ, Category.assoc]
    refine (SSet.unitHomEquiv _).injective (Subtype.ext ?_)
    change fst _ _ ≫ (η.app X).left ≫ (F.map f.down).hom.left =
      fst _ _ ≫ ((schemeOrdinaryPoints k).map f.down).left ≫ (η.app Y).left
    exact congrArg (fun m => fst _ _ ≫ m)
      (congrArg CommaMorphism.left (η.naturality f.down)).symm
  exact hpre.of_comp_right (key ▸ (isEquivalence_of_isIso S).comp hΘ)

end DerivedGeometry

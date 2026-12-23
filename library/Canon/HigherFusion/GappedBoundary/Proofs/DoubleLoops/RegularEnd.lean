/-
The endomorphisms of the regular module category in a presented 3-category.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TwoReading
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalObject
import Canon.Lemmas.FusionFieldTheory.Dualizable.PureTensors
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.EvaluationNat
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.Monoidal

/-!
# Endomorphisms of the regular module category

Let `C` be a finite tensor category and `P` a presentation of a 3-category of finite tensor
categories.  In the homotopy bicategory of the 1-morphisms from `Vect` to `C` the endomorphisms
of the regular module category `C` are, monoidally, `C` in the opposite order of composition, and
the 1-morphisms out of it are the objects of the target bimodule category, composition being the
action.  The presentation records composites without their associators; the associator is pinned
by the arrow module of a generator.

* `HigherFusion.regularEnd`: the equivalence.
* `HigherFusion.regularHom`: 1-morphisms out of the regular module category.
* `HigherFusion.regularActIso`: composition is the action.
* `HigherFusion.exists_monoidal_regularEnd`: the equivalence is monoidal, and acting twice at
  the triples `(0, x, 0)` is the associator.
-/

open CategoryTheory MonoidalCategory TensorCat HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Coherence
open HigherFusion.ArrowModule
open scoped MonoidalRightAction CategoryTheory.Prod

noncomputable section

namespace HigherFusion

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) (C : FinTensorCat.{w, w, w + 1} k)

/-- The generator of the regular module category. -/
abbrev regularUnit : (vectRegular C).carrier :=
  (𝟙_ C.carrier : C.carrier)

instance isEquivalence_orbit_regularUnit : (orbit (regularUnit C)).IsEquivalence := by
  let e : 𝟭 C.carrier ≅ orbit (regularUnit C) :=
    NatIso.ofComponents (fun c : C.carrier => (λ_ c).symm)
      fun {c d : C.carrier} g => leftUnitor_inv_naturality g
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ e
    (CategoryTheory.Equivalence.refl (C := C.carrier)).isEquivalence_functor

variable {C} (N : FinBimodCat k (FinTensorCat.vect k) C)

instance isEquivalence_evalAt_regularUnit : (evalAt N (regularUnit C)).IsEquivalence where
  essSurj := ⟨fun b => by
    obtain ⟨f, hf⟩ := exists_vectRegular_hom (N := N) b
    exact ⟨f, ⟨(hf (𝟙_ C.carrier)).some ≪≫ ρᵣ b⟩⟩⟩

instance isEquivalence_endCoord_regularUnit : (endCoord (regularUnit C)).IsEquivalence := by
  unfold endCoord
  infer_instance

variable (C) in
/-- The objects of `C` as endomorphisms of the regular module category. -/
def regularEnd : C.carrier ⥤ (EndMonoidal (twoPt P (vectRegular C)))ᴹᵒᵖ :=
  (endCoord (regularUnit C)).inv ⋙ twoLabelFunctor P (vectRegular C) (vectRegular C) ⋙
    mopFunctor _

variable (C) in
instance isEquivalence_regularEnd : (regularEnd P C).IsEquivalence := by
  have : (mopFunctor (twoPt P (vectRegular C) ⟶ twoPt P (vectRegular C))).IsEquivalence :=
    (MonoidalOpposite.mopEquiv _).isEquivalence_functor
  unfold regularEnd
  infer_instance

/-- The objects of a bimodule category as 1-morphisms out of the regular one. -/
def regularHom : N.carrier ⥤ (twoPt P (vectRegular C) ⟶ twoPt P N) :=
  (evalAt N (regularUnit C)).inv ⋙ twoLabelFunctor P (vectRegular C) N

instance isEquivalence_regularHom : (regularHom P N).IsEquivalence := by
  unfold regularHom
  infer_instance

/-- Composition of bimodule functors is, naturally, composition of their images. -/
def labelCompIso (M Q R : FinBimodCat k (FinTensorCat.vect k) C) :
    (twoLabelFunctor P M Q).prod (twoLabelFunctor P Q R) ⋙
        Functor.uncurry.obj (Bicategory.precomposing (twoPt P M) (twoPt P Q) (twoPt P R)) ≅
      Functor.uncurry.obj (Bicategory.precomposing M Q R) ⋙ twoLabelFunctor P M R :=
  NatIso.ofComponents (fun p => (exists_twoCompIso P M Q R).choose p.1 p.2) fun u =>
    (congrArg (· ≫ _) (horHom_eq _ _ _).symm).trans
      ((exists_twoCompIso P M Q R).choose_spec u.1 u.2)

attribute [local instance] precompAction

/-- Composition with the endomorphisms of the regular module category is the action. -/
def regularActIso :
    (regularEnd P C).prod (regularHom P N) ⋙ Functor.uncurry.obj
        (MonoidalRightAction.curriedAction (EndMonoidal (twoPt P (vectRegular C)))ᴹᵒᵖ
          (twoPt P (vectRegular C) ⟶ twoPt P N)) ≅
      Functor.uncurry.obj (MonoidalRightAction.curriedAction C.carrier N.carrier) ⋙
        regularHom P N :=
  let i := (endCoord (regularUnit C)).inv.prod (evalAt N (regularUnit C)).inv
  let e := Functor.isoWhiskerLeft
      (i ⋙ (twoLabelFunctor P (vectRegular C) (vectRegular C)).prod
        (twoLabelFunctor P (vectRegular C) N))
      (precompActionNatIso (twoPt P (vectRegular C)) (twoPt P N)) ≪≫
    Functor.isoWhiskerLeft i
      (labelCompIso P (vectRegular C) (vectRegular C) N ≪≫
        Functor.isoWhiskerLeft
          (Functor.uncurry.obj (Bicategory.precomposing (vectRegular C) (vectRegular C) N))
          ((Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
            (evalAt N (regularUnit C)).asEquivalence.unitIso
            (twoLabelFunctor P (vectRegular C) N)) ≪≫
        Functor.isoWhiskerRight (evalCompNatIso N (regularUnit C)) (regularHom P N)) ≪≫
    Functor.isoWhiskerRight
      (NatIso.prod (endCoord (regularUnit C)).asEquivalence.counitIso
        (evalAt N (regularUnit C)).asEquivalence.counitIso)
      (Functor.uncurry.obj (MonoidalRightAction.curriedAction C.carrier N.carrier) ⋙
        regularHom P N)
  NatIso.ofComponents (fun p => e.app p) fun u => e.hom.naturality u

variable (C) in
/-- The equivalence takes tensor products to tensor products. -/
def regularTensorIso :
    (regularEnd P C).prod (regularEnd P C) ⋙ tensor _ ≅
      tensor C.carrier ⋙ regularEnd P C :=
  let j := (endCoord (regularUnit C)).inv.prod (endCoord (regularUnit C)).inv
  let s := CategoryTheory.Prod.swap C.carrier C.carrier
  let e := Functor.isoWhiskerLeft ((regularEnd P C).prod (regularEnd P C))
      (MonoidalOpposite.tensorIso _) ≪≫
    Functor.isoWhiskerLeft (s ⋙ j)
      (Functor.isoWhiskerRight (labelCompIso P (vectRegular C) (vectRegular C)
          (vectRegular C)) (mopFunctor _) ≪≫
        Functor.isoWhiskerLeft
          (Functor.uncurry.obj (Bicategory.precomposing (vectRegular C) (vectRegular C)
            (vectRegular C)))
          ((Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
            (endCoord (regularUnit C)).asEquivalence.unitIso
            (twoLabelFunctor P (vectRegular C) (vectRegular C) ⋙ mopFunctor _)) ≪≫
        Functor.isoWhiskerRight (coordCompNatIso (regularUnit C)) (regularEnd P C)) ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft s (NatIso.prod (endCoord (regularUnit C)).asEquivalence.counitIso
        (endCoord (regularUnit C)).asEquivalence.counitIso))
      (CategoryTheory.Prod.swap C.carrier C.carrier ⋙ tensor C.carrier ⋙ regularEnd P C)
  NatIso.ofComponents (fun p => e.app p) fun u => e.hom.naturality u

section Naturality

variable {A₀ A₁ B₀ B₁ D₀ D₁ : Type*} [Category* A₀] [Category* A₁] [Category* B₀] [Category* B₁]
  [Category* D₀] [Category* D₁] {F : A₀ ⥤ A₁} {G : B₀ ⥤ B₁} {K : D₀ ⥤ D₁}
  {T₁ : A₁ ⥤ B₁ ⥤ D₁} {T₀ : A₀ ⥤ B₀ ⥤ D₀}

/-- Naturality of a comparison of bifunctors in the second variable alone. -/
theorem map_comp_app_of_uncurry
    (σ : F.prod G ⋙ Functor.uncurry.obj T₁ ≅ Functor.uncurry.obj T₀ ⋙ K) (a : A₀) {b b' : B₀}
    (g : b ⟶ b') :
    (T₁.obj (F.obj a)).map (G.map g) ≫ σ.hom.app (a, b') =
      σ.hom.app (a, b) ≫ K.map ((T₀.obj a).map g) := by
  simpa using σ.hom.naturality ((𝟙 a ×ₘ g) : (a, b) ⟶ (a, b'))

/-- Naturality of a comparison of bifunctors in the first variable alone. -/
theorem app_map_comp_of_uncurry
    (σ : F.prod G ⋙ Functor.uncurry.obj T₁ ≅ Functor.uncurry.obj T₀ ⋙ K) {a a' : A₀}
    (g : a ⟶ a') (b : B₀) :
    (T₁.map (F.map g)).app (G.obj b) ≫ σ.hom.app (a', b) =
      σ.hom.app (a, b) ≫ K.map ((T₀.map g).app b) := by
  simpa using σ.hom.naturality ((g ×ₘ 𝟙 b) : (a, b) ⟶ (a', b))

end Naturality

attribute [local instance] rightAction

variable {X : C.carrier}

/-- The objects of the arrow module as 1-morphisms out of the regular module category. -/
abbrev pairArrow : FusionFieldTheory.Coherence.Pairs C.carrier X ⥤
    (twoPt P (vectRegular C) ⟶ twoPt P (bimodule X)) :=
  regularHom P (bimodule X)

instance isEquivalence_pairArrow : (pairArrow P (X := X)).IsEquivalence :=
  isEquivalence_regularHom P (bimodule X)

/-- Composition is the action on the arrow module. -/
abbrev arrowActIso (n : FusionFieldTheory.Coherence.Pairs C.carrier X) (c : C.carrier) :
    (pairArrow P).obj n ⊙ᵣ (regularEnd P C).obj c ≅ (pairArrow P).obj (n ⊙ᵣ c) :=
  (regularActIso P (bimodule X)).app (c, n)

/-- The equivalence with the endomorphisms of the regular module category is monoidal, and acting
twice at the triples `(0, x, 0)` is the associator. -/
theorem exists_monoidal_regularEnd (hX : GeneratesByRetracts X) :
    ∃ _ : (regularEnd P C).Monoidal, ∀ x c d : C.carrier,
      (twice (regularEnd P C) (pairArrow P) (Functor.Monoidal.μIso (regularEnd P C))
        (arrowActIso P) ((incl X).obj x) c d).right = (α_ x c d).hom :=
  exists_monoidal hX.isSeparator (regularEnd P C) (pairArrow P)
    (fun c d => (regularTensorIso P C).app (c, d)) (arrowActIso P)
    (fun f c => map_comp_app_of_uncurry (regularActIso P (bimodule X)) c f)
    (fun n _ _ g => app_map_comp_of_uncurry (regularActIso P (bimodule X)) g n)
    (fun g d => by simpa using (regularTensorIso P C).hom.naturality (g ×ₘ 𝟙 d))
    (fun c _ _ g => by simpa using (regularTensorIso P C).hom.naturality (𝟙 c ×ₘ g))

end HigherFusion

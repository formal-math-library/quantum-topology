import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SemiLevels
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedHomTransport
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InjectiveRestriction

/-!
# The modules of maps of values over a smooth nerve

Along the levels of an atlas let maps of rings from a second functor make pushout squares along
the injections.  The maps out of the values of a section with supported values are then cartesian
modules over the nerve of that functor, the rings acting through one family of scalars of these
values, the actions of degree zero homology.  These are the modules entering the detection by
twists of the source.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 7.2 and Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.exists_addEquiv_supportedHomSystem_scalars`
* `DerivedGeometry.Prestack.exists_semiLevelScalars`
* `DerivedGeometry.Prestack.exists_nerveModule_semiLevelScalars`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.FreeSections
open DerivedGeometry.tuplePower
open DerivedGeometry.SupportConditions (NerveModule)

attribute [local instance] uliftCategory

noncomputable section

namespace CategoryTheory.Iso

/-- Actions that correspond along all maps are carried over to one action. -/
theorem conjScalars_eq_of_comm {C : Type*} [Category C] [Preadditive C] {B₀ : Type*} [CommRing B₀]
    {X Y Y' : C} (c : X ≅ Y) (c' : X ≅ Y') {β : B₀ →+* End Y} {β' : B₀ →+* End Y'} (s : B₀)
    (h : ∀ n : Y ⟶ Y', β s ≫ n = n ≫ β' s) : c.conjScalars β s = c'.conjScalars β' s :=
  (cancel_mono c'.hom).1 ((Iso.conjScalars_comp_of_comm c h c'.hom).trans
    (c'.conjScalars_comp_hom β' s).symm)

end CategoryTheory.Iso

namespace CategoryTheory

/-- An identification of maps through a functor carries endomorphisms of the source along. -/
theorem Functor.symm_comp_of_conj {C C' : Type*} [Category C] [Category C'] [Preadditive C]
    [Preadditive C'] (J : C ⥤ C') {a b : C} {a' b' : C'} (ha : J.obj a = a') (hb : J.obj b = b')
    (Φ : (a ⟶ b) ≃+ (a' ⟶ b'))
    (hΦ : ∀ f, Φ f = eqToHom ha.symm ≫ J.map f ≫ eqToHom hb) (s : End a) (γ : End a')
    (hs : eqToHom ha.symm ≫ J.map s ≫ eqToHom ha = γ) (g : a' ⟶ b') :
    Φ.symm (γ ≫ g) = s ≫ Φ.symm g := by
  subst ha hb hs
  refine Φ.symm_apply_eq.2 ((hΦ _).trans ?_).symm
  have h := (hΦ _).symm.trans (Φ.apply_symm_apply g)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  rw [J.map_comp, h]

end CategoryTheory

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  (hN : IsConicalSupportCondition Y N)
  (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
    (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
  (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
    (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
      Function.Bijective (DG.tangentClassMap φ))
  {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
  (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
  [Quasicategory (smoothPoints Y : SSet.{u + 1})] [InnerFibration q]

section

variable {D : Type (u + 1)} [Category.{u + 1} D] {j : nerve D ⟶ (smoothPoints Y : SSet.{u + 1})}
  {σx σF : nerve D ⟶ Z} (hσx : σx ≫ q = j) (hσF : σF ≫ q = j)
  (hxc : ∀ {d d' : D} (l : d ⟶ d'), IsCoCartesianEdge q (σx.app _ (nerve.edgeMk l).edge))
  (hFc : ∀ {d d' : D} (l : d ⟶ d'), IsCoCartesianEdge q (σF.app _ (nerve.edgeMk l).edge))
  (hx : ∀ d, ∃ b, Nonempty (nerveSectionObj σx hσx d ≅
    HomotopyCategory.mk ((fibreMap i hi.2.2.2.1.choose _).app (op ⦋0⦌) b)))
  {A U : FintypeCat.{0} ⥤ CommRingCat.{u}} {pt : ∀ (S : FintypeCat.{0}) [Nonempty S], D}
  {arr : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T),
    Function.Injective g → (pt S ⟶ pt T)}
  (harr : ∀ {S T R : FintypeCat.{0}} [Nonempty S] [Nonempty T] [Nonempty R] (g : S ⟶ T)
    (g' : T ⟶ R) (hg : Function.Injective g) (hg' : Function.Injective g')
    (h : Function.Injective (g ≫ g')), arr (g ≫ g') h = arr g hg ≫ arr g' hg')
  (ρ : ∀ (S : FintypeCat.{0}) [Nonempty S],
    U.obj S ≃+* CommDGAlgCat.zeroHomology (levelAlgebra j (pt S)).1)
  (hρ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
    (hg : Function.Injective g) (φ : (levelAlgebra j (pt S)).1 ⟶ (levelAlgebra j (pt T)).1),
    (algebraEdge φ).edge =
        (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk (arr g hg)).edge) →
      ∀ r, ρ T (U.map g r) = (CommDGAlgCat.zeroHomologyMap φ).toRingHom (ρ S r))
  (τ : ∀ (S : FintypeCat.{0}) [Nonempty S], A.obj S →+* U.obj S)
  (hτ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T), Function.Injective g →
    IsPushout (A.map g) (CommRingCat.ofHom (τ S)) (CommRingCat.ofHom (τ T)) (U.map g))

include hN hfin hrel hxc hFc hx harr hρ hτ in
/-- **The maps between the values as an injective system over the second rings**, scalars acting
on the first values through the actions of degree zero homology. -/
theorem exists_addEquiv_supportedHomSystem_scalars :
    letI : ∀ d : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
        (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
      fun _ => indFibrePreadditive hnoeth hi _
    ∃ (H : SupportConditions.InjectiveSystem A) (e : ∀ (S : FintypeCat.{0}) [Nonempty S],
        H.obj S ≃+ (nerveSectionObj σx hσx (pt S) ⟶ nerveSectionObj σF hσF (pt S))),
      (∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T) (hg : Function.Injective g)
        z, e T (H.map g hg z) = SupportConditions.sectionMap hσx hσF hxc (arr g hg) (e S z)) ∧
      ∀ (S : FintypeCat.{0}) [Nonempty S] (M : SemifreeModule (levelAlgebra j (pt S)).1.obj)
        (hM : IsSupportedPair j N (pt S) ⟨levelAlgebra j (pt S), M⟩)
        (c : nerveSectionObj σx hσx (pt S) ≅ pairValue hi.2.2.2.1.choose hM) (r : A.obj S) z,
        e S (r • z) = c.conjScalars (pairScalars hi.2.2.2.1.choose hM hi.2.2.2.1.choose_spec)
          (ρ S (τ S r)) ≫ e S z := by
  let : ∀ d : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  have : ∀ (S : FintypeCat.{0}) [Nonempty S], Small.{u}
      (nerveSectionObj σx hσx (pt S) ⟶ nerveSectionObj σF hσF (pt S)) := fun S _ => by
    obtain ⟨M, hM, ⟨c⟩⟩ := exists_iso_pairValue hi.2.2.2.1.choose (hx (pt S))
    exact small_hom_of_iso_pairValue _ hi.2.2.2.1.choose_spec hM c _
  let G := supportedHomSystem hN hnoeth hfin hrel hi hσx hσF hxc hFc hx U harr ρ hρ
  let eG : ∀ (S : FintypeCat.{0}) [Nonempty S],
      G.obj S ≃+ (nerveSectionObj σx hσx (pt S) ⟶ nerveSectionObj σF hσF (pt S)) :=
    fun S _ => Shrink.addEquiv
  have heG : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
      (hg : Function.Injective g) z,
      eG T (G.map g hg z) = SupportConditions.sectionMap hσx hσF hxc (arr g hg) (eG S z) :=
    fun {S T} _ _ g hg z => Equiv.apply_symm_apply (equivShrink _).symm _
  have hlin : ∀ (S : FintypeCat.{0}) [Nonempty S]
      (M : SemifreeModule (levelAlgebra j (pt S)).1.obj)
      (hM : IsSupportedPair j N (pt S) ⟨levelAlgebra j (pt S), M⟩)
      (c : nerveSectionObj σx hσx (pt S) ≅ pairValue hi.2.2.2.1.choose hM) (r : U.obj S) z,
      eG S (r • z) = c.conjScalars (pairScalars hi.2.2.2.1.choose hM hi.2.2.2.1.choose_spec)
        (ρ S r) ≫ eG S z := fun S _ M hM c r z => by
    refine (Equiv.apply_symm_apply (equivShrink _).symm _).trans ?_
    exact congrArg (fun m : End (nerveSectionObj σx hσx (pt S)) => m ≫ eG S z)
      (Iso.conjScalars_eq_of_comm _ c _ fun n => pairScalars_comm _ _ hM _ _ n)
  obtain ⟨H, e', he'map, he'smul⟩ := G.exists_restrict τ hτ
  refine ⟨H, fun S _ => (e' S).trans (eG S), fun {S T} _ _ g hg z => ?_,
    fun S _ M hM c r z => ?_⟩
  · exact (congrArg (eG T) (he'map g hg z)).trans (heG g hg _)
  · exact (congrArg (eG S) (he'smul S r z)).trans (hlin S M hM c _ _)

end

/-! ### Along the levels of the semisimplices -/

variable {A R : FintypeCat.{0} ⥤ CommRingCat.{u}}
  (j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))
  [InnerFibration (Limits.pullback.snd q (semiLevels.{u} ≫ j))]
  [∀ b : ULift.{u + 1} SemiSimplexCategory, Preadditive ((truncation 2).obj
    (InfinityCat.fibre (Limits.pullback.snd q (semiLevels.{u} ≫ j)) (nerveEquiv.symm b) :
      SSet.{u + 1})).HomotopyCategory]
  {σx : nerve InjectiveIndex.{u} ⟶ Z} (hσx : σx ≫ q = j)
  (hxc : ∀ {d d' : InjectiveIndex.{u}} (l : d ⟶ d'),
    IsCoCartesianEdge q (σx.app _ (nerve.edgeMk l).edge))
  (hx : ∀ d, ∃ b, Nonempty (nerveSectionObj σx hσx d ≅
    HomotopyCategory.mk ((fibreMap i hi.2.2.2.1.choose _).app (op ⦋0⦌) b)))
  {x : (sectionsIn (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ : SSet.{u + 1}) _⦋0⦌}
  (hxσ : (homVertexEquiv (nerve (ULift.{u + 1} SemiSimplexCategory))
      (Limits.pullback q (semiLevels.{u} ≫ j))).symm x.1 ≫
      Limits.pullback.fst q (semiLevels.{u} ≫ j) =
    semiLevels.{u} ≫ σx)
  (hxp : ∀ {c d : ULift.{u + 1} SemiSimplexCategory} (θ : c ⟶ d),
    (indexFunctor (Limits.pullback.snd q (semiLevels.{u} ≫ j))).IsStronglyCocartesian θ
      (((valueArrows _ Set.univ).arrow θ).app (HomotopyCategory.mk x)))
  (ρ : ∀ (S : FintypeCat.{0}) [Nonempty S],
    R.obj S ≃+* CommDGAlgCat.zeroHomology (levelAlgebra j (pointIndex S)).1)
  (τ : ∀ (S : FintypeCat.{0}) [Nonempty S], A.obj S →+* R.obj S)
  (hadd : letI : ∀ d, Preadditive ((truncation 2).obj (InfinityCat.fibre q
        (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
      fun _ => indFibrePreadditive hnoeth hi _
    ∀ b : ULift.{u + 1} SemiSimplexCategory,
      (mapHo (levelFibreIso (q := q) (j := j) semiLevels_app_vertex b).hom).Additive)

omit [Quasicategory (smoothPoints Y : SSet.{u + 1})] in
include hxc hx hxσ hxp hadd in
/-- **The scalars of the values at the semisimplices.** -/
theorem exists_semiLevelScalars :
    letI : ∀ d, Preadditive ((truncation 2).obj (InfinityCat.fibre q
        (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
      fun _ => indFibrePreadditive hnoeth hi _
    ∃ σ : ∀ n : ℕ, A.obj (FintypeCat.ofSimplex.obj ⦋n⦌) →
        End ((mapHo (value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ
          (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory))).obj (HomotopyCategory.mk x)),
      ∀ (n : ℕ) (M : SemifreeModule
          (levelAlgebra j (pointIndex (FintypeCat.ofSimplex.obj ⦋n⦌))).1.obj)
        (hM : IsSupportedPair j N (pointIndex (FintypeCat.ofSimplex.obj ⦋n⦌)) ⟨_, M⟩)
        (c : nerveSectionObj σx hσx (pointIndex (FintypeCat.ofSimplex.obj ⦋n⦌)) ≅
          pairValue hi.2.2.2.1.choose hM) (r : A.obj (FintypeCat.ofSimplex.obj ⦋n⦌)),
        eqToHom (congrArg hoObj (levelFibreIso_value semiLevels_app_vertex hσx hxσ
            (ULift.up ⦋n⦌ₛ))).symm ≫
          (mapHo (levelFibreIso (q := q) (j := j) semiLevels_app_vertex
            (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory)).hom).map (σ n r) ≫
          eqToHom (congrArg hoObj (levelFibreIso_value semiLevels_app_vertex hσx hxσ
            (ULift.up ⦋n⦌ₛ))) =
        c.conjScalars (pairScalars hi.2.2.2.1.choose hM hi.2.2.2.1.choose_spec)
          (ρ _ (τ _ r)) := by
  let : ∀ d, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  obtain ⟨Φ, hΦ, -⟩ := exists_addEquiv_transportMap semiLevels_app_vertex hadd semiLevels_app_edge
    hσx hσx hxc hxσ hxσ hxp
  choose M hM hc using fun n : ℕ => exists_iso_pairValue hi.2.2.2.1.choose
    (hx (pointIndex (FintypeCat.ofSimplex.obj ⦋n⦌)))
  refine ⟨fun n r => (Φ (ULift.up ⦋n⦌ₛ)).symm ((hc n).some.conjScalars
    (pairScalars hi.2.2.2.1.choose (hM n) hi.2.2.2.1.choose_spec) (ρ _ (τ _ r))),
    fun n M' hM' c r => ?_⟩
  refine (hΦ _ _).symm.trans (((Φ _).apply_symm_apply _).trans ?_)
  exact Iso.conjScalars_eq_of_comm _ c _ fun m => pairScalars_comm _ _ hM' _ _ m

variable (hρ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
    (hg : Function.Injective g)
    (φ : (levelAlgebra j (pointIndex S)).1 ⟶ (levelAlgebra j (pointIndex T)).1),
    (algebraEdge φ).edge =
        (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk (pointIndexHom g hg)).edge) →
      ∀ r, ρ T (R.map g r) = (CommDGAlgCat.zeroHomologyMap φ).toRingHom (ρ S r))
  (hτ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T), Function.Injective g →
    IsPushout (A.map g) (CommRingCat.ofHom (τ S)) (CommRingCat.ofHom (τ T)) (R.map g))
  (σ : ∀ n : ℕ, A.obj (FintypeCat.ofSimplex.obj ⦋n⦌) →
    End ((mapHo (value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ
      (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory))).obj (HomotopyCategory.mk x)))
  (hσ : letI : ∀ d, Preadditive ((truncation 2).obj (InfinityCat.fibre q
        (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
      fun _ => indFibrePreadditive hnoeth hi _
    ∀ (n : ℕ) (M : SemifreeModule
        (levelAlgebra j (pointIndex (FintypeCat.ofSimplex.obj ⦋n⦌))).1.obj)
      (hM : IsSupportedPair j N (pointIndex (FintypeCat.ofSimplex.obj ⦋n⦌)) ⟨_, M⟩)
      (c : nerveSectionObj σx hσx (pointIndex (FintypeCat.ofSimplex.obj ⦋n⦌)) ≅
        pairValue hi.2.2.2.1.choose hM) (r : A.obj (FintypeCat.ofSimplex.obj ⦋n⦌)),
      eqToHom (congrArg hoObj (levelFibreIso_value semiLevels_app_vertex hσx hxσ
          (ULift.up ⦋n⦌ₛ))).symm ≫
        (mapHo (levelFibreIso (q := q) (j := j) semiLevels_app_vertex
          (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory)).hom).map (σ n r) ≫
        eqToHom (congrArg hoObj (levelFibreIso_value semiLevels_app_vertex hσx hxσ
          (ULift.up ⦋n⦌ₛ))) =
      c.conjScalars (pairScalars hi.2.2.2.1.choose hM hi.2.2.2.1.choose_spec) (ρ _ (τ _ r)))
  {σF : nerve InjectiveIndex.{u} ⟶ Z} (hσF : σF ≫ q = j)
  (hFc : ∀ {d d' : InjectiveIndex.{u}} (l : d ⟶ d'),
    IsCoCartesianEdge q (σF.app _ (nerve.edgeMk l).edge))
  {y : (sectionsIn (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ : SSet.{u + 1}) _⦋0⦌}
  (hyσ : (homVertexEquiv (nerve (ULift.{u + 1} SemiSimplexCategory))
      (Limits.pullback q (semiLevels.{u} ≫ j))).symm y.1 ≫
      Limits.pullback.fst q (semiLevels.{u} ≫ j) =
    semiLevels.{u} ≫ σF)

set_option maxHeartbeats 800000 in -- the identifications of fibres unfold slowly
include hN hfin hrel hx hxc hxσ hxp hadd hρ hτ hσ hσF hFc hyσ in
/-- **The maps between the values as a cartesian module over the second rings**, linear in the
scalars of the values of the source. -/
theorem exists_nerveModule_semiLevelScalars :
    ∃ M : NerveModule A, SupportConditions.NerveModule.IsCartesian M ∧
      ∃ E : ∀ n : ℕ, (NerveModule.eval A (FintypeCat.ofSimplex.obj ⦋n⦌)).obj M ≃+
          ((mapHo (value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ
              (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory))).obj (HomotopyCategory.mk x) ⟶
            (mapHo (value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ
              (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory))).obj (HomotopyCategory.mk y)),
        (∀ n r z, E n (r • z) = σ n r ≫ E n z) ∧
        ∀ (n : ℕ) (l : Fin (n + 2)) z,
          E (n + 1) (NerveModule.transition M
              (FintypeCat.ofSimplex.map (SimplexCategory.δ l)) z) =
            (valueArrows _ Set.univ).transportMap (isFibreModel_fibreι _) hxp
              ((ULift.upFunctor : SemiSimplexCategory ⥤ _).map (SemiSimplexCategory.semiFace l))
              (HomotopyCategory.mk y) (E n z) := by
  let : ∀ d, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  obtain ⟨H, e, hemap, helin⟩ := exists_addEquiv_supportedHomSystem_scalars hN hnoeth hfin hrel hi
    hσx hσF hxc hFc hx (pt := fun S _ => pointIndex S) (arr := fun g hg => pointIndexHom g hg)
    (fun g g' hg hg' h => pointIndexHom_comp g g' hg hg' h) ρ hρ τ hτ
  obtain ⟨Φ, hΦ, hΦθ⟩ := exists_addEquiv_transportMap semiLevels_app_vertex hadd
    semiLevels_app_edge hσx hσF hxc hxσ hyσ hxp
  refine ⟨H.nerveModule, H.isCartesian_nerveModule, fun n =>
    ((H.valueEquiv (FintypeCat.ofSimplex.obj ⦋n⦌)).toAddEquiv.trans
      (e (FintypeCat.ofSimplex.obj ⦋n⦌))).trans (Φ (ULift.up ⦋n⦌ₛ)).symm,
    fun n r z => ?_, fun n l z => ?_⟩
  · obtain ⟨M, hM, ⟨c⟩⟩ := exists_iso_pairValue hi.2.2.2.1.choose
      (hx (pointIndex (FintypeCat.ofSimplex.obj ⦋n⦌)))
    refine (congrArg (Φ (ULift.up ⦋n⦌ₛ)).symm
      ((congrArg (e _) (map_smul (H.valueEquiv _) r z)).trans (helin _ M hM c r _))).trans ?_
    exact Functor.symm_comp_of_conj
      (a := (mapHo (value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ
        (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory))).obj (HomotopyCategory.mk x))
      (b := (mapHo (value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ
        (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory))).obj (HomotopyCategory.mk y))
      (mapHo (levelFibreIso (q := q) (j := j) semiLevels_app_vertex
        (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory)).hom)
      (congrArg hoObj (levelFibreIso_value semiLevels_app_vertex hσx hxσ _))
      (congrArg hoObj (levelFibreIso_value semiLevels_app_vertex hσF hyσ _))
      (Φ (ULift.up ⦋n⦌ₛ)) (hΦ _) (σ n r) _ (hσ n M hM c r) _
  · have hface : ∀ g, SupportConditions.sectionMap hσx hσF hxc
        (pointIndexHom (FintypeCat.ofSimplex.map (SimplexCategory.δ l))
          (injective_ofSimplex_δ l)) g =
        SupportConditions.sectionMap hσx hσF hxc (semiIndex.map
          ((ULift.upFunctor : SemiSimplexCategory ⥤ ULift.{u + 1} SemiSimplexCategory).map
            (SemiSimplexCategory.semiFace l))) g := fun g => by
      rw [semiIndex_map_face n l (injective_ofSimplex_δ l)]
      rfl
    refine (congrArg (Φ (ULift.up ⦋n + 1⦌ₛ)).symm
      ((congrArg (e _) (H.valueEquiv_transition _ (injective_ofSimplex_δ l) z)).trans
        (hemap _ (injective_ofSimplex_δ l) _))).trans ?_
    refine (Φ (ULift.up ⦋n + 1⦌ₛ)).symm_apply_eq.2 (Eq.trans ?_ (hΦθ _ _).symm)
    refine (hface _).trans (congrArg (SupportConditions.sectionMap hσx hσF hxc _) ?_)
    exact ((Φ (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory)).apply_symm_apply
      (e _ (H.valueEquiv (FintypeCat.ofSimplex.obj ⦋n⦌) z))).symm

end DerivedGeometry.Prestack

end

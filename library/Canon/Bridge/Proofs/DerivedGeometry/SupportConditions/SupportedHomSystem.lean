import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedFibres
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedModulesFamily
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FibrewiseStable
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedBaseChange
import Canon.Lemmas.InfinityCat.Stable.AdditiveTransport

/-!
# Maps out of supported sections as cartesian systems over the levels

Let `q` be a fibrewise Ind-completion of the supported coherent modules over the affines smooth
over a prestack and `j` a diagram of these affines with arrows for the injections of nonempty
finite sets, the zeroth homology of whose algebras are given rings.  For two coCartesian sections
along `j`, the first with supported values, the maps between the values form an injective system
over these rings.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 7.2 and Proposition 9.2.6.

## Main definitions and results

* `DerivedGeometry.Prestack.isSupportedPair_baseChange`: base change preserves support.
* `DerivedGeometry.Prestack.indFibrePreadditive`: the homotopy categories of the fibres.
* `DerivedGeometry.Prestack.exists_transport_additive`: transports are additive on them.
* `DerivedGeometry.Prestack.supportedHomSystem`: the injective system.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open FintypeCat (vertex)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  {D : Type (u + 1)} [Category.{u + 1} D] {j : nerve D ⟶ (smoothPoints Y : SSet.{u + 1})}

omit [CharZero k] in
/-- The algebra map of an arrow, flat as the arrow is smooth. -/
theorem exists_levelMap [Algebra ℚ k] {d d' : D} (l : d ⟶ d') :
    ∃ φ : (levelAlgebra j d).1 ⟶ (levelAlgebra j d').1,
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk l).edge) ∧
        CommDGAlgCat.IsFlatMap φ := by
  let f := (nerve.edgeMk l).map j
  let E : SSet.Edge (algebraVertex (levelAlgebra j d)) (algebraVertex (levelAlgebra j d')) :=
    SSet.Edge.mk (f.map (smoothPoints.algebra Y)).edge
      ((f.map (smoothPoints.algebra Y)).src_eq.trans (algebraVertex_algebraOf _).symm)
      ((f.map (smoothPoints.algebra Y)).tgt_eq.trans (algebraVertex_algebraOf _).symm)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq E
  exact ⟨φ, hφ,
    isFlatMap_of_isFlat φ (hφ.symm ▸ (isSmooth_toAnimated_of_smoothPoints f.edge).1)⟩

variable (hN : IsConicalSupportCondition Y N)
  (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
    (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
  (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
    (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
      Function.Bijective (DG.tangentClassMap φ))

omit [CharZero k] in
include hN hnoeth hfin hrel in
/-- **Base change along an arrow preserves support.** -/
theorem isSupportedPair_baseChange {d d' : D} (l : d ⟶ d')
    {φ : (levelAlgebra j d).1 ⟶ (levelAlgebra j d').1}
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk l).edge))
    (hflat : CommDGAlgCat.IsFlatMap φ) {M : SemifreeModule (levelAlgebra j d).1.obj}
    (hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩) :
    IsSupportedPair j N d' ⟨levelAlgebra j d', M.baseChange φ.hom⟩ := by
  obtain ⟨hMc, hMs⟩ := (isSupportedPair_iff M).1 hM
  have : IsNoetherianRing (levelAlgebra j d).1.zeroHomology := hnoeth _
  exact (isSupportedPair_iff _).2 (isCoherent_and_mapSupport_baseChange hflat (hfin _) hMc
    (hrel _ _ ((nerve.edgeMk l).map j) φ hφ)
    (fun _ _ => N.mem_iff_of_liesOver ((nerve.edgeMk l).map j) hφ) hMs)

variable {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
  (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)

/-- The homotopy category of a fibre of a fibrewise Ind-completion is preadditive, the fibre being
stable. -/
@[instance_reducible]
def indFibrePreadditive (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Preadditive ((truncation 2).obj
      (InfinityCat.fibre q y : SSet.{u + 1})).HomotopyCategory :=
  hoPreadditive (hi.isStableCategory_isPresentable_fibre
    (fun y => have := hnoeth y; isStableCategory_supportedModulesFibre)
    (exists_small_equivalence_supportedModules Y N) y).1

include hN hfin hrel in
/-- **Transports are additive.** -/
theorem exists_transport_additive [Quasicategory (smoothPoints Y : SSet.{u + 1})]
    {s t : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge s t) :
    letI := indFibrePreadditive hnoeth hi s
    letI := indFibrePreadditive hnoeth hi t
    ∃ G, IsAssociatedFunctor q f G ∧ (mapHo G).Additive := by
  obtain ⟨G, hG, hL, -⟩ := hi.exists_transport_preservesColimitsOfShape
    (fun y => have := hnoeth y; isStableCategory_supportedModulesFibre)
    (exists_small_equivalence_supportedModules Y N)
    (fun f =>
      let ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hi.1 f
      ⟨F, hF, isRightExact_supportedModulesTransport hN hnoeth hfin hrel hF⟩) f
  obtain ⟨hs, _, hp⟩ := hi.isStableCategory_isPresentable_fibre
    (fun y => have := hnoeth y; isStableCategory_supportedModulesFibre)
    (exists_small_equivalence_supportedModules Y N) s
  obtain ⟨ht, _, -⟩ := hi.isStableCategory_isPresentable_fibre
    (fun y => have := hnoeth y; isStableCategory_supportedModulesFibre)
    (exists_small_equivalence_supportedModules Y N) t
  exact ⟨G, hG, additive_mapHo_of_preservesDiscrete.{u} hs ht hp.1 fun S hS =>
    hL (DiscreteDiagram.sset S) fun _ => hS⟩

omit [CharZero k] in
/-- An object isomorphic to one of the image is isomorphic to a value of a supported module. -/
theorem exists_iso_pairValue [Algebra ℚ k] (hiq : i ≫ q = supportedModulesProj Y N) {d : D}
    {x : ((truncation 2).obj (InfinityCat.fibre q (j.app _ (nerveEquiv.symm d)) :
      SSet.{u + 1})).HomotopyCategory}
    (hx : ∃ b, Nonempty (x ≅ HomotopyCategory.mk ((fibreMap i hiq _).app (op ⦋0⦌) b))) :
    ∃ (M : SemifreeModule (levelAlgebra j d).1.obj)
      (hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩), Nonempty (x ≅ pairValue hiq hM) := by
  obtain ⟨b, ⟨c⟩⟩ := hx
  obtain ⟨M, hM, hb⟩ := exists_toFibre_eq hiq b
  exact ⟨M, hM, ⟨c ≪≫ eqToIso (congrArg HomotopyCategory.mk hb)⟩⟩

variable [Quasicategory (smoothPoints Y : SSet.{u + 1})] [InnerFibration q]
  {σx σF : nerve D ⟶ Z} (hσx : σx ≫ q = j) (hσF : σF ≫ q = j)
  (hxc : ∀ {d d' : D} (l : d ⟶ d'), IsCoCartesianEdge q (σx.app _ (nerve.edgeMk l).edge))
  (hFc : ∀ {d d' : D} (l : d ⟶ d'), IsCoCartesianEdge q (σF.app _ (nerve.edgeMk l).edge))
  (hx : ∀ d, ∃ b, Nonempty (nerveSectionObj σx hσx d ≅
    HomotopyCategory.mk ((fibreMap i hi.2.2.2.1.choose _).app (op ⦋0⦌) b)))
  (U : FintypeCat.{0} ⥤ CommRingCat.{u}) {pt : ∀ (S : FintypeCat.{0}) [Nonempty S], D}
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

include hN hnoeth hfin hrel hi hxc hFc hx harr hρ in
/-- **The maps between the values of two sections along the levels form an injective system**,
the first section having supported values. -/
def supportedHomSystem : SupportConditions.InjectiveSystem U := by
  let : ∀ d : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
    fun d => indFibrePreadditive hnoeth hi _
  choose M hM hc using fun d => exists_iso_pairValue hi.2.2.2.1.choose (hx d)
  let c := fun d => (hc d).some
  let act := fun (S : FintypeCat.{0}) [Nonempty S] =>
    ((c (pt S)).conjScalars (pairScalars _ (hM (pt S)) hi.2.2.2.1.choose_spec)).comp (ρ S).toRingHom
  have hact : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
      (hg : Function.Injective g) (r : U.obj S),
      (mapHo (fibreTo q j (pt S))).map (act S r) ≫ nerveSectionArrow σx hσx (arr g hg) =
        nerveSectionArrow σx hσx (arr g hg) ≫
          (mapHo (fibreTo q j (pt T))).map (act T (U.map g r)) := fun {S T} _ _ g hg r => by
    obtain ⟨φ, hφ, hflat⟩ := exists_levelMap (j := j) (arr g hg)
    exact map_conjScalars_comp_nerveSectionArrow hi.2.2.2.1.choose hi.2.2.1
      hi.2.2.2.1.choose_spec (arr g hg) φ hφ (hM _) (hM _)
      (isSupportedPair_baseChange hN hnoeth hfin hrel _ hφ hflat (hM _)) hσx (c _) (c _)
      (U.map g).hom (ρ S) (ρ T) (hρ g hg φ hφ) r
  have htr : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
      (hg : Function.Injective g), ∃ G, IsAssociatedFunctor q
        ((nerve.edgeMk (arr g hg)).map j) G ∧ (mapHo G).Additive := fun g hg =>
    exists_transport_additive hN hnoeth hfin hrel hi _
  have : ∀ (S : FintypeCat.{0}) [Nonempty S], Small.{u}
      (nerveSectionObj σx hσx (pt S) ⟶ nerveSectionObj σF hσF (pt S)) := fun S _ =>
    small_hom_of_iso_pairValue _ hi.2.2.2.1.choose_spec (hM _) (c _) _
  refine SupportConditions.sectionHomSystem hσx hσF hxc harr hact htr fun {S} _ s => ?_
  let l := arr (vertex s) (Function.injective_of_subsingleton _)
  have hl := exists_levelMap (j := j) l
  have := hnoeth (j.app _ (nerveEquiv.symm (pt FintypeCat.point)))
  exact isSemilinearBaseChange_sectionHom hi.2.2.2.1.choose hi.2.2.1 hi.2.2.2.1.choose_spec l
    hl.choose hl.choose_spec.1 (hM _) (hM _) hl.choose_spec.2 (hfin _)
    (isSupportedPair_baseChange hN hnoeth hfin hrel l hl.choose_spec.1 hl.choose_spec.2)
    (htr _ _) (hi.2.2.2.2 _ _ _) hσx hσF hxc (hFc l) (c _) (c _) (U.map (vertex s)).hom
    (ρ FintypeCat.point) (ρ S) (hρ _ _ _ hl.choose_spec.1)

end DerivedGeometry.Prestack

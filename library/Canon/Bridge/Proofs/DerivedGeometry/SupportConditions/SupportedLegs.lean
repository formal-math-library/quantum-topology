import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedHomSystem

/-!
# Values with support along a diagram of smooth points

Along a diagram of smooth points let a coCartesian section of a fibrewise Ind-completion of the
supported coherent modules have a supported value at the source of an arrow; then it has one at
the target.  When all its values are supported, one action of the homology rings in degree zero
on them makes the maps completing squares semilinear base changes along every arrow.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 7.2.

## Main results

* `DerivedGeometry.Prestack.exists_iso_value_of_arrow`: supported values move along arrows.
* `DerivedGeometry.Prestack.exists_supportedScalars`: the actions, with base change.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open DerivedGeometry.SupportConditions (sectionMap sectionHom)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  {D : Type (u + 1)} [Category.{u + 1} D] {j : nerve D ⟶ (smoothPoints Y : SSet.{u + 1})}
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
  {σx σF : nerve D ⟶ Z} (hσx : σx ≫ q = j) (hσF : σF ≫ q = j)

include hN hnoeth hfin hrel in
/-- **Supported values move along arrows.** -/
theorem exists_iso_value_of_arrow {d d' : D} (l : d ⟶ d')
    (hl : IsCoCartesianEdge q (σx.app _ (nerve.edgeMk l).edge))
    (hd : ∃ b, Nonempty (nerveSectionObj σx hσx d ≅
      HomotopyCategory.mk ((fibreMap i hi.2.2.2.1.choose _).app (op ⦋0⦌) b))) :
    ∃ b, Nonempty (nerveSectionObj σx hσx d' ≅
      HomotopyCategory.mk ((fibreMap i hi.2.2.2.1.choose _).app (op ⦋0⦌) b)) := by
  have hiq := hi.2.2.2.1.choose
  obtain ⟨M, hM, ⟨c⟩⟩ := exists_iso_pairValue (j := j) hiq hd
  obtain ⟨φ, hφ, hflat⟩ := exists_levelMap (j := j) l
  have hB := isSupportedPair_baseChange hN hnoeth hfin hrel l hφ hflat hM
  obtain ⟨T, hT, -⟩ := exists_transport_additive hN hnoeth hfin hrel hi ((nerve.edgeMk l).map j)
  obtain ⟨τ, hτc, hτ⟩ := exists_transportArrows l hT
  have hκ := isFibreModel_fibreTo q j d'
  have := isStronglyCocartesian_pairArrow hiq hi.2.2.1 l φ hφ hM hB
  have := isStronglyCocartesian_nerveSectionArrow σx hσx l hl
  let eM := pairArrow hiq hM hB l (SemifreePair.toBaseChange φ M) hφ
  obtain ⟨c₀, hc₀⟩ := hκ.exists_comparison eM l τ
  obtain ⟨s, -⟩ := hκ.exists_iso_square eM l τ hτ c₀ hc₀ (nerveSectionArrow σx hσx l) c
  exact ⟨(supportedFibreMap Y N _).app _ (levelVertex hB), ⟨s ≪≫ eqToIso rfl⟩⟩

variable (hxc : ∀ {d d' : D} (l : d ⟶ d'), IsCoCartesianEdge q (σx.app _ (nerve.edgeMk l).edge))
  (hFc : ∀ {d d' : D} (l : d ⟶ d'), IsCoCartesianEdge q (σF.app _ (nerve.edgeMk l).edge))
  (hx : ∀ d, ∃ b, Nonempty (nerveSectionObj σx hσx d ≅
    HomotopyCategory.mk ((fibreMap i hi.2.2.2.1.choose _).app (op ⦋0⦌) b)))

include hN hfin hrel hxc hFc hx in
/-- **One action of the homology rings on supported values makes squares base changes.** -/
theorem exists_supportedScalars :
    letI : ∀ d : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
        (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
      fun _ => indFibrePreadditive hnoeth hi _
    ∃ act : ∀ d : D, CommDGAlgCat.zeroHomology (levelAlgebra j d).1 →+*
        End (nerveSectionObj σx hσx d),
      ∀ {d d' : D} (l : d ⟶ d') (φ : (levelAlgebra j d).1 ⟶ (levelAlgebra j d').1),
        (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk l).edge) →
          letI := homModule (act d) (nerveSectionObj σF hσF d)
          letI := homModule (act d') (nerveSectionObj σF hσF d')
          ∃ hact : ∀ r, (mapHo (fibreTo q j d)).map (act d r) ≫ nerveSectionArrow σx hσx l =
              nerveSectionArrow σx hσx l ≫ (mapHo (fibreTo q j d')).map
                (act d' ((CommDGAlgCat.zeroHomologyMap φ).toRingHom r)),
            (sectionHom hσx hσF hxc l (exists_transport_additive hN hnoeth hfin hrel hi _)
              (CommDGAlgCat.zeroHomologyMap φ).toRingHom (act d) (act d')
              hact).IsSemilinearBaseChange := by
  let : ∀ d : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  choose M hM hc using fun d => exists_iso_pairValue hi.2.2.2.1.choose (hx d)
  let c := fun d => (hc d).some
  refine ⟨fun d => ((c d).conjScalars (pairScalars _ (hM d) hi.2.2.2.1.choose_spec)).comp
    (RingEquiv.refl _).toRingHom, fun {d d'} l φ hφ => ?_⟩
  have hflat : CommDGAlgCat.IsFlatMap φ := isFlatMap_of_isFlat φ
    (hφ.symm ▸ (isSmooth_toAnimated_of_smoothPoints ((nerve.edgeMk l).map j).edge).1)
  have := hnoeth (j.app _ (nerveEquiv.symm d))
  refine ⟨fun r => map_conjScalars_comp_nerveSectionArrow hi.2.2.2.1.choose hi.2.2.1
    hi.2.2.2.1.choose_spec l φ hφ (hM d) (hM d')
    (isSupportedPair_baseChange hN hnoeth hfin hrel l hφ hflat (hM d)) hσx (c d) (c d')
    (CommDGAlgCat.zeroHomologyMap φ).toRingHom (RingEquiv.refl _) (RingEquiv.refl _)
    (fun _ => rfl) r, ?_⟩
  exact isSemilinearBaseChange_sectionHom hi.2.2.2.1.choose hi.2.2.1 hi.2.2.2.1.choose_spec l
    φ hφ (hM d) (hM d') hflat (hfin _)
    (isSupportedPair_baseChange hN hnoeth hfin hrel l hφ hflat)
    (exists_transport_additive hN hnoeth hfin hrel hi _) (hi.2.2.2.2 _ _ _) hσx hσF hxc (hFc l)
    (c d) (c d') (CommDGAlgCat.zeroHomologyMap φ).toRingHom (RingEquiv.refl _) (RingEquiv.refl _)
    (fun _ => rfl)

end DerivedGeometry.Prestack

end

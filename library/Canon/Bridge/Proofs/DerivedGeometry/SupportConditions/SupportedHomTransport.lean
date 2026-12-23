import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedHomSystem
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.ValueTransport

/-!
# The maps of the system of supported sections complete squares

The injective system of the maps between the values of two coCartesian sections along the levels,
the first with supported values, is at each set the group of these maps, its transition maps
completing the squares; so along simplices it gives cartesian modules over the nerve whose cofaces
are the transports of the maps between the values of the pulled back sections.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 7.2 and Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.exists_addEquiv_supportedHomSystem`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open DerivedGeometry.SupportConditions (sectionMap)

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

/-- **The system is the maps between the values, with the maps completing squares.** -/
theorem exists_addEquiv_supportedHomSystem :
    letI : ∀ d : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
        (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
      fun _ => indFibrePreadditive hnoeth hi _
    ∃ e : ∀ (S : FintypeCat.{0}) [Nonempty S],
        (supportedHomSystem hN hnoeth hfin hrel hi hσx hσF hxc hFc hx U harr ρ hρ).obj S ≃+
          (nerveSectionObj σx hσx (pt S) ⟶ nerveSectionObj σF hσF (pt S)),
      ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
        (hg : Function.Injective g) z,
        e T ((supportedHomSystem hN hnoeth hfin hrel hi hσx hσF hxc hFc hx U harr ρ hρ).map g hg
          z) = sectionMap hσx hσF hxc (arr g hg) (e S z) := by
  let : ∀ d : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  have : ∀ (S : FintypeCat.{0}) [Nonempty S], Small.{u}
      (nerveSectionObj σx hσx (pt S) ⟶ nerveSectionObj σF hσF (pt S)) := fun S _ => by
    obtain ⟨M, hM, ⟨c⟩⟩ := exists_iso_pairValue hi.2.2.2.1.choose (hx (pt S))
    exact small_hom_of_iso_pairValue _ hi.2.2.2.1.choose_spec hM c _
  exact ⟨fun S _ => Shrink.addEquiv, fun {S T} _ _ g hg z =>
    Equiv.apply_symm_apply (equivShrink _).symm _⟩

end DerivedGeometry.Prestack

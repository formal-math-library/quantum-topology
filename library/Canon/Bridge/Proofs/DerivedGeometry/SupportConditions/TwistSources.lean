import Canon.Bridge.Proofs.DerivedGeometry.PerfectSheafDualisable
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.Assembly
import Canon.Lemmas.CategoryTheory.Monoidal.TwistValues
import Canon.Lemmas.DerivedGeometry.SupportConditions.TwistMembership
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.Operators.ColourVertices
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.InfinityCat.Stable.OrthogonalShifts
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The twists of a supported coherent sheaf by a system of perfect sheaves

Perfect sheaves have perfect duals, so the twists of a coherent sheaf with prescribed singular
support by the duals of a system of perfect sheaves are again supported coherent sheaves, with
pairings universal for transposition and compatible maps along the system.  What receives nothing
from the restrictions of the supported coherent sheaves receives nothing from them in any degree.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `CategoryTheory.IsTransposeUniversal.map_of_exactPairing`: images of universal pairings.
* `DerivedGeometry.Prestack.exists_supportedTwists`: the twists.
* `DerivedGeometry.Prestack.subsingleton_shift_of_orthogonal`: the vanishing in all degrees.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat InfinityCat.Operators
open InfinityCat.SegalFibration (mapHo)
open InfinityFoundations

noncomputable section

namespace CategoryTheory

/-- **Monoidal functors keep universal pairings with objects that have duals.** -/
theorem IsTransposeUniversal.map_of_exactPairing {C : Type*} [Category C] [MonoidalCategory C]
    {E : Type*} [Category E] [MonoidalCategory E] (F : C ⥤ E) [F.Monoidal] {R M W D : C}
    [ExactPairing M D] {e : R ⊗ M ⟶ W} (he : IsTransposeUniversal e) :
    IsTransposeUniversal (mapPairing F e) := by
  obtain ⟨θ, hθ, hθe⟩ := he.exists_isIso (isTransposeUniversal_pairingAt M D W)
  refine (isTransposeUniversal_mapPairing_pairingAt F M D W).of_iso (F.map θ) (𝟙 _) ?_
  rw [Category.comp_id, mapPairing, mapPairing, ← hθe, Functor.map_comp,
    Functor.LaxMonoidal.μ_natural_left_assoc]

end CategoryTheory

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}

/-- **The twists of a supported coherent sheaf by the duals of a system of perfect sheaves.** -/
theorem exists_supportedTwists [Quasicategory (DGAlgebra k)]
    [Quasicategory (QCoh Y : SSet.{u + 1})] [Quasicategory (supportedCoherent Y N : SSet.{u + 1})]
    (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hx : x ∈ (supportedCoherent Y N).obj (op ⦋0⦌))
    {ι : Type*} [Preorder ι]
    (D : ι ⥤ Colours (isOperatorCategory_homotopyIndex (sheafTensorCategory hq Y)))
    (hD : ∀ a, ∃ v : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      IsPerfectObject Y v ∧ colourAt (sheafTensorCategory hq Y) v = D.obj a) :
    ∃ (z : ι → (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌)
      (e : ∀ a, colourAt (sheafTensorCategory hq Y) (z a).1 ⊗ D.obj a ⟶
        colourAt (sheafTensorCategory hq Y) x)
      (zmap : ∀ {a b : ι}, a ≤ b →
        (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
            (supportedCoherent Y N : SSet.{u + 1})) (z b) ⟶
          Truncated.HomotopyCategory.mk (z a))),
      (∀ a, ∃ M, Nonempty (ExactPairing (D.obj a) M)) ∧
      (∀ a, IsTransposeUniversal (e a)) ∧
      (∀ {a b} (h : a ≤ b),
        (underlyingToColours (sheafTensorCategory hq Y)).map
            ((mapHo (supportedCoherent Y N).ι).map (zmap h)) ▷ D.obj a ≫ e a =
          colourAt (sheafTensorCategory hq Y) (z b).1 ◁ D.map (homOfLE h) ≫ e b) ∧
      (∀ a, zmap (le_refl a) = 𝟙 _) ∧
      ∀ {a b c} (h : a ≤ b) (h' : b ≤ c), zmap h' ≫ zmap h = zmap (h.trans h') := by
  let C := sheafTensorCategory hq Y
  let hP := isOperatorCategory_homotopyIndex C
  -- the duals and the twists
  have hd : ∀ a, ∃ (M : Colours hP) (T : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
      Nonempty (ExactPairing (D.obj a) M) ∧ T ∈ (supportedCoherent Y N).obj (op ⦋0⦌) ∧
        colourAt C T = colourAt C x ⊗ M := fun a => by
    obtain ⟨v, hv, hva⟩ := hD a
    obtain ⟨y, hy⟩ := (isDualisable_iff_isPerfectObject Y).2 hv
    obtain ⟨pr⟩ := nonempty_exactPairing_of_isDualPair hP (colourAt C v) (colourAt C y) hy
    have hyd : IsPerfectObject Y y := (isDualisable_iff_isPerfectObject Y).1
      ⟨v, @isDualPair_of_exactPairing _ _ _ hP (colourAt C y) (colourAt C v)
        (@BraidedCategory.exactPairing_swap _ _ _ _ (colourAt C v) (colourAt C y) pr)⟩
    obtain ⟨T, hT⟩ := exists_fibreObj_eq C (colourAt C x ⊗ colourAt C y).1
      (colourAt C x ⊗ colourAt C y).2
    have hTc : colourAt C T = colourAt C x ⊗ colourAt C y := Subtype.ext hT
    exact ⟨colourAt C y, T, hva ▸ ⟨pr⟩,
      mem_supportedCoherent_of_iso_tensor hq hnoeth hx hyd (eqToIso hTc), hTc⟩
  choose M T hpair hT hTc using hd
  let z : ι → (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌ := fun a => ⟨T a, hT a⟩
  -- the pairings and their maps
  let e : ∀ a, colourAt C (T a) ⊗ D.obj a ⟶ colourAt C x := fun a =>
    letI := (hpair a).some
    eqToHom (hTc a) ▷ D.obj a ≫ pairingAt (ε_ (D.obj a) (M a)) (colourAt C x)
  have he : ∀ a, IsTransposeUniversal (e a) := fun a =>
    letI := (hpair a).some
    (isTransposeUniversal_pairingAt (D.obj a) (M a) (colourAt C x)).of_iso (eqToHom (hTc a))
      (𝟙 _) (by simp only [Category.comp_id]; rfl)
  obtain ⟨m, hm, hmid, hmcomp⟩ := exists_twistMaps D e he
  -- back to the supported sheaves
  let G := mapHo (supportedCoherent Y N).ι ⋙ underlyingToColours C
  have : (mapHo (supportedCoherent Y N).ι).Full :=
    full_mapHomotopyCategory_of_isFullyFaithful (isFullyFaithful_fullSubcomplex_ι _).toQuasicategory
  have : (mapHo (supportedCoherent Y N).ι).Faithful :=
    faithful_mapHomotopyCategory_of_isFullyFaithful
      (isFullyFaithful_fullSubcomplex_ι _).toQuasicategory
  have : (underlyingToColours C).IsEquivalence := isEquivalence_underlyingToColours C
  have : G.Full := Functor.Full.comp _ _
  have : G.Faithful := Functor.Faithful.comp _ _
  let zmap : ∀ {a b : ι}, a ≤ b →
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
          (supportedCoherent Y N : SSet.{u + 1})) (z b) ⟶
        Truncated.HomotopyCategory.mk (z a)) := fun {a b} h =>
    G.preimage (X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (supportedCoherent Y N : SSet.{u + 1})) (z b))
      (Y := Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (supportedCoherent Y N : SSet.{u + 1})) (z a)) (m h)
  have hz : ∀ {a b : ι} (h : a ≤ b), G.map (zmap h) = m h := fun h => G.map_preimage _
  refine ⟨z, e, zmap, fun a => ⟨M a, hpair a⟩, he, fun {a b} h => ?_, fun a => ?_,
    fun {a b c} h h' => ?_⟩
  · exact (congrArg (fun l => l ▷ D.obj a ≫ e a) (hz h)).trans (hm h)
  · exact G.map_injective ((hz _).trans ((hmid a).trans
      (G.map_id (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (supportedCoherent Y N : SSet.{u + 1})) (z a))).symm))
  · exact G.map_injective ((G.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (hz h') (hz h)).trans ((hmcomp h h').trans (hz _).symm)))

/-- **What receives nothing from the supported coherent sheaves receives nothing from them in any
degree.** -/
theorem subsingleton_shift_of_orthogonal [Quasicategory (smoothPoints Y : SSet.{u + 1})]
    [Quasicategory (supportedCoherent Y N : SSet.{u + 1})]
    (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hex : ∀ {s t : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : Edge s t), ∃ F,
      IsAssociatedFunctor (supportedModulesProj Y N) f F ∧ SSet.IsRightExact F)
    {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
    {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
    (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
    [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1})]
    {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
    (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
      MonoidalClosed.curry (supportedRestriction Y N ≫ i))
    (hA : IsStableCategory
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}))
    {G : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) _⦋0⦌}
    (hG : ∀ a, Subsingleton (hoObj (Θ.app (op ⦋0⦌) a) ⟶ hoObj G))
    (a : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    letI := suspensionHasShift hA
    Subsingleton (hoObj (Θ.app (op ⦋0⦌) a) ⟶ (hoObj G)⟦n⟧) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hS, -, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Y
  have := hS.quasicategory
  obtain ⟨hC, hι, -⟩ := isStableCategory_isExact_supportedCoherent (N := N) hS hdet hnoeth
  have hst := fun y => have := hnoeth y; isStableCategory_supportedModulesFibre (N := N) (y := y)
  have hsmall := exists_small_equivalence_supportedModules Y N
  have := hi.2.1.1
  have : Quasicategory Z := quasicategory_of_innerFibration q
  have hexact : SSet.IsRightExact Θ :=
    isRightExact_of_restriction_eq N hι hdet hi
      (fun L _ s => hasColimitsOfShape_of_isCocomplete
        (hi.isStableCategory_isPresentable_fibre hst hsmall s).2.2.1
        fun _ => Countable.toSmall _)
      (fun L _ {s t} f => by
        obtain ⟨T, hT, hTc, -⟩ :=
          hi.exists_transport_preservesColimitsOfShape hst hsmall hex f
        exact ⟨T, hT, hTc L fun _ => Countable.toSmall _⟩) hΘ
  let := suspensionHasShift hA
  let : Preadditive (hoFunctor.obj
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})) :=
    hoPreadditive hA
  have := additive_shiftFunctor_hoFunctor hA
  refine ⟨fun f g => ?_⟩
  rw [eq_zero_of_orthogonal_of_isRightExact (suspensionShiftIso hA) hC hA hexact hG a n f,
    eq_zero_of_orthogonal_of_isRightExact (suspensionShiftIso hA) hC hA hexact hG a n g]

end DerivedGeometry.Prestack

end

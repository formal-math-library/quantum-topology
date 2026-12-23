import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.VertexPower
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Units
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.SectionHomotopy

/-!
# Classes of fillers

Two maps out of a diagram of sets with the same image under a map `ρ`, say the vertices, take
their values at an element in one homotopy fibre of `ρ`, the fillers. The classes of paths
between these values in that fibre form a diagram of sets over the elements; it is a point where
the fillers are the elements, and a section of it makes the maps homotopic as coherent maps.

## Main definitions

* `HigherFusion.fillers ρ μ`: the homotopy fibres of `ρ` over the values of a map.
* `HigherFusion.fillerClasses ρ μ μ' h`: the classes of paths between the two values.

## Main results

* `HigherFusion.π₀_mk_ofNatTrans_eq_of_section`
* `HigherFusion.bijective_fillerClassesπ`
-/

universe u

open CategoryTheory Simplicial Opposite Limits
open HigherCat

noncomputable section

namespace HigherFusion

variable {D : Type} [SmallCategory D] {X R : D ⥤ SSet.{u}} (ρ : X ⟶ R) {S : D ⥤ Type u}
  (μ μ' : S ⋙ discrete ⟶ X) (h : μ ≫ ρ = μ' ≫ ρ)

/-- The homotopy fibres over the images of the values of a map out of a diagram of sets. -/
abbrev fillers : D ⥤ SSet.{u} :=
  hoPullbackFunctor ρ (μ ≫ ρ)

/-- A map with the same image, as a map to the fillers. -/
abbrev fillerLift : S ⋙ discrete ⟶ fillers ρ μ :=
  hoPullbackFunctor.lift (a := μ') (b := 𝟙 _) (h.symm.trans (Category.id_comp _).symm)

theorem fillerLift_fst (k : D) :
    (fillerLift ρ μ μ' h).app k ≫ hoPullback.fst (ρ.app k) ((μ ≫ ρ).app k) = μ'.app k :=
  hoPullback.lift_fst (a := μ'.app k) (b := (𝟙 (S ⋙ discrete) : _).app k) (by
    rw [NatTrans.id_app, Category.id_comp, ← NatTrans.comp_app, h])

theorem fillerLift_snd (k : D) :
    (fillerLift ρ μ μ' h).app k ≫ hoPullback.snd (ρ.app k) ((μ ≫ ρ).app k) = 𝟙 _ :=
  hoPullback.lift_snd (a := μ'.app k) (b := (𝟙 (S ⋙ discrete) : _).app k) (by
    rw [NatTrans.id_app, Category.id_comp, ← NatTrans.comp_app, h])

/-- The fillers form Kan complexes. -/
theorem kanComplex_fillers (hX : ∀ k, SSet.KanComplex (X.obj k))
    (hR : ∀ k, SSet.KanComplex (R.obj k)) (k : D) : SSet.KanComplex ((fillers ρ μ).obj k) :=
  have := hX k
  have := hR k
  have : SSet.KanComplex ((S ⋙ discrete).obj k) := discrete_kanComplex _
  kanComplex_hoPullback _ _

/-- The classes of paths from the first value to the second one at one element, in the homotopy
fibre over their image. -/
abbrev fillerClasses : D ⥤ Type u :=
  pathClasses (fillerLift ρ μ μ rfl) (fillerLift ρ μ μ' h)

/-- The two ends of a class of paths are values at one element. -/
theorem mapπ₀_snd_eq_fst {k : D} (c : (fillerClasses ρ μ μ' h).obj k) :
    SSet.mapπ₀ (hoPullback.snd ((fillerLift ρ μ μ rfl).app k) ((fillerLift ρ μ μ' h).app k)) c =
      SSet.mapπ₀ (hoPullback.fst ((fillerLift ρ μ μ rfl).app k) ((fillerLift ρ μ μ' h).app k))
        c := by
  have e := congrArg (SSet.mapπ₀ (hoPullback.snd (ρ.app k) ((μ ≫ ρ).app k)))
    (CobordismGeneral.mapπ₀_hoPullback_fst_eq ((fillerLift ρ μ μ rfl).app k)
      ((fillerLift ρ μ μ' h).app k) c)
  have hs : ∀ {ν : (S ⋙ discrete).obj k ⟶ (fillers ρ μ).obj k}
      {Z : SSet.{u}} (π : Z ⟶ (S ⋙ discrete).obj k) (z : SSet.π₀ Z),
      ν ≫ hoPullback.snd (ρ.app k) ((μ ≫ ρ).app k) = 𝟙 _ →
      SSet.mapπ₀ (hoPullback.snd (ρ.app k) ((μ ≫ ρ).app k)) (SSet.mapπ₀ (π ≫ ν) z) =
        SSet.mapπ₀ π z := fun {ν} {Z} π z hν =>
    (SSet.mapπ₀_comp_apply _ _ _).symm.trans (congrArg (fun t => SSet.mapπ₀ t z)
      ((Category.assoc _ _ _).trans ((congrArg (π ≫ ·) hν).trans (Category.comp_id _))))
  exact ((hs _ c (fillerLift_snd ρ μ μ rfl k)).symm.trans
    (e.trans (hs _ c (fillerLift_snd ρ μ μ' h k)))).symm

/-- The element of a class of paths. -/
def fillerClassesπ : fillerClasses ρ μ μ' h ⟶ S where
  app k := ↾fun c => π₀DiscreteEquiv _ (SSet.mapπ₀
    (hoPullback.fst ((fillerLift ρ μ μ rfl).app k) ((fillerLift ρ μ μ' h).app k)) c)
  naturality k k' u := by
    ext c
    obtain ⟨w, hw⟩ := (π₀DiscreteEquiv (S.obj k)).symm.surjective (SSet.mapπ₀
      (hoPullback.fst ((fillerLift ρ μ μ rfl).app k) ((fillerLift ρ μ μ' h).app k)) c)
    change π₀DiscreteEquiv _ (SSet.mapπ₀ _ ((pathClasses _ _).map u c)) =
      S.map u (π₀DiscreteEquiv _ (SSet.mapπ₀ _ c))
    refine Eq.trans ?_ (congrArg (fun x => S.map u (π₀DiscreteEquiv (S.obj k) x)) hw :)
    rw [Equiv.apply_symm_apply]
    refine Eq.trans (congrArg (π₀DiscreteEquiv (S.obj k')) (?_ : _ = SSet.π₀.mk
      (X := discrete.obj (S.obj k')) (S.map u w))) ((π₀DiscreteEquiv (S.obj k')).right_inv _)
    refine (SSet.mapπ₀_comp_apply _ _ _).symm.trans ?_
    refine (congrArg (fun t => SSet.mapπ₀ t c) (hoPullback.map_fst _ _ _
          ((fillerLift ρ μ μ rfl).naturality u).symm
          ((fillerLift ρ μ μ' h).naturality u).symm)).trans ?_
    exact (SSet.mapπ₀_comp_apply _ _ _).trans ((congrArg _ hw.symm).trans (SSet.mapπ₀_mk _ _))

/-- The first end of a class of paths is the value at its element. -/
theorem mapπ₀_fst_eq {k : D} (c : (fillerClasses ρ μ μ' h).obj k) :
    SSet.mapπ₀ (hoPullback.fst ((fillerLift ρ μ μ rfl).app k) ((fillerLift ρ μ μ' h).app k)) c =
      (π₀DiscreteEquiv (S.obj k)).symm ((fillerClassesπ ρ μ μ' h).app k c) :=
  ((π₀DiscreteEquiv (S.obj k)).symm_apply_apply _).symm

/-- **A section of the classes of fillers makes two maps homotopic**, on the sets it is given
over. -/
theorem π₀_mk_ofNatTrans_eq_of_section (hX : ∀ k, SSet.KanComplex (X.obj k))
    (hR : ∀ k, SSet.KanComplex (R.obj k))
    (hm : ∀ k, IsWeakEquivalence (toComponentsSSet.app
      ((hoPullbackFunctor (fillerLift ρ μ μ rfl) (fillerLift ρ μ μ' h)).obj k)))
    {S' : D ⥤ Type u} (α : S' ⟶ S) (σ : S' ⟶ fillerClasses ρ μ μ' h)
    (hσ : σ ≫ fillerClassesπ ρ μ μ' h = α) :
    SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerRight α discrete ≫ μ)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerRight α discrete ≫ μ')) := by
  have hw : ∀ k (w : S'.obj k),
      SSet.mapπ₀ (hoPullback.fst ((fillerLift ρ μ μ rfl).app k) ((fillerLift ρ μ μ' h).app k))
        (σ.app k w) = SSet.π₀.mk (α.app k w : ((S ⋙ discrete).obj k) _⦋0⦌) := fun k w =>
    (mapπ₀_fst_eq ρ μ μ' h _).trans (congrArg (π₀DiscreteEquiv (S.obj k)).symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ k) w))
  have key := π₀_mk_ofNatTrans_eq_of_classes (kanComplex_fillers ρ μ hX hR) α
    (fillerLift ρ μ μ rfl) (fillerLift ρ μ μ' h) hm σ hw
    (fun k w => (mapπ₀_snd_eq_fst ρ μ μ' h _).trans (hw k w))
  let p : fillers ρ μ ⟶ X :=
    { app := fun k => hoPullback.fst (ρ.app k) ((μ ≫ ρ).app k)
      naturality := fun k k' u => hoPullback.map_fst _ _ _ (ρ.naturality u).symm
        ((μ ≫ ρ).naturality u).symm }
  have hp : ∀ ν (hν : μ ≫ ρ = ν ≫ ρ), fillerLift ρ μ ν hν ≫ p = ν := fun ν hν =>
    NatTrans.ext (funext (fillerLift_fst ρ μ ν hν))
  have := congrArg (SSet.mapπ₀ (coherentNat.postcomp (S' ⋙ discrete) p)) key
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans,
    coherentNat.postcomp_ofNatTrans, Category.assoc, Category.assoc, hp, hp] at this

/-- Where the fillers are the elements, so are the paths between the values. -/
theorem isWeakEquivalence_fillerPaths_fst (hX : ∀ k, SSet.KanComplex (X.obj k))
    (hR : ∀ k, SSet.KanComplex (R.obj k)) {k : D}
    (hk : IsWeakEquivalence (hoPullback.snd (ρ.app k) ((μ ≫ ρ).app k))) :
    IsWeakEquivalence
      (hoPullback.fst ((fillerLift ρ μ μ rfl).app k) ((fillerLift ρ μ μ' h).app k)) := by
  have := hX k
  have := hR k
  have : SSet.KanComplex ((S ⋙ discrete).obj k) := discrete_kanComplex _
  have := kanComplex_fillers ρ μ hX hR k
  exact isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
    (IsWeakEquivalence.of_comp_right hk
      ((congrArg IsWeakEquivalence (fillerLift_snd ρ μ μ' h k)).mpr (isWeakEquivalence_id _)))

/-- **Where the fillers are the elements there is one class**, as over a cell with a single vertex
in one direction. -/
theorem bijective_fillerClassesπ (hX : ∀ k, SSet.KanComplex (X.obj k))
    (hR : ∀ k, SSet.KanComplex (R.obj k)) {k : D}
    (hk : IsWeakEquivalence (hoPullback.snd (ρ.app k) ((μ ≫ ρ).app k))) :
    Function.Bijective ((fillerClassesπ ρ μ μ' h).app k) :=
  (π₀DiscreteEquiv (S.obj k)).bijective.comp
    (isWeakEquivalence_fillerPaths_fst ρ μ μ' h hX hR hk).bijective_mapπ₀

end HigherFusion

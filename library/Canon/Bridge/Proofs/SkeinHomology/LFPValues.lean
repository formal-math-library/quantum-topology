/-
Universal cocones of functors on disks with compact values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.LocallyFinitelyPresentable
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Surfaces
import Canon.Bridge.Proofs.FactorizationHomology.Value.UniversalValues
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraLFP
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Universal values in locally finitely presentable categories

If the values of a functor on disks are locally finitely presentable and its functors preserve
compact objects, then so are the vertices and the legs of the universal cocones, and a functor
out of a vertex preserves compact objects once it does after every leg.

* `DiskFunctor.LinearStructure.HasCompactLegs`: these three properties of a cocone.
* `DiskFunctor.LinearStructure.HasCompactValues.exists_pick`: values with them at all surfaces,
  those of universal cocones at the small ones.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace FactorizationHomology.Bridge

universe w u

open Canon Canon.PresentableLinearCategory

attribute [local instance] Cardinal.fact_isRegular_aleph0

theorem isCompact_comp {A B E : Type (w + 1)} [Category.{w} A] [Category.{w} B] [Category.{w} E]
    {Φ : A ⥤ B} {Ψ : B ⥤ E} (h : Φ.IsCompact.{w}) (h' : Ψ.IsCompact.{w}) :
    (Φ ⋙ Ψ).IsCompact.{w} :=
  fun x hx => h' _ (h x hx)

theorem isCompact_of_iso {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] {Φ Ψ : A ⥤ B}
    (e : Φ ≅ Ψ) (h : Φ.IsCompact.{w}) : Ψ.IsCompact.{w} := fun x hx =>
  (isCardinalPresentable _ Cardinal.aleph0.{w}).prop_of_iso (e.app x) (h x hx)

theorem isCompact_of_isEquivalence {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B]
    (Φ : A ⥤ B) [Φ.IsEquivalence] : Φ.IsCompact.{w} := fun x hx =>
  have : IsCardinalPresentable x Cardinal.aleph0.{w} := hx
  Φ.asEquivalence.toAdjunction.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{w} x

namespace DiskFunctor.LinearStructure

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C} {P : C → Prop}
  {F : DiskFunctor.{w, w + 1} hC P} {L : F.LinearStructure k} {M : C}

/-- A cocone with a locally finitely presentable vertex and compact legs on which compactness of
the functors out of the vertex is detected. -/
structure HasCompactLegs {D : PresentableLinearCategory.{w, w, w + 1} k}
    (G : F.PathCocone M D.carrier) : Prop where
  isLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{w} D.carrier
  isCompact_leg : ∀ X f, (G.cocone.leg X f).IsCompact.{w}
  detect : ∀ {E : PresentableLinearCategory.{w, w, w + 1} k} (Φ : D ⟶ E),
    (∀ X f, (G.cocone.leg X f ⋙ Φ.functor).IsCompact.{w}) → Φ.functor.IsCompact.{w}

/-- The property is carried along an equivalence. -/
theorem HasCompactLegs.of_equivalence {D D' : PresentableLinearCategory.{w, w, w + 1} k}
    {G : F.PathCocone M D.carrier} (h : HasCompactLegs G) {G' : F.PathCocone M D'.carrier}
    (Φ : D ⟶ D') [Φ.functor.IsEquivalence] (e : G.postcomp Φ.functor ≅ G') :
    HasCompactLegs G' where
  isLocallyFinitelyPresentable :=
    have := h.isLocallyFinitelyPresentable
    Φ.functor.asEquivalence.isCardinalLocallyPresentable Cardinal.aleph0.{w}
  isCompact_leg X f := isCompact_of_iso (PathCocone.appIso e X f)
    (isCompact_comp (h.isCompact_leg X f) (isCompact_of_isEquivalence _))
  detect {E} Ψ hΨ y hy := by
    have hΦΨ : (Φ ≫ Ψ).functor.IsCompact.{w} := h.detect (Φ ≫ Ψ) fun X f =>
      isCompact_of_iso
        (Functor.isoWhiskerRight (PathCocone.appIso e X f).symm Ψ.functor ≪≫
          Functor.associator _ _ _)
        (hΨ X f)
    let E₀ := Φ.functor.asEquivalence
    exact (isCardinalPresentable _ Cardinal.aleph0.{w}).prop_of_iso
      (Ψ.functor.mapIso (E₀.counitIso.app y))
      (hΦΨ _ (isCompact_of_isEquivalence E₀.inverse y hy))

/-- A functor on disks with locally finitely presentable values and compact functors. -/
def HasCompactValues (L : F.LinearStructure k) : Prop :=
  (∀ D, IsLocallyFinitelyPresentable.{w} (L.value D).carrier) ∧
    ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1), ((F.map D D').obj ⟨a⟩).IsCompact.{w}

/-- At an object with the property the cocone of the morphisms into it has the property. -/
theorem hasCompactLegs_tautCocone (hL : L.HasCompactValues) (D : {D : C // P D}) :
    HasCompactLegs (D := L.value D) (F.tautCocone D) where
  isLocallyFinitelyPresentable := hL.1 D
  isCompact_leg _ f := hL.2 f
  detect Φ h := isCompact_of_iso
    (Functor.isoWhiskerRight (F.mapId D) Φ.functor ≪≫ Functor.leftUnitor _) (h D (𝟙 D.1))

/-- A bicolimit over representatives, with enough shrinks, gives a universal cocone with the
property. -/
theorem exists_universal_hasCompactLegs {J : Type w} [Preorder J] {R : Representatives P M J}
    (hR : ∀ i j, i ≤ j ↔ ∃ a : (R.obj i).1 ⟶ (R.obj j).1, a ≫ R.incl j = R.incl i)
    (S : F.ShrinkSystem M) (hL : L.HasCompactValues) :
    ∃ (D : PresentableLinearCategory.{w, w, w + 1} k) (G : F.PathCocone M D.carrier),
      L.IsUniversal G ∧ HasCompactLegs G := by
  obtain ⟨D, σ, hσ, hD, hleg, hdet⟩ := exists_isBicolimit_locallyFinitelyPresentable
    (L.diagram R hR) (fun j => hL.1 (R.obj j)) fun f x hx => hL.2 _ x hx
  let ψ := Representatives.Cocone.ofDiagramCocone L hR σ
  let G₀ := (R.restriction F D.carrier).objPreimage ψ
  let i₀ := (R.restriction F D.carrier).objObjPreimageIso ψ
  refine ⟨D, ⟨G₀, S.pathAction G₀⟩, isUniversal_of_restriction hR S hσ ⟨G₀, S.pathAction G₀⟩ i₀,
    hD, fun X f => ?_, fun {E} Φ hΦ => hdet Φ fun j => ?_⟩
  · exact isCompact_of_iso (G₀.cell (R.toRep X f) _ f (R.toRep_incl X f)).symm
      (isCompact_comp (hL.2 _) (isCompact_of_iso (Representatives.Cocone.appIso i₀ _).symm
        (hleg _)))
  · exact isCompact_of_iso
      (Functor.isoWhiskerRight (Representatives.Cocone.appIso i₀ j) Φ.functor) (hΦ _ _)

end DiskFunctor.LinearStructure

open DiskFunctor LinearStructure

variable {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false) (Surface.continuous_comp false)
    (Surface.IsDiskUnion false)} {L : F.LinearStructure k}

/-- The zero value is locally finitely presentable and detects compactness. -/
theorem hasCompactLegs_zero {M : Surface.{w + 1} false} :
    HasCompactLegs (k := k) (D := asPresentable (PrTensor.PrCat.zero.{w} k)) (zeroCocone F M) where
  isLocallyFinitelyPresentable := PrTensor.PrCat.isLocallyFinitelyPresentable_zeroCat k
  isCompact_leg _ _ _ _ := PrTensor.PrCat.isFinitelyPresentable_zeroCat k _
  detect {E} Φ _ := by
    intro z _
    have := Φ.preservesColimits
    have hz : IsInitial (Φ.functor.obj z) := by
      have : PreservesColimitsOfSize.{0, 0} Φ.functor := preservesColimitsOfSize_shrink _
      exact IsInitial.isInitialObj _ _ (IsInitial.ofUniqueHom
        (fun Y => eqToHom (isZeroCat_zero.subsingleton.elim z Y))
        fun _ _ => (isZeroCat_zero.subsingleton_hom _ _).elim _ _)
    have hK : HasCardinalLT (Arrow (Discrete PEmpty.{1})) Cardinal.aleph0.{w} := by
      have : IsEmpty (Arrow (Discrete PEmpty.{1})) := ⟨fun f => f.left.as.elim⟩
      exact (hasCardinalLT_aleph0_iff _).2 inferInstance
    have : ∀ j : Discrete PEmpty.{1},
        IsCardinalPresentable ((Functor.empty.{0} E.carrier).obj j) Cardinal.aleph0.{w} :=
      fun j => j.as.elim
    exact isCardinalPresentable_of_isColimit' (asEmptyCocone _) hz Cardinal.aleph0 hK

/-- Values with compact legs at all surfaces, those of the functor on disks at the unions of
disks and those of universal cocones at the small surfaces. -/
theorem DiskFunctor.LinearStructure.HasCompactValues.exists_pick (hL : L.HasCompactValues) :
    ∃ pick : ∀ M, L.Pick IsLargeSurface.{w + 1, w} M,
      (∀ (M : {M : Surface.{w + 1} false // M.IsDiskUnion false}),
        pick M.1 = Pick.taut M (not_isLargeSurface_of_isDiskUnion M.2)) ∧
      (∀ M, HasCompactLegs (D := asPresentable (pick M).value) (pick M).col) ∧
      ∀ (M : Surface.{w + 1} false), Small.{w} M →
        L.IsUniversal (D := asPresentable (pick M).value) (pick M).col := by
  classical
  have h (M : Surface.{w + 1} false) (hs : Small.{w} M) :
      ∃ (D : PresentableLinearCategory.{w, w, w + 1} k) (G : F.PathCocone M D.carrier),
        L.IsUniversal G ∧ HasCompactLegs G :=
    exists_universal_hasCompactLegs (smoothDiscs_le_iff (Shrink.homeomorph.{w} M))
      (diskShrinkSystem F M) hL
  choose D G hG hGc using h
  refine ⟨fun M => if hP : M.IsDiskUnion false then
      Pick.taut ⟨M, hP⟩ (not_isLargeSurface_of_isDiskUnion hP)
    else if hs : Small.{w} M then Pick.ofUniversal (Large := IsLargeSurface.{w + 1, w})
      (not_not.2 hs) (G M hs) (hG M hs)
    else Pick.zero hs, fun M => dif_pos M.2, fun M => ?_, fun M hs => ?_⟩
  · have key : ∀ {p q : L.Pick IsLargeSurface.{w + 1, w} M}, p = q →
        HasCompactLegs (D := asPresentable q.value) q.col →
          HasCompactLegs (D := asPresentable p.value) p.col := by
      rintro p _ rfl hp
      exact hp
    by_cases hP : M.IsDiskUnion false
    · exact key (dif_pos hP) (hasCompactLegs_tautCocone hL ⟨M, hP⟩)
    by_cases hs : Small.{w} M
    · exact key ((dif_neg hP).trans (dif_pos hs)) (hGc M hs)
    · exact key ((dif_neg hP).trans (dif_neg hs)) hasCompactLegs_zero
  · have key : ∀ {p q : L.Pick IsLargeSurface.{w + 1, w} M}, p = q →
        L.IsUniversal (D := asPresentable q.value) q.col →
          L.IsUniversal (D := asPresentable p.value) p.col := by
      rintro p _ rfl hp
      exact hp
    by_cases hP : M.IsDiskUnion false
    · exact key (dif_pos hP) (isUniversal_tautCocone ⟨M, hP⟩)
    · exact key ((dif_neg hP).trans (dif_pos hs)) (hG M hs)

end FactorizationHomology.Bridge

end

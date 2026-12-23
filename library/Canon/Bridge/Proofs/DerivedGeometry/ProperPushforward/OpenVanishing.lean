import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.ChartPoints
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.ChartPushforward
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.SheafVanishing
import Canon.Lemmas.DerivedGeometry.BaseChange.AffinePushforward
import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.StableSheaves.Sheaves
import Canon.Lemmas.InfinityCat.AdjunctionComposition

/-!
# Sheaves pushed forward from an affine open, at charts

Pullback to an affine open of a prestack with affine diagonal has a fully faithful right adjoint.
Its values at a point of the open are those of the sheaf there, and at any chart those at a chart
in the open inside it.  So they vanish in the degrees in which the sheaf vanishes at all charts.

## Main results

* `DerivedGeometry.Prestack.exists_openPushforward`: the adjoint;
* `DerivedGeometry.Prestack.subsingleton_sheafHomologyIn_openPushforward`: its values in the open;
* `DerivedGeometry.Prestack.exists_chart_openPushforward`: its values at charts.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  {X : Prestack k} {P : Set (X.points _⦋0⦌)}

include hT in
/-- **Pullback to an affine open has a fully faithful right adjoint.** -/
theorem exists_openPushforward (hdiag : HasAffineDiagonal X.proj)
    (hP : ∀ a b, Edge a b → a ∈ P → b ∈ P) (haff : IsAffineSubprestack P) :
    ∃ (Gj : ((SSet.truncation 2).obj (QCoh (subprestack X hP) : SSet.{u + 1})).HomotopyCategory ⥤
        ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory)
      (_ : mapHomotopyCategory ((SSet.truncation 2).map
        (underlyingPullback (subprestackMap X hP))) ⊣ Gj), Gj.Full ∧ Gj.Faithful := by
  let j := subprestackMap X hP
  obtain ⟨G, adj, hmono, -⟩ := exists_affinePushforward j
    (leftFibrations_dgPointsMap_subprestackMap X hP)
    (isAffineMorphism_dgPointsMap_subprestackMap hP hT hdiag haff)
    (StableSheaves.isStableCategory_qcoh X).quasicategory
    (StableSheaves.isStableCategory_qcoh _).quasicategory
  obtain ⟨ff⟩ := adj.isInvertibleTransformation_counit_iff_fullyFaithful.1
    (hmono (mono_dgPointsMap_subprestackMap X hP))
  exact ⟨_, adj.homotopyCategoryAdjunction, ff.full, ff.faithful⟩

variable {hP : ∀ a b, Edge a b → a ∈ P → b ∈ P}

/-- Homology at a point of an open is that of the restriction to the open. -/
theorem exists_point_pullback (n : ℤ) {v : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hv : v.1.1 ∈ P) :
    ∃ x : (dgPoints (subprestack X hP) : SSet.{u + 1}) _⦋0⦌,
      ∀ F : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory,
        (sheafHomologyIn n X).obj (HomotopyCategory.mk v, F) =
          (sheafHomologyIn n (subprestack X hP)).obj (HomotopyCategory.mk x,
            (mapHomotopyCategory ((SSet.truncation 2).map
              (underlyingPullback (subprestackMap X hP)))).obj F) :=
  ⟨⟨(⟨v.1.1, (vertex_mem_fullSubcomplex_iff _).2 hv⟩, v.1.2), v.2⟩, fun F =>
    Functor.congr_obj (prod_sheafHomology_pullback (subprestackMap X hP) n)
      (HomotopyCategory.mk (V := (SSet.truncation 2).obj
        (dgPoints (subprestack X hP) : SSet.{u + 1}))
          ⟨(⟨v.1.1, (vertex_mem_fullSubcomplex_iff _).2 hv⟩, v.1.2), v.2⟩, F)⟩

variable
  {Gj : ((SSet.truncation 2).obj (QCoh (subprestack X hP) : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory}
  (adjj : mapHomotopyCategory ((SSet.truncation 2).map
    (underlyingPullback (subprestackMap X hP))) ⊣ Gj)
  [Gj.Full] [Gj.Faithful]

include adjj in
/-- At a point of the open the pushforward of the restriction vanishes with the sheaf. -/
theorem subsingleton_sheafHomologyIn_openPushforward (n : ℤ)
    {v : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hv : v.1.1 ∈ P)
    (F : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory)
    (h : Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk v, F)).module) :
    Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk v, Gj.obj ((mapHomotopyCategory
      ((SSet.truncation 2).map (underlyingPullback (subprestackMap X hP)))).obj F))).module := by
  obtain ⟨x, hx⟩ := exists_point_pullback (hP := hP) n hv
  rw [hx] at h ⊢
  exact subsingleton_sheafHomologyIn_of_iso x n (asIso (adjj.counit.app _)).symm h

variable (hdiag : HasAffineDiagonal X.proj) (hO : IsZariskiOpen (animatedAlgebras.piZero k) X.proj P)
  (haff : IsAffineSubprestack P)

include hT hdiag hO haff adjj in
/-- **At a chart a pushforward from an affine open is read at a chart in the open inside it.** -/
theorem exists_chart_openPushforward (c : AffineChart X) :
    ∃ d : AffineChart X, d.1.1.1 ∈ P ∧ Nonempty (Edge c.1.1.1 d.1.1.1) ∧ ∀ (n : ℤ) M,
      Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk d.1, Gj.obj M)).module →
      Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk c.1, Gj.obj M)).module := by
  obtain ⟨c, O, hOc, hcO, hci⟩ := c
  obtain ⟨hc', hc''⟩ := isStronglyInitial_dgPoints_of_open hT hOc hcO hci
  have hup : ∀ {W : Set (X.points _⦋0⦌)}, IsZariskiOpen (animatedAlgebras.piZero k) X.proj W →
      ∀ a b : (dgPoints X : SSet.{u + 1}) _⦋0⦌, Edge a b → a.1.1 ∈ W → b.1.1 ∈ W :=
    fun hW _ _ e h => hW.mem_of_edge (e.map ((dgPoints X).ι ≫ fst _ _)) h
  have := quasicategory_dgPoints X
  obtain ⟨⟨o, ho⟩, hoi⟩ := exists_initial_preimage (subprestackMap X hP) hT hdiag haff
    (R := {v | v.1.1 ∈ O}) (hup hOc) (z := ⟨c, hc'⟩) hc''
  let v := (dgPointsMap (subprestackMap X hP)).app _ o
  have hvO : v.1.1 ∈ O := (vertex_mem_fullSubcomplex_iff
    (P := {a : (dgPoints (subprestack X hP) : SSet.{u + 1}) _⦋0⦌ |
      ((dgPointsMap (subprestackMap X hP)).app _ a).1.1 ∈ O}) _).1 ho
  have hvP : v.1.1 ∈ P := dgPointsMap_subprestackMap_mem hP o
  let S : Set ((dgPoints X : SSet.{u + 1}) _⦋0⦌) := {a | a.1.1 ∈ P ∩ O}
  have hv : v ∈ S := ⟨hvP, hvO⟩
  have key : ∀ (S' : Set ((dgPoints (subprestack X hP) : SSet.{u + 1}) _⦋0⦌))
      (_ : {a | (dgPointsMap (subprestackMap X hP)).app _ a ∈ {w | w.1.1 ∈ O}} = S')
      (h : o ∈ (InfinityCat.fullSubcomplex _ S').obj (op ⦋0⦌)),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex _ S' : SSet.{u + 1})) ⟨o, h⟩ := by
    rintro _ rfl h
    exact hoi
  have hvi : IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) S :
      SSet.{u + 1})) ⟨v, (vertex_mem_fullSubcomplex_iff _).2 hv⟩ :=
    (isStronglyInitial_subprestack_iff hP (S := S) (fun a ha => ha.1)
      (h := (vertex_mem_fullSubcomplex_iff _).2 hv)).2 (key {a | (dgPointsMap (subprestackMap X hP)).app _ a ∈ S}
        (Set.ext fun a =>
        ⟨fun ha => ⟨dgPointsMap_subprestackMap_mem hP a, ha⟩, fun ha => ha.2⟩) _)
  have hchart : IsAffineOpenPoint X v.1.1 :=
    isAffineOpenPoint_of_isStronglyInitial_dgPoint hT (hO.inter hOc) hvi
  obtain ⟨e⟩ := hc''.nonempty_edge ⟨v, (vertex_mem_fullSubcomplex_iff _).2 hvO⟩
  let e' := e.map (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) _).ι
  refine ⟨⟨v, hchart⟩, hvP, ⟨e'.map ((dgPoints X).ι ≫ fst _ _)⟩, fun n M h => ?_⟩
  exact (Equiv.ofBijective _ (bijective_restriction_openPushforward hT hP haff adjj hdiag
    (R := {a | a.1.1 ∈ O}) (hup hOc) (z := ⟨c, hc'⟩) hc'' (S := S) (fun a => Iff.rfl)
    (d := ⟨v, (vertex_mem_fullSubcomplex_iff _).2 hv⟩) hvi
    (HomotopyCategory.homMk e'.toTruncated) n M)).subsingleton

end DerivedGeometry.Prestack

end

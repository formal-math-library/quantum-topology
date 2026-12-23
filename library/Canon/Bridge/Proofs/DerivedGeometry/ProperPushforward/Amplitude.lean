import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.InfinityCat.Adjunction
import Canon.Lemmas.CategoryTheory.Triangulated.DevissageBound
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.QCohTStructure
import Canon.Lemmas.DerivedGeometry.IndCoherent.QCohColimits
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.ChartIntersections
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.PointPushforward
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Pushforward has finite cohomological amplitude

Let `p` be a map from a prestack with affine diagonal and a finite affine open cover to a prestack
with affine diagonal.  A sheaf pushed forward from a member of the cover is then pushed forward on
the target from a dg point, so is connective if its module is; and every sheaf is built from such
sheaves in as many steps as there are members.  So pushforward along `p` of connective sheaves has
homology bounded below uniformly.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, Proposition 2.2.2.

## Main results

* `DerivedGeometry.Prestack.exists_amplitude_pushforward`: the bound.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  SSet Simplicial Opposite InfinityFoundations InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **Pushforward has finite amplitude**: for some `N` pushforwards of connective sheaves have no
homology below degree `-N` at the charts of the target. -/
theorem exists_amplitude_pushforward {P Y' : Prestack k} (p : P ⟶ Y')
    (cP : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) P.proj)
    (hdiagP : HasAffineDiagonal P.proj) (hdiagY' : HasAffineDiagonal Y'.proj)
    {hqY' : Quasicategory (QCoh Y' : SSet.{u + 1})} {hqP : Quasicategory (QCoh P : SSet.{u + 1})}
    (pqc : (⟨(QCoh P : SSet.{u + 1}), hqP⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨(QCoh Y' : SSet.{u + 1}), hqY'⟩)
    (adjp : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback p)) pqc) :
    ∃ N : ℤ, ∀ F ∈ connectiveSheaves P, ∀ (y : AffineChart Y') a,
      ∀ n < -N, ((valueTuple Y' (pqc.hom.app _ F) y.1).obj a).toDGModule.HomologyVanishes n := by
  have hT := isEquivalence_toAnimated k
  -- the triangulated homotopy categories, with exact evaluations and pushforward
  have hSP := isStableCategory_qcoh P
  have hSY := isStableCategory_qcoh Y'
  have hM := fun v : (DGAlgebra k) _⦋0⦌ => isStableCategory_underlying_modProj (v := v)
  have := hSP.quasicategory
  have := hSY.quasicategory
  have := fun v => (hM v).quasicategory
  obtain ⟨_, _, _, _, _, φ, _, hdist⟩ := exists_isTriangulated_hoFunctor _ hSP
  obtain ⟨_, _, _, _, _, φ', _, hdist'⟩ := exists_isTriangulated_hoFunctor _ hSY
  choose _ _ _ _ _ χ htri hdistM using fun v => exists_isTriangulated_hoFunctor _ (hM v)
  have := htri
  choose _ hexP using fun y => exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_underlyingEvaluation P y)
    (hM ((dgPoints.algebra P).app _ y)).exists_zero φ (χ _) hSP.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh P) fun _ => inferInstance) hdist
    (hdistM _)
  have := hexP
  choose _ hexY using fun y => exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_underlyingEvaluation Y' y)
    (hM ((dgPoints.algebra Y').app _ y)).exists_zero φ' (χ _) hSY.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Y') fun _ => inferInstance) hdist'
    (hdistM _)
  have := hexY
  obtain ⟨_, hpt⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (C := (QCoh Y' : SSet.{u + 1})) (D := (QCoh P : SSet.{u + 1})) (F := underlyingPullback p)
    (preservesSmallColimits_underlyingPullback_field p) hSP.exists_zero φ' φ hSY.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Y') fun _ => inferInstance) hdist' hdist
  let push : hoFunctor.obj (QCoh P : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh Y' : SSet.{u + 1}) :=
    (hoFunctor.map pqc.hom).toFunctor
  let adjP : (hoFunctor.map (underlyingPullback p)).toFunctor ⊣ push :=
    adjp.homotopyCategoryAdjunction
  let _ := adjP.rightAdjointCommShift ℤ
  have := adjP.commShift_of_leftAdjoint ℤ
  have : push.IsTriangulated := adjP.isTriangulated_rightAdjoint
  choose t ht using fun v => exists_tStructure_underlying_modProj (χ v) (hdistM v)
  -- the charts of the source, and the dg points of the target under them
  obtain ⟨m, c, G, hc, -, -, -, hadj, hfull, hfaith, hzero, hread⟩ :=
    PerfectStacks.exists_affine_charts hT P hdiagP cP
  have := hfull
  have := hfaith
  let adj := fun i => (hadj i).some
  let := fun i => (adj i).rightAdjointCommShift ℤ
  let evP := fun y => (hoFunctor.map (underlyingEvaluation P y)).toFunctor
  let evY := fun y => (hoFunctor.map (underlyingEvaluation Y' y)).toFunctor
  let R := fun i => (hoFunctor.map (G i)).toFunctor
  let LP : ℤ → ObjectProperty (hoFunctor.obj (QCoh P : SSet.{u + 1})) := fun a X =>
    ∀ y, (t _).IsLE ((evP y).obj X) a
  let LY : ℤ → ObjectProperty (hoFunctor.obj (QCoh P : SSet.{u + 1})) := fun a X =>
    ∀ y, (t _).IsLE ((evY y).obj (push.obj X)) a
  have hLP : ∀ X, LP 0 X → X.as.as ∈ connectiveSheaves P := fun X hX y a n hn =>
    (ht _ 0 ((underlyingEvaluation P y).app _ X.as.as)).1.1 (hX y).le a n (by omega)
  -- at level zero, pushing forward from a chart keeps connective sheaves connective
  have hR₀ : ∀ i X, LP 0 X →
      LP 0 ((R i).obj ((evP (c i)).obj X)) ∧ LY 0 ((R i).obj ((evP (c i)).obj X)) := by
    intro i X hX
    let b := (underlyingEvaluation P (c i)).app _ X.as.as
    have hb : ∀ a, ∀ n < 0, ((tupleOf b.1.1).obj a).toDGModule.HomologyVanishes n :=
      fun a n hn => hLP X hX (c i) a n hn
    obtain ⟨H, ⟨adjH⟩, hH⟩ := exists_point_pushforward hT hdiagP (c i)
    obtain ⟨H', ⟨adjH'⟩, hH'⟩ :=
      exists_point_pushforward hT hdiagY' ((dgPointsMap p).app _ (c i))
    have hev : (hoFunctor.map (underlyingEvaluation Y' ((dgPointsMap p).app _ (c i)))).toFunctor =
        (hoFunctor.map (underlyingPullback p)).toFunctor ⋙ evP (c i) := by
      exact (congrArg (fun F => (hoFunctor.map F).toFunctor)
        (underlyingPullback_comp_underlyingEvaluation p (c i)).symm).trans
        (congrArg _ (hoFunctor.map_comp _ _))
    refine ⟨fun y => ?_, fun y => ?_⟩
    · have : (t _).IsLE ((evP y).obj ((hoFunctor.map H).toFunctor.obj ((evP (c i)).obj X))) 0 :=
        ⟨(ht _ 0 ((underlyingEvaluation P y).app _ (H.app _ b))).1.2
          fun a n hn => hH b hb y a n (by omega)⟩
      exact (t _).isLE_of_iso
        ((evP y).mapIso ((adjH.rightAdjointUniq (adj i)).app ((evP (c i)).obj X))) 0
    · have : (t _).IsLE ((evY y).obj ((hoFunctor.map H').toFunctor.obj ((evP (c i)).obj X))) 0 :=
        ⟨(ht _ 0 ((underlyingEvaluation Y' y).app _ (H'.app _ b))).1.2
          fun a n hn => hH' b hb y a n (by omega)⟩
      exact (t _).isLE_of_iso ((evY y).mapIso
        ((adjH'.rightAdjointUniq ((adjP.comp (adj i)).ofNatIsoLeft (eqToIso hev.symm))).app
          ((evP (c i)).obj X))) 0
  -- a shift moves this to every level
  have hR : ∀ i a X, LP a X →
      LP a ((R i).obj ((evP (c i)).obj X)) ∧ LY a ((R i).obj ((evP (c i)).obj X)) := by
    intro i a X hX
    have h := hR₀ i (X⟦a⟧) fun y => by
      have := hX y
      have : (t _).IsLE (((evP y).obj X)⟦a⟧) 0 := (t _).isLE_shift _ a a 0
      exact (t _).isLE_of_iso (show ((evP y).obj X)⟦a⟧ ≅ (evP y).obj (X⟦a⟧) from
        (((evP y).commShiftIso a).app X).symm) 0
    refine ⟨fun y => ?_, fun y => ?_⟩
    · have := h.1 y
      have : (t _).IsLE (((evP y).obj ((R i).obj ((evP (c i)).obj X)))⟦a⟧) 0 :=
        (t _).isLE_of_iso
          (show (evP y).obj ((R i).obj ((evP (c i)).obj (X⟦a⟧))) ≅ _ from
            (evP y).mapIso ((evP (c i) ⋙ R i).commShiftIso a |>.app X) ≪≫
              ((evP y).commShiftIso a).app _) 0
      exact (t _).isLE_of_shift ((evP y).obj ((R i).obj ((evP (c i)).obj X))) a a 0
    · have := h.2 y
      have : (t _).IsLE (((evY y).obj (push.obj ((R i).obj ((evP (c i)).obj X))))⟦a⟧) 0 :=
        (t _).isLE_of_iso
          (show (evY y).obj (push.obj ((R i).obj ((evP (c i)).obj (X⟦a⟧)))) ≅ _ from
            (push ⋙ evY y).mapIso ((evP (c i) ⋙ R i).commShiftIso a |>.app X) ≪≫
              ((push ⋙ evY y).commShiftIso a).app _) 0
      exact (t _).isLE_of_shift ((evY y).obj (push.obj ((R i).obj ((evP (c i)).obj X)))) a a 0
  obtain ⟨N, hN⟩ := exists_bound_of_jointly_zero_detecting adj
    (fun i j X => PerfectStacks.isZero_restriction_pushforward hc hread adj i j X) hzero LP LY
    (fun a T hT' h₁ h₂ y => isLE_map_obj₃ (t _) (evP y) hT' (h₁ y) (h₂ y))
    (fun a T hT' h₂ h₃ y =>
      isLE_map_obj₁ (t _) (evY y) (push.map_distinguished _ hT') (h₂ y) (h₃ y))
    hR (fun a b hab X hX y => have := hX y; (t _).isLE_of_le _ a b)
    fun a X hX y => (t _).isLE_of_isZero ((evY y).map_isZero (push.map_isZero hX)) a
  refine ⟨N, fun F hF y a n hn => ?_⟩
  have h := hN 0 (hoObj F) (fun z => ⟨(ht _ 0 ((underlyingEvaluation P z).app _ F)).1.2
    fun a n hn => hF z a n (by omega)⟩) y.1
  exact (ht _ _ ((underlyingEvaluation Y' y.1).app _ (pqc.hom.app _ F))).1.1 h.le a n (by omega)

end DerivedGeometry.Prestack

end

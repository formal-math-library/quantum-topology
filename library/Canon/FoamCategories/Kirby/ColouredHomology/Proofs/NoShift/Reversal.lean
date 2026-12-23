/-
Kirby-coloured Khovanov homology without a regrading changes when a component is reversed.
-/
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.Common
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Discharge
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Discharge
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Value.Discharge
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Presentation
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Value
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.NoShift.Transfer
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.NoShift.Vanishing

/-!
# Reversing a component changes the unshifted Kirby-coloured homology

For three parallels of the great circle with framing `-1` the Kirby-coloured homology in the
degrees of framed oriented cables is not zero in the bidegree `(4, -5)`; with one component
reversed it is zero there.  So, in these degrees, it is no invariant of 2-handlebodies, nor of
framed links without orientations: the theorem of Hogancamp, Rose and Wedrich needs a regrading of
the parities.

## Main results

* `FoamCat.KirbyColour.StatementNotions.exists_isotopicB_not_iso`: the two links.
* `FoamCat.KirbyColour.StatementNotions.not_unshifted_invariant`: no invariance without regrading.
-/

open CategoryTheory
open scoped Manifold ContDiff Matrix DirectSum
open Metric

noncomputable section

namespace FoamCat.KirbyColour.StatementNotions

open Lasagna

variable {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}

/-- The parallels with the last one reversed. -/
abbrev lastReversed : Fin 3 → Bool := ![false, false, true]

/-- The strands of a cable of the parallels, counted with their directions. -/
theorem sum_sign_strands (ε : Fin 3 → Bool) (r : (Fin 3 → ℕ) × (Fin 3 → ℕ))
    (ε' : Fin (Fintype.card (Strand r)) → Bool)
    (hε : ∀ l, ε' l = (ε ((Fintype.equivFin (Strand r)).symm l).1 ^^
      ((Fintype.equivFin (Strand r)).symm l).2.isRight)) :
    (Fintype.card (Strand r) : ℤ) - 2 * (Finset.univ.filter fun l => ε' l).card =
      ∑ i, sign (ε i) * ((r.1 i : ℤ) - r.2 i) := by
  have h1 : (Fintype.card (Strand r) : ℤ) - 2 * (Finset.univ.filter fun l => ε' l).card =
      ∑ l, (1 - 2 * if ε' l then (1 : ℤ) else 0) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  have h2 : ∑ l, (1 - 2 * if ε' l then (1 : ℤ) else 0) =
      ∑ a : Strand r, (1 - 2 * if (ε a.1 ^^ a.2.isRight) then (1 : ℤ) else 0) :=
    Fintype.sum_equiv (Fintype.equivFin (Strand r)).symm _ _ fun l => by rw [hε]
  rw [h1, h2, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  rcases h : ε i <;> simp [sign, h] <;> ring

/-- **The summands of the parallels in high homological degrees vanish.** -/
theorem gradedPiece_parallelsTube_eq_bot (hA : A.IsKhRTwo) (ε : Fin 3 → Bool) (α : Fin 3 → ℤ)
    {h : ℤ} (hh : (∑ i, sign (ε i) * α i) ^ 2 < 2 * h) (j : ℤ) :
    CabledHomology.gradedPiece A (parallelsTube ε) α (h, j) = ⊥ := by
  classical
  rw [CabledHomology.gradedPiece, Submodule.span_eq_bot]
  rintro _ ⟨r, hr, ⟨d₁, d₂⟩, v, hd, rfl⟩
  obtain rfl : d₁ = h := by simpa using congrArg Prod.fst hd
  let a := fun l => (Fintype.equivFin (Strand r)).symm l
  have hp : Function.Injective fun l => bump (a l).1 (a l).point := fun x y e =>
    (Fintype.equivFin (Strand r)).symm.injective
      (Strand.point_injective (bump_eq_bump e).1 (bump_eq_bump e).2)
  have hJ : ∀ l t, cableLink (parallelsTube ε) r l t =
      baseTube 0 (Knot.Link.flip (ε (a l).1 ^^ (a l).2.isRight) t, bump (a l).1 (a l).point) := by
    intro l t
    show strandCurve (parallelsTube ε) (a l) t = _
    rw [strandCurve, parallelsTube_apply]
    congr 2
    rcases h : (a l).2 with x | x <;> cases ε (a l).1 <;>
      simp [Strand.direction, h, Knot.Link.flip]
  have hsum := sum_sign_strands ε r (fun l => ε (a l).1 ^^ (a l).2.isRight) fun _ => rfl
  simp only [hr] at hsum
  have := subsingleton_space_of_parallels hA isotopic_greatCircle_unknot baseTube
    (Knot.SphereTube.sphereLinkingNumber_corePair_tube (-1)) (cableLink (parallelsTube ε) r)
    (GlTwo.cableLoops (parallelsTube ε) r).tangents_eq hp _ hJ (by rwa [hsum]) d₂
  rw [Subsingleton.elim v 0, CabledHomology.mk, map_zero]
  rfl

/-- **The summand of the class `(1, 1, 1)` of the parallels in the bidegree `(4, -5)` is not
zero.** -/
theorem gradedPiece_allOne_ne_bot (hA : A.IsKhRTwo) :
    CabledHomology.gradedPiece A plainTube (fun _ => (1 : ℤ)) (4, -5) ≠ ⊥ := by
  obtain ⟨e⟩ := hasPeriodicity_isKhRTwo hA (parallelsFramed fun _ => false) plainTube
    (isFramedBy_parallelsTube _) mixedClass (fun _ => 1) (fun i => by fin_cases i <;> decide)
    (-1, 0)
  have hM : (parallelsLink fun _ => false).linkingMatrix
      (parallelsFramed fun _ => false).framing = Matrix.of fun _ _ => (-1 : ℤ) := by
    ext i j
    rw [linkingMatrix_parallelsFramed]
    rfl
  have hmix : formDegree (parallelsFramed fun _ => false) mixedClass = ((-1 : ℤ), (1 : ℤ)) := by
    show (_, _) = _
    rw [show (parallelsFramed fun _ => false).toLink = parallelsLink fun _ => false from rfl, hM]
    decide
  have hone : formDegree (parallelsFramed fun _ => false) (fun _ => (1 : ℤ)) =
      ((-5 : ℤ), (5 : ℤ)) := by
    show (_, _) = _
    rw [show (parallelsFramed fun _ => false).toLink = parallelsLink fun _ => false from rfl, hM]
    decide
  rw [hmix, hone] at e
  intro h0
  refine gradedPiece_oneEach_ne_bot hA ?_
  rw [show (((-1 : ℤ), (0 : ℤ)) - ((-1 : ℤ), (1 : ℤ)) : ℤ × ℤ) = (0, -1) from by decide,
    show (((-1 : ℤ), (0 : ℤ)) - ((-5 : ℤ), (5 : ℤ)) : ℤ × ℤ) = (4, -5) from by decide] at e
  rw [← Submodule.subsingleton_iff_eq_bot] at h0 ⊢
  exact @Equiv.subsingleton _ _ e.toEquiv h0

/-- **Reversing a component changes the homology in the degrees of framed oriented cables.**  Two
framed links of the 3-sphere which differ by the reversal of a component have homologies, both
without regrading, that differ in some bidegree. -/
theorem exists_isotopicB_not_iso (hA : A.IsKhRTwo) :
    ∃ (L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
      (H H' : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)),
      L.IsotopicB L' ∧ IsKirbyColouredKhR A L H ∧ IsKirbyColouredKhR A L' H' ∧
        ∃ p, ¬ Nonempty (H p ≅ H' p) := by
  have hex : ∀ L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      ∃ H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k), IsKirbyColouredKhR A L H := fun L => by
    obtain ⟨K, T, hK, hT⟩ := exists_tube_framing L
    obtain ⟨Φ, hΦ⟩ := exists_isCablingFunctor_isKhRTwo hA T 0
    exact exists_isKirbyColouredKhR_of_cablingFunctor hK hT hΦ
  obtain ⟨H, hH⟩ := hex (parallelsFramed fun _ => false)
  obtain ⟨H', hH'⟩ := hex (parallelsFramed lastReversed)
  refine ⟨_, _, H, H', isotopicB_parallelsFramed lastReversed, hH, hH', (4, -5), fun ⟨e⟩ => ?_⟩
  obtain ⟨f⟩ := hasCabledValue_of hA (exists_isHandleValue hA) 0 (parallelsFramed fun _ => false)
    plainTube (isFramedBy_parallelsTube _) H hH (4, -5)
  obtain ⟨f'⟩ := hasCabledValue_of hA (exists_isHandleValue hA) 0 (parallelsFramed lastReversed)
    (parallelsTube lastReversed) (isFramedBy_parallelsTube _) H' hH' (4, -5)
  have hzero : ∀ a : Fin 3 → Fin 2, Subsingleton ↥(CabledHomology.gradedPiece A
      (parallelsTube lastReversed) (fun i => ((a i).val : ℤ))
      ((4, -5) - (0 : (Fin 3 → ZMod 2) → ℤ × ℤ) fun i => ((a i).val : ZMod 2))) := fun a => by
    rw [Pi.zero_apply, sub_zero, Submodule.subsingleton_iff_eq_bot]
    refine gradedPiece_parallelsTube_eq_bot hA _ _ ?_ _
    have h0 := (a 0).isLt
    have h1 := (a 1).isLt
    have h2 := (a 2).isLt
    simp only [Fin.sum_univ_three, lastReversed, sign, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, cond_false, cond_true]
    interval_cases (a 0).val <;> interval_cases (a 1).val <;> interval_cases (a 2).val <;> norm_num
  have hs : Subsingleton ((a : Fin 3 → Fin 2) → ↥(CabledHomology.gradedPiece A
      (parallelsTube lastReversed) (fun i => ((a i).val : ℤ))
      ((4, -5) - (0 : (Fin 3 → ZMod 2) → ℤ × ℤ) fun i => ((a i).val : ZMod 2)))) :=
    ⟨fun _ _ => funext fun a => (hzero a).elim _ _⟩
  have hall := @Equiv.subsingleton _ _ (f.symm.trans (e.toLinearEquiv.trans f')).toEquiv hs
  refine gradedPiece_allOne_ne_bot hA ((Submodule.eq_bot_iff _).2 fun y hy => ?_)
  have hy' : y ∈ CabledHomology.gradedPiece A plainTube
      (fun i => (((fun _ => 1 : Fin 3 → Fin 2) i).val : ℤ))
      ((4, -5) - (0 : (Fin 3 → ZMod 2) → ℤ × ℤ) fun i =>
        (((fun _ => 1 : Fin 3 → Fin 2) i).val : ZMod 2)) := by
    rw [Pi.zero_apply, sub_zero]
    exact hy
  have := congrFun (hall.elim (Pi.single (fun _ => 1 : Fin 3 → Fin 2) ⟨y, hy'⟩) 0) fun _ => 1
  rw [Pi.single_eq_same] at this
  exact congrArg Subtype.val this

/-- **Kirby-coloured Khovanov homology in the degrees of framed oriented cables is no invariant of
2-handlebodies**: the invariance without shift is false unless the parities are regraded. -/
theorem not_unshifted_invariant (hA : A.IsKhRTwo) :
    ¬ ∀ (n n' : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
      (H H' : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)),
      IsKirbyColouredKhR A L H → IsKirbyColouredKhR A L' H' →
      (∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
        (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W),
        haveI : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
        _root_.Kirby.IsTwoHandlebody L W o ∧ _root_.Kirby.IsTwoHandlebody L' W o) →
      ∀ p, Nonempty (H p ≅ H' p) := by
  intro hinv
  obtain ⟨L, L', H, H', hiso, hH, hH', p, hp⟩ := exists_isotopicB_not_iso hA
  obtain ⟨W, iT, -, -, iC, iM, o, hW⟩ :=
    _root_.Kirby.IsTwoHandlebody.exists_common_of_isotopicB hiso
  exact hp (hinv 3 3 L L' H H' hH hH' ⟨W, iT, iC, iM, o, hW⟩ p)

end FoamCat.KirbyColour.StatementNotions

end

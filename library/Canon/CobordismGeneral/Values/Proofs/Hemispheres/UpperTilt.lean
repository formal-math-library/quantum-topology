import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Upper
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.HalfEquivalence
import Canon.CobordismGeneral.Values.Proofs.Overlap.Equivalence

/-!
# The tilt of the upper hemisphere

On the upper hemisphere the last times of the slice are minus the last times of the tangential
parts, as the cap there is reflected.  So the upper hemisphere ends at the tilt at height one
followed by an involution of sliced values: negating the last tangential part and the entries of
the last times across the axis.  The involution keeps the upper half and the overlap, so the tilt
followed by it is still seen as an equivalence on both.

## Main definitions

* `CobordismGeneral.Values.descendValue`: the involution.
* `CobordismGeneral.Values.upperTilt n`, `upperOverlapTilt n`: the tilts followed by it.

## Main results

* `CobordismGeneral.Values.upperOverlapTilt_ι`
* `CobordismGeneral.Values.isWeakEquivalence_precomp_forgetLast_upperTilt`
* `CobordismGeneral.Values.isWeakEquivalence_precomp_forgetLast_upperOverlapTilt`
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Canon.Bordism
open CobordismLow (Local.Sub Local.model Local.IsLocal)
open CobordismLow.Opens (fieldBord fieldBordMap valueSub value)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

open Slices (LastTimes slicedType forgetLast)

variable {n : ℕ}

/-- Negating the last tangential part and the last times across the axis. -/
def descendValue : C((slicedType (n + 1)).Value, (slicedType (n + 1)).Value) :=
  ⟨fun x ↦ ((flipLast x).1, ⟨-(flipLast x).2.1, neg_ne_zero.2 (flipLast x).2.2⟩), by
    have h : Continuous fun x : (slicedType (n + 1)).Value ↦ flipLast x := flipLast.continuous
    exact (continuous_fst.comp h).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp h)).neg.subtype_mk _)⟩

/-- Descending twice gives back the value. -/
theorem descendValue_descendValue (x : (slicedType (n + 1)).Value) :
    descendValue (descendValue x) = x := by
  refine Prod.ext (congrArg Prod.fst (flipLast_flipLast x) :) (Subtype.ext (funext fun j ↦ ?_))
  change -(timeSign (Fin.last (n + 1)) j * -(timeSign (Fin.last (n + 1)) j * x.2.1 j)) = x.2.1 j
  rw [mul_neg, neg_neg, ← mul_assoc, timeSign_mul_self, one_mul]

/-- Descending keeps values admissible. -/
theorem isAdmissible_descendValue (W : Submodule ℝ (Ambient (n + 1)))
    (x : (slicedType (n + 1)).Value) (h : (slicedType (n + 1)).IsAdmissible W x) :
    (slicedType (n + 1)).IsAdmissible W (descendValue x) := by
  obtain ⟨hspan, hsum, hker⟩ := isAdmissible_flipLast W x h
  refine ⟨hspan, ?_, fun c hc ↦ ?_⟩
  · change ∑ j, (-(flipLast x).2.1 j) • (flipLast x).1 j = 0
    simp only [neg_smul, Finset.sum_neg_distrib, hsum, neg_zero]
  · obtain ⟨r, hr⟩ := hker c hc
    exact ⟨-r, hr.trans (neg_smul_neg r (flipLast x).2.1).symm⟩

/-- Descending keeps the overlap. -/
theorem descendValue_mem_offAxis {x : (slicedType (n + 1)).Value} (h : x.2 ∈ offAxis n) :
    (descendValue x).2 ∈ offAxis n := by
  obtain ⟨j, hj⟩ := (flipLast_mem_offAxis_iff x).2 h
  exact ⟨j, neg_ne_zero.2 hj⟩

/-- Descending keeps each half. -/
theorem descendValue_mem_halfTimes {ε : ℝ} {x : (slicedType (n + 1)).Value}
    (h : x.2 ∈ halfTimes n ε) : (descendValue x).2 ∈ halfTimes n ε := by
  refine h.imp (fun h ↦ ?_) fun h ↦ descendValue_mem_offAxis h
  change 0 < ε * -(timeSign (Fin.last (n + 1)) (Fin.last (n + 1)) * x.2.1 (Fin.last (n + 1)))
  rwa [timeSign_self, neg_one_mul, neg_neg]

/-- Descending on the bordisms with last times in a set which it keeps. -/
def descendOn (S : Set (LastTimes (n + 1)))
    (hS : ∀ x : (slicedType (n + 1)).Value, x.2 ∈ S → (descendValue x).2 ∈ S) :
    (valueSub (slicedType (n + 1)) fun v ↦ v.2 ∈ S).toDiagram ⟶
      (valueSub (slicedType (n + 1)) fun v ↦ v.2 ∈ S).toDiagram :=
  Local.Sub.restrictMap (fieldBordMap descendValue isAdmissible_descendValue)
    (valueSub (slicedType (n + 1)) fun v ↦ v.2 ∈ S) (valueSub (slicedType (n + 1)) fun v ↦ v.2 ∈ S)
    fun {_ _} _ hz p ↦ hS _ (hz p)

/-- Descending is an involution. -/
theorem descendOn_descendOn (S : Set (LastTimes (n + 1)))
    (hS : ∀ x : (slicedType (n + 1)).Value, x.2 ∈ S → (descendValue x).2 ∈ S) :
    descendOn S hS ≫ descendOn S hS = 𝟙 _ := by
  ext d L z
  exact Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ descendValue_descendValue _)

/-- Descending is an isomorphism. -/
theorem isIso_descendOn (S : Set (LastTimes (n + 1)))
    (hS : ∀ x : (slicedType (n + 1)).Value, x.2 ∈ S → (descendValue x).2 ∈ S) :
    IsIso (descendOn S hS) :=
  ⟨descendOn S hS, descendOn_descendOn S hS, descendOn_descendOn S hS⟩

variable (n) in
/-- **The tilt of the upper hemisphere**, into the upper half. -/
def upperTilt : fieldBord (frameType (n + 1) (n + 1)) ⟶ (halfSub n 1).toDiagram :=
  halfTilt (n := n) (one_ne_zero (α := ℝ)) ≫
    descendOn (halfTimes n 1) fun _ ↦ descendValue_mem_halfTimes

variable (n) in
/-- **The tilt of the upper hemisphere**, into the overlap. -/
def upperOverlapTilt : (regularFrames n).toDiagram ⟶ (overlapSub n).toDiagram :=
  overlapTilt (n := n) (one_ne_zero (α := ℝ)) ≫
    descendOn (offAxis n) fun _ ↦ descendValue_mem_offAxis

/-- The tilts of the upper hemisphere commute with the inclusions. -/
theorem upperOverlapTilt_ι :
    upperOverlapTilt n ≫ Local.Sub.homOfLE (overlapSub_le (n := n) (ε := 1)) =
      (regularFrames n).ι ≫ upperTilt n :=
  rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)}

/-- **A complete target sees the upper half as framed bordisms**, read in one direction more,
along the tilt of the upper hemisphere. -/
theorem isWeakEquivalence_precomp_forgetLast_upperTilt (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (Functor.whiskerLeft (forgetLast (n + 1)) (upperTilt n)) (Local.model C)) := by
  have : IsIso (descendOn (halfTimes n 1) fun _ ↦ descendValue_mem_halfTimes) :=
    isIso_descendOn _ _
  rw [upperTilt, Functor.whiskerLeft_comp, Canon.mapSpace.precomp_comp]
  exact ((CobordismLow.Local.isLocal_of_isIso _).isWeakEquivalence
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)).comp
    ((isLocal_forgetLast_halfTilt (n := n) 1 one_ne_zero).isWeakEquivalence
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC))

/-- **A target with duals sees the overlap as the bordisms without critical points**, read in one
direction more, along the tilt of the upper hemisphere. -/
theorem isWeakEquivalence_precomp_forgetLast_upperOverlapTilt (hn : 0 < n)
    (hlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete D →
      HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint n D))
    (htop : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1), IsSymmetricMonoidalComplete D →
      HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (n + 1) D))
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (Functor.whiskerLeft (forgetLast (n + 1)) (upperOverlapTilt n)) (Local.model C)) := by
  have : IsIso (descendOn (offAxis n) fun _ ↦ descendValue_mem_offAxis) := isIso_descendOn _ _
  rw [upperOverlapTilt, Functor.whiskerLeft_comp, Canon.mapSpace.precomp_comp]
  exact ((CobordismLow.Local.isLocal_of_isIso _).isWeakEquivalence
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)).comp
    (isWeakEquivalence_precomp_forgetLast_overlapTilt one_ne_zero hn hlow htop hC hd)

end CobordismGeneral.Values

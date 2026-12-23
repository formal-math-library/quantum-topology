import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Hemisphere
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.Halves
import Canon.CobordismGeneral.Values.Proofs.Reverse.Fields

/-!
# The upper hemisphere

Negating the last tangential part and the last entry of the last times exchanges the two halves of
the last times and turns the tilt at one height into the tilt at the opposite one.  With the last
time reflected it carries the lower hemisphere, with its path of values, to the upper one, whose
values lie in the other half.

## Main definitions

* `CobordismGeneral.Values.flipLast`: the change of sliced values.
* `CobordismGeneral.Values.upperMember`: the upper hemisphere with its path of values.

## Main results

* `CobordismGeneral.Values.flipLast_tiltValue`: tilts at opposite heights.
* `CobordismGeneral.Values.value_upperMember_mem`: where the values lie.
-/

open CategoryTheory Set Function Canon.Bordism Matrix
open CobordismLow.Opens (value mapValue)
open CobordismGeneral.Slices (slicedType LastTimes)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- Negating the last tangential part and the last entry of the last times. -/
def flipLast : C((slicedType (n + 1)).Value, (slicedType (n + 1)).Value) :=
  ⟨fun x ↦ (fun j ↦ timeSign (Fin.last (n + 1)) j • x.1 j,
      ⟨fun j ↦ timeSign (Fin.last (n + 1)) j * x.2.1 j, fun h ↦ x.2.2 (funext fun j ↦ by
        have := congrFun h j
        calc x.2.1 j
            = timeSign (Fin.last (n + 1)) j * (timeSign (Fin.last (n + 1)) j * x.2.1 j) := by
              rw [← mul_assoc, timeSign_mul_self, one_mul]
          _ = 0 := by rw [this, Pi.zero_apply, mul_zero])⟩),
    by
      have h1 : Continuous fun x : (slicedType (n + 1)).Value ↦ x.1 := continuous_fst
      have h2 : Continuous fun x : (slicedType (n + 1)).Value ↦ x.2.1 :=
        continuous_subtype_val.comp continuous_snd
      exact (continuous_pi fun j ↦
        ((continuous_apply j).comp h1).const_smul (timeSign (Fin.last (n + 1)) j)).prodMk
        ((continuous_pi fun j ↦ continuous_const.mul
          ((continuous_apply j).comp h2)).subtype_mk _)⟩

/-- Flipping twice gives back the value. -/
theorem flipLast_flipLast (x : (slicedType (n + 1)).Value) : flipLast (flipLast x) = x :=
  Prod.ext (funext fun j ↦ show timeSign (Fin.last (n + 1)) j •
      timeSign (Fin.last (n + 1)) j • x.1 j = x.1 j by
      rw [smul_smul, timeSign_mul_self, one_smul])
    (Subtype.ext (funext fun j ↦ show timeSign (Fin.last (n + 1)) j *
      (timeSign (Fin.last (n + 1)) j * x.2.1 j) = x.2.1 j by
      rw [← mul_assoc, timeSign_mul_self, one_mul]))

/-- Flipping keeps values admissible. -/
theorem isAdmissible_flipLast (W : Submodule ℝ (Ambient (n + 1))) (x : (slicedType (n + 1)).Value)
    (h : (slicedType (n + 1)).IsAdmissible W x) :
    (slicedType (n + 1)).IsAdmissible W (flipLast x) := by
  set s := fun j ↦ timeSign (Fin.last (n + 1)) j
  have hs : ∀ j, s j * s j = 1 := timeSign_mul_self _
  obtain ⟨hspan, hsum, hker⟩ := h
  refine ⟨?_, ?_, fun c hc ↦ ?_⟩
  · rw [← hspan]
    refine le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j ↦
      show s j • x.1 j ∈ Submodule.span ℝ (range x.1) from
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))))
      (Submodule.span_le.2 (range_subset_iff.2 fun j ↦ ?_))
    have hj : x.1 j = s j • ((flipLast x).1 j) := by
      change x.1 j = s j • s j • x.1 j
      rw [smul_smul, hs, one_smul]
    rw [hj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
  · change ∑ j, (s j * x.2.1 j) • s j • x.1 j = 0
    simpa [smul_smul, mul_comm (s _) (x.2.1 _), mul_assoc, hs] using hsum
  · change ∑ j, c j • s j • x.1 j = 0 at hc
    obtain ⟨r, hr⟩ := hker (fun j ↦ c j * s j) (by simpa [smul_smul] using hc)
    refine ⟨r, funext fun j ↦ ?_⟩
    have := congrFun hr j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    change c j = r * (s j * x.2.1 j)
    rw [mul_left_comm, ← this, mul_left_comm, hs, mul_one]

/-- **Tilts at opposite heights differ by the flip.** -/
theorem flipLast_tiltValue {ε : ℝ} (h : ε ≠ 0) (w : Fin (n + 1) → Ambient (n + 1)) :
    flipLast (tiltValue ε h w) = tiltValue (-ε) (neg_ne_zero.2 h) w := by
  refine Prod.ext (funext fun j ↦ ?_) (Subtype.ext (funext fun j ↦ ?_))
  · induction j using Fin.lastCases with
    | last =>
      change timeSign (Fin.last (n + 1)) (Fin.last (n + 1)) •
          (Fin.snoc w (-ε⁻¹ • ∑ a, (w a).2 (Fin.last n) • w a) : Fin (n + 1 + 1) → _)
            (Fin.last (n + 1)) =
        (Fin.snoc w (-(-ε)⁻¹ • ∑ a, (w a).2 (Fin.last n) • w a) : Fin (n + 1 + 1) → _)
          (Fin.last (n + 1))
      simp [inv_neg]
    | cast a =>
      change timeSign (Fin.last (n + 1)) a.castSucc •
          (Fin.snoc w (-ε⁻¹ • ∑ a, (w a).2 (Fin.last n) • w a) : Fin (n + 1 + 1) → _) a.castSucc =
        (Fin.snoc w (-(-ε)⁻¹ • ∑ a, (w a).2 (Fin.last n) • w a) : Fin (n + 1 + 1) → _) a.castSucc
      rw [timeSign_of_ne _ (Fin.castSucc_ne_last a), one_smul, Fin.snoc_castSucc,
        Fin.snoc_castSucc]
  · change timeSign (Fin.last (n + 1)) j * (tiltValue ε h w).2.1 j = _
    induction j using Fin.lastCases with
    | last => rw [timeSign_self, tiltValue_last, tiltValue_last, neg_one_mul]
    | cast a =>
      rw [timeSign_of_ne _ (Fin.castSucc_ne_last a), one_mul, tiltValue_castSucc,
        tiltValue_castSucc]

/-- Flipping exchanges the halves. -/
theorem flipLast_mem_halfTimes_iff {ε : ℝ} (x : (slicedType (n + 1)).Value) :
    (flipLast x).2 ∈ halfTimes n ε ↔ x.2 ∈ halfTimes n (-ε) := by
  refine or_congr ?_ (exists_congr fun j ↦ ?_)
  · change 0 < ε * (timeSign (Fin.last (n + 1)) (Fin.last (n + 1)) * x.2.1 _) ↔ _
    rw [timeSign_self, neg_one_mul, mul_neg, neg_mul]
  · change timeSign (Fin.last (n + 1)) j.castSucc * x.2.1 _ ≠ 0 ↔ _
    rw [timeSign_of_ne _ (Fin.castSucc_ne_last j), one_mul]

/-- Flipping keeps the overlap. -/
theorem flipLast_mem_offAxis_iff (x : (slicedType (n + 1)).Value) :
    (flipLast x).2 ∈ offAxis n ↔ x.2 ∈ offAxis n := by
  refine exists_congr fun j ↦ ?_
  change timeSign (Fin.last (n + 1)) j.castSucc * x.2.1 _ ≠ 0 ↔ _
  rw [timeSign_of_ne _ (Fin.castSucc_ne_last j), one_mul]

variable {a b : SimplexCategory}

/-- **The upper hemisphere with its path of values.** -/
def upperMember (g : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure (slicedType (n + 1))) 1 (boxLen n) a :=
  mapValue flipLast (reverseStructured (Fin.last n) (hemisphereMember g)) fun p ↦
    isAdmissible_flipLast _ _ (((reverseStructured (Fin.last n) (hemisphereMember g)).str :
      TangentField (slicedType (n + 1))
        (reverseStructured (Fin.last n) (hemisphereMember g)).family.total).isAdmissible p)

/-- **The upper hemisphere lies over the upper half.** -/
theorem value_upperMember_mem (g : C(Canon.TopologicalSimplex a.len, I))
    (p : (upperMember (n := n) g).family.total) :
    (value (upperMember g) p).2 ∈ halfTimes n 1 :=
  (flipLast_mem_halfTimes_iff _).2
    (value_hemisphereMember_mem g ⟨_, (mem_total_reverseFamily (Fin.last n)).1 p.2⟩)

end CobordismGeneral.Values

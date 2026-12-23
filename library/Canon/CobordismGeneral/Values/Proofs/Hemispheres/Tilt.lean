import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Regular
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.HeightShear

/-!
# Tilting framed bordisms into sliced values

A framed bordism of dimension `n` is the slice at height zero of its product with a line, for a
last time tilted by the bordism's own last time: the last times `c` of the frame, completed by a
height `ε`, are the last times of the tilted time, and the frame, completed by the vector which
makes the relation with them hold, gives the tangential parts.  This is a map to the bordisms with
sliced values which changes no point.  The new coordinate is the height, so the values lie over one
open half space of last times, and over the bordisms without critical points of their last time
they are off the axis.

## Main definitions

* `CobordismGeneral.Values.tiltVector`, `tiltValue`: the value at a frame.
* `CobordismGeneral.Values.tilt n ε h`: the map of diagrams.

## Main results

* `CobordismGeneral.Values.isAdmissible_tiltValue`: the values are admissible.
* `CobordismGeneral.Values.tiltValue_last`: the last time along the height.
* `CobordismGeneral.Values.exists_tiltValue_ne_zero`: off the axis without critical points.
-/

open CategoryTheory Opposite Set HigherCat Canon.Bordism
open CobordismLow.Opens (fieldBord mapValue value)
open CobordismLow.Slices (IsRegular)

noncomputable section

namespace CobordismGeneral.Values

open Slices (LastTimes slicedType)

variable {n : ℕ} (ε : ℝ)

/-- The last times of the vectors of a frame, with a height. -/
def tiltVector (w : Fin (n + 1) → Ambient (n + 1)) : Fin (n + 1 + 1) → ℝ :=
  Fin.snoc (fun a ↦ (w a).2 (Fin.last n)) ε

/-- The height is the last coordinate. -/
@[simp]
theorem tiltVector_last (w : Fin (n + 1) → Ambient (n + 1)) :
    tiltVector ε w (Fin.last (n + 1)) = ε := by
  simp [tiltVector]

/-- The other coordinates are the last times. -/
@[simp]
theorem tiltVector_castSucc (w : Fin (n + 1) → Ambient (n + 1)) (a : Fin (n + 1)) :
    tiltVector ε w a.castSucc = (w a).2 (Fin.last n) := by
  simp [tiltVector]

/-- The last times and the height depend continuously on the frame. -/
theorem continuous_tiltVector : Continuous (tiltVector (n := n) ε) := by
  refine continuous_pi fun j ↦ ?_
  induction j using Fin.lastCases with
  | last => simpa using continuous_const
  | cast a =>
    simp only [tiltVector_castSucc]
    exact (continuous_apply (Fin.last n)).comp (continuous_snd.comp (continuous_apply a))

variable (h : ε ≠ 0)

/-- The value of the tilt at a frame: the frame with the vector that makes the relation hold, and
the last times completed by the height. -/
def tiltValue : C((frameType (n + 1) (n + 1)).Value, (slicedType (n + 1)).Value) :=
  ⟨fun w ↦ (Fin.snoc w (-ε⁻¹ • ∑ a, (w a).2 (Fin.last n) • w a),
      ⟨tiltVector ε w, fun e ↦ h ((tiltVector_last ε w).symm.trans
          (congrFun e (Fin.last (n + 1))))⟩), by
    refine Continuous.prodMk (continuous_pi fun j ↦ ?_) ((continuous_tiltVector ε).subtype_mk _)
    induction j using Fin.lastCases with
    | last =>
      change Continuous fun w : Fin (n + 1) → Ambient (n + 1) ↦
        (Fin.snoc w (-ε⁻¹ • ∑ a, (w a).2 (Fin.last n) • w a) : Fin (n + 1 + 1) → Ambient (n + 1))
          (Fin.last (n + 1))
      simp only [Fin.snoc_last]
      fun_prop
    | cast a =>
      change Continuous fun w : Fin (n + 1) → Ambient (n + 1) ↦
        (Fin.snoc w (-ε⁻¹ • ∑ a, (w a).2 (Fin.last n) • w a) : Fin (n + 1 + 1) → Ambient (n + 1))
          a.castSucc
      simp only [Fin.snoc_castSucc]
      exact continuous_apply a⟩

/-- The last time along the height is the height. -/
theorem tiltValue_last (w : Fin (n + 1) → Ambient (n + 1)) :
    (tiltValue ε h w).2.1 (Fin.last (n + 1)) = ε :=
  tiltVector_last ε w

/-- The last times along the frame are those of the frame. -/
theorem tiltValue_castSucc (w : Fin (n + 1) → Ambient (n + 1)) (a : Fin (n + 1)) :
    (tiltValue ε h w).2.1 a.castSucc = (w a).2 (Fin.last n) :=
  tiltVector_castSucc ε w a

/-- A frame of the tangent space gives an admissible value. -/
theorem isAdmissible_tiltValue {W : Submodule ℝ (Ambient (n + 1))}
    {w : Fin (n + 1) → Ambient (n + 1)} (hw : LinearIndependent ℝ w)
    (hspan : Submodule.span ℝ (range w) = W) :
    (slicedType (n + 1)).IsAdmissible W (tiltValue ε h w) := by
  have e : tiltValue ε h w =
      (graphVector (Fin.last (n + 1)) (tiltVector ε w) w, (tiltValue ε h w).2) := by
    refine Prod.ext ?_ rfl
    change (Fin.snoc w (-ε⁻¹ • ∑ a, (w a).2 (Fin.last n) • w a) :
      Fin (n + 1 + 1) → Ambient (n + 1)) = _
    rw [graphVector_last]
    simp
  rw [e]
  exact isAdmissible_graphVector _ hw hspan (tiltValue ε h w).2
    ((tiltValue_last ε h w).trans_ne h)

/-- The frames of a family span its tangent spaces. -/
theorem span_value_frame {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (frameType n n)) m k a) (p : σ.family.total) :
    Submodule.span ℝ (range (value σ p)) = verticalTangent σ.family.total p.1 := by
  obtain ⟨hrank, hfin⟩ := σ.family.finrank_verticalTangent_total p.2
  have hp := (σ.str : TangentField (frameType n n) σ.family.total).isAdmissible p
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hp.2)) ?_
  exact (finrank_span_eq_card hp.1).trans ((Fintype.card_fin n).trans hrank.symm)

/-- The values of the tilt of a family are admissible. -/
theorem isAdmissible_tiltValue_value {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m k a)
    (p : σ.family.total) :
    (slicedType (n + 1)).IsAdmissible (verticalTangent σ.family.total p.1)
      (tiltValue ε h (value σ p)) :=
  isAdmissible_tiltValue ε h
    ((σ.str : TangentField (frameType (n + 1) (n + 1)) σ.family.total).isAdmissible p).1
    (span_value_frame σ p)

variable (n) in
/-- **The tilt**: framed bordisms as bordisms with sliced values, with the same points. -/
def tilt : fieldBord (frameType (n + 1) (n + 1)) ⟶ fieldBord (slicedType (n + 1)) where
  app _ :=
    { app := fun _ ↦ ↾fun σ ↦
        mapValue (tiltValue ε h)
          (σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) _ _ _)
          fun p ↦ isAdmissible_tiltValue_value ε h
            (σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) _ _ _) p
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- Without critical points of the last time the last times are off the axis of heights. -/
theorem exists_tiltValue_ne_zero {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m k a}
    (hσ : IsRegular σ.family) (p : σ.family.total) :
    ∃ j : Fin (n + 1), (tiltValue ε h (value σ p)).2.1 j.castSucc ≠ 0 := by
  obtain ⟨v, hv, hv'⟩ := hσ p.1 p.2 fun _ ↦ 1
  rw [← span_value_frame σ p] at hv
  let w : Fin (n + 1) → Ambient (n + 1) := value σ p
  change ∃ j : Fin (n + 1), tiltVector ε w j.castSucc ≠ 0
  by_contra hne
  push Not at hne
  have hw : ∀ j, (w j).2 (Fin.last n) = 0 := fun j ↦ by
    rw [← tiltVector_castSucc ε w j]
    exact hne j
  have hzero : v.2 (Fin.last n) = 0 := by
    refine Submodule.span_induction (p := fun x _ ↦ x.2 (Fin.last n) = 0) ?_ rfl ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      exact hw j
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro r x _ hx
      simp [hx]
  exact one_ne_zero ((hv' (Fin.last n) le_rfl).symm.trans hzero)

end CobordismGeneral.Values

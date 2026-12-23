import Canon.CobordismSingularities.Proofs.Excision.AllowedClasses
import Canon.CobordismSingularities.Structured.Proofs.Excision.Band

/-!
# Feature classes of structured configurations with a band lie in allowed sets

The adapted coordinates show whether the top radial is within the narrow width.  Where it is, and
the width is less than one, a point is of the deepest stratum or has positive weight; elsewhere
its top radial is not zero, so it is above the deepest stratum.  So in a member with a band every
class of equal features lies in one of two open sets: the lower, off the deepest stratum and its
wall, and the upper, the deepest stratum with the points of positive weight.

## Main results

* `CobordismSingularities.Structured.Excision.continuous_codim`: the codimension is continuous.
* `CobordismSingularities.Structured.Excision.coordPart_zero_of_lt`: the deepest stratum has no
  top radial.
* `CobordismSingularities.Structured.Excision.IsBand.hasAllowedClasses`: the allowed classes.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.Tower (PartProperty)
open CobordismSingularities.Excision (coordPart squareCoord halfMember HasAllowedClasses)
open CobordismSingularities.Generic (adapted)
open scoped Simplicial

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- The codimension of a value is continuous. -/
theorem continuous_codim {X : ConfigShape n k} : Continuous (codim (X := X)) :=
  continuous_sigma fun j ↦
    (continuous_const : Continuous fun _ : StratumValue X j ↦ (j : ℕ))

/-- The codimension of a value is at most the length. -/
theorem codim_le {X : ConfigShape n k} (v : ConfigValue X) : codim v ≤ k :=
  Nat.lt_succ_iff.1 v.1.isLt

variable {X : ConfigShape n (k + 1)}

/-- Points of the deepest stratum have no top radial. -/
theorem coordPart_zero_of_lt {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    (hσ : IsConfig σ) {p : σ.family.total} (hp : k < codim (value σ p)) :
    coordPart n p.1.1.1 0 = 0 := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  refine (hσ β).support p hβ 0 ?_
  rw [show codim (value σ p) = k + 1 by have := codim_le (value σ p); omega]
  rintro (h | ⟨h, -⟩) <;> omega

variable {y : StructuredFamily (fieldStructure (bandType X)) m K ⦋0⦌} {E : Type*}
  {φ : Ambient n → E} {d e : ℕ → ℝ}

/-- Points within a width less than one are of the deepest stratum or have positive weight. -/
theorem IsBand.upper_of_lt {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
    (hσ : IsBand σ) (p : σ.family.total) (hr : |coordPart n p.1.1.1 0| < 1) :
    k < codim (value σ p).1 ∨ 0 < (value σ p).2.1 := by
  rcases lt_or_ge k (codim (value σ p).1) with hk | hk
  · exact Or.inl hk
  · refine Or.inr ?_
    rw [hσ.weight p, if_pos hk]
    exact lt_max_of_lt_left (by linarith)

/-- **Allowed classes.** In a member with a band the classes of a feature which determines the
adapted coordinates, narrower than one at the top, lie in open sets of allowed parts when the
open sets inside the lower set and those inside the upper set are allowed. -/
theorem IsBand.hasAllowedClasses (hy : IsBand y) (hc : IsConfig (forgetBand y))
    (hd : 0 < d (k + 1)) (hd₁ : d (k + 1) < 1)
    (hφ : ∀ u ∈ halfMember y, ∀ u' ∈ halfMember y, u.2 = u'.2 → φ u = φ u' →
      adapted (k + 1) d e (squareCoord n (k + 1) u.1) =
        adapted (k + 1) d e (squareCoord n (k + 1) u'.1))
    {G : PartProperty (bandType X)}
    (hlower : ∀ W : Set (Point n 0), IsOpen W → (∀ p : y.family.total, p.1 ∈ W →
      codim (value y p).1 ≤ k ∧ coordPart n p.1.1.1 0 ≠ 0) → G y W)
    (hupper : ∀ W : Set (Point n 0), IsOpen W → (∀ p : y.family.total, p.1 ∈ W →
      k < codim (value y p).1 ∨ 0 < (value y p).2.1) → G y W) : HasAllowedClasses G y φ := by
  have hcont := (y.str : TangentField (bandType X) y.family.total).continuous_value
  have hcodim := continuous_codim.comp (continuous_fst.comp hcont)
  obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.1
    (show IsOpen (X := y.family.total)
      {p | codim (value y p).1 ≤ k ∧ coordPart n p.1.1.1 0 ≠ 0} from
      ((isOpen_discrete (Iic k)).preimage hcodim).inter (isOpen_ne.preimage
        ((continuous_apply _).comp
          (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))))
  obtain ⟨W, hWo, hWeq⟩ := isOpen_induced_iff.1
    (show IsOpen (X := y.family.total) {p | k < codim (value y p).1 ∨ 0 < (value y p).2.1} from
      ((isOpen_discrete (Ioi k)).preimage hcodim).union
        (isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp hcont))))
  intro u hu
  have hsq : ∀ v : Ambient n, squareCoord n (k + 1) v.1 0 = coordPart n v.1 0 ^ 2 :=
    fun _ ↦ if_pos k.succ_pos
  have hiff : ∀ v ∈ halfMember y, v.2 = u.2 → φ v = φ u →
      (coordPart n v.1 0 ^ 2 ≤ d (k + 1) ↔ coordPart n u.1 0 ^ 2 ≤ d (k + 1)) :=
    fun v hv ht hφv ↦ by
      simpa only [hsq] using
        CobordismSingularities.Excision.le_iff_of_adapted_eq hd (hφ v hv u hu ht hφv)
  let pt : ∀ v ∈ halfMember y, y.family.total := fun v hv ↦ ⟨(v, stdSimplex.vertex 0), hv.1⟩
  by_cases hr : coordPart n u.1 0 ^ 2 ≤ d (k + 1)
  · refine ⟨W, hWo, hupper W hWo fun p hp ↦ (Set.ext_iff.1 hWeq p).1 hp,
      fun v hv ht hφv ↦ (Set.ext_iff.1 hWeq (pt v hv)).2 (hy.upper_of_lt (pt v hv) ?_)⟩
    exact (sq_lt_one_iff_abs_lt_one _).1 (((hiff v hv ht hφv).2 hr).trans_lt hd₁)
  · refine ⟨U, hUo, hlower U hUo fun p hp ↦ (Set.ext_iff.1 hUeq p).1 hp,
      fun v hv ht hφv ↦ (Set.ext_iff.1 hUeq (pt v hv)).2 ?_⟩
    have h0 : coordPart n v.1 0 ≠ 0 := fun h ↦ hr ((hiff v hv ht hφv).1 (by
      rw [h]
      simpa using hd.le))
    exact ⟨not_lt.1 fun hk ↦ h0 (coordPart_zero_of_lt hc (p := pt v hv) hk), h0⟩

end CobordismSingularities.Structured.Excision

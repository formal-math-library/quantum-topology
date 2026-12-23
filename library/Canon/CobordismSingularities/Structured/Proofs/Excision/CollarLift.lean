import Canon.CobordismSingularities.Structured.Proofs.Excision.AllowedClasses
import Canon.CobordismSingularities.Structured.Proofs.Excision.Product

/-!
# Narrow collar families carry bands

Where all points of codimension at most `k` have top radial less than one, a band records
exactly what a collar family records: the weight is a function of the point and the value.  So
forgetting the weight is a bijection from such bands onto such collar families.

## Main definitions

* `CobordismSingularities.Structured.Excision.narrowSet X`: the points within the band or on the
  deepest stratum.
* `CobordismSingularities.Structured.Excision.bandOver σ`: the band over a collar family.

## Main results

* `CobordismSingularities.Structured.Excision.IsCollarFamily.isBand`: narrow collar families
  carry bands.
* `CobordismSingularities.Structured.Excision.IsBand.value_eq`: bands are determined by what they
  record.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (coordPart)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

variable (X) in
/-- The points within the band or on the deepest stratum. -/
def narrowSet : Set (Canon.Bordism.Ambient n × (collarType X).Value) :=
  {z | k < codim z.2.1 ∨ |coordPart n z.1.1 0| < 1}

variable (X) in
/-- The points within the band or on the deepest stratum form an open set. -/
theorem isOpen_narrowSet : IsOpen (narrowSet X) :=
  ((isOpen_discrete (Ioi k)).preimage
    (continuous_codim.comp (continuous_fst.comp continuous_snd))).union
    (isOpen_lt (continuous_abs.comp ((continuous_apply _).comp
      (continuous_fst.comp continuous_fst))) continuous_const)

/-- The weight of a band at a point with a value. -/
def bandWidth {l : ℕ} (p : Point n l) (v : ConfigValue X) : ℝ :=
  if codim v ≤ k then max (1 - |coordPart n p.1.1 0|) 0 else 0

/-- The weights are continuous along a family. -/
theorem continuous_bandWidth (σ : StructuredFamily (fieldStructure (collarType X)) m K a) :
    Continuous fun p : σ.family.total ↦ bandWidth p.1 (value σ p).1 := by
  have hc : Continuous fun p : σ.family.total ↦ codim (value σ p).1 :=
    continuous_codim.comp
      (σ.str : TangentField (collarType X) σ.family.total).continuous_value.fst
  refine Continuous.if (fun p hp ↦ ?_) ?_ continuous_const
  · have : IsClopen {p : σ.family.total | codim (value σ p).1 ≤ k} :=
      (isClopen_discrete (Iic k)).preimage hc
    rw [this.frontier_eq] at hp
    exact hp.elim
  · exact (continuous_const.sub (continuous_abs.comp ((continuous_apply _).comp
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))))).max continuous_const

/-- The band over a collar family. -/
def bandOver (σ : StructuredFamily (fieldStructure (collarType X)) m K a) :
    StructuredFamily (fieldStructure (bandType X)) m K a :=
  ⟨σ.family, ({
    value := fun p ↦ ((value σ p).1, (bandWidth p.1 (value σ p).1, (value σ p).2))
    continuous_value :=
      (σ.str : TangentField (collarType X) σ.family.total).continuous_value.fst.prodMk
        ((continuous_bandWidth σ).prodMk
          (σ.str : TangentField (collarType X) σ.family.total).continuous_value.snd)
    isAdmissible := fun _ ↦ ⟨trivial, trivial⟩ } :
    TangentField (bandType X) σ.family.total)⟩

/-- **A narrow collar family carries a band.** -/
theorem IsCollarFamily.isBand {σ : StructuredFamily (fieldStructure (collarType X)) m K a}
    (hσ : IsCollarFamily σ)
    (h : ∀ p : σ.family.total, (p.1.1, value σ p) ∈ narrowSet X) : IsBand (bandOver σ) := by
  have hr : ∀ p : σ.family.total, codim (value σ p).1 ≤ k → |coordPart n p.1.1.1 0| < 1 :=
    fun p hp ↦ (h p).resolve_left (not_lt.2 hp)
  refine ⟨⟨fun p hp _ ↦ ?_, fun p q hp hq _ ↦ hσ.part p q hp hq (mem_univ _), hσ.wall,
    fun p hp ↦ hσ.off p (Or.inl (hp.elim id fun hE ↦ not_le.1 fun hc ↦ hE (hr p hc))),
    hσ.continuous_class, hσ.regular_walls, hσ.translated⟩, fun _ ↦ rfl⟩
  obtain ⟨β, hβ, hw, hall, hex⟩ := hσ.product p hp (mem_univ _)
  exact ⟨β, hβ, hw, fun q e hq ↦ ⟨(hall q e hq).1, fun _ ↦ (hall q e hq).2 (mem_univ _)⟩, hex⟩

/-- **The value of a band is determined by the point and what is recorded.** -/
theorem IsBand.value_eq {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
    (hσ : IsBand σ) (p : σ.family.total) :
    value σ p = ((value σ p).1, (bandWidth p.1 (value σ p).1, (value σ p).2.2)) :=
  Prod.ext rfl (Prod.ext (hσ.weight p) rfl)

/-- The points of a band inside the set of the collar lie within the band or on the deepest
stratum. -/
theorem IsBand.narrow {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
    (hσ : IsBand σ) (p : σ.family.total) (h : (p.1.1, value σ p) ∈ bandUpper X) :
    k < codim (value σ p).1 ∨ |coordPart n p.1.1.1 0| < 1 :=
  (lt_or_ge k (codim (value σ p).1)).imp id fun hp ↦ hσ.abs_lt_one p hp h

/-- Within the band or on the deepest stratum a band lies in the set of the collar. -/
theorem IsBand.mem_bandUpper {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
    (hσ : IsBand σ) (p : σ.family.total)
    (h : k < codim (value σ p).1 ∨ |coordPart n p.1.1.1 0| < 1) :
    (p.1.1, value σ p) ∈ bandUpper X := by
  rcases lt_or_ge k (codim (value σ p).1) with hk | hk
  · exact Or.inl (show codim (value σ p).1 = k + 1 by have := codim_le (value σ p).1; omega)
  · exact Or.inr ⟨hk, (hσ.upper_of_lt p (h.resolve_left (not_lt.2 hk))).resolve_left
      (not_lt.2 hk)⟩

end CobordismSingularities.Structured.Excision

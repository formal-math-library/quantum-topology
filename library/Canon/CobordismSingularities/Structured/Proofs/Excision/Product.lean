import Canon.CobordismSingularities.Proofs.Excision.SingleBand
import Canon.CobordismSingularities.Proofs.Excision.TopLinkage
import Canon.CobordismSingularities.Structured.Proofs.Excision.AllowedClasses
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandSub

/-!
# The allowed sets of the band and their products

A point with its value is allowed off the deepest stratum and its wall, or on the deepest stratum
and where the band has positive weight.  Both sets are open, since the stratum of a value is open.
Where all points are in the second set the products of the band are recorded at every radial that
occurs, so that forgetting the weight gives a collar family; in the first set forgetting the band
gives a configuration without deepest stratum.

## Main definitions

* `CobordismSingularities.Structured.Excision.bandLower X`, `bandUpper X`: the allowed sets.
* `CobordismSingularities.Structured.Excision.bandParts X`: the parts inside one of them.
* `CobordismSingularities.Structured.Excision.bandToCollar X`: the map forgetting the weight.

## Main results

* `CobordismSingularities.Structured.Excision.isPartProperty_bandParts`.
* `forget_mem_lowerSub`, `bandToCollar_mem_collarSub`, `bandToCollar_mem_collarLowerSub`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value fieldBordMap)
open CobordismLow.Tower (PartProperty IsPartProperty)
open CobordismSingularities.Excision (coordPart forgetWeight valueSetSub valueParts labelSets
  isOpen_labelSets isPartProperty_valueParts)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} (X : ConfigShape n (k + 1))

/-- The allowed set of the lower part: off the deepest stratum and its wall. -/
def bandLower : Set (Canon.Bordism.Ambient n × (bandType X).Value) :=
  {z | codim z.2.1 ≤ k ∧ coordPart n z.1.1 0 ≠ 0}

/-- The allowed set of the collar: the deepest stratum and the band of positive weight. -/
def bandUpper : Set (Canon.Bordism.Ambient n × (bandType X).Value) :=
  {z | codim z.2.1 = k + 1} ∪ {z | codim z.2.1 ≤ k ∧ 0 < z.2.2.1}

/-- The lower set is open. -/
theorem isOpen_bandLower : IsOpen (bandLower X) :=
  ((isOpen_discrete (Iic k)).preimage
    (continuous_codim.comp (continuous_fst.comp continuous_snd))).inter
    (isOpen_ne.preimage
      ((continuous_apply (n + 2 + 0)).comp (continuous_fst.comp continuous_fst)))

/-- The set of the collar is open. -/
theorem isOpen_bandUpper : IsOpen (bandUpper X) :=
  have hc : Continuous fun z : Canon.Bordism.Ambient n × (bandType X).Value ↦ codim z.2.1 :=
    continuous_codim.comp (continuous_fst.comp continuous_snd)
  ((isOpen_discrete {k + 1}).preimage hc).union (((isOpen_discrete (Iic k)).preimage hc).inter
    (isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp continuous_snd))))

/-- The parts inside one of the allowed sets. -/
def bandParts : PartProperty (bandType X) :=
  valueParts (D := bandType X)
    (labelSets (D := bandType X) (bandLower X) fun _ : Unit ↦ bandUpper X)

/-- The parts inside one of the allowed sets form a property of parts. -/
theorem isPartProperty_bandParts : IsPartProperty (bandParts X) :=
  isPartProperty_valueParts (D := bandType X)
    (isOpen_labelSets (D := bandType X) (isOpen_bandLower X) fun _ ↦ isOpen_bandUpper X)

/-- The map forgetting the weights of a band. -/
def bandToCollar : fieldBord (bandType X) ⟶ fieldBord (collarType X) :=
  fieldBordMap (D := bandType X) (E := collarType X)
    ⟨fun v ↦ (v.1, v.2.2), continuous_fst.prodMk (continuous_snd.comp continuous_snd)⟩
    fun _ _ h ↦ h

variable {X} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- Recorded products are recorded at every radial when no others occur. -/
theorem IsCollared.of_forall_mem {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    {D E : Set ℝ} {δ : σ.family.total → Option (StratumValue X (Fin.last k).succ)}
    (h : IsCollared σ D E δ) (hE : ∀ p : σ.family.total, codim (value σ p) ≤ k →
      |coordPart n p.1.1.1 0| ∈ D ∧ |coordPart n p.1.1.1 0| ∈ E) :
    IsCollared σ univ univ δ where
  product p hp _ := by
    obtain ⟨β, hf, hw, hall, hex⟩ := h.product p hp (hE p hp).1
    exact ⟨β, hf, hw, fun q e hq ↦ ⟨(hall q e hq).1, fun _ ↦ (hall q e hq).2 (hE p hp).2⟩, hex⟩
  part p q hp hq _ := h.part p q hp hq (hE p hp).1
  wall := h.wall
  off p hp := h.off p (Or.inl (hp.resolve_right fun h ↦ h trivial))
  continuous_class := h.continuous_class
  regular_walls := h.regular_walls
  translated := h.translated

/-- A point with positive weight off the deepest stratum has top radial less than one. -/
theorem IsBand.abs_lt_one {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
    (hσ : IsBand σ) (p : σ.family.total) (hp : codim (value σ p).1 ≤ k)
    (h : (p.1.1, value σ p) ∈ bandUpper X) : |coordPart n p.1.1.1 0| < 1 := by
  rcases h with h | ⟨-, h⟩
  · rw [show codim (value σ p).1 = k + 1 from h] at hp
    omega
  · have h' : 0 < (value σ p).2.1 := h
    rw [hσ.weight p, if_pos hp] at h'
    by_contra hr
    rw [max_eq_right (by linarith [not_lt.1 hr])] at h'
    exact lt_irrefl _ h'

variable {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (σ : ((fieldBord (bandType X)).obj d).obj L)

/-- The single families of the lower set forget to configurations without deepest stratum. -/
theorem forget_mem_lowerSub
    (h : (valueSetSub (D := bandType X) (bandLower X) (isOpen_bandLower X) (bandSub X)).Mem σ) :
    (lowerSub X).Mem (((forgetWeight (configType X) (ℝ × TopDatum X)).app d).app L σ) :=
  ⟨h.2.2, fun p ↦ (h.1 p).1⟩

/-- **The single families of the collar set forget to collar families.** -/
theorem bandToCollar_mem_collarSub
    (h : (valueSetSub (D := bandType X) (bandUpper X) (isOpen_bandUpper X) (bandSub X)).Mem σ) :
    (collarSub X).Mem (((bandToCollar X).app d).app L σ) :=
  have hσ := ((mem_bandSub_iff σ).1 h.2).1
  ⟨hσ.collared.of_forall_mem fun p hp ↦
    ⟨(hσ.abs_lt_one p hp (h.1 p)).le, hσ.abs_lt_one p hp (h.1 p)⟩, h.2.2⟩

/-- The single families in both sets forget to collar families without deepest stratum. -/
theorem bandToCollar_mem_collarLowerSub
    (h : (Local.Sub.inter
      (valueSetSub (D := bandType X) (bandLower X) (isOpen_bandLower X) (bandSub X))
      (valueSetSub (D := bandType X) (bandUpper X) (isOpen_bandUpper X) (bandSub X))).Mem σ) :
    (collarLowerSub X).Mem (((bandToCollar X).app d).app L σ) :=
  ⟨(bandToCollar_mem_collarSub σ h.2).1, h.2.2.2, fun p ↦ (h.1.1 p).1⟩

end CobordismSingularities.Structured.Excision

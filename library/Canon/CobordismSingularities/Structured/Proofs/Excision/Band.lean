import Canon.CobordismSingularities.Proofs.Excision.Band
import Canon.CobordismSingularities.Structured.Proofs.Excision.Config

/-!
# Structured configurations with a band at the deepest stratum

Over the collar of the deepest stratum the other strata are products with the varying links.  The
identification is not determined by the configuration, so it is recorded: at a point over the
collar the class of a representative of the point of the collar below, radial vector included.
In a band it is recorded where the top radial is less than one, with the weight `max (1 - r) 0`,
so that the collar is an open condition on values; on collar parts it is recorded everywhere.  The
recorded classes do not count in the topology: their continuity is a condition.

## Main definitions

* `CobordismSingularities.Structured.Excision.TopDatum X`: recorded classes.
* `CobordismSingularities.Structured.Excision.bandType X`, `collarType X`: the kinds of fields.
* `CobordismSingularities.Structured.Excision.IsCollared σ D E δ`: the strata are products where
  the top radial is in `D`, recorded by `δ` where it is in `E`.
* `CobordismSingularities.Structured.Excision.IsBand σ`: the band of a family is the fixed one.
* `CobordismSingularities.Structured.Excision.IsCollarFamily σ`: recorded products everywhere.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value mapValue)
open CobordismSingularities.Excision (coordPart weightedType forgetWeight collarCoords collarPoint)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

/-- The coordinates of a link are not coordinates of the collar. -/
theorem notMem_range_linkCoord_of_collar {k r : ℕ} (hr : r ∈ collarCoords k) :
    r ∉ range (linkCoord (k + 1) k) := by
  rintro ⟨q, rfl⟩
  rcases hr with h | h
  · exact linkCoord_ne_radialCoord (Nat.lt_succ_self k) q
      (h.trans (show (0 : ℕ) = radialCoord (k + 1) k from (Nat.sub_self _).symm))
  · exact linkCoord_notMem_stratumCoords (Nat.lt_succ_self k) (Nat.lt_succ_self k) q h

variable {n k : ℕ} (X : ConfigShape n (k + 1))

/-- The class of a representative of a point of the collar, or none. -/
structure TopDatum where
  /-- The recorded class. -/
  get : Option (StratumValue X (Fin.last k).succ)

instance : TopologicalSpace (TopDatum X) := ⊤

/-- The fields of configurations with a band: a weight and a recorded class. -/
abbrev bandType : FieldType n :=
  weightedType (configType X) (ℝ × TopDatum X)

/-- The fields of configurations with recorded classes. -/
abbrev collarType : FieldType n :=
  weightedType (configType X) (TopDatum X)

variable {X} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- A point of a configuration folded into the orthant, with its value. -/
def foldedPoint {l : ℕ} (p : Point n l) (v : ConfigValue X) : Point n l × ConfigValue X :=
  (((foldedCoord p.1.1 v, p.1.2), p.2), v)

/-- The point of the wall below a point of the collar. -/
def wallPoint (k : ℕ) {l : ℕ} (p : Point n l) : Point n l :=
  ((Function.update (collarPoint k p).1.1 0 0, p.1.2), p.2)

/-- A representative of a point of the collar: its `n - k` vectors, the last the radial one, are
independent and use only the coordinates of the collar, and its walls are regular along the link. -/
def IsCollarRep (β : StratumRep X (Fin.last k).succ) : Prop :=
  LinearIndependent ℝ (fun d : Fin (n - k) ↦ β.vec (d.castLE (Nat.sub_le _ _))) ∧
    (∀ q : Fin n, (∀ p ∉ collarCoords k, (β.vec q).1 p = 0) ∧ (n - k ≤ q → β.vec q = 0)) ∧
    ∀ j : ℕ, IsRegularWalls {w : ((Unit × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ)) | w.1.1.2 = β.frame ∧ (w.1.2, w.2) ∈ β.walls j}

/-- The strata of codimension at most `k` are, where the absolute top radial is in `D`, exactly the
products with the links, recorded by `δ` where it is in `E`.

* (`product`) the points over one point of the collar are those of one product, with one class;
* (`part`) they lie in one part;
* (`wall`) near the wall the class is constantly that of the point of the deepest stratum below;
* (`off`) elsewhere, and at the deepest stratum, nothing is recorded;
* (`continuous_class`, `regular_walls`, `translated`) the classes are continuous, their walls
  regular and translated near the corners of the links. -/
structure IsCollared (σ : StructuredFamily (fieldStructure (configType X)) m K a) (D E : Set ℝ)
    (δ : σ.family.total → Option (StratumValue X (Fin.last k).succ)) : Prop where
  product : ∀ p : σ.family.total, codim (value σ p) ≤ k → |coordPart n p.1.1.1 0| ∈ D →
    ∃ β : StratumRep X (Fin.last k).succ, IsCollarRep β ∧ IsWalls (Fin.last k) β ∧
      (∀ q : σ.family.total, collarPoint k q.1 = collarPoint k p.1 → codim (value σ q) ≤ k →
        foldedPoint q.1 (value σ q) ∈ productSet (Fin.last k) {(collarPoint k p.1, β)} ∧
          (|coordPart n p.1.1.1 0| ∈ E → δ q = some (Quotient.mk _ β))) ∧
      ∀ z ∈ productSet (Fin.last k) {(collarPoint k p.1, β)}, ∃ q : σ.family.total,
        collarPoint k q.1 = collarPoint k p.1 ∧ foldedPoint q.1 (value σ q) = z
  part : ∀ p q : σ.family.total, codim (value σ p) ≤ k → codim (value σ q) ≤ k →
    |coordPart n p.1.1.1 0| ∈ D → collarPoint k q.1 = collarPoint k p.1 →
      ∀ β, p.1 ∈ σ.family.part β → q.1 ∈ σ.family.part β
  wall : ∀ q₀ ∈ σ.family.intervals.box, ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
    ∀ p q : σ.family.total, timeParam p.1 ∈ O → codim (value σ p) ≤ k →
      |coordPart n p.1.1.1 0| < c → collarPoint k q.1 = wallPoint k p.1 →
        ∀ r : StratumRep X (Fin.last k).succ, value σ q = mkValue (Fin.last k).succ r →
          δ p = some (Quotient.mk _ (r.addRadial (k + 1)))
  off : ∀ p : σ.family.total,
    k < codim (value σ p) ∨ |coordPart n p.1.1.1 0| ∉ E → δ p = none
  continuous_class : Continuous fun p : {p // δ p ≠ none} ↦
    (δ p.1).get (Option.ne_none_iff_isSome.1 p.2)
  regular_walls : ∀ j : ℕ, IsRegularWalls
    {w : ((Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
        ((ℕ → ℝ) × (ℕ → ℝ)) |
      ∃ (h : w.1.1.1 ∈ σ.family.total) (r : StratumRep X (Fin.last k).succ),
        δ ⟨_, h⟩ = some (Quotient.mk _ r) ∧ r.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ r.walls j}
  translated : ∀ (i' : Fin ((Fin.last k : Fin (k + 1)) : ℕ)), ∀ q₀ ∈ σ.family.intervals.box,
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ p : σ.family.total, timeParam p.1 ∈ O →
      ∀ r, δ p = some (Quotient.mk _ r) → IsTranslated (Fin.last k) i' c r

/-- The configuration under a family with a band. -/
def forgetBand (σ : StructuredFamily (fieldStructure (bandType X)) m K a) :
    StructuredFamily (fieldStructure (configType X)) m K a :=
  mapValue ⟨Prod.fst, continuous_fst⟩ σ fun _ ↦ trivial

/-- A family has the fixed band: products where the top radial is at most one, recorded where it
is less, with the weight `max (1 - r) 0` off the deepest stratum. -/
structure IsBand (σ : StructuredFamily (fieldStructure (bandType X)) m K a) : Prop where
  collared : IsCollared (forgetBand σ) (Iic 1) (Iio 1) fun p ↦ (value σ p).2.2.get
  weight : ∀ p : σ.family.total, (value σ p).2.1 =
    if codim (value σ p).1 ≤ k then max (1 - |coordPart n p.1.1.1 0|) 0 else 0

/-- The configuration under a family with recorded classes. -/
def forgetCollar (σ : StructuredFamily (fieldStructure (collarType X)) m K a) :
    StructuredFamily (fieldStructure (configType X)) m K a :=
  mapValue ⟨Prod.fst, continuous_fst⟩ σ fun _ ↦ trivial

/-- A family is a collar family: products recorded at every radial. -/
def IsCollarFamily (σ : StructuredFamily (fieldStructure (collarType X)) m K a) : Prop :=
  IsCollared (forgetCollar σ) univ univ fun p ↦ (value σ p).2.get

end CobordismSingularities.Structured.Excision

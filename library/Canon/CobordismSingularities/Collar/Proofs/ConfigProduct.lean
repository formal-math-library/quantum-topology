import Canon.CobordismSingularities.Collar.Proofs.BulkCoord
import Canon.CobordismSingularities.Collar.Proofs.Coords
import Canon.CobordismSingularities.Collar.Proofs.ProductAlgebra
import Canon.CobordismSingularities.Proofs.Excision.CollarParts

/-!
# Products of configurations with a link: the strata

A configuration of the point datum of codimension `k + 1` has two strata: a double with collar and
its wall.  For a label `x` of this codimension, moving its coordinates to those of the bordisms
near the stratum and taking the product of the double with the link at `x` gives the strata of a
configuration whose parts are collar parts at `x`.

## Main definitions

* `CobordismSingularities.Collar.moveCoord ι κ`: the coordinates selected by `κ`, placed at `ι`.
* `CobordismSingularities.Collar.collarMove`, `collarBack`, `linkBack`: the moves of the product.
* `CobordismSingularities.Collar.productStrata x S`: the strata of the product.
* `CobordismSingularities.Collar.IsProductConfig x σ τ`: `τ` is the product of `σ` with the link.

## Main results

* `CobordismSingularities.Collar.IsProductConfig.isProductPart`: products are collar parts.
-/

open Set Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

/-- The coordinates selected by `κ`, placed at the coordinates selected by `ι`. -/
def moveCoord (ι κ : ℕ → ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  push ι (v ∘ κ)

/-- The coordinates of the double of the point datum, moved near the top stratum. -/
def collarMove (k : ℕ) : (ℕ → ℝ) → ℕ → ℝ :=
  moveCoord (wallCoord k) (bulkCoord k)

/-- The inverse of `collarMove` on the coordinates of the double. -/
def collarBack (k : ℕ) : (ℕ → ℝ) → ℕ → ℝ :=
  moveCoord (bulkCoord k) (wallCoord k)

/-- The coordinates of the link in a product with it. -/
def linkBack (k : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  v ∘ linkCoord (k + 1) k

variable {n k l : ℕ} {X Y : SingularityShape n (k + 1)}

/-- A frame of the point datum, moved near the top stratum. -/
def moveFrame (k : ℕ) (f : Fin n → Ambient n) : Fin n → Ambient n :=
  fun d ↦ (collarMove k (f d).1, (f d).2)

/-- A point of the point datum with its frame, moved near the top stratum. -/
def moveFactor (k : ℕ) (z : Point n l × ConfigValue Y) : Point n l × (Fin n → Ambient n) :=
  (((collarMove k z.1.1.1, z.1.1.2), z.1.2), moveFrame k z.2.2)

variable (x : X.Label (Fin.last k).succ)

/-- The folded points with values of the product of the strata `S` of a configuration of the point
datum with the link at `x`: the moved wall with the label `x`, and the product of the moved double
with the link. -/
def productStrata (S : Set (Point n l × ConfigValue Y)) : Set (Point n l × ConfigValue X) :=
  {z | z.2.1.ofTopology = ⟨(Fin.last k).succ, x⟩ ∧
      ∃ zS ∈ S, codim zS.2 = k + 1 ∧ (z.1, z.2.2) = moveFactor k zS} ∪
    productSet x (moveFactor k '' {zS | zS ∈ S ∧ codim zS.2 = k})

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

open CobordismLow in
/-- The configuration `τ` is the product of the configuration `σ` of the point datum with the link
at `x`: it has the same intervals and each part has the strata of the product. -/
structure IsProductConfig (σ : StructuredFamily (fieldStructure (configType Y)) m K a)
    (τ : StructuredFamily (fieldStructure (configType X)) m K a) : Prop where
  intervals_eq : τ.family.intervals = σ.family.intervals
  strata_eq : ∀ β, strata τ β = productStrata x (strata σ β)

variable {x}

/-- A part of a product is a collar part at `x`. -/
theorem IsProductConfig.isProductPart
    {σ : StructuredFamily (fieldStructure (configType Y)) m K a}
    {τ : StructuredFamily (fieldStructure (configType X)) m K a} (h : IsProductConfig x σ τ)
    (hσ : ∀ β, ∀ zS ∈ strata σ β, codim zS.2 = k →
      ∀ q : Fin n, n - k ≤ q → zS.2.2 q = 0) (β : Fin m) : IsProductPart x τ β := by
  have hrange : ∀ v p, p ∉ collarCoords k → collarMove k v p = 0 := fun v p hp ↦ by
    refine push_apply_of_notMem (fun ⟨q, hq⟩ ↦ hp ?_) _
    subst hq
    rcases q with - | q
    · exact mem_insert 0 _
    · exact mem_insert_of_mem _ (wallCoord_succ_mem_stratumCoords le_rfl q)
  refine ⟨fun z hz hk ↦ ?_, moveFactor k '' {zS | zS ∈ strata σ β ∧ codim zS.2 = k},
    fun w hw ↦ ?_, fun z hk ↦ ?_⟩
  · rw [h.strata_eq] at hz
    exact hz.elim (fun h' ↦ h'.1) fun h' ↦
      absurd (codim_le_of_mem_productSet h') (not_le.2 hk)
  · obtain ⟨zS, ⟨hS, hc⟩, rfl⟩ :
        w ∈ moveFactor k '' {zS | zS ∈ strata σ β ∧ codim zS.2 = k} := hw
    refine ⟨hrange _, fun q ↦ ⟨hrange _, fun hq ↦ ?_⟩⟩
    show (collarMove k (zS.2.2 q).1, (zS.2.2 q).2) = 0
    rw [hσ β zS hS hc q hq]
    exact Prod.ext (push_zero (wallCoord_injective k)) rfl
  · rw [h.strata_eq]
    exact ⟨fun h' ↦ h'.resolve_left fun h'' ↦ absurd hk (by
      simp [codim, h''.1]), Or.inr⟩

end CobordismSingularities.Collar

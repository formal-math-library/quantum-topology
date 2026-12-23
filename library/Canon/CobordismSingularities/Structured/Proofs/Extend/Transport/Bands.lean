import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Correction.Band
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Band
import Canon.CobordismSingularities.Structured.Proofs.Extend.Transport.Vectors

/-!
# The bands of a flat bordism

In the band of a wall of a flat bordism a stratum consists of the vectors of the wall moved along
the radial coordinate.  Maps that may move the strata commute there with this radial coordinate
from the codimension at which they move on.

## Main results

* `CobordismSingularities.Extend.IsFlat.bandVector_mem`: the bands.
* `CobordismSingularities.Extend.IsTransport.apply_bandVector`: the moved band.
-/

open Bundle HigherBord Set Function

noncomputable section

namespace CobordismSingularities.Extend

section Flat

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k} {p : X.Tuple m K l} {i : Fin k}
  {j : Fin ((i : ℕ) + 1)} {β : Fin m} {q : FamilyVector n l × PointVector} {W a b : ℝ}

/-- Setting a coordinate at which a vector vanishes adds multiples of the unit vector. -/
theorem setCoord_eq_single_add {r : ℕ} {y : FamilyVector n l} (h1 : y.1.1 r = 0)
    (h2 : y.2.1 r = 0) : setCoord r a b y =
      ((Pi.single r a + y.1.1, y.1.2), (Pi.single r b + y.2.1, y.2.2)) := by
  rw [single_add_eq_update h1, single_add_eq_update h2]
  rfl

/-- A vector of the link with the radial component `b` gives a vector of the stratum with the
same value at every radial coordinate in the width. -/
theorem IsFlat.bandVector_mem (hflat : IsFlat W p) {zS : X.Graph i.succ l}
    (hS : zS ∈ p.strata i.succ β) {zE} (hE : zE ∈ X.link i j) (hb : zE.1.2 = (b, zS.2))
    (ha : 0 ≤ a) (ha1 : a < W) :
    (bandVector p i j β (zS.1, zE.1.1) a b, zE.2) ∈
      p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
  refine (mem_strata_bandVector_iff hflat ⟨zS, hS, zE, hE, by rw [hb], rfl⟩ ha ha1).2
    ⟨zS, hS, rfl, ?_⟩
  rw [← hb]
  exact hE

/-- The vectors of a wall are vectors of the stratum. -/
theorem wallImage_mem_image (hreg : IsRegularLink X i j) (hq : q ∈ wallSource p i j β) :
    wallImage p i j β q ∈ Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β :=
  ((wallImage_image hreg).subset ⟨q, hq, rfl⟩).1

end Flat

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {i i' : Fin k} {w w₀ : ℝ}
  {p : X.toStructured.Tuple m K l}
  {f : Fin ((i : ℕ) + 1) → Fin m → FamilyVector n l → FamilyVector n l}

/-- **The moved band.** From the codimension `i + 1` on the maps commute in the band of a wall
with its radial coordinate. -/
theorem IsTransport.apply_bandVector (h : IsTransport X i w w₀ p f) (hk : k ≤ n)
    (hX : ∀ i x, X.IsLink i x) (hi : i ≤ i') {j : Fin ((i' : ℕ) + 1)} (hj : (j : ℕ) ≤ i)
    {β : Fin m} {q : FamilyVector n l × PointVector} (hq : q ∈ wallSource p i' j β) {a b : ℝ}
    (ha : 0 ≤ a) (ha1 : a < w₀) :
    f ⟨j, Nat.lt_succ_of_le hj⟩ β (bandVector p i' j β q a b) =
      setCoord (radialCoord k i') a b
        (f ⟨j, Nat.lt_succ_of_le hj⟩ β (wallImage p i' j β q)) := by
  rcases hi.eq_or_lt with rfl | hlt
  · exact h.const j β q hq a b ha ha1
  · obtain ⟨z, hz, hze⟩ := wallImage_mem_image (isRegularLink_toStructured hk hX i' j) hq
    have h0 : z.1.1.1 (radialCoord k i') < w := by
      rw [hze]
      exact lt_of_eq_of_lt (wallFun_proj hq).2.2.1 h.pos_width
    have := h.slide i' hlt ⟨j, Nat.lt_succ_of_le hj⟩ β z hz h0 a b ha (ha1.trans h.lt)
    rwa [hze] at this

end CobordismSingularities.Extend

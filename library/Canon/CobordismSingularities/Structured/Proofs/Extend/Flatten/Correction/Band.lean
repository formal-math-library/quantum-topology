import Canon.CobordismSingularities.Structured.Proofs.Extend.BandFacts
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Correction.Defs

/-!
# The vectors in a band

In a band where a stratum is collared every vector of it is one of the wall moved, from a unique
source.

## Main results

* `CobordismSingularities.Extend.exists_bandVector`: every vector in a band is one of the wall.
* `CobordismSingularities.Extend.bandSource_bandVector`: its source is unique.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k} {p : X.Tuple m K l} {i : Fin k}
  {j : Fin ((i : ℕ) + 1)} {β : Fin m} {q q' : FamilyVector n l × PointVector} {a a' b b' : ℝ}

/-- The source of a vector in a band is unique. -/
theorem bandSource_bandVector (hq : q ∈ wallSource p i j β) :
    bandSource p i j β (bandVector p i j β q a b) = q := by
  have : Nonempty (FamilyVector n l × PointVector) := ⟨q⟩
  rw [bandSource, setCoord_bandVector, bandVector_zero hq]
  exact injOn_wallImage.leftInvOn_invFunOn hq

/-- **Every vector of a collared stratum in its band is one of the wall.** -/
theorem exists_bandVector {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hcol : X.IsCollared i j ε (p.strata i.succ β)
      (p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β) (p.walls i j β))
    {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hz : z ∈ p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (hlt : z.1.1.1 (radialCoord k i) < ε z.1.1.2) :
    ∃ zS ∈ p.strata i.succ β, ∃ zE ∈ X.link i j, ∃ a b : ℝ,
      (zS.1, zE.1.1) ∈ wallSource p i j β ∧ 0 ≤ a ∧ a = z.1.1.1 (radialCoord k i) ∧
        zE.1.2 = (b, zS.2) ∧ zE.2 = z.2 ∧ z.1 = bandVector p i j β (zS.1, zE.1.1) a b := by
  obtain ⟨zS, hS, zE, hE, y, hy, a, b, ha, hb, e1, e2, e3⟩ := (hcol z hlt).1 hz
  obtain ⟨hq, rfl⟩ := mem_walls_iff.1 hy
  have he : z.1 = bandVector p i j β (zS.1, zE.1.1) a b := by
    rw [bandVector_eq hq]
    exact Prod.ext e1 e2
  exact ⟨zS, hS, zE, hE, a, b, hq, ha, by rw [he, (bandVector_radial _ _ _).1], hb, e3.symm, he⟩

/-- **The vectors in the band are vectors of the stratum.** -/
theorem exists_mem_strata_bandVector (hreg : IsRegularLink X i j)
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hcol : X.IsCollared i j ε (p.strata i.succ β)
      (p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β) (p.walls i j β))
    (hq : q ∈ wallSource p i j β) (ha : 0 ≤ a) (hlt : a < ε q.1.1.2) (b : ℝ) :
    ∃ v, (bandVector p i j β q a b, v) ∈
      p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
  obtain ⟨zS, hS, zE, hE, hx, rfl⟩ := id hq
  obtain ⟨v, hv⟩ := hreg.full zE hE b zS.2 hx.symm
  refine ⟨v, (hcol (bandVector p i j β (zS.1, zE.1.1) a b, v)
    (((bandVector_radial _ _ _).1).trans_lt hlt)).2 ⟨zS, hS, _, hv, _, mem_walls_iff.2 ⟨hq, rfl⟩, a,
      b, ha, rfl, ?_, ?_, rfl⟩⟩
  · exact congrArg Prod.fst (bandVector_eq hq a b)
  · exact congrArg Prod.snd (bandVector_eq hq a b)

end CobordismSingularities.Extend

/-
Schubert cells that are points.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.ArcGenerators

/-!
# Schubert cells that are points

A cocharacter `l` that vanishes on the roots commutes with the generators of the arcs up to
arcs, so the orbit of `t^l` under the arc group is the point `t^l`. For dominant `l` it is enough
that `l` vanishes on the sum of the positive roots. These are the orbits that carry the invertible
objects of the Satake category.

## Main results

* `HopfAlgebra.CellDatum.tpow_conj_mem_range`: such a translation normalises the arcs.
* `HopfAlgebra.BorelTorus.arcOrbit_eq_singleton`: the orbit is a point.
* `HopfAlgebra.BorelTorus.arcOrbit_eq_singleton_of_twoRho`: the criterion for dominant cocharacters.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] [Infinite k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
  [D.P.IsReduced] [Finite ι]

/-- A translation orthogonal to all roots carries arcs to arcs by conjugation. -/
theorem tpow_conj_mem_range (b : D.P.Base) {y : Y} (hy : ∀ i, D.P.root' i y = 0)
    {g : LoopGroup k H k} (hg : g ∈ (ArcGroup.toLoopGroup k H k).range) :
    (D.tpow (ofAdd y))⁻¹ * g * D.tpow (ofAdd y) ∈ (ArcGroup.toLoopGroup k H k).range := by
  rw [show (D.tpow (ofAdd y))⁻¹ = D.tpow (ofAdd (-y)) by rw [ofAdd_neg, map_inv],
    show D.tpow (ofAdd y) = (D.tpow (ofAdd (-y)))⁻¹ by rw [ofAdd_neg, map_inv, inv_inv]]
  rw [D.range_eq_closure b] at hg
  refine (Subgroup.closure_le ((ArcGroup.toLoopGroup k H k).range.comap
    (MulAut.conj (D.tpow (ofAdd (-y)))).toMonoidHom)).2 ?_ hg
  rintro g (hg | ⟨i, -, r, hr, rfl⟩)
  · change D.tpow (ofAdd (-y)) * g * (D.tpow (ofAdd (-y)))⁻¹ ∈
      (ArcGroup.toLoopGroup k H k).range
    rw [D.tpow_torusArcs (-y) hg]
    exact D.torusArcs_le_range hg
  · refine D.loopRoot_le_range ?_ (D.tpow_loopRoot (-y) (D.x_mem_loopRoot (i := i) hr))
    rw [map_neg, hy, neg_zero, add_zero]

end HopfAlgebra.CellDatum

namespace HopfAlgebra.BorelTorus

open AlgebraicGeometry CategoryTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The orbit of a cocharacter that vanishes on the roots is a point. -/
theorem arcOrbit_eq_singleton (hH : IsReductive k H) {l : X →+ ℤ}
    (hl : ∀ α ∈ P.positiveRoots, l α = 0) : P.arcOrbit l = {P.grassmannianPoint l} := by
  obtain ⟨ι, _, D, b, F, htor, -, -, hred, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hH
  have := hred
  have hroot : ∀ i, D.P.root' i l = 0 := fun i => by
    let := D.P.indexNeg
    rw [show D.P.root' i l = l (D.P.root i) from hev _ _]
    by_cases hi : b.IsPos i
    · exact hl _ (hpos ▸ Set.mem_image_of_mem D.P.root hi)
    · have h := hl _ (hpos ▸ Set.mem_image_of_mem D.P.root
        ((RootPairing.Base.IsPos.neg_iff_not b i).2 hi))
      simpa using h
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by rw [grassmannianPoint]; simp⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  rw [grassmannianPoint, loopQuotientPoint_ground_eq_iff, loopPoint_eq_tpow hev htor]
  have h := D.tpow_conj_mem_range b hroot (g := (ArcGroup.toLoopGroup k H k a)⁻¹)
    (inv_mem ⟨a, rfl⟩)
  simpa [mul_assoc] using h

/-- A dominant cocharacter killing the sum of the positive roots has a point as orbit. -/
theorem arcOrbit_eq_singleton_of_twoRho (hH : IsReductive k H) {l : X →+ ℤ}
    (hdom : P.IsDominant l) (h0 : l P.twoRho = 0) :
    P.arcOrbit l = {P.grassmannianPoint l} := by
  have := hH.1
  refine P.arcOrbit_eq_singleton hH fun α hα => ?_
  have hfin := P.finite_positiveRoots
  rw [twoRho, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum] at h0
  exact (Finset.sum_eq_zero_iff_of_nonneg fun β hβ => hdom β (hfin.mem_toFinset.1 hβ)).1 h0 α
    (hfin.mem_toFinset.2 hα)

end HopfAlgebra.BorelTorus

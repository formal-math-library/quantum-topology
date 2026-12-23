/-
Orbits and semi-infinite orbits as sets of cosets.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.FibreStrata
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Torus
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.Lemmas.ClassicalLanglands.Convolution.TwistedLocus

/-!
# Orbits of the affine Grassmannian in coset language

The orbits `Gr^l` and `S_l` and the parts of the twisted product over two orbits, read on loops.

## Main results

* `HopfAlgebra.BorelTorus.mem_arcOrbit_iff`, `HopfAlgebra.BorelTorus.mem_semiInfiniteOrbit_iff`.
* `HopfAlgebra.BorelTorus.exists_arc_loopPoint`: the points of one orbit differ by arcs.
* `HopfAlgebra.BorelTorus.exists_of_mem_twistedLocus`: loops for a point over two orbits.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ConvolutionStrata

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  {τ : Multiplicative (X →+ ℤ) →* LoopGroup k H k}
  (hτ : ∀ l, τ (Multiplicative.ofAdd l) = P.loopPoint l)
  {N : Subgroup (LoopGroup k H k)} (hN : ∀ n, n ∈ N ↔ ∀ a ∈ P.radical, n.val.ofConv a = 0)

include hτ in
/-- The orbit `Gr^l` read on loops. -/
theorem mem_arcOrbit_iff {l : X →+ ℤ} {g : LoopGroup k H k} :
    loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l ↔
      (g : LoopGroup k H k ⧸ (ArcGroup.toLoopGroup k H k).range) ∈
        orbit (ArcGroup.toLoopGroup k H k).range τ l := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, ⟨a, rfl⟩, by
      rw [hτ, QuotientGroup.eq, ← loopQuotientPoint_ground_eq_iff]; exact ha.symm⟩
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    rw [hτ, QuotientGroup.eq, ← loopQuotientPoint_ground_eq_iff] at ha
    exact ⟨a, ha.symm⟩

include hτ hN in
/-- The semi-infinite orbit `S_l` read on loops. -/
theorem mem_semiInfiniteOrbit_iff {l : X →+ ℤ} {g : LoopGroup k H k} :
    loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.semiInfiniteOrbit l ↔
      (g : LoopGroup k H k ⧸ (ArcGroup.toLoopGroup k H k).range) ∈
        stratum (ArcGroup.toLoopGroup k H k).range N τ l := by
  constructor
  · rintro ⟨n, hn, e⟩
    exact ⟨n, (hN n).2 hn,
      by rw [hτ, QuotientGroup.eq, ← loopQuotientPoint_ground_eq_iff]; exact e.symm⟩
  · rintro ⟨n, hn, e⟩
    rw [hτ, QuotientGroup.eq, ← loopQuotientPoint_ground_eq_iff] at e
    exact ⟨n, (hN n).1 hn, e.symm⟩

include hτ hN in
/-- An orbit and a semi-infinite orbit meet exactly when their sets of cosets meet. -/
theorem nonempty_inter_iff {μ ν : X →+ ℤ} :
    (P.arcOrbit μ ∩ P.semiInfiniteOrbit ν).Nonempty ↔
      (orbit (ArcGroup.toLoopGroup k H k).range τ μ ∩
        stratum (ArcGroup.toLoopGroup k H k).range N τ ν).Nonempty := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective y
    exact ⟨_, (P.mem_arcOrbit_iff hτ).1 hy.1, (P.mem_semiInfiniteOrbit_iff hτ hN).1 hy.2⟩
  · rintro ⟨c, hc⟩
    induction c using QuotientGroup.induction_on with
    | H g => exact ⟨_, (P.mem_arcOrbit_iff hτ).2 hc.1, (P.mem_semiInfiniteOrbit_iff hτ hN).2 hc.2⟩

include hτ hN in
/-- If every point of `Gr` lies in a semi-infinite orbit, every coset lies in a stratum. -/
theorem exists_mem_stratum
    (hex : ∀ y : (loopQuotient k H).obj (CommAlgCat.of k k), ∃ ν, y ∈ P.semiInfiniteOrbit ν)
    (c : LoopGroup k H k ⧸ (ArcGroup.toLoopGroup k H k).range) :
    ∃ ν, c ∈ stratum (ArcGroup.toLoopGroup k H k).range N τ ν := by
  induction c using QuotientGroup.induction_on with
  | H g => exact (hex _).imp fun ν => (P.mem_semiInfiniteOrbit_iff hτ hN).1

include hτ hN in
/-- The translations normalise the loops in the radical, in the form that the strata use. -/
theorem translation_conj_mem (ν : X →+ ℤ) {n : LoopGroup k H k} (hn : n ∈ N) :
    τ (Multiplicative.ofAdd ν) * n * (τ (Multiplicative.ofAdd ν))⁻¹ ∈ N := by
  rw [hτ]
  exact (hN _).2 (P.conj_loopPoint_radical ν ((hN n).1 hn))

/-- A point of the orbit of `l` is an arc times any `t^σ` of that orbit. -/
theorem exists_arc_loopPoint {l σ : X →+ ℤ} (hσ : P.grassmannianPoint σ ∈ P.arcOrbit l)
    {y : (loopQuotient k H).obj (CommAlgCat.of k k)} (hy : y ∈ P.arcOrbit l) :
    ∃ b ∈ (ArcGroup.toLoopGroup k H k).range,
      y = loopQuotientPoint k H (CommAlgCat.of k k) (b * P.loopPoint σ) := by
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨c, hc⟩ := hσ
  refine ⟨ArcGroup.toLoopGroup k H k (a * c⁻¹), ⟨_, rfl⟩, ?_⟩
  refine loopQuotientPoint_ground_eq_iff.2 ?_
  have e := loopQuotientPoint_ground_eq_iff.1 hc
  rwa [map_mul, map_inv, show (ArcGroup.toLoopGroup k H k a * P.loopPoint l)⁻¹ *
    (ArcGroup.toLoopGroup k H k a * (ArcGroup.toLoopGroup k H k c)⁻¹ * P.loopPoint σ) =
      (ArcGroup.toLoopGroup k H k c * P.loopPoint l)⁻¹ * P.loopPoint σ by group]

include hτ in
/-- A point of the twisted product over two orbits with product the class of `z` gives a point of
the fibre in coset language. -/
theorem exists_of_mem_twistedLocus {μ₁ μ₂ : X →+ ℤ}
    {p : (twistedSquare k H).obj (CommAlgCat.of k k)}
    (hp : p ∈ twistedLocus k H (P.arcOrbit μ₁) (P.arcOrbit μ₂)) {z : LoopGroup k H k}
    (hz : (convolutionMul k H).app (CommAlgCat.of k k) p =
      loopQuotientPoint k H (CommAlgCat.of k k) z) :
    ∃ g, (twistedFst k H).app (CommAlgCat.of k k) p =
        loopQuotientPoint k H (CommAlgCat.of k k) g ∧
      (g : LoopGroup k H k ⧸ (ArcGroup.toLoopGroup k H k).range) ∈
        fibre (ArcGroup.toLoopGroup k H k).range τ μ₁ μ₂ z := by
  obtain ⟨g, x, hg, hx, rfl⟩ := hp
  rw [convolutionMul_point] at hz
  refine ⟨g, twistedFst_point k H (CommAlgCat.of k k) g x,
    mem_fibre_iff.2 ⟨(P.mem_arcOrbit_iff hτ).1 hg, ?_⟩⟩
  have e : (x : LoopGroup k H k ⧸ (ArcGroup.toLoopGroup k H k).range) = ↑(g⁻¹ * z) := by
    rw [QuotientGroup.eq, ← mul_assoc, ← mul_inv_rev]
    exact loopQuotientPoint_ground_eq_iff.1 hz
  exact e ▸ (P.mem_arcOrbit_iff hτ).1 hx

end HopfAlgebra.BorelTorus

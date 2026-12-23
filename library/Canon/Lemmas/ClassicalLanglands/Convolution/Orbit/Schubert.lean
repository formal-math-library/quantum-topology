/-
Convolution of Schubert varieties on points, from the orbit combinatorics.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Fibre
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Image

/-!
# Convolution of Schubert varieties on points

Let `w` send a dominant cocharacter to the least `σ` with `t^σ` in its orbit.  The facts about one
orbit (every semi-infinite orbit that meets it is above `S_σ`, which meets it in one point) and the
decomposition of closures into orbits give the image of two Schubert varieties under convolution
and the uniqueness of preimages over the open orbit.

## Main results

* `HopfAlgebra.BorelTorus.OrbitOrder`: the facts about orbits that are used.
* `HopfAlgebra.BorelTorus.OrbitOrder.image_subset_closure`: the image lies in the Schubert variety
  of the sum.
* `HopfAlgebra.BorelTorus.OrbitOrder.image_eq_closure`: it is that variety, if it is closed.
* `HopfAlgebra.BorelTorus.OrbitOrder.existsUnique_preimage`: one preimage over the open orbit.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

attribute [local instance] zariskiTopologyPoints

/-- The facts about orbits and semi-infinite orbits that convolution uses: `w` gives the lowest
translation in the orbit of a dominant cocharacter, `C` is the cone of the order and `D` is the set
of dominant cocharacters. -/
structure OrbitOrder (P : BorelTorus k H X) (w : (X →+ ℤ) →+ (X →+ ℤ))
    (C : AddSubmonoid (X →+ ℤ)) (D : Set (X →+ ℤ)) : Prop where
  /-- The cone has no lines. -/
  eq_zero : ∀ c ∈ C, -c ∈ C → c = 0
  /-- The sum of two dominant cocharacters is dominant. -/
  add_mem : ∀ l ∈ D, ∀ m ∈ D, l + m ∈ D
  /-- `w` is injective. -/
  injective : Function.Injective w
  /-- `w` reverses the order. -/
  sub_mem_iff : ∀ l ∈ D, ∀ m ∈ D, w l - w m ∈ C ↔ m - l ∈ C
  /-- Every point lies in a semi-infinite orbit. -/
  exists_semiInfinite : ∀ y : (loopQuotient k H).obj (CommAlgCat.of k k),
    ∃ ν, y ∈ P.semiInfiniteOrbit ν
  /-- Every point lies in a dominant orbit. -/
  exists_arcOrbit : ∀ y : (loopQuotient k H).obj (CommAlgCat.of k k), ∃ l ∈ D, y ∈ P.arcOrbit l
  /-- `t^(w l)` is in the orbit of `l`. -/
  point_mem : ∀ l ∈ D, P.grassmannianPoint (w l) ∈ P.arcOrbit l
  /-- A semi-infinite orbit that meets the orbit of `l` is above that of `w l`. -/
  lowest : ∀ l ∈ D, ∀ η, (P.arcOrbit l ∩ P.semiInfiniteOrbit η).Nonempty → η - w l ∈ C
  /-- The lowest semi-infinite orbit meets the orbit once. -/
  subsingleton : ∀ l ∈ D, (P.arcOrbit l ∩ P.semiInfiniteOrbit (w l)).Subsingleton
  /-- A Schubert variety is the union of the orbits below. -/
  closure_eq : ∀ l ∈ D, closure (P.arcOrbit l) = ⋃ ν ∈ {ν ∈ D | l - ν ∈ C}, P.arcOrbit ν

namespace OrbitOrder

variable {P : BorelTorus k H X} {w : (X →+ ℤ) →+ (X →+ ℤ)} {C : AddSubmonoid (X →+ ℤ)}
  {D : Set (X →+ ℤ)} (O : OrbitOrder P w C D) {l m : X →+ ℤ} (hl : l ∈ D) (hm : m ∈ D)

include O hl hm

/-- A point over two Schubert varieties lies over two orbits below. -/
theorem exists_orbits {p : (twistedSquare k H).obj (CommAlgCat.of k k)}
    (hp : p ∈ twistedLocus k H (closure (P.arcOrbit l)) (closure (P.arcOrbit m))) :
    ∃ l' ∈ D, ∃ m' ∈ D, l - l' ∈ C ∧ m - m' ∈ C ∧
      p ∈ twistedLocus k H (P.arcOrbit l') (P.arcOrbit m') := by
  obtain ⟨g, x, hg, hx, rfl⟩ := hp
  rw [O.closure_eq l hl] at hg
  rw [O.closure_eq m hm] at hx
  obtain ⟨l', ⟨hl', hlC⟩, hg⟩ := Set.mem_iUnion₂.1 hg
  obtain ⟨m', ⟨hm', hmC⟩, hx⟩ := Set.mem_iUnion₂.1 hx
  exact ⟨l', hl', m', hm', hlC, hmC, g, x, hg, hx, rfl⟩

/-- The lowest translation of the orbit of a product is above the sum of the two lowest ones. -/
theorem sub_add_mem {n : X →+ ℤ} (hn : n ∈ D)
    {p : (twistedSquare k H).obj (CommAlgCat.of k k)}
    (hp : p ∈ twistedLocus k H (P.arcOrbit l) (P.arcOrbit m))
    (hy : (convolutionMul k H).app (CommAlgCat.of k k) p ∈ P.arcOrbit n) :
    w n - (w l + w m) ∈ C :=
  P.sub_mem_of_convolutionMul_mem C O.exists_semiInfinite (O.lowest l hl) (O.lowest m hm)
    (O.point_mem n hn) hp hy

/-- Convolution maps two Schubert varieties into that of the sum. -/
theorem image_subset_closure :
    (convolutionMul k H).app (CommAlgCat.of k k) ''
        twistedLocus k H (closure (P.arcOrbit l)) (closure (P.arcOrbit m)) ⊆
      closure (P.arcOrbit (l + m)) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨l', hl', m', hm', hlC, hmC, hp'⟩ := O.exists_orbits hl hm hp
  obtain ⟨n, hn, hy⟩ := O.exists_arcOrbit ((convolutionMul k H).app (CommAlgCat.of k k) p)
  have h := O.sub_add_mem hl' hm' hn hp' hy
  rw [O.closure_eq _ (O.add_mem l hl m hm)]
  refine Set.mem_biUnion (x := n) ⟨hn, (O.sub_mem_iff n hn _ (O.add_mem l hl m hm)).1 ?_⟩ hy
  have h' := C.add_mem (C.add_mem h ((O.sub_mem_iff l' hl' l hl).2 hlC))
    ((O.sub_mem_iff m' hm' m hm).2 hmC)
  rwa [map_add, show w n - (w l + w m) =
    w n - (w l' + w m') + (w l' - w l) + (w m' - w m) by abel]

/-- If the image is closed it is the Schubert variety of the sum. -/
theorem image_eq_closure
    (hcl : IsClosed ((convolutionMul k H).app (CommAlgCat.of k k) ''
      twistedLocus k H (closure (P.arcOrbit l)) (closure (P.arcOrbit m)))) :
    (convolutionMul k H).app (CommAlgCat.of k k) ''
        twistedLocus k H (closure (P.arcOrbit l)) (closure (P.arcOrbit m)) =
      closure (P.arcOrbit (l + m)) :=
  (O.image_subset_closure hl hm).antisymm (P.closure_arcOrbit_add_subset_image hcl)

/-- Over the open orbit of the sum there is exactly one point of the two Schubert varieties, and
it lies over the two open orbits. -/
theorem existsUnique_preimage {y : (loopQuotient k H).obj (CommAlgCat.of k k)}
    (hy : y ∈ P.arcOrbit (l + m)) :
    ∃ p ∈ twistedLocus k H (P.arcOrbit l) (P.arcOrbit m),
      (convolutionMul k H).app (CommAlgCat.of k k) p = y ∧
      ∀ q ∈ twistedLocus k H (closure (P.arcOrbit l)) (closure (P.arcOrbit m)),
        (convolutionMul k H).app (CommAlgCat.of k k) q = y → q = p := by
  obtain ⟨p, hp, rfl⟩ := P.arcOrbit_add_subset_image (s := P.arcOrbit l) (t := P.arcOrbit m)
    (fun a g hg => P.arc_mul_mem_arcOrbit l a hg)
    ⟨1, by dsimp only; rw [map_one, one_mul]; rfl⟩ ⟨1, by dsimp only; rw [map_one, one_mul]; rfl⟩ hy
  refine ⟨p, hp, rfl, fun q hq e => ?_⟩
  obtain ⟨l', hl', m', hm', hlC, hmC, hq'⟩ := O.exists_orbits hl hm hq
  have hlm := O.add_mem l hl m hm
  have hy' : (convolutionMul k H).app (CommAlgCat.of k k) q ∈ P.arcOrbit (l + m) := e ▸ hy
  have h := O.sub_add_mem hl' hm' hlm hq' hy'
  have ha := (O.sub_mem_iff l' hl' l hl).2 hlC
  have hb := (O.sub_mem_iff m' hm' m hm).2 hmC
  have ha0 : w l' - w l = 0 := O.eq_zero _ ha (by
    convert C.add_mem h hb using 1
    rw [map_add]; abel)
  have hb0 : w m' - w m = 0 := O.eq_zero _ hb (by
    convert C.add_mem h ha using 1
    rw [map_add]; abel)
  obtain rfl := O.injective (sub_eq_zero.1 ha0)
  obtain rfl := O.injective (sub_eq_zero.1 hb0)
  exact P.eq_of_convolutionMul_eq C O.eq_zero O.exists_semiInfinite (O.lowest _ hl)
    (O.lowest _ hm) (O.subsingleton _ hl) (map_add w _ _ ▸ O.point_mem _ hlm) hq' hp hy' e

omit hl in
/-- The fibre over a point of the orbit of `n` has at most the dimension of a closed set that
contains the part of the first orbit in the semi-infinite orbits allowed by the second. -/
theorem topologicalKrullDim_fibre_le (h : (X →+ ℤ) →+ ℤ) (hC : ∀ c ∈ C, 0 ≤ h c) {n : X →+ ℤ}
    (hn : n ∈ D) {y : (loopQuotient k H).obj (CommAlgCat.of k k)} (hy : y ∈ P.arcOrbit n)
    {Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hZ : ∀ ν, h ν ≤ h (w n) - h (w m) → P.arcOrbit l ∩ P.semiInfiniteOrbit ν ⊆ Z) :
    topologicalKrullDim {p : (twistedSquare k H).obj (CommAlgCat.of k k) |
        p ∈ twistedLocus k H (P.arcOrbit l) (P.arcOrbit m) ∧
          (convolutionMul k H).app (CommAlgCat.of k k) p = y} ≤
      topologicalKrullDim Z := by
  refine P.topologicalKrullDim_fibre_le h (m := -h (w m)) O.exists_semiInfinite (fun η hη => ?_)
    (O.point_mem n hn) hy fun ν hν => hZ ν (by rwa [← sub_eq_add_neg] at hν)
  have := hC _ (O.lowest m hm η hη)
  rw [map_sub] at this
  linarith

end OrbitOrder

end HopfAlgebra.BorelTorus

/-
Regions of a planar arc diagram and cocycles with two values.
-/
import Canon.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarEuler
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Functions on the regions of an arc diagram and their differences across the arcs

Let a wiring diagram come with a set of regions: a region at every marked point, the same along
each face, and two regions for every closed arc.  A function on the regions with values in
`ZMod 2` has a difference across every arc between marked points and across every closed arc.
The differences across the arcs between marked points form a one-cycle of the combinatorial map
of the diagram.  This file shows that, for a planar wiring diagram whose regions are connected,
the count of regions in the definition of a planar arc diagram holds exactly when every one-cycle
and every function on the closed arcs are the differences of a function on the regions.

## Main results

* `BarNatan.ArcDiagram.exists_regionCoboundary_eq`: with the count of regions, every one-cycle
  and every function on the closed arcs come from a function on the regions.
* `BarNatan.ArcDiagram.card_regions_of_exists_regionCoboundary_eq`: the converse.
* `BarNatan.PlanarArcCode.exists_regionPotential`: the first statement for a record of a
  planar arc diagram.
-/

open CombinatorialMapB Module

namespace BarNatan

/-- The sum of the values of a function at the two regions on the two sides of a closed arc. -/
def sideSum {n : ℕ} (f : Fin n → ZMod 2) : Sym2 (Fin n) → ZMod 2 :=
  Sym2.lift ⟨fun a b => f a + f b, fun a b => add_comm (f a) (f b)⟩

/-- The sum at the two sides of a closed arc, for a pair of regions. -/
theorem sideSum_mk {n : ℕ} (f : Fin n → ZMod 2) (a b : Fin n) : sideSum f s(a, b) = f a + f b :=
  rfl

/-- The sum at the two sides after renaming the regions. -/
theorem sideSum_map {n n' : ℕ} (g : Fin n' → Fin n) (f : Fin n → ZMod 2) (e : Sym2 (Fin n')) :
    sideSum f (e.map g) = sideSum (fun a => f (g a)) e := by
  induction e using Sym2.ind with
  | _ a b => rfl

/-- The sum at the two sides vanishes exactly when the function takes one value there. -/
theorem sideSum_eq_zero_iff {n : ℕ} (f : Fin n → ZMod 2) (e : Sym2 (Fin n)) :
    sideSum f e = 0 ↔ (e.map f).IsDiag := by
  induction e using Sym2.ind with
  | _ a b => rw [sideSum_mk, Sym2.map_mk, Sym2.mk_isDiag_iff, CharTwo.add_eq_zero]

/-- Adding a constant to a function does not change the sum of its values at the two sides of a
closed arc. -/
theorem sideSum_add_const {n : ℕ} (g : Fin n → ZMod 2) (c : ZMod 2) (e : Sym2 (Fin n)) :
    sideSum (fun b => g b + c) e = sideSum g e := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [sideSum_mk, sideSum_mk]
    linear_combination c * CharTwo.two_eq_zero (R := ZMod 2)

/-- A function that takes one value at the two sides of a closed arc keeps doing so after it is
composed with a map. -/
theorem isDiag_map_comp {α β γ : Type*} (f : α → β) (g : β → γ) {e : Sym2 α}
    (h : (e.map f).IsDiag) : (e.map fun a => g (f a)).IsDiag := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at h ⊢
    rw [h]

namespace ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The differences of a function on the regions across the arcs between marked points and
across the closed arcs. -/
def regionCoboundary (G : ArcDiagram ι ks k) {n : ℕ} (region : ArcEnd ι ks k → Fin n)
    (sides : Fin G.loops → Sym2 (Fin n)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (ArcEnd ι ks k → ZMod 2) × (Fin G.loops → ZMod 2) where
  toFun f := (fun x => f (region x) + f (region (G.pair x)), fun l => sideSum f (sides l))
  map_add' f g := by
    refine Prod.ext (funext fun x => ?_) (funext fun l => ?_)
    · simp only [Pi.add_apply, Prod.fst_add]
      ring
    · simp only [Pi.add_apply, Prod.snd_add]
      induction sides l using Sym2.ind with
      | _ a b =>
        simp only [sideSum_mk, Pi.add_apply]
        ring
  map_smul' c f := by
    refine Prod.ext (funext fun x => ?_) (funext fun l => ?_)
    · simp only [Pi.smul_apply, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Pi.smul_apply, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      induction sides l using Sym2.ind with
      | _ a b =>
        simp only [sideSum_mk, Pi.smul_apply, smul_eq_mul]
        ring

variable (G : ArcDiagram ι ks k) {n : ℕ} (region : ArcEnd ι ks k → Fin n)
  (sides : Fin G.loops → Sym2 (Fin n))

omit [Fintype ι] [DecidableEq ι] in
/-- The difference of a function on the regions across the arc at a marked point. -/
theorem regionCoboundary_fst (f : Fin n → ZMod 2) (x : ArcEnd ι ks k) :
    (G.regionCoboundary region sides f).1 x = f (region x) + f (region (G.pair x)) :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The difference of a function on the regions across a closed arc. -/
theorem regionCoboundary_snd (f : Fin n → ZMod 2) (l : Fin G.loops) :
    (G.regionCoboundary region sides f).2 l = sideSum f (sides l) :=
  rfl

variable {G region sides}

omit [DecidableEq ι] in
/-- The differences of a function on the regions across the arcs between marked points form a
one-cycle, when the region is the same along each face. -/
theorem regionCoboundary_fst_mem
    (hface : ∀ x, region (rotPerm ι ks k (G.pair x)) = region x) (f : Fin n → ZMod 2) :
    (G.regionCoboundary region sides f).1 ∈ oneCycles (ZMod 2) (rotPerm ι ks k) G.pairPerm := by
  refine mem_oneCycles G.pair_pair G.pair_ne (fun x => ?_) fun u hu => ?_
  · show f (region (G.pair x)) + f (region (G.pair (G.pair x))) =
      -(f (region x) + f (region (G.pair x)))
    rw [G.pair_pair, CharTwo.neg_eq, add_comm]
  · have h1 : ∀ x, region (G.pair x) = region (rotPerm ι ks k x) := fun x => by
      have := hface (G.pair x)
      rw [G.pair_pair] at this
      exact this.symm
    have h2 : ∑ x, u x * f (region (G.pair x)) = ∑ x, u x * f (region x) := by
      rw [← Equiv.sum_comp (rotPerm ι ks k) fun x => u x * f (region x)]
      exact Finset.sum_congr rfl fun x _ => by rw [h1, hu]
    simp only [regionCoboundary_fst, mul_add, Finset.sum_add_distrib, h2]
    exact CharTwo.add_self_eq_zero _

omit [Fintype ι] [DecidableEq ι] in
/-- A function on connected regions whose differences across all arcs vanish is constant. -/
theorem eq_of_regionCoboundary_eq_zero
    (hconn : ∀ f : Fin n → Bool, (∀ x, f (region (G.pair x)) = f (region x)) →
      (∀ l, ((sides l).map f).IsDiag) → ∀ r r', f r = f r')
    {f : Fin n → ZMod 2} (hf : G.regionCoboundary region sides f = 0) (r r' : Fin n) :
    f r = f r' := by
  have h1 : ∀ x, f (region (G.pair x)) = f (region x) := fun x => by
    have := congrFun (congrArg Prod.fst hf) x
    rw [regionCoboundary_fst] at this
    exact (CharTwo.add_eq_zero.1 this).symm
  have h2 : ∀ l, ((sides l).map f).IsDiag := fun l => by
    have := congrFun (congrArg Prod.snd hf) l
    rw [regionCoboundary_snd] at this
    exact (sideSum_eq_zero_iff f _).1 this
  have h := hconn (fun s => decide (f s = f r')) (fun x => by rw [h1])
    (fun l => isDiag_map_comp f (fun c => decide (c = f r')) (h2 l)) r r'
  simpa using h

/-- The dimension of the space of one-cycles of a planar wiring diagram. -/
theorem IsDrawable.finrank_oneCycles (hG : G.IsDrawable) :
    finrank (ZMod 2) (oneCycles (ZMod 2) (rotPerm ι ks k) G.pairPerm) + G.numPieces =
      G.numFaces := by
  have h1 := finrank_oneCycles_le (K := ZMod 2) (σ := rotPerm ι ks k) (α := G.pairPerm)
    G.pair_pair G.pair_ne
  have h2 := le_finrank_oneCycles (K := ZMod 2) (σ := rotPerm ι ks k) (α := G.pairPerm)
    G.pair_pair G.pair_ne
  have h3 := (isDrawable_iff_euler G).1 hG
  have h4 : G.numFaces = numOrbits ({rotPerm ι ks k * G.pairPerm} : Set _) :=
    Diagram.numCycles_eq_numOrbits _
  rw [numPieces_eq_numOrbits, h4]
  omega

/-- The map to the one-cycles and the functions on the closed arcs. -/
noncomputable def regionCoboundaryCycle
    (hface : ∀ x, region (rotPerm ι ks k (G.pair x)) = region x) :
    (Fin n → ZMod 2) →ₗ[ZMod 2]
      oneCycles (ZMod 2) (rotPerm ι ks k) G.pairPerm × (Fin G.loops → ZMod 2) :=
  LinearMap.prod
    (LinearMap.codRestrict _ ((LinearMap.fst _ _ _).comp (G.regionCoboundary region sides))
      (regionCoboundary_fst_mem (sides := sides) hface))
    ((LinearMap.snd _ _ _).comp (G.regionCoboundary region sides))

/-- The dimensions of the image and of the target of the map to the one-cycles and the functions
on the closed arcs, for a planar wiring diagram with connected regions. -/
theorem finrank_range_regionCoboundaryCycle (hG : G.IsDrawable) (r₀ : Fin n)
    (hface : ∀ x, region (rotPerm ι ks k (G.pair x)) = region x)
    (hconn : ∀ f : Fin n → Bool, (∀ x, f (region (G.pair x)) = f (region x)) →
      (∀ l, ((sides l).map f).IsDiag) → ∀ r r', f r = f r') :
    finrank (ZMod 2) (LinearMap.range (regionCoboundaryCycle (sides := sides) hface)) + 1 = n ∧
      finrank (ZMod 2)
        (oneCycles (ZMod 2) (rotPerm ι ks k) G.pairPerm × (Fin G.loops → ZMod 2)) +
          G.numPieces = G.numFaces + G.loops := by
  constructor
  · have hone : ((fun _ => 1) : Fin n → ZMod 2) ≠ 0 := fun h => one_ne_zero (congrFun h r₀)
    have hker : LinearMap.ker (regionCoboundaryCycle (sides := sides) hface) =
        Submodule.span (ZMod 2) {((fun _ => 1) : Fin n → ZMod 2)} := by
      apply le_antisymm
      · intro f hf
        rw [Submodule.mem_span_singleton]
        refine ⟨f r₀, funext fun r => ?_⟩
        have h0 : G.regionCoboundary region sides f = 0 := by
          have h1 := LinearMap.mem_ker.1 hf
          have h2 : (G.regionCoboundary region sides f).1 = 0 :=
            congrArg Subtype.val (congrArg Prod.fst h1)
          have h3 : (G.regionCoboundary region sides f).2 = 0 := congrArg Prod.snd h1
          exact Prod.ext h2 h3
        simp [eq_of_regionCoboundary_eq_zero hconn h0 r r₀]
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        refine Prod.ext (Subtype.ext (funext fun x => ?_)) (funext fun l => ?_)
        · exact CharTwo.add_self_eq_zero (1 : ZMod 2)
        · show sideSum (fun _ => 1) (sides l) = 0
          induction sides l using Sym2.ind with
          | _ a b => exact CharTwo.add_self_eq_zero (1 : ZMod 2)
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (regionCoboundaryCycle (sides := sides) hface)
    rw [hker, finrank_span_singleton hone, Module.finrank_fin_fun] at hrn
    exact hrn
  · rw [Module.finrank_prod, Module.finrank_fin_fun]
    have := hG.finrank_oneCycles
    omega

/-- On a planar wiring diagram with connected regions that satisfy the count of regions of a
planar arc diagram, every one-cycle and every function on the closed arcs are the differences of
a function on the regions. -/
theorem exists_regionCoboundary_eq (hG : G.IsDrawable) (r₀ : Fin n)
    (hface : ∀ x, region (rotPerm ι ks k (G.pair x)) = region x)
    (hconn : ∀ f : Fin n → Bool, (∀ x, f (region (G.pair x)) = f (region x)) →
      (∀ l, ((sides l).map f).IsDiag) → ∀ r r', f r = f r')
    (hcard : G.numFaces + G.loops + 1 = G.numPieces + n)
    {z : ArcEnd ι ks k → ZMod 2} (hz : z ∈ oneCycles (ZMod 2) (rotPerm ι ks k) G.pairPerm)
    (m : Fin G.loops → ZMod 2) :
    ∃ f : Fin n → ZMod 2, G.regionCoboundary region sides f = (z, m) := by
  obtain ⟨h1, h2⟩ := finrank_range_regionCoboundaryCycle (sides := sides) hG r₀ hface hconn
  have htop : LinearMap.range (regionCoboundaryCycle (sides := sides) hface) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  obtain ⟨f, hf⟩ := LinearMap.range_eq_top.1 htop (⟨z, hz⟩, m)
  have h3 : (G.regionCoboundary region sides f).1 = z :=
    congrArg Subtype.val (congrArg Prod.fst hf)
  have h4 : (G.regionCoboundary region sides f).2 = m := congrArg Prod.snd hf
  exact ⟨f, Prod.ext h3 h4⟩

/-- On a planar wiring diagram with connected regions, if every one-cycle and every function on
the closed arcs are the differences of a function on the regions, then the regions satisfy the
count of regions of a planar arc diagram. -/
theorem card_regions_of_exists_regionCoboundary_eq (hG : G.IsDrawable) (r₀ : Fin n)
    (hface : ∀ x, region (rotPerm ι ks k (G.pair x)) = region x)
    (hconn : ∀ f : Fin n → Bool, (∀ x, f (region (G.pair x)) = f (region x)) →
      (∀ l, ((sides l).map f).IsDiag) → ∀ r r', f r = f r')
    (hsurj : ∀ z ∈ oneCycles (ZMod 2) (rotPerm ι ks k) G.pairPerm, ∀ m : Fin G.loops → ZMod 2,
      ∃ f : Fin n → ZMod 2, G.regionCoboundary region sides f = (z, m)) :
    G.numFaces + G.loops + 1 = G.numPieces + n := by
  obtain ⟨h1, h2⟩ := finrank_range_regionCoboundaryCycle (sides := sides) hG r₀ hface hconn
  have htop : LinearMap.range (regionCoboundaryCycle (sides := sides) hface) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨⟨z, hz⟩, m⟩
    obtain ⟨f, hf⟩ := hsurj z hz m
    have h3 : (G.regionCoboundary region sides f).1 = z := congrArg Prod.fst hf
    have h4 : (G.regionCoboundary region sides f).2 = m := congrArg Prod.snd hf
    exact ⟨f, Prod.ext (Subtype.ext h3) h4⟩
  rw [htop, finrank_top] at h1
  omega

end ArcDiagram

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- For a record of a planar arc diagram, every one-cycle with two values and every function on
the closed arcs with two values are the differences of a function on the regions: its values at
the two sides of the arc at a marked point `x` add up to the value of the cycle at `x`, and its
values at the two sides of a closed arc add up to the value at that closed arc. -/
theorem exists_regionPotential (P : PlanarArcCode ι ks k) {z : ArcEnd ι ks k → ZMod 2}
    (hz : z ∈ oneCycles (ZMod 2) (ArcDiagram.rotPerm ι ks k) P.toArcDiagram.pairPerm)
    (m : Fin P.toArcDiagram.loops → ZMod 2) :
    ∃ f : Fin P.regions → ZMod 2,
      (∀ x, f (P.region x) + f (P.region (P.toArcDiagram.pair x)) = z x) ∧
      ∀ l, sideSum f (P.sides l) = m l := by
  obtain ⟨f, hf⟩ := ArcDiagram.exists_regionCoboundary_eq (G := P.toArcDiagram)
    (region := P.region) (sides := P.sides) P.planar (P.base none) P.region_face P.connected
    P.card_regions hz m
  exact ⟨f, fun x => congrFun (congrArg Prod.fst hf) x, fun l => congrFun (congrArg Prod.snd hf) l⟩

end PlanarArcCode

end BarNatan

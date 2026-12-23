/-
Cycles of a pattern in the pages and the boundary, split by slabs.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Surface

/-!
# Splitting cycles by slabs

The tetrahedra are sorted into slabs and between neighbouring slabs lie pages.  In an acyclic
pattern a cycle of arcs in the pages and the boundary is a sum of cycles on the spheres round the
slabs, and each of these has one value at every point of its sphere.  So a functional on chains in
the pages and the boundary that kills their cycles is the change of values at the points.

## Main definitions

* `LowDimensionalTopology.SlabSplit`: slabs and pages, at most two triangles of a sphere at each point.

## Main results

* `LowDimensionalTopology.SlabSplit.exists_split`: a cycle is a sum over the spheres.
* `LowDimensionalTopology.exists_potential_of_supported`: potentials for functionals on supported chains.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

namespace LowDimensionalTopology

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- A sorting of the tetrahedra into slabs with pages between them, fit for a pattern: round each
slab at most two of the triangles at a point are in its pages or in the boundary. -/
structure SlabSplit (P : K.Pattern) (n : ℕ) where
  /-- The slab of a tetrahedron. -/
  slab : Finset V → ZMod n
  /-- The triangles of the page before a slab. -/
  page : ZMod n → Finset (Finset V)
  slab_of_page : ∀ k, ∀ F ∈ page k, ∀ s ∈ K.tetsAt F, slab s = k - 1 ∨ slab s = k
  slab_eq : ∀ F ∈ K.triangles, (∀ k, F ∉ page k) → ∀ s ∈ K.tetsAt F, ∀ t ∈ K.tetsAt F,
    slab s = slab t
  sphere_two : ∀ j, ∀ x ∈ P.pts, ∀ F ∈ K.trianglesAt x.1, ∀ G ∈ K.trianglesAt x.1,
    ∀ H ∈ K.trianglesAt x.1,
    (F ∈ page j ∨ F ∈ page (j + 1) ∨ K.IsBoundaryTriangle F ∧ ∀ s ∈ K.tetsAt F, slab s = j) →
    (G ∈ page j ∨ G ∈ page (j + 1) ∨ K.IsBoundaryTriangle G ∧ ∀ s ∈ K.tetsAt G, slab s = j) →
    (H ∈ page j ∨ H ∈ page (j + 1) ∨ K.IsBoundaryTriangle H ∧ ∀ s ∈ K.tetsAt H, slab s = j) →
    F = G ∨ F = H ∨ G = H

namespace SlabSplit

variable {P : K.Pattern} {n : ℕ} (D : SlabSplit P n)

/-- A triangle of the sphere round a slab. -/
def InSphere (j : ZMod n) (F : Finset V) : Prop :=
  F ∈ D.page j ∨ F ∈ D.page (j + 1) ∨ K.IsBoundaryTriangle F ∧ ∀ s ∈ K.tetsAt F, D.slab s = j

/-- A triangle of a page or of the boundary. -/
def InRim (F : Finset V) : Prop :=
  (∃ k, F ∈ D.page k) ∨ K.IsBoundaryTriangle F

/-- A cycle has equal values in two triangles at a point when it vanishes in all others. -/
theorem eq_of_cycle {c : Finset V → Finset V × ℤ → ZMod 2}
    (hc : boundary (K := K) c = 0) {x : Finset V × ℤ} {F G : Finset V}
    (hF : F ∈ K.trianglesAt x.1) (hG : G ∈ K.trianglesAt x.1)
    (h : ∀ H ∈ K.trianglesAt x.1, H ≠ F → H ≠ G → c H x = 0) : c F x = c G x := by
  by_cases hFG : F = G
  · rw [hFG]
  · have h0 : ∑ H ∈ K.trianglesAt x.1, c H x = 0 := congrFun hc x
    rw [Finset.sum_eq_add F G hFG (fun H hH hne => h H hH hne.1 hne.2)
      (fun h' => absurd hF h') fun h' => absurd hG h'] at h0
    exact CharTwo.add_eq_zero.1 h0

/-- **A cycle in the pages and the boundary is a sum of cycles on the spheres.** -/
theorem exists_split [NeZero n] (hP : P.IsAcyclic) {c : Finset V → Finset V × ℤ → ZMod 2}
    (hc : c ∈ P.cycles) (hsupp : ∀ F x, ¬ D.InRim F → c F x = 0) :
    ∃ B : ZMod n → Finset V → Finset V × ℤ → ZMod 2,
      (∀ F x, c F x = ∑ j, B j F x) ∧ (∀ j, B j ∈ P.cycles) ∧
      (∀ j F x, ¬ D.InSphere j F → B j F x = 0) ∧
      ∀ j, ∀ x ∈ P.pts, ∀ F ∈ K.trianglesAt x.1, ∀ G ∈ K.trianglesAt x.1,
        D.InSphere j F → D.InSphere j G → B j F x = B j G x := by
  classical
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1
    (show c ∈ ⨆ s ∈ K.tets, P.cyclesIn s from hP hc)
  let B : ZMod n → Finset V → Finset V × ℤ → ZMod 2 :=
    fun j => ∑ s ∈ K.tets with D.slab s = j, (μ s : Finset V → Finset V × ℤ → ZMod 2)
  have happ : ∀ j F x, B j F x = ∑ s ∈ K.tets with D.slab s = j,
      (μ s : Finset V → Finset V × ℤ → ZMod 2) F x := fun j F x => by
    simp only [B, Finset.sum_apply]
  have hsum : ∀ F x, c F x = ∑ j, B j F x := fun F x => by
    rw [← congrFun (congrFun hμ F) x]
    simp only [happ, Finset.sum_apply]
    exact (Finset.sum_fiberwise _ _ _).symm
  have hzero : ∀ j F x, (∀ s ∈ K.tetsAt F, D.slab s ≠ j) → B j F x = 0 := fun j F x h => by
    rw [happ]
    refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨hs, hj⟩ := Finset.mem_filter.1 hs
    exact (μ s).2.2 F x fun hFs => h s (Finset.mem_filter.2 ⟨hs, hFs⟩) hj
  have hcyc : ∀ j, B j ∈ P.cycles := fun j => Submodule.sum_mem _ fun s _ => (μ s).2.1
  have houtside : ∀ j F x, ¬ D.InSphere j F → B j F x = 0 := fun j F x hn => by
    by_cases hT : F ∈ K.triangles
    swap
    · exact (hcyc j).1.1 F x fun h => hT h.1
    by_cases hk : ∃ k, F ∈ D.page k
    · obtain ⟨k, hk⟩ := hk
      refine hzero j F x fun s hs e => hn ?_
      rcases D.slab_of_page k F hk s hs with h | h
      · right; left
        rwa [show j + 1 = k by rw [← e, h, sub_add_cancel]]
      · left
        rwa [show j = k by rw [← e, h]]
    push Not at hk
    by_cases hb : K.IsBoundaryTriangle F
    · refine hzero j F x fun s hs e => hn (.inr (.inr ⟨hb, fun t ht => ?_⟩))
      rw [← e, D.slab_eq F hT hk t ht s hs]
    · -- inside a slab only that slab contributes, and the cycle vanishes there
      obtain ⟨s, hs⟩ := tetsAt_nonempty hT
      have hone : c F x = B (D.slab s) F x := by
        rw [hsum, Finset.sum_eq_single (D.slab s)]
        · exact fun i _ hi => hzero i F x fun t ht e => hi (e ▸ D.slab_eq F hT hk t ht s hs)
        · exact fun h => absurd (Finset.mem_univ _) h
      by_cases hj : j = D.slab s
      · rw [hj, ← hone]
        exact hsupp F x fun h => h.elim (fun ⟨k, h⟩ => hk k h) hb
      · exact hzero j F x fun t ht e => hj (e ▸ D.slab_eq F hT hk t ht s hs)
  refine ⟨B, hsum, hcyc, houtside, fun j x hx F hF G hG hFj hGj => ?_⟩
  by_cases hFG : F = G
  · rw [hFG]
  refine eq_of_cycle (LinearMap.mem_ker.1 (hcyc j).2) hF hG fun H hH hHF hHG => ?_
  refine houtside j H x fun hHj => ?_
  rcases D.sphere_two j x hx F hF G hG H hH hFj hGj hHj with e | e | e
  exacts [hFG e, hHF e.symm, hHG e.symm]

end SlabSplit

/-- A functional that kills the cycles among the chains in a set of triangles is, on those chains,
the change of values at the points. -/
theorem exists_potential_of_supported (P : K.Pattern) (T : Finset V → Prop)
    (φ : Module.Dual (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2))
    (hφ : ∀ c ∈ P.cycles, (∀ F x, ¬ T F → c F x = 0) → φ c = 0) :
    ∃ g : Finset V × ℤ → ZMod 2, ∀ c ∈ P.chains, (∀ F x, ¬ T F → c F x = 0) →
      ∀ x y, boundary (K := K) c = Pi.single x 1 + Pi.single y 1 → φ c = g x + g y := by
  classical
  let W : Submodule (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2) :=
    { carrier := {c | c ∈ P.chains ∧ ∀ F x, ¬ T F → c F x = 0}
      add_mem' := fun {a b} ha hb =>
        ⟨add_mem ha.1 hb.1, fun F x h => by simp [ha.2 F x h, hb.2 F x h]⟩
      zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl⟩
      smul_mem' := fun r a ha =>
        ⟨Submodule.smul_mem _ r ha.1, fun F x h => by simp [ha.2 F x h]⟩ }
  let b := (boundary (K := K)).comp W.subtype
  have hker : LinearMap.ker b ≤ LinearMap.ker (φ.comp W.subtype) := fun c hc =>
    hφ c ⟨c.2.1, LinearMap.mem_ker.2 hc⟩ c.2.2
  have hrange : φ.comp W.subtype ∈ LinearMap.range b.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun c hc => LinearMap.mem_ker.1 (hker hc)
  obtain ⟨ψ, hψ⟩ := hrange
  refine ⟨fun x => ψ (Pi.single x 1), fun c hc hcT x y hb => ?_⟩
  have h := LinearMap.congr_fun hψ ⟨c, hc, hcT⟩
  simp only [LinearMap.dualMap_apply, b, LinearMap.comp_apply, Submodule.coe_subtype, hb,
    map_add] at h
  exact h.symm

end LowDimensionalTopology

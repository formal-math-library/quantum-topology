/-
The Mayer–Vietoris sequences of two open sets on representatives: cochains on the union, and
cocycles with compact support above the dimension.
-/
import Canon.Lemmas.Duality.CupPairing

/-!
# Mayer–Vietoris on representatives

Let `U` and `V` be open subsets of a space.  This file holds the statements on cochains which
the Mayer–Vietoris step of Poincaré duality in pairing form
(`AlgebraicTopology.Oriented.IsPoincareDualityOn.union`) compares: the Mayer–Vietoris sequence of
the cohomology of `U`, `V`, `U ∩ V` and `U ∪ V`, written on cochains which are cocycles or
coboundaries on these sets, and the passage of the vanishing of the cohomology with compact
support in a degree from `U`, `V` and `U ∩ V` to `U ∪ V`.

The inputs are the small simplices theorem for two open sets
(`Canon.Lemmas.Duality.SmallCochains`) and the Mayer–Vietoris sequence of the cochains with
compact support (`Canon.Lemmas.Duality.CompactSupport`).

## Main results

* `AlgebraicTopology.exists_isVanishingOn_sub_of_inter`: gluing of cochains which agree on an
  intersection.
* `AlgebraicTopology.exists_mem_cocyclesOn_union_of_sub_mem_coboundariesOn`,
  `AlgebraicTopology.exists_mem_cocyclesOn_union_of_mem_cocyclesOn_inter`,
  `AlgebraicTopology.mem_coboundariesOn_union_of_sub_mem_coboundariesOn`: the Mayer–Vietoris
  sequence of the cohomology of two open sets, on representatives.
* `AlgebraicTopology.compactSupportCocycles_union_le`: if the cohomology with compact support of
  `U` and of `V` vanishes in degree `q` and that of `U ∩ V` in degree `q + 1`, that of `U ∪ V`
  vanishes in degree `q`.
-/

open CategoryTheory Simplicial Opposite

universe u v

noncomputable section

namespace AlgebraicTopology

section Gluing

variable {X : Type u} [TopologicalSpace X]

open Classical in
/-- **Gluing cochains.**  Two cochains which agree on the simplices lying in `U ∩ V` are glued
by a cochain which agrees with the first on `U` and with the second on `V`. -/
theorem exists_isVanishingOn_sub_of_inter {A : Type v} [AddCommGroup A] {k : ℕ} {U V : Set X}
    {α β : singularCochain X A k} (h : IsVanishingOn (α - β) (U ∩ V)) :
    ∃ ε : singularCochain X A k, IsVanishingOn (ε - α) U ∧ IsVanishingOn (ε - β) V := by
  refine ⟨fun σ => if ∀ t, SingularSimplex.toMap σ t ∈ U then α σ else β σ, fun σ hσ => ?_,
    fun σ hσ => ?_⟩
  · rw [Pi.sub_apply, if_pos hσ, sub_self]
  · by_cases hU : ∀ t, SingularSimplex.toMap σ t ∈ U
    · rw [Pi.sub_apply, if_pos hU]
      exact h σ fun t => ⟨hU t, hσ t⟩
    · rw [Pi.sub_apply, if_neg hU, sub_self]

variable {U V : Set X}

/-- Two cocycles on open sets `U` and `V` which agree on `U ∩ V` are glued, up to cochains
vanishing on `U` and on `V`, by a cocycle on `U ∪ V`. -/
theorem exists_mem_cocyclesOn_union_of_isVanishingOn_sub (hU : IsOpen U) (hV : IsOpen V) {j : ℕ}
    {ψU ψV : singularCochain X ℚ j} (hψU : ψU ∈ cocyclesOn U j) (hψV : ψV ∈ cocyclesOn V j)
    (h : IsVanishingOn (ψU - ψV) (U ∩ V)) :
    ∃ Ψ ∈ cocyclesOn (U ∪ V) j, IsVanishingOn (Ψ - ψU) U ∧ IsVanishingOn (Ψ - ψV) V := by
  obtain ⟨ε, hεU, hεV⟩ := exists_isVanishingOn_sub_of_inter h
  have hδU : IsVanishingOn (singularCoboundary ℚ X ℚ j ε) U := by
    have h1 := (hεU.singularCoboundary ℚ).add (mem_cocyclesOn.1 hψU)
    rwa [map_sub, sub_add_cancel] at h1
  have hδV : IsVanishingOn (singularCoboundary ℚ X ℚ j ε) V := by
    have h1 := (hεV.singularCoboundary ℚ).add (mem_cocyclesOn.1 hψV)
    rwa [map_sub, sub_add_cancel] at h1
  obtain ⟨Ψ, hΨ, hΨU, hΨV⟩ := exists_isVanishingOn_coboundary_union (R := ℚ) hU hV ε hδU hδV
  refine ⟨Ψ, hΨ, ?_, ?_⟩
  · have h1 := hΨU.add hεU
    rwa [sub_add_sub_cancel] at h1
  · have h1 := hΨV.add hεV
    rwa [sub_add_sub_cancel] at h1

/-- Two cocycles on open sets `U` and `V` whose difference is a coboundary on `U ∩ V` are glued,
up to coboundaries on `U` and on `V`, by a cocycle on `U ∪ V`: the Mayer–Vietoris sequence is
exact at `H^j(U) ⊕ H^j(V)`. -/
theorem exists_mem_cocyclesOn_union_of_sub_mem_coboundariesOn (hU : IsOpen U) (hV : IsOpen V)
    {j : ℕ} {ψU ψV : singularCochain X ℚ j} (hψU : ψU ∈ cocyclesOn U j)
    (hψV : ψV ∈ cocyclesOn V j) (h : ψU - ψV ∈ coboundariesOn (U ∩ V) j) :
    ∃ Ψ ∈ cocyclesOn (U ∪ V) j, Ψ - ψU ∈ coboundariesOn U j ∧ Ψ - ψV ∈ coboundariesOn V j := by
  cases j with
  | zero =>
    obtain ⟨Ψ, hΨ, hΨU, hΨV⟩ := exists_mem_cocyclesOn_union_of_isVanishingOn_sub hU hV hψU hψV
      (mem_coboundariesOn_zero.1 h)
    exact ⟨Ψ, hΨ, hΨU, hΨV⟩
  | succ i =>
    obtain ⟨γ, hγ⟩ := mem_coboundariesOn_succ.1 h
    have hψU' : ψU - singularCoboundary ℚ X ℚ i γ ∈ cocyclesOn U (i + 1) :=
      Submodule.sub_mem _ hψU
        (coboundariesOn_le_cocyclesOn U _ (singularCoboundary_mem_coboundariesOn U γ))
    obtain ⟨Ψ, hΨ, hΨU, hΨV⟩ := exists_mem_cocyclesOn_union_of_isVanishingOn_sub hU hV hψU' hψV
      (by rwa [sub_right_comm])
    refine ⟨Ψ, hΨ, mem_coboundariesOn_succ.2 ⟨-γ, ?_⟩, mem_coboundariesOn_of_isVanishingOn hΨV⟩
    rwa [map_neg, sub_neg_eq_add, sub_add]

/-- **The connecting map of the Mayer–Vietoris sequence in cohomology.**  For a cocycle `θ` on
`U ∩ V` there is a cocycle on `U ∪ V` which agrees with `δ θ` on `U` and vanishes on `V`. -/
theorem exists_mem_cocyclesOn_union_of_mem_cocyclesOn_inter (hU : IsOpen U) (hV : IsOpen V)
    {i : ℕ} {θ : singularCochain X ℚ i} (hθ : θ ∈ cocyclesOn (U ∩ V) i) :
    ∃ Ψ ∈ cocyclesOn (U ∪ V) (i + 1),
      IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ i θ) U ∧ IsVanishingOn Ψ V := by
  obtain ⟨Ψ, hΨ, hΨU, hΨV⟩ := exists_mem_cocyclesOn_union_of_isVanishingOn_sub hU hV
    (ψU := singularCoboundary ℚ X ℚ i θ) (ψV := 0)
    (coboundariesOn_le_cocyclesOn U _ (singularCoboundary_mem_coboundariesOn U θ))
    (Submodule.zero_mem _) (by rw [sub_zero]; exact hθ)
  exact ⟨Ψ, hΨ, hΨU, by rwa [sub_zero] at hΨV⟩

/-- A cocycle on `U ∪ V` which agrees with `δ α` on `U` and with `δ β` on `V`, where `α - β` is a
coboundary on `U ∩ V`, is a coboundary on `U ∪ V`: the Mayer–Vietoris sequence is exact at
`H^(i+1)(U ∪ V)`. -/
theorem mem_coboundariesOn_union_of_sub_mem_coboundariesOn (hU : IsOpen U) (hV : IsOpen V)
    {i : ℕ} {Ψ : singularCochain X ℚ (i + 1)} (hΨ : Ψ ∈ cocyclesOn (U ∪ V) (i + 1))
    {α β : singularCochain X ℚ i} (hα : IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ i α) U)
    (hβ : IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ i β) V)
    (h : α - β ∈ coboundariesOn (U ∩ V) i) : Ψ ∈ coboundariesOn (U ∪ V) (i + 1) := by
  -- the case where the two cochains agree on the intersection
  have key : ∀ α' : singularCochain X ℚ i,
      IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ i α') U → IsVanishingOn (α' - β) (U ∩ V) →
        Ψ ∈ coboundariesOn (U ∪ V) (i + 1) := by
    intro α' hα' h'
    obtain ⟨ε, hεU, hεV⟩ := exists_isVanishingOn_sub_of_inter h'
    have hΞU : IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ i ε) U := by
      have h1 := hα'.sub (hεU.singularCoboundary ℚ)
      rwa [map_sub, sub_sub_sub_cancel_right] at h1
    have hΞV : IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ i ε) V := by
      have h1 := hβ.sub (hεV.singularCoboundary ℚ)
      rwa [map_sub, sub_sub_sub_cancel_right] at h1
    have hd : IsVanishingOn (singularCoboundary ℚ X ℚ (i + 1)
        (Ψ - singularCoboundary ℚ X ℚ i ε)) (U ∪ V) := by
      rw [map_sub, singularCoboundary_singularCoboundary, sub_zero]
      exact hΨ
    obtain ⟨ζ, -, -, hζ⟩ :=
      exists_isVanishingOn_sub_coboundary_union (R := ℚ) hU hV _ hΞU hΞV hd
    exact mem_coboundariesOn_succ.2 ⟨ε + ζ, by rwa [map_add, ← sub_sub]⟩
  cases i with
  | zero => exact key α hα (mem_coboundariesOn_zero.1 h)
  | succ i' =>
    obtain ⟨γ, hγ⟩ := mem_coboundariesOn_succ.1 h
    refine key (α - singularCoboundary ℚ X ℚ i' γ) ?_ ?_
    · rwa [map_sub, singularCoboundary_singularCoboundary, sub_zero]
    · rwa [sub_right_comm]

end Gluing

section CompactSupport

variable {X : Type u} [TopologicalSpace X] [T2Space X] {U V : Set X}

/-- If, in degree `q`, the cocycles with compact support in `U` and in `V` are coboundaries of
cochains with compact support, and so are, in degree `q + 1`, those with compact support in
`U ∩ V`, then the cocycles of degree `q` with compact support in `U ∪ V` are coboundaries of
cochains with compact support in `U ∪ V`. -/
theorem compactSupportCocycles_union_le (hU : IsOpen U) (hV : IsOpen V) {q : ℕ}
    (hI : compactSupportCocycles (U ∩ V) (q + 1) ≤ compactSupportCoboundaries (U ∩ V) (q + 1))
    (hUq : compactSupportCocycles U q ≤ compactSupportCoboundaries U q)
    (hVq : compactSupportCocycles V q ≤ compactSupportCoboundaries V q) :
    compactSupportCocycles (U ∪ V) q ≤ compactSupportCoboundaries (U ∪ V) q := by
  intro φ hφ
  obtain ⟨φU, hφU, φV, hφV, rfl, hδ⟩ :=
    exists_add_coboundary_mem_compactSupportCochains_inter hU hV hφ
  obtain ⟨zU, hzU, zV, hzV, hz⟩ := exists_compactSupportCocycles_add_of_coboundary_mem hφU hφV
    (mem_compactSupportCocycles.1 hφ).2
    (hI (mem_compactSupportCocycles.2 ⟨hδ, singularCoboundary_singularCoboundary q φU⟩))
  rw [← hz]
  exact Submodule.add_mem _ (compactSupportCoboundaries_mono Set.subset_union_left q (hUq hzU))
    (compactSupportCoboundaries_mono Set.subset_union_right q (hVq hzV))

end CompactSupport

end AlgebraicTopology

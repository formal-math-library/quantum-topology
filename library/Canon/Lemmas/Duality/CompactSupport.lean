/-
Singular cochains with compact support in an open subset, and the steps of their Mayer–Vietoris
sequence used for Poincaré duality, in terms of representatives.
-/
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.SingularCohomology.Basic
import Mathlib.Topology.Separation.Basic

/-!
# Cochains with compact support in an open subset

Let `M` be a topological space.  All cochains here are rational singular cochains of the whole
space `M`; a subset `W` enters only through the condition that a cochain vanish on the singular
simplices lying in a given set (`AlgebraicTopology.IsVanishingOn`).

## Main definitions

* `AlgebraicTopology.compactSupportCochains W k`: the `k`-cochains with compact support in `W`:
  those vanishing on all simplices that miss some compact subset of `W`.
* `AlgebraicTopology.compactSupportCocycles W k`: the cocycles among them.
* `AlgebraicTopology.compactSupportCoboundaries W k`: the coboundaries of the `(k - 1)`-cochains
  with compact support in `W`.

The quotient of the second by the third is the cohomology with compact supports `H_c^k(W)`; it is
not formed here, all statements are about representatives.

## Main statements

* `AlgebraicTopology.compactSupportCochains_union`: for open subsets `U`, `V` of a Hausdorff space,
  a cochain with compact support in `U ∪ V` is the sum of one with compact support in `U` and one
  with compact support in `V`.
* `AlgebraicTopology.exists_sub_coboundary_mem_compactSupportCochains_inter`: a cochain with
  compact support in `U` and in `V` whose coboundary has compact support in `U ∩ V` differs from a
  cochain with compact support in `U ∩ V` by the coboundary of a cochain with compact support in
  `U` and in `V`.
* Two steps of the Mayer–Vietoris sequence
  `H_c^q(U ∩ V) → H_c^q(U) ⊕ H_c^q(V) → H_c^q(U ∪ V) → H_c^(q+1)(U ∩ V)`, in terms of
  representatives: `exists_add_coboundary_mem_compactSupportCochains_inter` (the connecting map: a
  cocycle `φ` with compact support in `U ∪ V` is `φ_U + φ_V` with `δ φ_U` of compact support in
  `U ∩ V`) and `exists_compactSupportCocycles_add_of_coboundary_mem` (exactness at `U ∪ V`).
* `AlgebraicTopology.mem_compactSupportCochains_sUnion`: a cochain with compact support in the
  union of a directed family of open sets has compact support in one of them; the same for
  cocycles.
-/

universe u

open Set

namespace AlgebraicTopology

variable {M : Type u} [TopologicalSpace M]

/-- The rational singular `k`-cochains of `M` with compact support in the subset `W`: the cochains
that vanish on every singular simplex missing `K`, for some compact subset `K` of `W`
(`AlgebraicTopology.HasCompactSupportIn`). -/
def compactSupportCochains (W : Set M) (k : ℕ) : Submodule ℚ (singularCochain M ℚ k) where
  carrier := {φ | HasCompactSupportIn φ W}
  add_mem' hφ hψ := hφ.add hψ
  zero_mem' := hasCompactSupportIn_zero k W
  smul_mem' c _ hφ := hφ.smul c

/-- A cochain with compact support in `W` has compact support in every larger set. -/
theorem compactSupportCochains_mono {W W' : Set M} (h : W ⊆ W') (k : ℕ) :
    compactSupportCochains W k ≤ compactSupportCochains W' k :=
  fun _ hφ => HasCompactSupportIn.mono hφ h

/-- The coboundary of a cochain with compact support in `W` has compact support in `W`. -/
theorem singularCoboundary_mem_compactSupportCochains {W : Set M} {k : ℕ}
    {φ : singularCochain M ℚ k} (hφ : φ ∈ compactSupportCochains W k) :
    singularCoboundary ℚ M ℚ k φ ∈ compactSupportCochains W (k + 1) :=
  HasCompactSupportIn.singularCoboundary ℚ hφ

/-- The rational singular `k`-cocycles of `M` with compact support in `W`. -/
noncomputable def compactSupportCocycles (W : Set M) (k : ℕ) :
    Submodule ℚ (singularCochain M ℚ k) :=
  compactSupportCochains W k ⊓ LinearMap.ker (singularCoboundary ℚ M ℚ k)

/-- A cochain is a cocycle with compact support in `W` exactly if it has compact support in `W`
and its coboundary vanishes. -/
theorem mem_compactSupportCocycles {W : Set M} {k : ℕ} {φ : singularCochain M ℚ k} :
    φ ∈ compactSupportCocycles W k ↔
      φ ∈ compactSupportCochains W k ∧ singularCoboundary ℚ M ℚ k φ = 0 :=
  Iff.rfl

/-- A cocycle with compact support in `W` has compact support in every larger set. -/
theorem compactSupportCocycles_mono {W W' : Set M} (h : W ⊆ W') (k : ℕ) :
    compactSupportCocycles W k ≤ compactSupportCocycles W' k :=
  inf_le_inf_right _ (compactSupportCochains_mono h k)

/-- The coboundaries of the cochains with compact support in `W`: in degree `k + 1` the images
under the coboundary of the `k`-cochains with compact support in `W`, in degree `0` only zero. -/
noncomputable def compactSupportCoboundaries (W : Set M) :
    (k : ℕ) → Submodule ℚ (singularCochain M ℚ k)
  | 0 => ⊥
  | m + 1 => (compactSupportCochains W m).map (singularCoboundary ℚ M ℚ m)

/-- In degree `0` the only coboundary is zero. -/
theorem mem_compactSupportCoboundaries_zero {W : Set M} {φ : singularCochain M ℚ 0} :
    φ ∈ compactSupportCoboundaries W 0 ↔ φ = 0 :=
  Submodule.mem_bot ℚ

/-- In degree `m + 1` the coboundaries with compact support in `W` are the coboundaries of the
`m`-cochains with compact support in `W`. -/
theorem mem_compactSupportCoboundaries_succ {W : Set M} {m : ℕ}
    {φ : singularCochain M ℚ (m + 1)} :
    φ ∈ compactSupportCoboundaries W (m + 1) ↔
      ∃ γ ∈ compactSupportCochains W m, singularCoboundary ℚ M ℚ m γ = φ :=
  Submodule.mem_map

/-- A coboundary with compact support in `W` has compact support in every larger set. -/
theorem compactSupportCoboundaries_mono {W W' : Set M} (h : W ⊆ W') (k : ℕ) :
    compactSupportCoboundaries W k ≤ compactSupportCoboundaries W' k := by
  cases k with
  | zero => exact le_refl _
  | succ m => exact Submodule.map_mono (compactSupportCochains_mono h m)

/-- Coboundaries with compact support in `W` are cocycles with compact support in `W`. -/
theorem compactSupportCoboundaries_le_compactSupportCocycles (W : Set M) (k : ℕ) :
    compactSupportCoboundaries W k ≤ compactSupportCocycles W k := by
  cases k with
  | zero =>
    intro φ hφ
    rw [mem_compactSupportCoboundaries_zero.1 hφ]
    exact Submodule.zero_mem _
  | succ m =>
    rintro φ hφ
    obtain ⟨γ, hγ, rfl⟩ := mem_compactSupportCoboundaries_succ.1 hφ
    exact ⟨singularCoboundary_mem_compactSupportCochains hγ,
      singularCoboundary_sq_apply ℚ M ℚ m γ⟩

/-! ### Splitting a cochain by its support -/

/-- A cochain vanishing on the simplices that miss `K₁ ∪ K₂` is the sum of a cochain vanishing on
the simplices that miss `K₁` and of one vanishing on the simplices that miss `K₂`: the first
summand keeps the values on the simplices that meet `K₁`, the second the other values. -/
theorem IsVanishingOn.exists_eq_add {k : ℕ} {φ : singularCochain M ℚ k} {K₁ K₂ : Set M}
    (hφ : IsVanishingOn φ (K₁ ∪ K₂)ᶜ) :
    ∃ φ₁ φ₂ : singularCochain M ℚ k,
      φ = φ₁ + φ₂ ∧ IsVanishingOn φ₁ K₁ᶜ ∧ IsVanishingOn φ₂ K₂ᶜ := by
  classical
  refine ⟨fun σ => if ∃ t, (SingularSimplex.toMap σ t : M) ∈ K₁ then φ σ else 0,
    fun σ => if ∃ t, (SingularSimplex.toMap σ t : M) ∈ K₁ then 0 else φ σ, ?_, ?_, ?_⟩
  · funext σ
    by_cases h : ∃ t, (SingularSimplex.toMap σ t : M) ∈ K₁
    · exact ((congrArg₂ (· + ·) (if_pos h) (if_pos h)).trans (add_zero _)).symm
    · exact ((congrArg₂ (· + ·) (if_neg h) (if_neg h)).trans (zero_add _)).symm
  · intro σ hσ
    exact if_neg fun ⟨t, ht⟩ => hσ t ht
  · intro σ hσ
    by_cases h : ∃ t, (SingularSimplex.toMap σ t : M) ∈ K₁
    · exact if_pos h
    · refine (if_neg h).trans (hφ σ fun t => ?_)
      rw [compl_union]
      exact ⟨fun ht => h ⟨t, ht⟩, hσ t⟩

/-- For open subsets `U`, `V` of a Hausdorff space, the cochains with compact support in `U ∪ V`
are the sums of a cochain with compact support in `U` and a cochain with compact support in
`V`. -/
theorem compactSupportCochains_union [T2Space M] {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (k : ℕ) :
    compactSupportCochains (U ∪ V) k =
      compactSupportCochains U k ⊔ compactSupportCochains V k := by
  apply le_antisymm
  · rintro φ ⟨K, hK, hKW, hφ⟩
    obtain ⟨K₁, K₂, hK₁, hK₂, hK₁U, hK₂V, rfl⟩ := hK.binary_compact_cover hU hV hKW
    obtain ⟨φ₁, φ₂, rfl, h₁, h₂⟩ := hφ.exists_eq_add
    exact Submodule.add_mem_sup ⟨K₁, hK₁, hK₁U, h₁⟩ ⟨K₂, hK₂, hK₂V, h₂⟩
  · exact sup_le (compactSupportCochains_mono subset_union_left k)
      (compactSupportCochains_mono subset_union_right k)

/-- A cochain with compact support in the union of two open subsets of a Hausdorff space is the
sum of a cochain with compact support in the first and a cochain with compact support in the
second. -/
theorem exists_add_of_mem_compactSupportCochains_union [T2Space M] {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) {k : ℕ} {φ : singularCochain M ℚ k}
    (hφ : φ ∈ compactSupportCochains (U ∪ V) k) :
    ∃ φU ∈ compactSupportCochains U k, ∃ φV ∈ compactSupportCochains V k, φU + φV = φ := by
  rw [compactSupportCochains_union hU hV] at hφ
  exact Submodule.mem_sup.1 hφ

/-! ### Cochains with compact support in both sets -/

/-- In a Hausdorff space, let `Ξ` be a cochain of positive degree with compact support in `U` and
in `V` whose coboundary has compact support in `U ∩ V`.  Then `Ξ` differs from a cochain with
compact support in `U ∩ V` by the coboundary of a cochain with compact support in `U` and in
`V`.  This is the theorem on small simplices, for the two open complements of compact sets. -/
theorem exists_sub_coboundary_mem_compactSupportCochains_inter [T2Space M] {U V : Set M} {m : ℕ}
    {Ξ : singularCochain M ℚ (m + 1)} (hU : Ξ ∈ compactSupportCochains U (m + 1))
    (hV : Ξ ∈ compactSupportCochains V (m + 1))
    (hδ : singularCoboundary ℚ M ℚ (m + 1) Ξ ∈ compactSupportCochains (U ∩ V) (m + 2)) :
    ∃ ζ : singularCochain M ℚ m, ζ ∈ compactSupportCochains U m ∧
      ζ ∈ compactSupportCochains V m ∧
      Ξ - singularCoboundary ℚ M ℚ m ζ ∈ compactSupportCochains (U ∩ V) (m + 1) := by
  obtain ⟨K, hK, hKU, hΞK⟩ := hU
  obtain ⟨L, hL, hLV, hΞL⟩ := hV
  obtain ⟨N, hN, hNUV, hδN⟩ := hδ
  have hKN : IsCompact (K ∪ N) := hK.union hN
  have hLN : IsCompact (L ∪ N) := hL.union hN
  have hsub : (K ∪ N)ᶜ ∪ (L ∪ N)ᶜ ⊆ Nᶜ :=
    union_subset (compl_subset_compl.2 subset_union_right)
      (compl_subset_compl.2 subset_union_right)
  obtain ⟨ζ, hζK, hζL, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := ℚ)
    hKN.isClosed.isOpen_compl hLN.isClosed.isOpen_compl Ξ
    (hΞK.mono (compl_subset_compl.2 subset_union_left))
    (hΞL.mono (compl_subset_compl.2 subset_union_left)) (hδN.mono hsub)
  refine ⟨ζ, ⟨K ∪ N, hKN, union_subset hKU (hNUV.trans inter_subset_left), hζK⟩,
    ⟨L ∪ N, hLN, union_subset hLV (hNUV.trans inter_subset_right), hζL⟩,
    (K ∪ N) ∩ (L ∪ N), hKN.inter hLN, ?_, ?_⟩
  · exact inter_subset_inter (union_subset hKU (hNUV.trans inter_subset_left))
      (union_subset hLV (hNUV.trans inter_subset_right))
  · rw [compl_inter]
    exact hζ

/-! ### The Mayer–Vietoris sequence, in terms of representatives -/

/-- **The connecting map.**  Let `U`, `V` be open subsets of a Hausdorff space.  A cocycle `φ`
with compact support in `U ∪ V` is the sum of cochains `φ_U`, `φ_V` with compact support in `U`
and in `V` such that the coboundary of `φ_U` has compact support in `U ∩ V`.  The cocycle
`δ φ_U` then represents the image of the class of `φ` under the connecting map
`H_c^q(U ∪ V) → H_c^(q+1)(U ∩ V)`. -/
theorem exists_add_coboundary_mem_compactSupportCochains_inter [T2Space M] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) {q : ℕ} {φ : singularCochain M ℚ q}
    (hφ : φ ∈ compactSupportCocycles (U ∪ V) q) :
    ∃ φU ∈ compactSupportCochains U q, ∃ φV ∈ compactSupportCochains V q, φU + φV = φ ∧
      singularCoboundary ℚ M ℚ q φU ∈ compactSupportCochains (U ∩ V) (q + 1) := by
  obtain ⟨φU, hφU, φV, hφV, rfl⟩ := exists_add_of_mem_compactSupportCochains_union hU hV hφ.1
  have hδ : singularCoboundary ℚ M ℚ q φU = -singularCoboundary ℚ M ℚ q φV := by
    have h := (mem_compactSupportCocycles.1 hφ).2
    rw [map_add] at h
    exact eq_neg_of_add_eq_zero_left h
  have hΞU := singularCoboundary_mem_compactSupportCochains hφU
  have hΞV : singularCoboundary ℚ M ℚ q φU ∈ compactSupportCochains V (q + 1) := by
    rw [hδ]
    exact Submodule.neg_mem _ (singularCoboundary_mem_compactSupportCochains hφV)
  obtain ⟨ζ, hζU, hζV, hζ⟩ := exists_sub_coboundary_mem_compactSupportCochains_inter hΞU hΞV
    (by rw [singularCoboundary_sq_apply]; exact Submodule.zero_mem _)
  refine ⟨φU - ζ, Submodule.sub_mem _ hφU hζU, φV + ζ, Submodule.add_mem _ hφV hζV, by abel, ?_⟩
  rw [map_sub]
  exact hζ

/-- **Exactness at `H_c^q(U ∪ V)`.**  Let `φ_U`, `φ_V` be cochains with compact support in `U` and
in `V` whose sum is a cocycle.  If `δ φ_U` is a coboundary with compact support in `U ∩ V`, then
`φ_U + φ_V` is the sum of a cocycle with compact support in `U` and a cocycle with compact support
in `V`. -/
theorem exists_compactSupportCocycles_add_of_coboundary_mem {U V : Set M} {q : ℕ}
    {φU φV : singularCochain M ℚ q} (hφU : φU ∈ compactSupportCochains U q)
    (hφV : φV ∈ compactSupportCochains V q)
    (hφ : singularCoboundary ℚ M ℚ q (φU + φV) = 0)
    (h : singularCoboundary ℚ M ℚ q φU ∈ compactSupportCoboundaries (U ∩ V) (q + 1)) :
    ∃ zU ∈ compactSupportCocycles U q, ∃ zV ∈ compactSupportCocycles V q,
      zU + zV = φU + φV := by
  obtain ⟨β, hβ, hβe⟩ := mem_compactSupportCoboundaries_succ.1 h
  refine ⟨φU - β, mem_compactSupportCocycles.2
    ⟨Submodule.sub_mem _ hφU (compactSupportCochains_mono inter_subset_left q hβ), ?_⟩,
    φV + β, mem_compactSupportCocycles.2
    ⟨Submodule.add_mem _ hφV (compactSupportCochains_mono inter_subset_right q hβ), ?_⟩, by abel⟩
  · rw [map_sub, hβe, sub_self]
  · rw [map_add] at hφ
    rw [map_add, hβe, add_comm (singularCoboundary ℚ M ℚ q φV)]
    exact hφ

/-! ### Directed unions -/

/-- A cochain with compact support in the union of a non-empty directed family of open sets has
compact support in one of them. -/
theorem mem_compactSupportCochains_sUnion {S : Set (Set M)} (hS : S.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) S) (hopen : ∀ U ∈ S, IsOpen U) {k : ℕ}
    {φ : singularCochain M ℚ k} :
    φ ∈ compactSupportCochains (⋃₀ S) k ↔ ∃ U ∈ S, φ ∈ compactSupportCochains U k := by
  constructor
  · rintro ⟨K, hK, hKS, hφ⟩
    have : Nonempty S := hS.to_subtype
    rw [sUnion_eq_iUnion] at hKS
    obtain ⟨U, hKU⟩ := hK.elim_directed_cover (fun U : S => (U : Set M))
      (fun U => hopen U U.2) hKS hdir.directed_val
    exact ⟨U, U.2, K, hK, hKU, hφ⟩
  · rintro ⟨U, hU, hφ⟩
    exact compactSupportCochains_mono (subset_sUnion_of_mem hU) k hφ

/-- A cocycle with compact support in the union of a non-empty directed family of open sets has
compact support in one of them. -/
theorem mem_compactSupportCocycles_sUnion {S : Set (Set M)} (hS : S.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) S) (hopen : ∀ U ∈ S, IsOpen U) {k : ℕ}
    {φ : singularCochain M ℚ k} :
    φ ∈ compactSupportCocycles (⋃₀ S) k ↔ ∃ U ∈ S, φ ∈ compactSupportCocycles U k := by
  constructor
  · rintro ⟨hφ, hδ⟩
    obtain ⟨U, hU, hφU⟩ := (mem_compactSupportCochains_sUnion hS hdir hopen).1 hφ
    exact ⟨U, hU, hφU, hδ⟩
  · rintro ⟨U, hU, hφ⟩
    exact compactSupportCocycles_mono (subset_sUnion_of_mem hU) k hφ

end AlgebraicTopology

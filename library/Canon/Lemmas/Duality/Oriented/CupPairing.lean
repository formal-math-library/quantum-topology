/-
The pairing of cochains with compactly supported cocycles on an open subset of an oriented
manifold.
-/
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.Duality.OrientationSmall

/-!
# The cup pairing on an open subset of an oriented manifold

Let `M` be a Hausdorff manifold of dimension `n` with an orientation `O` on chains
(`AlgebraicTopology.IsOrientation`) and let `W` be an open subset of `M`.  For a rational cochain
`ψ` of degree `j` which is a cocycle on `W` and a rational cocycle `φ` of degree `q` with compact
support in `W`, where `j + q = n`, the number `⟨ψ ⌣ φ, z⟩` does not depend on the compact set
`K ⊆ W` off which `φ` vanishes nor on the fundamental chain `z` of `K`, for the orientation `O`,
carried by `W`.  This is the **cup pairing** `Oriented.cupPairing O W ψ φ`.  It is bilinear, it
vanishes when `ψ` is a coboundary on `W` or `φ` is the coboundary of a cochain with compact
support in `W`, and it is compatible with inclusions of open sets.

## Main definitions

* `AlgebraicTopology.Oriented.cupPairing O W ψ φ`: the cup pairing.
* `AlgebraicTopology.Oriented.IsPoincareDualityOn O W`: Poincaré duality on `W` in pairing form,
  on representatives.

## Main results

* `AlgebraicTopology.Oriented.cupPairing_eq`: the cup pairing is computed by any compact set and
  any fundamental chain.
* `AlgebraicTopology.Oriented.cupPairing_eq_zero_of_mem_coboundariesOn`,
  `AlgebraicTopology.Oriented.cupPairing_eq_zero_of_mem_compactSupportCoboundaries`: the pairing
  descends to cohomology.
* `AlgebraicTopology.Oriented.exists_linearMap_eq_cupPairing`: pairing with a cocycle on `W` is
  a linear functional.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

namespace Oriented

variable {M : Type} [TopologicalSpace M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- A cochain with compact support in an open subset `W` of a Hausdorff oriented manifold
vanishes off a compact subset of `W` which has a fundamental chain carried by `W`. -/
theorem exists_isOrientedFundamentalChain_of_mem_compactSupportCochains [T2Space M]
    (hO : IsOrientation O) {W : Set M} (hW : IsOpen W) {q : ℕ} {φ : singularCochain M ℚ q}
    (hφ : φ ∈ compactSupportCochains W q) :
    ∃ (K : Set M) (z : singularChain M n), IsCompact K ∧ K ⊆ W ∧ IsVanishingOn φ Kᶜ ∧
      z ∈ singularChainsIn M W n ∧ IsOrientedFundamentalChain O K z := by
  obtain ⟨K, hK, hKW, hφK⟩ := hφ
  obtain ⟨z, hz, hzK⟩ := exists_isOrientedFundamentalChain_mem hO hK hW hKW
  exact ⟨K, z, hK, hKW, hφK, hz, hzK⟩

/-- The value of `ψ ⌣ φ` on a fundamental chain carried by `W` of a compact set off which the
cocycle `φ` vanishes does not depend on the fundamental chain, if `ψ` is a cocycle on `W`. -/
theorem linearCombination_cup_eq_of_isOrientedFundamentalChain [T2Space M] (hO : IsOrientation O)
    {W K : Set M} (hW : IsOpen W) {j q : ℕ} (hjq : j + q = n) {ψ : singularCochain M ℚ j}
    (hψ : ψ ∈ cocyclesOn W j) {φ : singularCochain M ℚ q}
    (hφ : singularCoboundary ℚ M ℚ q φ = 0) (hK : IsCompact K) (hKW : K ⊆ W)
    (hφK : IsVanishingOn φ Kᶜ) {z z' : singularChain M n} (hz : z ∈ singularChainsIn M W n)
    (hzK : IsOrientedFundamentalChain O K z) (hz' : z' ∈ singularChainsIn M W n)
    (hzK' : IsOrientedFundamentalChain O K z') :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ) z =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ) z' := by
  obtain ⟨w, hw, u, hu, hwu⟩ := hzK.exists_boundary_eq_of_mem hO hK hW hKW hzK' hz hz'
  have h1 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ) u = 0 :=
    (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) j n ψ hφK).linearCombination_eq_zero
      (singularChainsIn_mono Set.inter_subset_right n hu)
  have h2 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ)
      (singularChainBoundary M (n + 1) w) = 0 := by
    have h := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
      (show n + 1 = j + q + 1 from Nat.le_antisymm (Nat.succ_le_succ hjq.ge)
          (Nat.succ_le_succ hjq.le)) ψ φ w
    rw [hφ, map_zero, linearCombination_zero_cochain, smul_zero, add_zero] at h
    rw [← (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) q (n + 1) φ
      (mem_cocyclesOn.1 hψ)).linearCombination_eq_zero hw, ← h]
    rfl
  rw [hwu, map_sub, map_sub, h1, sub_zero, sub_eq_zero] at h2
  exact h2

open Classical in
/-- The **cup pairing** on the subset `W` of an oriented manifold, of a cochain `ψ` of degree
`j` and a cochain `φ` of degree `q`: the value of `ψ ⌣ φ` on a fundamental chain carried by `W`
of a compact subset of `W` off which `φ` vanishes, and `0` if there is no such compact set and
chain.  It is meant for `j + q = n`, `W` open, `ψ` a cocycle on `W` and `φ` a cocycle with compact
support in `W`; the value then does not depend on the choices (`cupPairing_eq`). -/
def cupPairing (O : singularChain M n → M → Prop) (W : Set M) {j q : ℕ}
    (ψ : singularCochain M ℚ j) (φ : singularCochain M ℚ q) : ℚ :=
  if h : ∃ (K : Set M) (z : singularChain M n), IsCompact K ∧ K ⊆ W ∧ IsVanishingOn φ Kᶜ ∧
      z ∈ singularChainsIn M W n ∧ IsOrientedFundamentalChain O K z then
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ) h.choose_spec.choose
  else 0

/-- **The cup pairing is well defined.**  For a cocycle `ψ` on the open set `W` of degree `j`
and a cocycle `φ` of degree `q`, with `j + q = n`, which vanishes off the compact subset `K` of
`W`, the cup pairing is the value of `ψ ⌣ φ` on any fundamental chain of `K` carried by `W`. -/
theorem cupPairing_eq [T2Space M] (hO : IsOrientation O) {W K : Set M} (hW : IsOpen W)
    {j q : ℕ} (hjq : j + q = n) {ψ : singularCochain M ℚ j} (hψ : ψ ∈ cocyclesOn W j)
    {φ : singularCochain M ℚ q} (hφ : singularCoboundary ℚ M ℚ q φ = 0) (hK : IsCompact K)
    (hKW : K ⊆ W) (hφK : IsVanishingOn φ Kᶜ) {z : singularChain M n}
    (hz : z ∈ singularChainsIn M W n) (hzK : IsOrientedFundamentalChain O K z) :
    cupPairing O W ψ φ =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ) z := by
  have h : ∃ (K : Set M) (z : singularChain M n), IsCompact K ∧ K ⊆ W ∧ IsVanishingOn φ Kᶜ ∧
      z ∈ singularChainsIn M W n ∧ IsOrientedFundamentalChain O K z := ⟨K, z, hK, hKW, hφK, hz, hzK⟩
  rw [cupPairing, dif_pos h]
  obtain ⟨hK', hKW', hφK', hz', hzK'⟩ := h.choose_spec.choose_spec
  -- compare both with a fundamental chain of the union of the two compact sets
  obtain ⟨z'', hz'', hzK''⟩ :=
    exists_isOrientedFundamentalChain_mem hO (hK.union hK') hW (Set.union_subset hKW hKW')
  rw [linearCombination_cup_eq_of_isOrientedFundamentalChain hO hW hjq hψ hφ hK' hKW' hφK' hz'
      hzK' hz'' (hzK''.mono Set.subset_union_right),
    linearCombination_cup_eq_of_isOrientedFundamentalChain hO hW hjq hψ hφ hK hKW hφK hz hzK hz''
      (hzK''.mono Set.subset_union_left)]

section Lemmas

variable [T2Space M] (hO : IsOrientation O) {W : Set M} (hW : IsOpen W) {j q : ℕ}
  (hjq : j + q = n)

include hO hW

/-- Two cochains with compact support in `W` vanish off a common compact subset of `W`, which has
a fundamental chain carried by `W`. -/
theorem exists_isOrientedFundamentalChain_of_mem_compactSupportCochains₂ {q q' : ℕ}
    {φ : singularCochain M ℚ q} {φ' : singularCochain M ℚ q'}
    (hφ : φ ∈ compactSupportCochains W q) (hφ' : φ' ∈ compactSupportCochains W q') :
    ∃ (K : Set M) (z : singularChain M n), IsCompact K ∧ K ⊆ W ∧ IsVanishingOn φ Kᶜ ∧
      IsVanishingOn φ' Kᶜ ∧ z ∈ singularChainsIn M W n ∧ IsOrientedFundamentalChain O K z := by
  obtain ⟨K, hK, hKW, hφK⟩ := hφ
  obtain ⟨K', hK', hKW', hφK'⟩ := hφ'
  obtain ⟨z, hz, hzK⟩ :=
    exists_isOrientedFundamentalChain_mem hO (hK.union hK') hW (Set.union_subset hKW hKW')
  exact ⟨K ∪ K', z, hK.union hK', Set.union_subset hKW hKW',
    hφK.mono (Set.compl_subset_compl.2 Set.subset_union_left),
    hφK'.mono (Set.compl_subset_compl.2 Set.subset_union_right), hz, hzK⟩

include hjq

/-- The cup pairing is additive in the first variable. -/
theorem cupPairing_add_left {ψ ψ' : singularCochain M ℚ j} (hψ : ψ ∈ cocyclesOn W j)
    (hψ' : ψ' ∈ cocyclesOn W j) {φ : singularCochain M ℚ q}
    (hφ : φ ∈ compactSupportCocycles W q) :
    cupPairing O W (ψ + ψ') φ = cupPairing O W ψ φ + cupPairing O W ψ' φ := by
  obtain ⟨K, z, hK, hKW, hφK, hz, hzK⟩ :=
    exists_isOrientedFundamentalChain_of_mem_compactSupportCochains hO hW hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  rw [cupPairing_eq hO hW hjq (Submodule.add_mem _ hψ hψ') hδ hK hKW hφK hz hzK,
    cupPairing_eq hO hW hjq hψ hδ hK hKW hφK hz hzK,
    cupPairing_eq hO hW hjq hψ' hδ hK hKW hφK hz hzK, map_add, LinearMap.add_apply,
    linearCombination_add_cochain]

/-- The cup pairing is homogeneous in the first variable. -/
theorem cupPairing_smul_left (r : ℚ) {ψ : singularCochain M ℚ j} (hψ : ψ ∈ cocyclesOn W j)
    {φ : singularCochain M ℚ q} (hφ : φ ∈ compactSupportCocycles W q) :
    cupPairing O W (r • ψ) φ = r * cupPairing O W ψ φ := by
  obtain ⟨K, z, hK, hKW, hφK, hz, hzK⟩ :=
    exists_isOrientedFundamentalChain_of_mem_compactSupportCochains hO hW hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  rw [cupPairing_eq hO hW hjq (Submodule.smul_mem _ r hψ) hδ hK hKW hφK hz hzK,
    cupPairing_eq hO hW hjq hψ hδ hK hKW hφK hz hzK, map_smul, LinearMap.smul_apply,
    linearCombination_smul_cochain, smul_eq_mul]

/-- The cup pairing is compatible with subtraction in the first variable. -/
theorem cupPairing_sub_left {ψ ψ' : singularCochain M ℚ j} (hψ : ψ ∈ cocyclesOn W j)
    (hψ' : ψ' ∈ cocyclesOn W j) {φ : singularCochain M ℚ q}
    (hφ : φ ∈ compactSupportCocycles W q) :
    cupPairing O W (ψ - ψ') φ = cupPairing O W ψ φ - cupPairing O W ψ' φ := by
  have h := cupPairing_add_left hO hW hjq (Submodule.sub_mem _ hψ hψ') hψ' hφ
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The cup pairing is additive in the second variable. -/
theorem cupPairing_add_right {ψ : singularCochain M ℚ j} (hψ : ψ ∈ cocyclesOn W j)
    {φ φ' : singularCochain M ℚ q} (hφ : φ ∈ compactSupportCocycles W q)
    (hφ' : φ' ∈ compactSupportCocycles W q) :
    cupPairing O W ψ (φ + φ') = cupPairing O W ψ φ + cupPairing O W ψ φ' := by
  obtain ⟨K, z, hK, hKW, hφK, hφK', hz, hzK⟩ :=
    exists_isOrientedFundamentalChain_of_mem_compactSupportCochains₂ hO hW hφ.1 hφ'.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  have hδ' := (mem_compactSupportCocycles.1 hφ').2
  rw [cupPairing_eq hO hW hjq hψ (by rw [map_add, hδ, hδ', add_zero]) hK hKW (hφK.add hφK') hz
      hzK,
    cupPairing_eq hO hW hjq hψ hδ hK hKW hφK hz hzK,
    cupPairing_eq hO hW hjq hψ hδ' hK hKW hφK' hz hzK, map_add, linearCombination_add_cochain]

/-- The cup pairing is homogeneous in the second variable. -/
theorem cupPairing_smul_right (r : ℚ) {ψ : singularCochain M ℚ j} (hψ : ψ ∈ cocyclesOn W j)
    {φ : singularCochain M ℚ q} (hφ : φ ∈ compactSupportCocycles W q) :
    cupPairing O W ψ (r • φ) = r * cupPairing O W ψ φ := by
  obtain ⟨K, z, hK, hKW, hφK, hz, hzK⟩ :=
    exists_isOrientedFundamentalChain_of_mem_compactSupportCochains hO hW hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  rw [cupPairing_eq hO hW hjq hψ (by rw [map_smul, hδ, smul_zero]) hK hKW (hφK.smul r) hz hzK,
    cupPairing_eq hO hW hjq hψ hδ hK hKW hφK hz hzK, map_smul, linearCombination_smul_cochain,
    smul_eq_mul]

/-- **The cup pairing is a linear functional.**  For a cocycle `ψ` on `W`, there is a linear
functional on the cochains of the complementary degree whose value on every cocycle with compact
support in `W` is the cup pairing with `ψ`. -/
theorem exists_linearMap_eq_cupPairing {ψ : singularCochain M ℚ j} (hψ : ψ ∈ cocyclesOn W j) :
    ∃ F : singularCochain M ℚ q →ₗ[ℚ] ℚ,
      ∀ φ ∈ compactSupportCocycles W q, F φ = cupPairing O W ψ φ := by
  let f : compactSupportCocycles W q →ₗ[ℚ] ℚ :=
    { toFun := fun φ => cupPairing O W ψ (φ : singularCochain M ℚ q)
      map_add' := fun φ φ' => cupPairing_add_right hO hW hjq hψ φ.2 φ'.2
      map_smul' := fun r φ => cupPairing_smul_right hO hW hjq r hψ φ.2 }
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  exact ⟨F, fun φ hφ => congrArg (fun g => g ⟨φ, hφ⟩) hF⟩

/-- The cup pairing with a coboundary on `W` vanishes. -/
theorem cupPairing_eq_zero_of_mem_coboundariesOn {ψ : singularCochain M ℚ j}
    (hψ : ψ ∈ coboundariesOn W j) {φ : singularCochain M ℚ q}
    (hφ : φ ∈ compactSupportCocycles W q) : cupPairing O W ψ φ = 0 := by
  obtain ⟨K, z, hK, hKW, hφK, hz, hzK⟩ :=
    exists_isOrientedFundamentalChain_of_mem_compactSupportCochains hO hW hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  rw [cupPairing_eq hO hW hjq (coboundariesOn_le_cocyclesOn W j hψ) hδ hK hKW hφK hz hzK]
  cases j with
  | zero =>
    exact (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) q n φ
      (mem_coboundariesOn_zero.1 hψ)).linearCombination_eq_zero hz
  | succ i =>
    obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 hψ
    have h1 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) (i + 1) q n
        (ψ - singularCoboundary ℚ M ℚ i β) φ) z = 0 :=
      (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) q n φ hβ).linearCombination_eq_zero hz
    have h2 := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
      (show n = i + q + 1 by omega) β φ z
    rw [hδ, map_zero, linearCombination_zero_cochain, smul_zero, add_zero,
      (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) i (n - 1) β
        hφK).linearCombination_eq_zero hzK.1] at h2
    rw [map_sub, LinearMap.sub_apply, linearCombination_sub_cochain, ← h2, sub_zero] at h1
    exact h1

/-- The cup pairing with the coboundary of a cochain with compact support in `W` vanishes. -/
theorem cupPairing_eq_zero_of_mem_compactSupportCoboundaries {ψ : singularCochain M ℚ j}
    (hψ : ψ ∈ cocyclesOn W j) {φ : singularCochain M ℚ q}
    (hφ : φ ∈ compactSupportCoboundaries W q) : cupPairing O W ψ φ = 0 := by
  cases q with
  | zero =>
    rw [mem_compactSupportCoboundaries_zero.1 hφ]
    have h := cupPairing_smul_right hO hW hjq 0 hψ
      (Submodule.zero_mem (compactSupportCocycles W 0))
    rwa [zero_smul, zero_mul] at h
  | succ p =>
    obtain ⟨η, hη, rfl⟩ := mem_compactSupportCoboundaries_succ.1 hφ
    obtain ⟨K, z, hK, hKW, hηK, hz, hzK⟩ :=
      exists_isOrientedFundamentalChain_of_mem_compactSupportCochains hO hW hη
    rw [cupPairing_eq hO hW hjq hψ (singularCoboundary_singularCoboundary p η) hK hKW
      (hηK.singularCoboundary ℚ) hz hzK]
    have h2 := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
      (show n = j + p + 1 from hjq.symm) ψ η z
    rw [(IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) j (n - 1) ψ
        hηK).linearCombination_eq_zero hzK.1,
      (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) p n η
        (mem_cocyclesOn.1 hψ)).linearCombination_eq_zero hz, zero_add] at h2
    rcases neg_one_pow_eq_or ℤ j with h | h
    · rw [h, one_smul] at h2
      exact h2.symm
    · rw [h, neg_smul, one_smul, eq_comm, neg_eq_zero] at h2
      exact h2

omit hW in
/-- **The cup pairing is compatible with inclusions.**  For open sets `W' ⊆ W`, a cocycle `ψ`
on `W` and a cocycle `φ` with compact support in `W'`, the cup pairings on `W'` and on `W`
agree. -/
theorem cupPairing_eq_of_subset {W' : Set M} (hW' : IsOpen W') (hW : IsOpen W) (h : W' ⊆ W)
    {ψ : singularCochain M ℚ j} (hψ : ψ ∈ cocyclesOn W j) {φ : singularCochain M ℚ q}
    (hφ : φ ∈ compactSupportCocycles W' q) : cupPairing O W' ψ φ = cupPairing O W ψ φ := by
  obtain ⟨K, z, hK, hKW, hφK, hz, hzK⟩ :=
    exists_isOrientedFundamentalChain_of_mem_compactSupportCochains hO hW' hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  rw [cupPairing_eq hO hW' hjq (cocyclesOn_anti h j hψ) hδ hK hKW hφK hz hzK,
    cupPairing_eq hO hW hjq hψ hδ hK (hKW.trans h) hφK (singularChainsIn_mono h n hz) hzK]

end Lemmas

/-- **Poincaré duality on the open subset `W`, in pairing form**, for an oriented manifold:
the cup pairing identifies the cohomology of `W` in degree `j` with the dual of the cohomology
with compact support of `W` in degree `n - j`, and the cohomology with compact support vanishes
above the dimension.  On representatives:

* a cocycle on `W` whose cup pairing with every cocycle with compact support in `W` of the
  complementary degree vanishes is a coboundary on `W` (for a degree `j > n` there is no
  complementary degree, and every cocycle on `W` is a coboundary on `W`);
* for `j + q = n`, every linear functional on the `q`-cochains which vanishes on the coboundaries
  of the cochains with compact support in `W` is, on the cocycles with compact support in `W`,
  the cup pairing with a cocycle on `W`;
* in a degree above `n`, every cocycle with compact support in `W` is the coboundary of a
  cochain with compact support in `W`. -/
structure IsPoincareDualityOn (O : singularChain M n → M → Prop) (W : Set M) : Prop where
  /-- The cup pairing detects the coboundaries on `W`. -/
  mem_coboundariesOn : ∀ {j : ℕ} {ψ : singularCochain M ℚ j}, ψ ∈ cocyclesOn W j →
    (∀ q, j + q = n → ∀ φ ∈ compactSupportCocycles W q, cupPairing O W ψ φ = 0) →
    ψ ∈ coboundariesOn W j
  /-- Every functional on the cohomology with compact support is a cup pairing. -/
  exists_cupPairing_eq : ∀ {j q : ℕ}, j + q = n → ∀ l : singularCochain M ℚ q →ₗ[ℚ] ℚ,
    compactSupportCoboundaries W q ≤ LinearMap.ker l →
    ∃ ψ ∈ cocyclesOn W j, ∀ φ ∈ compactSupportCocycles W q, cupPairing O W ψ φ = l φ
  /-- The cohomology with compact support vanishes above the dimension. -/
  compactSupportCocycles_le : ∀ q, n < q →
    compactSupportCocycles W q ≤ compactSupportCoboundaries W q

end Oriented

end AlgebraicTopology

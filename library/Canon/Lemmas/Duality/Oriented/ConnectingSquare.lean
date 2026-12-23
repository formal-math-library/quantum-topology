/-
The connecting square of the Mayer–Vietoris sequences for the cup pairing of an oriented manifold.
-/
import Canon.Lemmas.Duality.ConnectingSquare
import Canon.Lemmas.Duality.Oriented.CupPairing

/-!
# The connecting square for the cup pairing of an oriented manifold

Let `U` and `V` be open subsets of a Hausdorff manifold with an orientation `O` on chains
(`AlgebraicTopology.IsOrientation`).  The connecting maps `H^i(U ∩ V) → H^(i+1)(U ∪ V)` and
`H_c^q(U ∪ V) → H_c^(q+1)(U ∩ V)` of the Mayer–Vietoris sequences of the cohomology and of the
cohomology with compact support are adjoint for the cup pairing `Oriented.cupPairing O`, up to
the sign `(-1) ^ (i + 1)` (Hatcher, Lemma 3.36, in the form of a pairing).  The identity on
chains is `AlgebraicTopology.linearCombination_cup_sub_eq`; here it is evaluated on a fundamental
chain for `O` cut into three pieces.

## Main results

* `AlgebraicTopology.Oriented.cupPairing_sub_eq`: the identity for the cup pairings of `U ∪ V`
  and of `U ∩ V`.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

namespace Oriented

variable {M : Type} [TopologicalSpace M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- **The connecting square for the cup pairing** (Hatcher, Lemma 3.36).  Let `U` and `V` be open
subsets of a Hausdorff oriented manifold.  Let `Ψ` be a cocycle on `U ∪ V` of degree `i + 1`
which agrees with `δ α` on `U` and with `δ β` on `V`, and let `μ`, `ν` be cochains of degree `q`
with compact support in `U` and in `V`, with the same coboundary, which has compact support in
`U ∩ V`; here `i + 1 + q = n`.  Then the cup pairing on `U ∪ V` of `Ψ` and `μ - ν` is
`(-1) ^ (i + 1)` times the cup pairing on `U ∩ V` of `α - β` and `δ μ`. -/
theorem cupPairing_sub_eq [T2Space M] (hO : IsOrientation O) {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) {i q : ℕ} (hn : i + 1 + q = n) {Ψ : singularCochain M ℚ (i + 1)}
    (hΨ : Ψ ∈ cocyclesOn (U ∪ V) (i + 1)) {α β : singularCochain M ℚ i}
    (hα : IsVanishingOn (Ψ - singularCoboundary ℚ M ℚ i α) U)
    (hβ : IsVanishingOn (Ψ - singularCoboundary ℚ M ℚ i β) V) {μ ν : singularCochain M ℚ q}
    (hμ : μ ∈ compactSupportCochains U q) (hν : ν ∈ compactSupportCochains V q)
    (hμν : singularCoboundary ℚ M ℚ q μ = singularCoboundary ℚ M ℚ q ν)
    (hδ : singularCoboundary ℚ M ℚ q μ ∈ compactSupportCochains (U ∩ V) (q + 1)) :
    cupPairing O (U ∪ V) Ψ (μ - ν) =
      (-1 : ℤ) ^ (i + 1) • cupPairing O (U ∩ V) (α - β) (singularCoboundary ℚ M ℚ q μ) := by
  obtain ⟨K₀, hK₀, hK₀U, hμK₀⟩ := hμ
  obtain ⟨L₀, hL₀, hL₀V, hνL₀⟩ := hν
  obtain ⟨C, hC, hCUV, hδC⟩ := hδ
  -- enlarge the supports so that their intersection contains the support of `δ μ`
  have hK : IsCompact (K₀ ∪ C) := hK₀.union hC
  have hL : IsCompact (L₀ ∪ C) := hL₀.union hC
  have hKU : K₀ ∪ C ⊆ U := Set.union_subset hK₀U (hCUV.trans Set.inter_subset_left)
  have hLV : L₀ ∪ C ⊆ V := Set.union_subset hL₀V (hCUV.trans Set.inter_subset_right)
  have hμK : IsVanishingOn μ (K₀ ∪ C)ᶜ :=
    hμK₀.mono (Set.compl_subset_compl.2 Set.subset_union_left)
  have hνL : IsVanishingOn ν (L₀ ∪ C)ᶜ :=
    hνL₀.mono (Set.compl_subset_compl.2 Set.subset_union_left)
  have hδKL : IsVanishingOn (singularCoboundary ℚ M ℚ q μ) ((K₀ ∪ C) ∩ (L₀ ∪ C))ᶜ :=
    hδC.mono (Set.compl_subset_compl.2
      (Set.subset_inter Set.subset_union_right Set.subset_union_right))
  obtain ⟨a, ha, b, hb, c, hc, habc, hab, hbc, hbKL⟩ :=
    exists_isOrientedFundamentalChain_add_add hO hK hL hU hV hKU hLV
  have hz : a + b + c ∈ singularChainsIn M (U ∪ V) n :=
    Submodule.add_mem _ (Submodule.add_mem _
      (singularChainsIn_mono (fun x hx => Or.inl hx.1) n ha)
      (singularChainsIn_mono (fun x hx => Or.inl hx.1) n hb))
      (singularChainsIn_mono (fun x hx => Or.inr hx.1) n hc)
  have hμνKL : IsVanishingOn (μ - ν) ((K₀ ∪ C) ∪ (L₀ ∪ C))ᶜ :=
    (hμK.mono (Set.compl_subset_compl.2 Set.subset_union_left)).sub
      (hνL.mono (Set.compl_subset_compl.2 Set.subset_union_right))
  rw [cupPairing_eq hO (hU.union hV) hn hΨ (by rw [map_sub, hμν, sub_self]) (hK.union hL)
      (Set.union_subset_union hKU hLV) hμνKL hz habc,
    cupPairing_eq hO (hU.inter hV) (show i + (q + 1) = n by omega)
      (sub_mem_cocyclesOn_inter hα hβ) (singularCoboundary_singularCoboundary q μ) (hK.inter hL)
      (Set.inter_subset_inter hKU hLV) hδKL hb hbKL]
  exact linearCombination_cup_sub_eq (show n = i + q + 1 by omega) hα hβ hμν hμK hνL ha hb hc
    hab.1 hbc.1

end Oriented

end AlgebraicTopology

/-
The connecting square of the Mayer–Vietoris sequences for the cup product, on chains.
-/
import Canon.Lemmas.Duality.CupPairing

/-!
# The connecting square for the cup product, on chains

Let `U` and `V` be subsets of a space.  The Mayer–Vietoris sequences of the cohomology and of the
cohomology with compact support of `U`, `V`, `U ∩ V` and `U ∪ V` have connecting maps
`H^i(U ∩ V) → H^(i+1)(U ∪ V)` and `H_c^q(U ∪ V) → H_c^(q+1)(U ∩ V)`.  They are adjoint for the
cup pairing of an oriented manifold, up to the sign `(-1) ^ (i + 1)` (Hatcher, Lemma 3.36, in the
form of a pairing; `AlgebraicTopology.Oriented.cupPairing_sub_eq`).  This file proves the
identity of values of cup products on chains behind it.

On representatives: let `Ψ` be a cochain of degree `i + 1` with `Ψ = δ α` on `U` and `Ψ = δ β` on
`V`, so that `α - β` is a cocycle on `U ∩ V` whose image under the connecting map is the class of
`Ψ`; let `μ` and `ν` be `q`-cochains with compact support in `U` and in `V` with the same
coboundary, so that `μ - ν` is a cocycle with compact support in `U ∪ V` whose image under the
connecting map is the class of `δ μ`.  Then
`⟨Ψ ⌣ (μ - ν), z⟩ = (-1) ^ (i + 1) ⟨(α - β) ⌣ δ μ, b⟩`
for a chain `z = a + b + c` cut into a chain `a` in `U` off the support of `ν`, a chain `b` in
`U ∩ V` and a chain `c` in `V` off the support of `μ`.

## Main results

* `AlgebraicTopology.linearCombination_cup_sub_eq`: the identity on chains.
* `AlgebraicTopology.sub_mem_cocyclesOn_inter`: `α - β` is a cocycle on `U ∩ V`.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace AlgebraicTopology

section Chains

variable {X : Type u} [TopologicalSpace X]

/-- One half of the connecting square.  Let `Ψ` agree with `δ α` on `U`, let `μ` vanish off `K`
and `δ μ` vanish off `L`, and let `a`, `b`, `c` be chains with `a` off `L`, `c` off `K`, `a + b`
in `U` and the boundary of `a + b` off `K`.  Then
`⟨Ψ ⌣ μ, a + b + c⟩ = - (-1) ^ i ⟨α ⌣ δ μ, b⟩`. -/
theorem linearCombination_cup_add_add_eq {U K L : Set X} {i q n : ℕ} (hn : n = i + q + 1)
    {Ψ : singularCochain X ℚ (i + 1)} {α : singularCochain X ℚ i}
    (hα : IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ i α) U) {μ : singularCochain X ℚ q}
    (hμK : IsVanishingOn μ Kᶜ) (hμL : IsVanishingOn (singularCoboundary ℚ X ℚ q μ) Lᶜ)
    {a b c : singularChain X n} (ha : a ∈ singularChainsIn X Lᶜ n)
    (hab : a + b ∈ singularChainsIn X U n) (hc : c ∈ singularChainsIn X Kᶜ n)
    (hdab : singularChainBoundary X n (a + b) ∈ singularChainsIn X Kᶜ (n - 1)) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) (i + 1) q n Ψ μ) (a + b + c) =
      -((-1 : ℤ) ^ i • Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℚ ℚ) i (q + 1) n α (singularCoboundary ℚ X ℚ q μ)) b) := by
  have h1 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) (i + 1) q n Ψ μ) c =
      0 :=
    (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) (i + 1) n Ψ
      hμK).linearCombination_eq_zero hc
  have h2 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) (i + 1) q n
      (Ψ - singularCoboundary ℚ X ℚ i α) μ) (a + b) = 0 :=
    (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) q n μ hα).linearCombination_eq_zero hab
  have h3 := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ) hn α μ (a + b)
  rw [(IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) i (n - 1) α
    hμK).linearCombination_eq_zero hdab] at h3
  have h4 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) i (q + 1) n α
      (singularCoboundary ℚ X ℚ q μ)) a = 0 :=
    (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) i n α
      hμL).linearCombination_eq_zero ha
  rw [map_sub, LinearMap.sub_apply, linearCombination_sub_cochain, sub_eq_zero] at h2
  have h5 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) i (q + 1) n α
      (singularCoboundary ℚ X ℚ q μ)) (a + b) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) i (q + 1) n α
        (singularCoboundary ℚ X ℚ q μ)) b := by
    rw [map_add, h4, zero_add]
  rw [h5] at h3
  rw [map_add _ (a + b) c, h1, add_zero, h2]
  exact eq_neg_of_add_eq_zero_left h3.symm

/-- **The connecting square on chains** (Hatcher, Lemma 3.36).  Let `Ψ` agree with `δ α` on `U`
and with `δ β` on `V`; let `μ` vanish off `K` and `ν` vanish off `L`, with `δ μ = δ ν`; let `a`
be a chain in `U ∖ L`, `b` a chain in `U ∩ V` and `c` a chain in `V ∖ K` such that the boundary
of `a + b` misses `K` and the boundary of `b + c` misses `L`.  Then
`⟨Ψ ⌣ (μ - ν), a + b + c⟩ = (-1) ^ (i + 1) ⟨(α - β) ⌣ δ μ, b⟩`. -/
theorem linearCombination_cup_sub_eq {U V K L : Set X} {i q n : ℕ} (hn : n = i + q + 1)
    {Ψ : singularCochain X ℚ (i + 1)} {α β : singularCochain X ℚ i}
    (hα : IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ i α) U)
    (hβ : IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ i β) V) {μ ν : singularCochain X ℚ q}
    (hμν : singularCoboundary ℚ X ℚ q μ = singularCoboundary ℚ X ℚ q ν)
    (hμK : IsVanishingOn μ Kᶜ) (hνL : IsVanishingOn ν Lᶜ) {a b c : singularChain X n}
    (ha : a ∈ singularChainsIn X (U \ L) n) (hb : b ∈ singularChainsIn X (U ∩ V) n)
    (hc : c ∈ singularChainsIn X (V \ K) n)
    (hab : singularChainBoundary X n (a + b) ∈ singularChainsIn X Kᶜ (n - 1))
    (hbc : singularChainBoundary X n (b + c) ∈ singularChainsIn X Lᶜ (n - 1)) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) (i + 1) q n Ψ (μ - ν))
        (a + b + c) =
      (-1 : ℤ) ^ (i + 1) • Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℚ ℚ) i (q + 1) n (α - β) (singularCoboundary ℚ X ℚ q μ))
        b := by
  have haL : a ∈ singularChainsIn X Lᶜ n :=
    singularChainsIn_mono (fun x hx => hx.2) n ha
  have hcK : c ∈ singularChainsIn X Kᶜ n :=
    singularChainsIn_mono (fun x hx => hx.2) n hc
  have haU : a ∈ singularChainsIn X U n := singularChainsIn_mono (fun x hx => hx.1) n ha
  have hcV : c ∈ singularChainsIn X V n := singularChainsIn_mono (fun x hx => hx.1) n hc
  have hbU : b ∈ singularChainsIn X U n := singularChainsIn_mono Set.inter_subset_left n hb
  have hbV : b ∈ singularChainsIn X V n := singularChainsIn_mono Set.inter_subset_right n hb
  have h1 := linearCombination_cup_add_add_eq hn hα hμK
    (by rw [hμν]; exact hνL.singularCoboundary ℚ) haL (Submodule.add_mem _ haU hbU) hcK hab
  have h2 := linearCombination_cup_add_add_eq hn hβ hνL
    (by rw [← hμν]; exact hμK.singularCoboundary ℚ) hcK (Submodule.add_mem _ hcV hbV) haL
    (by rwa [add_comm])
  rw [show c + b + a = a + b + c by abel, ← hμν] at h2
  rw [map_sub, linearCombination_sub_cochain, h1, h2, map_sub, LinearMap.sub_apply,
    linearCombination_sub_cochain, pow_succ, mul_neg_one, neg_smul, smul_sub]
  abel

/-- If a cochain `Ψ` agrees with `δ α` on `U` and with `δ β` on `V`, then `α - β` is a cocycle on
`U ∩ V`. -/
theorem sub_mem_cocyclesOn_inter {U V : Set X} {i : ℕ} {Ψ : singularCochain X ℚ (i + 1)}
    {α β : singularCochain X ℚ i} (hα : IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ i α) U)
    (hβ : IsVanishingOn (Ψ - singularCoboundary ℚ X ℚ i β) V) : α - β ∈ cocyclesOn (U ∩ V) i := by
  have h : singularCoboundary ℚ X ℚ i (α - β) =
      (Ψ - singularCoboundary ℚ X ℚ i β) - (Ψ - singularCoboundary ℚ X ℚ i α) := by
    rw [map_sub]
    abel
  rw [mem_cocyclesOn, h]
  exact (hβ.mono Set.inter_subset_right).sub (hα.mono Set.inter_subset_left)

end Chains

end AlgebraicTopology

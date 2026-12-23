/-
Cup products of real singular cochains evaluated on chains: corrections by coboundaries and
localisation at a point.
-/
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# Local computations with cup products of cochains on chains

Cochains are functions on the singular simplices of one space `Y`, chains are finite integer
combinations of simplices, and `Finsupp.linearCombination ℤ φ z` is the value of the cochain `φ`
on the chain `z`.  This file collects the cochain algebra by which a cup square
`⟨κ ∪ κ, ζ⟩` of a relative cocycle is computed from the values of two cocycles near one point.

## Main results

* `AlgebraicTopology.exists_isVanishingOn_sub_coboundary`: a real cochain which takes the value
  zero on the cycles carried by a subset `U` can be corrected by a coboundary to vanish on `U`
  (universal coefficients on `U`, then extension by zero).
* `AlgebraicTopology.linearCombination_cochainCup_sub_coboundary`: for a cocycle `θ` and
  `κ = θ - δη` vanishing on `C`, the value of `κ ∪ κ` on a chain `ζ` whose boundary is that of a
  chain `ξ` carried by `C` is the value of `θ ∪ θ` on the cycle `ζ - ξ`.
* `AlgebraicTopology.linearCombination_cochainCup_singularCochainMap_eq_zero`: cup products of
  cocycles pulled back from a space without homology in the degree of the product take the
  value zero on cycles.
* `AlgebraicTopology.linearCombination_cochainCup_eq_of_homologousRel`: if `a` vanishes on the
  open set `A`, `b` on the open set `B`, and `A ∪ B` contains all points but `p₀`, the values of
  `a ∪ b` and `b ∪ a` on a chain with boundary in `C(A) + C(B)` depend only on the class of the
  chain relative to the complement of `p₀`.
* `AlgebraicTopology.linearCombination_cochainCup_eq_neg_two_mul`: the assembled formula
  `⟨κ ∪ κ, ζ⟩ = -2 v` for `κ = b - a - δη`.
-/

open CategoryTheory Simplicial Opposite Module

universe u v w

noncomputable section

namespace AlgebraicTopology

variable {Y : Type u} [TopologicalSpace Y]

/-! ### Correcting a cochain by a coboundary -/

/-- **Correction by a coboundary, injective coefficients.**  Let `A` be an injective abelian
group.  A cochain `ρ` of degree `n + 1` which takes the value zero on every cycle carried by the
subset `U` differs by a coboundary from a cochain vanishing on `U`. -/
theorem exists_isVanishingOn_sub_coboundary_of_baer {A : Type v} [AddCommGroup A]
    (hA : Module.Baer ℤ A) (R : Type w) [CommRing R] [Module R A] {U : Set Y} {n : ℕ}
    {ρ : singularCochain Y A (n + 1)}
    (h : ∀ c ∈ singularChainsIn Y U (n + 1), singularChainBoundary Y (n + 1) c = 0 →
      Finsupp.linearCombination ℤ ρ c = 0) :
    ∃ χ : singularCochain Y A n, IsVanishingOn (ρ - singularCoboundary R Y A n χ) U := by
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le hA
    ((singularChainBoundary Y (n + 1)).comp (singularChainsIn Y U (n + 1)).subtype)
    ((Finsupp.linearCombination ℤ ρ).comp (singularChainsIn Y U (n + 1)).subtype)
    fun c hc => LinearMap.mem_ker.2 (h c.1 c.2 (LinearMap.mem_ker.1 hc))
  refine ⟨cochainOfLinearMap e, fun σ hσ => ?_⟩
  have h1 := LinearMap.congr_fun he
    ⟨Finsupp.single σ 1, single_mem_singularChainsIn_of_forall_mem σ hσ 1⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.linearCombination_single,
    one_smul] at h1
  rw [Pi.sub_apply, singularCoboundary_cochainOfLinearMap_apply, h1, sub_self]

/-- **Correction by a coboundary.**  A real cochain `ρ` of degree `n + 1` which takes the value
zero on every cycle carried by the subset `U` differs by a coboundary from a cochain vanishing
on `U`. -/
theorem exists_isVanishingOn_sub_coboundary {U : Set Y} {n : ℕ}
    {ρ : singularCochain Y ℝ (n + 1)}
    (h : ∀ c ∈ singularChainsIn Y U (n + 1), singularChainBoundary Y (n + 1) c = 0 →
      Finsupp.linearCombination ℤ ρ c = 0) :
    ∃ χ : singularCochain Y ℝ n, IsVanishingOn (ρ - singularCoboundary ℝ Y ℝ n χ) U :=
  exists_isVanishingOn_sub_coboundary_of_baer (Module.Baer.of_divisible ℝ) ℝ h

/-! ### Cup products on cycles -/

/-- The value on a cycle of the cup product of a coboundary with a cocycle is zero. -/
theorem linearCombination_cochainCupAux_coboundary_left_of_cycle {p q N : ℕ}
    (hN : N = p + q + 1) {z : singularChain Y N} (hz : singularChainBoundary Y N z = 0)
    (χ : singularCochain Y ℝ p) {ψ : singularCochain Y ℝ q}
    (hψ : singularCoboundary ℝ Y ℝ q ψ = 0) :
    Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) q N (singularCoboundary ℝ Y ℝ p χ) ψ) z = 0 :=
  Manifold.IntersectionForm.linearCombination_cochainCupAux_coboundary_left (S := ∅) hN
    (by rw [hz]; exact Submodule.zero_mem _) χ hψ fun _ hσ => (hσ (stdSimplex.vertex 0)).elim

/-- The value on a cycle of the cup product of a cocycle with a coboundary is zero. -/
theorem linearCombination_cochainCupAux_coboundary_right_of_cycle {p q N : ℕ}
    (hN : N = p + q + 1) {z : singularChain Y N} (hz : singularChainBoundary Y N z = 0)
    (χ : singularCochain Y ℝ q) {ψ : singularCochain Y ℝ p}
    (hψ : singularCoboundary ℝ Y ℝ p ψ = 0) :
    Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) p (q + 1) N ψ (singularCoboundary ℝ Y ℝ q χ)) z = 0 :=
  Manifold.IntersectionForm.linearCombination_cochainCupAux_coboundary_right (S := ∅) hN
    (by rw [hz]; exact Submodule.zero_mem _) χ hψ fun _ hσ => (hσ (stdSimplex.vertex 0)).elim

/-- **The cup square of a corrected cocycle on a capped chain**, in any degree.  Let `θ` be a
cocycle of degree `p + 1` and `η` a cochain such that `κ = θ - δη` vanishes on the subset `C`.
If the chain `ζ` of degree `2 p + 2` has the boundary of a chain `ξ` carried by `C`, the value
of `κ ∪ κ` on `ζ` is the value of `θ ∪ θ` on the cycle `ζ - ξ`. -/
theorem linearCombination_cochainCupAux_sub_coboundary {C : Set Y} {p N : ℕ}
    (hN : N = 2 * p + 2) {θ : singularCochain Y ℝ (p + 1)}
    (hθ : singularCoboundary ℝ Y ℝ (p + 1) θ = 0) (η : singularCochain Y ℝ p)
    (hκ : IsVanishingOn (θ - singularCoboundary ℝ Y ℝ p η) C)
    {ζ ξ : singularChain Y N} (hξ : ξ ∈ singularChainsIn Y C N)
    (hζ : singularChainBoundary Y N ζ = singularChainBoundary Y N ξ) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) (p + 1) N
        (θ - singularCoboundary ℝ Y ℝ p η) (θ - singularCoboundary ℝ Y ℝ p η)) ζ =
      Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) (p + 1) N θ θ) (ζ - ξ) := by
  have hκδ : singularCoboundary ℝ Y ℝ (p + 1) (θ - singularCoboundary ℝ Y ℝ p η) = 0 := by
    rw [map_sub, hθ, singularCoboundary_singularCoboundary, sub_zero]
  have hz : singularChainBoundary Y N (ζ - ξ) = 0 := by rw [map_sub, hζ, sub_self]
  have h1 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) (p + 1) N
      (θ - singularCoboundary ℝ Y ℝ p η) (θ - singularCoboundary ℝ Y ℝ p η)) ξ = 0 :=
    (hκ.cochainCupAux_left (LinearMap.mul ℝ ℝ) (p + 1) N _).linearCombination_eq_zero hξ
  have h2 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) (p + 1) N
      (θ - singularCoboundary ℝ Y ℝ p η) (singularCoboundary ℝ Y ℝ p η)) (ζ - ξ) = 0 :=
    linearCombination_cochainCupAux_coboundary_right_of_cycle (by omega) hz η hκδ
  have h3 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) (p + 1) N
      (singularCoboundary ℝ Y ℝ p η) θ) (ζ - ξ) = 0 :=
    linearCombination_cochainCupAux_coboundary_left_of_cycle (by omega) hz η hθ
  have e : cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) (p + 1) N
      (θ - singularCoboundary ℝ Y ℝ p η) (θ - singularCoboundary ℝ Y ℝ p η) =
      cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) (p + 1) N θ θ -
        cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) (p + 1) N (singularCoboundary ℝ Y ℝ p η) θ -
        cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) (p + 1) N
          (θ - singularCoboundary ℝ Y ℝ p η) (singularCoboundary ℝ Y ℝ p η) := by
    rw [← LinearMap.sub_apply, ← map_sub, ← map_sub]
  have h4 : ζ = ζ - ξ + ξ := by abel
  conv_lhs => rw [h4]
  rw [map_add, h1, add_zero, e, linearCombination_sub_cochain, linearCombination_sub_cochain,
    h2, h3, sub_zero, sub_zero]

/-- **The cup square of a corrected cocycle on a capped chain.**  Let `θ` be a cocycle of degree
two and `η` a cochain such that `κ = θ - δη` vanishes on the subset `C`.  If the `4`-chain `ζ`
has the boundary of a chain `ξ` carried by `C`, the value of `κ ∪ κ` on `ζ` is the value of
`θ ∪ θ` on the cycle `ζ - ξ`. -/
theorem linearCombination_cochainCup_sub_coboundary {C : Set Y}
    {θ : singularCochain Y ℝ 2} (hθ : singularCoboundary ℝ Y ℝ 2 θ = 0)
    (η : singularCochain Y ℝ 1)
    (hκ : IsVanishingOn (θ - singularCoboundary ℝ Y ℝ 1 η) C)
    {ζ ξ : singularChain Y 4} (hξ : ξ ∈ singularChainsIn Y C 4)
    (hζ : singularChainBoundary Y 4 ζ = singularChainBoundary Y 4 ξ) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (θ - singularCoboundary ℝ Y ℝ 1 η) (θ - singularCoboundary ℝ Y ℝ 1 η)) ζ =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 θ θ) (ζ - ξ) :=
  linearCombination_cochainCupAux_sub_coboundary (p := 1) (N := 4) rfl hθ η hκ hξ hζ

/-- **Products pulled back from a space without homology.**  Let `f : Y → S` be continuous and
let every cycle of `S` of degree `p + q` be a boundary.  The cup product of the pull-backs of a
`p`-cocycle and a `q`-cocycle of `S` takes the value zero on every cycle of `Y`. -/
theorem linearCombination_cochainCup_singularCochainMap_eq_zero_of_forall_boundary
    {S : Type u} [TopologicalSpace S] (f : C(Y, S)) {p q : ℕ}
    (hS : ∀ c : singularChain S (p + q), singularChainBoundary S (p + q) c = 0 →
      ∃ b : singularChain S (p + q + 1), singularChainBoundary S (p + q + 1) b = c)
    {ρ : singularCochain S ℝ p} {ρ' : singularCochain S ℝ q}
    (hρ : singularCoboundary ℝ S ℝ p ρ = 0) (hρ' : singularCoboundary ℝ S ℝ q ρ' = 0)
    {Z : singularChain Y (p + q)} (hZ : singularChainBoundary Y (p + q) Z = 0) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) p q
      (singularCochainMap ℝ ℝ p f ρ) (singularCochainMap ℝ ℝ q f ρ')) Z = 0 := by
  obtain ⟨b, hb⟩ := hS (singularChainPush (p + q) f Z) (by
    rw [singularChainBoundary_singularChainPush, hZ, map_zero])
  have hcoc : singularCoboundary ℝ S ℝ (p + q) (cochainCup (LinearMap.mul ℝ ℝ) p q ρ ρ') = 0 :=
    LinearMap.mem_ker.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ)
      (LinearMap.mem_ker.2 hρ) (LinearMap.mem_ker.2 hρ'))
  have h1 := linearCombination_singularChainPush (p + q) f
    (cochainCup (LinearMap.mul ℝ ℝ) p q ρ ρ') Z
  rw [← hb, Manifold.IntersectionForm.linearCombination_singularChainBoundary_real, hcoc,
    Finsupp.linearCombination_zero, LinearMap.zero_apply] at h1
  rw [← singularCochainMap_cochainCup]
  exact h1.symm

/-- **Squares die.**  Let `p : Y → S` be continuous and let every `4`-cycle of `S` be a boundary.
The cup product of the pull-backs of two `2`-cocycles of `S` takes the value zero on every
`4`-cycle of `Y`. -/
theorem linearCombination_cochainCup_singularCochainMap_eq_zero {S : Type u} [TopologicalSpace S]
    (p : C(Y, S))
    (hS : ∀ c : singularChain S 4, singularChainBoundary S 4 c = 0 →
      ∃ b : singularChain S 5, singularChainBoundary S 5 b = c)
    {ρ ρ' : singularCochain S ℝ 2} (hρ : singularCoboundary ℝ S ℝ 2 ρ = 0)
    (hρ' : singularCoboundary ℝ S ℝ 2 ρ' = 0)
    {Z : singularChain Y 4} (hZ : singularChainBoundary Y 4 Z = 0) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
      (singularCochainMap ℝ ℝ 2 p ρ) (singularCochainMap ℝ ℝ 2 p ρ')) Z = 0 :=
  linearCombination_cochainCup_singularCochainMap_eq_zero_of_forall_boundary p (p := 2) (q := 2)
    hS hρ hρ' hZ

/-! ### Localisation at a point -/

/-- **Local invariance by small simplices.**  A cocycle which vanishes on each of two open sets
`A` and `B` takes the same value on two chains which are homologous relative to `A ∪ B` and
whose boundaries are sums of a chain carried by `A` and a chain carried by `B`. -/
theorem linearCombination_eq_of_homologousRel_union {G : Type v} [AddCommGroup G]
    (R : Type w) [CommRing R] [Module R G] {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B) {n : ℕ}
    {φ : singularCochain Y G n} (hφ : singularCoboundary R Y G n φ = 0)
    (hφA : IsVanishingOn φ A) (hφB : IsVanishingOn φ B) {Z Z' : singularChain Y n}
    (hZ : singularChainBoundary Y n Z ∈
      singularChainsIn Y A (n - 1) ⊔ singularChainsIn Y B (n - 1))
    (hZ' : singularChainBoundary Y n Z' ∈
      singularChainsIn Y A (n - 1) ⊔ singularChainsIn Y B (n - 1))
    (h : HomologousRel (A ∪ B) Z Z') :
    Finsupp.linearCombination ℤ φ Z = Finsupp.linearCombination ℤ φ Z' := by
  obtain ⟨w, u, hu, hw⟩ := h
  have hdu : singularChainBoundary Y n u ∈
      singularChainsIn Y A (n - 1) ⊔ singularChainsIn Y B (n - 1) := by
    have h0 := congrArg (singularChainBoundary Y n) hw
    rw [singularChainBoundary_singularChainBoundary_succ, map_sub, map_sub, eq_comm,
      sub_eq_zero] at h0
    rw [← h0]
    exact Submodule.sub_mem _ hZ' hZ
  obtain ⟨e, -, cA, hcA, cB, hcB, he⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hA hB hu hdu
  have hbd : ∀ x : singularChain Y (n + 1),
      Finsupp.linearCombination ℤ φ (singularChainBoundary Y (n + 1) x) = 0 := fun x => by
    rw [← linearCombination_singularCoboundary_eq (R := R), hφ, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  have h1 := hbd w
  have h2 := hbd e
  rw [he, map_sub, map_sub, hφA.linearCombination_eq_zero hcA,
    hφB.linearCombination_eq_zero hcB, sub_zero, sub_zero] at h2
  rw [hw, map_sub, map_sub, h2, sub_zero, sub_eq_zero] at h1
  exact h1.symm

/-- **Local invariance of the cross terms.**  Let `a` and `b` be cocycles of degree two, `a`
vanishing on the open set `A` and `b` on the open set `B`, where `A ∪ B` contains every point
but `p₀`.  On the `4`-chains whose boundary is a sum of a chain carried by `A` and a chain
carried by `B`, the values of `a ∪ b` and of `b ∪ a` depend only on the class of the chain
relative to the complement of `p₀`. -/
theorem linearCombination_cochainCup_eq_of_homologousRel {A B : Set Y} (hA : IsOpen A)
    (hB : IsOpen B) {p₀ : Y} (hAB : {p₀}ᶜ ⊆ A ∪ B)
    {a b : singularCochain Y ℝ 2} (ha : singularCoboundary ℝ Y ℝ 2 a = 0)
    (hb : singularCoboundary ℝ Y ℝ 2 b = 0) (haA : IsVanishingOn a A) (hbB : IsVanishingOn b B)
    {Z Z' : singularChain Y 4}
    (hZ : singularChainBoundary Y 4 Z ∈ singularChainsIn Y A 3 ⊔ singularChainsIn Y B 3)
    (hZ' : singularChainBoundary Y 4 Z' ∈ singularChainsIn Y A 3 ⊔ singularChainsIn Y B 3)
    (h : HomologousRel {p₀}ᶜ Z Z') :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b) Z =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b) Z' ∧
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 b a) Z =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 b a) Z' := by
  have h' : HomologousRel (A ∪ B) Z Z' := by
    obtain ⟨w, u, hu, hw⟩ := h
    exact ⟨w, u, singularChainsIn_mono hAB 4 hu, hw⟩
  have hab : singularCoboundary ℝ Y ℝ (2 + 2) (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b) = 0 :=
    LinearMap.mem_ker.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ)
      (LinearMap.mem_ker.2 ha) (LinearMap.mem_ker.2 hb))
  have hba : singularCoboundary ℝ Y ℝ (2 + 2) (cochainCup (LinearMap.mul ℝ ℝ) 2 2 b a) = 0 :=
    LinearMap.mem_ker.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ)
      (LinearMap.mem_ker.2 hb) (LinearMap.mem_ker.2 ha))
  refine ⟨linearCombination_eq_of_homologousRel_union ℝ hA hB (n := 2 + 2) hab
    (haA.cochainCupAux_left (LinearMap.mul ℝ ℝ) 2 (2 + 2) b)
    (hbB.cochainCupAux_right (LinearMap.mul ℝ ℝ) 2 (2 + 2) a) hZ hZ' h', ?_⟩
  refine linearCombination_eq_of_homologousRel_union ℝ hB hA (n := 2 + 2) hba
    (hbB.cochainCupAux_left (LinearMap.mul ℝ ℝ) 2 (2 + 2) a)
    (haA.cochainCupAux_right (LinearMap.mul ℝ ℝ) 2 (2 + 2) b) ?_ ?_ ?_
  · rw [sup_comm]
    exact hZ
  · rw [sup_comm]
    exact hZ'
  · rw [Set.union_comm]
    exact h'

/-- **The cup square from the cross terms at one point.**  Let `a` and `b` be cocycles of degree
two, `a` vanishing on the open set `A` and `b` on the open set `B`, where `A ∪ B` contains every
point but `p₀`, and let `κ = b - a - δη` vanish on a subset `C` missing `p₀`.  Let the `4`-chain
`ζ` have the boundary of a chain `ξ` carried by `C`, let the squares `a ∪ a` and `b ∪ b` take
the value zero on the cycle `ζ - ξ`, and let `ζ` be homologous relative to the complement of
`p₀` to a chain `Z'` with boundary in `C(A) + C(B)` on which both cross terms `a ∪ b` and
`b ∪ a` take the value `v`.  Then `⟨κ ∪ κ, ζ⟩ = -2 v`. -/
theorem linearCombination_cochainCup_eq_neg_two_mul {A B C : Set Y} (hA : IsOpen A)
    (hB : IsOpen B) {p₀ : Y} (hAB : {p₀}ᶜ ⊆ A ∪ B) (hC : C ⊆ {p₀}ᶜ)
    {a b : singularCochain Y ℝ 2} (ha : singularCoboundary ℝ Y ℝ 2 a = 0)
    (hb : singularCoboundary ℝ Y ℝ 2 b = 0) (haA : IsVanishingOn a A) (hbB : IsVanishingOn b B)
    (η : singularCochain Y ℝ 1)
    (hκ : IsVanishingOn (b - a - singularCoboundary ℝ Y ℝ 1 η) C)
    {ζ ξ Z' : singularChain Y 4} (hξ : ξ ∈ singularChainsIn Y C 4)
    (hζ : singularChainBoundary Y 4 ζ = singularChainBoundary Y 4 ξ)
    (haa : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) (ζ - ξ) = 0)
    (hbb : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 b b) (ζ - ξ) = 0)
    (hZ' : singularChainBoundary Y 4 Z' ∈ singularChainsIn Y A 3 ⊔ singularChainsIn Y B 3)
    (h : HomologousRel {p₀}ᶜ ζ Z') {v : ℝ}
    (hab : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b) Z' = v)
    (hba : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 b a) Z' = v) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (b - a - singularCoboundary ℝ Y ℝ 1 η) (b - a - singularCoboundary ℝ Y ℝ 1 η)) ζ =
      -2 * v := by
  have hθ : singularCoboundary ℝ Y ℝ 2 (b - a) = 0 := by rw [map_sub, ha, hb, sub_zero]
  have hcyc : singularChainBoundary Y 4 (ζ - ξ) = 0 := by rw [map_sub, hζ, sub_self]
  have hrel : HomologousRel {p₀}ᶜ (ζ - ξ) Z' := by
    obtain ⟨w, u, hu, hw⟩ := h
    exact ⟨w, u + ξ, Submodule.add_mem _ hu (singularChainsIn_mono hC 4 hξ), by rw [hw]; abel⟩
  obtain ⟨h1, h2⟩ := linearCombination_cochainCup_eq_of_homologousRel hA hB hAB ha hb haA hbB
    (by rw [hcyc]; exact Submodule.zero_mem _) hZ' hrel
  rw [hab] at h1
  rw [hba] at h2
  have e : cochainCup (LinearMap.mul ℝ ℝ) 2 2 (b - a) (b - a) =
      cochainCup (LinearMap.mul ℝ ℝ) 2 2 b b - cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b -
        (cochainCup (LinearMap.mul ℝ ℝ) 2 2 b a - cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a) := by
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
  rw [linearCombination_cochainCup_sub_coboundary hθ η hκ hξ hζ, e,
    linearCombination_sub_cochain, linearCombination_sub_cochain, linearCombination_sub_cochain,
    haa, hbb, h1, h2]
  ring

end AlgebraicTopology

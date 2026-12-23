/-
Cocycles modulo two of a filling with supports over disjoint sets.
-/
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Disjoint cocycles of a filling

Let `W` be a space with a subspace `V`, and suppose that the cup squares of the relative cocycles
modulo two of degree two are relative coboundaries, as for a spin 4-manifold with boundary `V`.  If
two cohomologous cocycles `ω₁` and `ω₂` of `W` have disjoint supports and the restriction of `ω₁` to
`V` is a coboundary `δη`, then the product of `η` with the restriction of `ω₂` takes the value zero
on the cycle of `V` that bounds a relative cycle of `W`.

## Main results

* `AlgebraicTopology.ModTwo.exists_split`: relative cycles that are small for a closed set in an
  open one.
* `AlgebraicTopology.ModTwo.exists_cup_eq_zero`.
-/

open CategoryTheory Opposite Set Topology

noncomputable section

namespace AlgebraicTopology.ModTwo

variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W] {i : C(V, W)}

/-- A cochain of a subspace is the restriction of a cochain. -/
theorem exists_singularCochainMap_eq (hi : Function.Injective i) {k : ℕ}
    (η : singularCochain V (ZMod 2) k) :
    ∃ η', singularCochainMap (ZMod 2) (ZMod 2) k i η' = η :=
  ⟨Function.extend (singularSimplexMap k i) η 0,
    funext fun σ => (singularSimplexMap_injective k hi).extend_apply η 0 σ⟩

/-- A cochain that restricts to zero on an embedded space vanishes on its image. -/
theorem isVanishingOn_range (hi : IsEmbedding i) {k : ℕ} {φ : singularCochain W (ZMod 2) k}
    (h : singularCochainMap (ZMod 2) (ZMod 2) k i φ = 0) : IsVanishingOn φ (range i) := by
  intro σ hσ
  let τ : (TopCat.toSSet.obj (TopCat.of V)).obj (op (SimplexCategory.mk k)) := SingularSimplex.ofMap
    ⟨fun t => hi.toHomeomorph.symm ⟨SingularSimplex.toMap σ t, hσ t⟩,
      hi.toHomeomorph.symm.continuous.comp ((SingularSimplex.toMap σ).continuous.subtype_mk hσ)⟩
  have hτ : singularSimplexMap k i τ = σ := SingularSimplex.ext_toMap fun t => by
    rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]
    exact congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply ⟨_, hσ t⟩)
  rw [← hτ]
  exact congrFun h τ

/-- **Small relative cycles.**  A relative cycle is changed, together with its boundary, to a sum of
a chain in an open set and a chain off a closed subset of it. -/
theorem exists_split {n : ℕ} {w : singularChain W (n + 1)} {m : singularChain V n}
    (hw : singularChainBoundary W (n + 1) w = singularChainPush n i m)
    (hm : singularChainBoundary V n m = 0) {U C : Set W} (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) :
    ∃ m₁ ∈ singularChainsIn V (i ⁻¹' U) n, ∃ m₂ ∈ singularChainsIn V (i ⁻¹' C)ᶜ n,
      ∃ e : singularChain V (n + 1), singularChainBoundary V (n + 1) e = m - m₁ - m₂ ∧
        ∃ z₁ ∈ singularChainsIn W U (n + 1), ∃ z₂ ∈ singularChainsIn W Cᶜ (n + 1), ∃ e',
          singularChainBoundary W (n + 2) e' = w - singularChainPush (n + 1) i e - z₁ - z₂ := by
  have hcov : U ∪ Cᶜ = univ := eq_univ_of_forall fun x =>
    (em (x ∈ C)).imp (fun h => hCU h) id
  have huniv : ∀ {X : Type} [TopologicalSpace X] {k : ℕ} (c : singularChain X k),
      c ∈ singularChainsIn X univ k := fun c =>
    (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _
  obtain ⟨e, -, m₁, hm₁, m₂, hm₂, he⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    (hU.preimage i.continuous) (hC.isOpen_compl.preimage i.continuous) (c := m)
    (by rw [← preimage_union, hcov]; exact huniv _) (by rw [hm]; exact Submodule.zero_mem _)
  have hb : singularChainBoundary W (n + 1) (w - singularChainPush (n + 1) i e) =
      singularChainPush n i m₁ + singularChainPush n i m₂ := by
    rw [map_sub, hw, singularChainBoundary_singularChainPush]
    change singularChainPush n i m - singularChainPush n i (singularChainBoundary V (n + 1) e) = _
    rw [he, map_sub, map_sub]
    abel
  obtain ⟨e', -, z₁, hz₁, z₂, hz₂, he'⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    hU hC.isOpen_compl (c := w - singularChainPush (n + 1) i e) (by rw [hcov]; exact huniv _) (by
      rw [hb]
      exact Submodule.add_mem_sup (singularChainPush_mem_singularChainsIn n i (fun _ h => h) hm₁)
        (singularChainPush_mem_singularChainsIn n i (fun _ h => h) hm₂))
  exact ⟨m₁, hm₁, m₂, hm₂, e, he, z₁, hz₁, z₂, hz₂, e', he'⟩

/-- **Disjoint cocycles.**  If the relative cup squares are relative coboundaries, two cohomologous
cocycles with disjoint supports have restrictions which are not linked. -/
theorem exists_cup_eq_zero {B : Set W}
    (hsq : ∀ φ ∈ relativeCocycles (ZMod 2) W (ZMod 2) B 2,
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 φ φ ∈
        relativeCoboundaries (ZMod 2) W (ZMod 2) B 4)
    (hi : IsEmbedding i) (hir : range i = B) {w : singularChain W 4} {m : singularChain V 3}
    (hw : singularChainBoundary W 4 w = singularChainPush 3 i m)
    (hm : singularChainBoundary V 3 m = 0) {ω₁ ω₂ : singularCochain W (ZMod 2) 2}
    (h₁ : singularCoboundary (ZMod 2) W (ZMod 2) 2 ω₁ = 0)
    (h₂ : singularCoboundary (ZMod 2) W (ZMod 2) 2 ω₂ = 0) {θ : singularCochain W (ZMod 2) 1}
    (hθ : singularCoboundary (ZMod 2) W (ZMod 2) 1 θ = ω₁ - ω₂) {U C : Set W} (hU : IsOpen U)
    (hC : IsClosed C) (hCU : C ⊆ U) (hω₁ : IsVanishingOn ω₁ U) (hω₂ : IsVanishingOn ω₂ Cᶜ)
    {η : singularCochain V (ZMod 2) 1} (hη : singularCoboundary (ZMod 2) V (ZMod 2) 1 η =
      singularCochainMap (ZMod 2) (ZMod 2) 2 i ω₁) :
    ∃ m₁ ∈ singularChainsIn V (i ⁻¹' U) 3, ∃ m₂ ∈ singularChainsIn V (i ⁻¹' C)ᶜ 3,
      ∃ e, singularChainBoundary V 4 e = m - m₁ - m₂ ∧ Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) 1 2 3 η
          (singularCochainMap (ZMod 2) (ZMod 2) 2 i ω₂)) m₁ = 0 := by
  obtain ⟨m₁, hm₁, m₂, hm₂, e, he, z₁, hz₁, z₂, hz₂, e', he'⟩ := exists_split hw hm hU hC hCU
  refine ⟨m₁, hm₁, m₂, hm₂, e, he, ?_⟩
  set μ := LinearMap.mul (ZMod 2) (ZMod 2)
  have hz : singularChainBoundary W 4 (z₁ + z₂) = singularChainPush 3 i (m₁ + m₂) := by
    have h := singularChainBoundary_singularChainBoundary_succ 4 e'
    rw [he', map_sub, map_sub, map_sub, hw, singularChainBoundary_singularChainPush] at h
    change singularChainPush 3 i m - singularChainPush 3 i (singularChainBoundary V 4 e) - _ - _ = 0
      at h
    rw [he, ← map_sub, show m - (m - m₁ - m₂) = m₁ + m₂ by abel, sub_sub, sub_eq_zero] at h
    rw [map_add, ← h]
  obtain ⟨η', hη'⟩ := exists_singularCochainMap_eq (W := W) hi.injective η
  set ω := ω₁ - singularCoboundary (ZMod 2) W (ZMod 2) 1 η' with hω
  have hωB : IsVanishingOn ω B := hir ▸ isVanishingOn_range hi (by
    rw [hω, map_sub, singularCochainMap_singularCoboundary, hη', hη, sub_self])
  have hωd : singularCoboundary (ZMod 2) W (ZMod 2) 2 ω = 0 := by
    rw [hω, map_sub, h₁, singularCoboundary_sq_apply, sub_zero]
  obtain ⟨ρ, hρ, hρω⟩ := mem_relativeCoboundaries_succ_iff.1
    (hsq ω ⟨mem_relativeCochains_iff_forall.2 hωB, hωd⟩)
  have hzB : singularChainBoundary W 4 (z₁ + z₂) ∈ singularChainsIn W B 3 := by
    rw [hz]
    exact singularChainPush_mem_singularChainsIn_of_forall _ _ (fun v => hir ▸ mem_range_self v) _
  -- the square of the relative cocycle
  have h0 : Finsupp.linearCombination ℤ (cochainCupAux μ 2 2 4 ω ω) (z₁ + z₂) = 0 := by
    refine (congrArg (fun φ => Finsupp.linearCombination ℤ φ (z₁ + z₂)) hρω.symm).trans ?_
    rw [linearCombination_singularCoboundary_eq (R := ZMod 2)]
    exact linearCombination_eq_zero_of_mem_relativeCochains hρ hzB
  -- the product with a coboundary
  have h3 := linearCombination_cochainCupAux_boundary (R := ZMod 2) μ (show 4 = 2 + 1 + 1 from rfl)
    ω (η' - θ) (z₁ + z₂)
  rw [(hωB.cochainCupAux_left μ 1 3 _).linearCombination_eq_zero hzB, hωd, map_zero,
    LinearMap.zero_apply, linearCombination_zero_cochain, zero_add, neg_one_sq, one_smul] at h3
  have h4 : Finsupp.linearCombination ℤ (cochainCupAux μ 2 2 4 ω ω₂) (z₁ + z₂) = 0 := by
    rw [show ω₂ = ω + singularCoboundary (ZMod 2) W (ZMod 2) 1 (η' - θ) by
      rw [map_sub, hθ, hω]; abel, map_add (cochainCupAux μ 2 2 4 ω),
      linearCombination_add_cochain, h0, ← h3, zero_add]
  -- the product of the disjoint cocycles
  have h5 : Finsupp.linearCombination ℤ (cochainCupAux μ 2 2 4 ω₁ ω₂) (z₁ + z₂) = 0 := by
    rw [map_add, (hω₁.cochainCupAux_left μ 2 4 ω₂).linearCombination_eq_zero hz₁,
      (hω₂.cochainCupAux_right μ 2 4 ω₁).linearCombination_eq_zero hz₂, zero_add]
  have h6 := linearCombination_cochainCupAux_boundary (R := ZMod 2) μ (show 4 = 1 + 2 + 1 from rfl)
    η' ω₂ (z₁ + z₂)
  rw [h₂, map_zero, linearCombination_zero_cochain, smul_zero, add_zero, hz,
    show singularCoboundary (ZMod 2) W (ZMod 2) 1 η' = ω₁ - ω by rw [hω, sub_sub_cancel], map_sub,
    LinearMap.sub_apply, linearCombination_sub_cochain, h5, h4, sub_zero,
    ← linearCombination_singularCochainMap_eq (R := ZMod 2), singularCochainMap_cochainCupAux, hη',
    map_add] at h6
  rw [← h6, IsVanishingOn.linearCombination_eq_zero
    (φ := cochainCupAux μ 1 2 3 η (singularCochainMap (ZMod 2) (ZMod 2) 2 i ω₂))
    ((hω₂.singularCochainMap (ZMod 2) i).cochainCupAux_right μ 1 3 η) hm₂, add_zero]

end AlgebraicTopology.ModTwo

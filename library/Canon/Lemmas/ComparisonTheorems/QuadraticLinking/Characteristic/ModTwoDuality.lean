/-
A cocycle modulo two of a closed 4-manifold without products is a coboundary.
-/
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.ClosedDuality
import Canon.Lemmas.Duality.RelativeRationalClasses

/-!
# Duality modulo two on a closed 4-manifold

On a closed oriented 4-manifold the cup product of cocycles modulo two of degree two is a perfect
pairing: a cocycle whose product with every cocycle vanishes on the fundamental cycle is a
coboundary.  This follows from integral duality.  An integral lift of the cocycle has a cap product
with the fundamental cycle that is a boundary modulo two, and corrections by even cochains make the
lift a cocycle and its cap product a boundary.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_boundary_eq_sub_two_smul`: a chain on which the cocycles
  modulo two vanish is a boundary modulo two.
* `ComparisonTheorems.QuadraticLinking.mem_singularCoboundaries_of_forall_cochainCup_eq_zero`: duality.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

/-- A chain on which every cocycle modulo two vanishes is the sum of a boundary and of twice a
chain. -/
theorem exists_boundary_eq_sub_two_smul {X : Type} [TopologicalSpace X] {k : ℕ}
    {x : singularChain X k}
    (h : ∀ φ ∈ singularCocyclesB ℤ X (ZMod 2) k, Finsupp.linearCombination ℤ φ x = 0) :
    ∃ (f : singularChain X (k + 1)) (e : singularChain X k),
      singularChainBoundary X (k + 1) f = x - (2 : ℤ) • e := by
  let S : Submodule ℤ (singularChain X k) :=
    LinearMap.range (singularChainBoundary X (k + 1)) ⊔
      LinearMap.range (LinearMap.lsmul ℤ (singularChain X k) 2)
  have h2 : ∀ y : singularChain X k ⧸ S, 2 • y = 0 := fun y => by
    obtain ⟨c, rfl⟩ := S.mkQ_surjective y
    rw [← map_nsmul]
    refine (Submodule.Quotient.mk_eq_zero S).2 (Submodule.mem_sup_right ⟨c, ?_⟩)
    exact ofNat_smul_eq_nsmul ℤ 2 c
  let := AddCommGroup.zmodModule h2
  have hx : S.mkQ x = 0 := (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).1 fun l => by
    have e := h (cochainOfLinearMap (l.toAddMonoidHom.toIntLinearMap ∘ₗ S.mkQ))
      (mem_singularCocycles_iff.2 (funext fun τ => by
        rw [singularCoboundary_cochainOfLinearMap_apply]
        refine (congrArg l ((Submodule.Quotient.mk_eq_zero S).2 ?_)).trans (map_zero l)
        exact Submodule.mem_sup_left ⟨_, rfl⟩))
    rwa [linearCombination_cochainOfLinearMap] at e
  obtain ⟨_, ⟨f, rfl⟩, _, ⟨e, rfl⟩, h⟩ :=
    Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero S).1 hx)
  exact ⟨f, e, eq_sub_of_add_eq h⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 4) M}

/-- **Duality modulo two**: a cocycle modulo two of degree two of a closed oriented 4-manifold whose
product with every such cocycle vanishes on the fundamental cycle is a coboundary. -/
theorem mem_singularCoboundaries_of_forall_cochainCup_eq_zero {μ : singularChain M (2 + 2)}
    (hμ : Manifold.IsFundamentalCycle o μ) {a : singularCochain M (ZMod 2) 2}
    (ha : a ∈ singularCocyclesB ℤ M (ZMod 2) 2)
    (h : ∀ φ ∈ singularCocyclesB ℤ M (ZMod 2) 2, Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℤ (ZMod 2)) 2 2 φ a) μ = 0) :
    a ∈ singularCoboundariesB ℤ M (ZMod 2) 2 := by
  -- an integral lift and half of its coboundary
  let A : singularCochain M ℤ 2 := fun σ => (a σ).val
  have hA : ∀ σ, ((A σ : ℤ) : ZMod 2) = a σ := fun σ => by simp [A]
  have hAa : (Int.castAddHom (ZMod 2) ∘ A : singularCochain M (ZMod 2) 2) = a := funext hA
  have hev : ∀ τ, (2 : ℤ) ∣ singularCoboundary ℤ M ℤ 2 A τ := fun τ => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    have e := congrFun (singularCoboundary_comp_addMonoidHom_ringChange ℤ ℤ
      (Int.castAddHom (ZMod 2)) A) τ
    rw [hAa, mem_singularCocycles_iff.1 ha] at e
    exact e.symm
  let β : singularCochain M ℤ 3 := fun τ => singularCoboundary ℤ M ℤ 2 A τ / 2
  have hβ : singularCoboundary ℤ M ℤ 2 A = (2 : ℤ) • β :=
    funext fun τ => (Int.mul_ediv_cancel' (hev τ)).symm
  have hβ0 : singularCoboundary ℤ M ℤ 3 β = 0 := by
    have e := singularCoboundary_singularCoboundary (R := ℤ) (X := M) 2 A
    rw [hβ, map_smul] at e
    exact (smul_eq_zero.1 e).resolve_left two_ne_zero
  -- its cap product with the fundamental cycle
  obtain ⟨f, e, hf⟩ := exists_boundary_eq_sub_two_smul (x := capChain 2 2 4 A μ) fun φ hφ => by
    rw [linearCombination_capChain, ← h φ hφ]
    congr 2
    funext σ
    rw [cochainCup_apply, zsmul_eq_mul, hA, mul_comm]
    rfl
  have hμ0 : singularChainBoundary M 4 μ = 0 := hμ.boundary_eq_zero
  have he : singularChainBoundary M 2 e = capChain 1 3 4 β μ := by
    have h1 := singularChainBoundary_singularChainBoundary 1 f
    change singularChainBoundary M 2 (singularChainBoundary M 3 f) = 0 at h1
    rw [hf, map_sub, singularChainBoundary_capChain 1 2 4 rfl, hμ0, map_zero, hβ,
      capChain_zsmul_left, map_smul, zero_add, smul_comm, ← smul_sub] at h1
    have h2 := (smul_eq_zero.1 h1).resolve_left two_ne_zero
    norm_num at h2
    exact (sub_eq_zero.1 h2).symm
  obtain ⟨γ, hγ⟩ := exists_singularCoboundary_eq hμ (p := 1) (q := 2) rfl hβ0 he
  obtain ⟨ζ, hζ, g, hg⟩ := exists_cocycle_capChain_sub_eq hμ (p := 2) (q := 2) rfl
    (z := e - capChain 2 2 4 γ μ) (by
      rw [map_sub, he, singularChainBoundary_capChain 1 2 4 rfl, hγ, hμ0, map_zero]
      norm_num)
  obtain ⟨α, hα⟩ := exists_singularCoboundary_eq hμ (p := 2) (q := 1) rfl
    (β := A - (2 : ℤ) • (γ + ζ)) (by
      rw [map_sub, map_smul, map_add, hβ, hγ, hζ, add_zero, sub_self])
    (f := f - (2 : ℤ) • g) (by
      rw [map_sub, map_smul, hg, capChain_sub_left, capChain_zsmul_left, capChain_add_left, hf]
      module)
  refine mem_singularCoboundaries_succ_iff.2 ⟨Int.castAddHom (ZMod 2) ∘ α, ?_⟩
  rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ ℤ, hα]
  refine funext fun σ => ?_
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp [hA, h2]

end ComparisonTheorems.QuadraticLinking

end

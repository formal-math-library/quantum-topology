/-
Fibring of the product of a circle and a sphere.
-/
import Canon.Lemmas.CircleFibration.PowerBundle
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Surface.TorusType

/-!
# Epimorphisms of the product of a circle and a sphere fibre

* `Manifold3.fibersOverCircle_of_homeomorph_circle_prod_sphere`: on a space homeomorphic to
  `S¹ × S²` every epimorphism onto the integers fibres.
-/

open Bundle Set Metric

namespace Manifold3

/-- On a space homeomorphic to `S¹ × S²` every epimorphism onto the integers fibres. -/
theorem fibersOverCircle_of_homeomorph_circle_prod_sphere {N : Type*} [TopologicalSpace N]
    (e : N ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {x₀ : N}
    {ψ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hψ : Function.Surjective ψ) :
    FibersOverCircle ψ := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  let f : C(N, Circle) :=
    ContinuousMap.fst.comp (e : C(N, Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  let E := FundamentalGroup.homeoCircleProdEquiv e x₀
  have hE : ∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = E γ := fun γ => by
    rw [FundamentalGroup.map_comp_apply]
    exact (Circle.ofAdd_round_monodromy_exp _ _)
  have hbase : FibersOverCircle E.toMonoidHom := by
    obtain ⟨t, ht⟩ := Trivialization.exists_of_homeomorph (proj := (f : N → Circle)) e fun _ => rfl
    have htb : ∀ b, b ∈ t.baseSet := fun b => ht ▸ mem_univ b
    refine ⟨f, fun b => ?_, fun b => ?_, hE⟩
    · obtain ⟨t', ht'⟩ := t.exists_preimage_singleton (htb b)
      exact ⟨t', ht' ▸ htb b⟩
    · exact ⟨1, fun _ => univ, fun _ => isOpen_univ, fun i j h => absurd (Subsingleton.elim i j) h,
        iUnion_const _, fun _ => ⟨0, 0, Surface.isOfType_of_homeomorph_standard
          (((Homeomorph.Set.univ _).trans (t.preimageSingletonHomeomorph (htb b))).trans
            (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))⟩⟩
  have hm : ψ = E.toMonoidHom ^ (ψ (E.symm (Multiplicative.ofAdd 1))).toAdd := by
    refine MonoidHom.ext fun γ => Multiplicative.toAdd.injective ?_
    conv_lhs => rw [← E.symm_apply_apply γ, ← ofAdd_toAdd (E γ), ← mul_one (E γ).toAdd,
      ← smul_eq_mul, ofAdd_zsmul, map_zpow, map_zpow]
    simp [mul_comm]
  have hne : (ψ (E.symm (Multiplicative.ofAdd 1))).toAdd ≠ 0 := fun h => by
    obtain ⟨g, hg⟩ := hψ (Multiplicative.ofAdd 1)
    rw [hm, h, zpow_zero, MonoidHom.one_apply] at hg
    simpa using congrArg Multiplicative.toAdd hg
  rw [hm]
  exact hbase.zpow hne

end Manifold3

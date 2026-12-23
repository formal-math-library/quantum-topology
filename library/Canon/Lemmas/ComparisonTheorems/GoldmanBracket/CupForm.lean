/-
The cup product on the first cohomology of the fundamental group of a closed surface.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Duality

/-!
# The cup product for Mathlib's fundamental group

The product of Mathlib's fundamental group runs through the second loop first, and the fundamental
class of a closed surface is represented in the opposite group.  The form of the opposite group is
carried along inversion.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_cupForm_inv`: the form on the first cohomology.
-/

open Goldman groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V]

/-- The first cohomology of a group and of its opposite agree through inversion. -/
theorem exists_H1_equiv_mulOpposite {π : Type} [Group π] (σ : Representation k π V) :
    let σ' : Representation k πᵐᵒᵖ V := σ.comp (MulEquiv.inv' π).symm.toMonoidHom
    ∃ ι : H1 (Rep.of σ) ≃ₗ[k] H1 (Rep.of σ'),
      ∀ u : cocycles₁ (Rep.of σ), ∃ u' : cocycles₁ (Rep.of σ'), (∀ a, u' a = u a.unop⁻¹) ∧
        ι (H1π _ u) = H1π _ u' := by
  intro σ'
  let T : cocycles₁ (Rep.of σ) →ₗ[k] cocycles₁ (Rep.of σ') :=
    { toFun := fun u => ⟨fun a => u a.unop⁻¹, (mem_cocycles₁_iff (A := Rep.of σ') _).2 fun a b => by
        have h := (mem_cocycles₁_iff (A := Rep.of σ) u).1 u.2 a.unop⁻¹ b.unop⁻¹
        rw [← mul_inv_rev, ← MulOpposite.unop_mul] at h
        exact h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q : cocycles₁ (Rep.of σ) →ₗ[k] H1 (Rep.of σ) := (H1π (Rep.of σ)).hom
  let q' : cocycles₁ (Rep.of σ) →ₗ[k] H1 (Rep.of σ') := (H1π (Rep.of σ')).hom ∘ₗ T
  have hq : Function.Surjective q := (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hT : Function.Surjective T := fun v =>
    ⟨⟨fun a => v (.op a⁻¹), (mem_cocycles₁_iff (A := Rep.of σ) _).2 fun a b => by
      have h := (mem_cocycles₁_iff (A := Rep.of σ') v).1 v.2 (.op a⁻¹) (.op b⁻¹)
      rw [← MulOpposite.op_mul, ← mul_inv_rev] at h
      refine h.trans ?_
      show σ (a⁻¹)⁻¹ (v (.op b⁻¹)) + v (.op a⁻¹) = σ a (v (.op b⁻¹)) + v (.op a⁻¹)
      rw [inv_inv]⟩, Subtype.ext (funext fun a => by
        show v (.op a.unop⁻¹⁻¹) = v a
        rw [inv_inv, MulOpposite.op_unop])⟩
  have hq' : Function.Surjective q' :=
    ((ModuleCat.epi_iff_surjective (H1π (Rep.of σ'))).1 inferInstance).comp hT
  have hker : LinearMap.ker q = LinearMap.ker q' := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    refine (H1π_eq_zero_iff_exists u).trans (Iff.trans ?_ (H1π_eq_zero_iff_exists (T u)).symm)
    refine exists_congr fun X => ⟨fun h a => h _, fun h a => ?_⟩
    have h1 : u a⁻¹⁻¹ = σ a⁻¹⁻¹ X - X := h (.op a⁻¹)
    rwa [inv_inv] at h1
  refine ⟨(q.quotKerEquivOfSurjective hq).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    q'.quotKerEquivOfSurjective hq', fun u => ⟨T u, fun a => rfl, ?_⟩⟩
  have h1 : (q.quotKerEquivOfSurjective hq).symm (q u) = Submodule.Quotient.mk u := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  show q'.quotKerEquivOfSurjective hq' (Submodule.quotEquivOfEq _ _ hker
    ((q.quotKerEquivOfSurjective hq).symm (q u))) = q' u
  rw [h1]
  rfl

/-- **The cup product on the first cohomology.**  The statement of `exists_cupForm` for a
representation of Mathlib's fundamental group, carried along inversion. -/
theorem exists_cupForm_inv [CharZero k] [FiniteDimensional k V] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (σ : Representation k (FundamentalGroup S x) V) {B : LinearMap.BilinForm k V}
    (hB : ∀ γ X Y, B (σ γ X) (σ γ Y) = B X Y) (hs : ∀ X Y, B X Y = B Y X) (hn : B.Nondegenerate) :
    FiniteDimensional k (H1 (Rep.of σ)) ∧
    ∃ Ω : LinearMap.BilinForm k (H1 (Rep.of σ)), Ω.IsAlt ∧ Ω.Nondegenerate ∧
      ∀ z, IsFundamentalGroupCycle o x z → ∀ u v : cocycles₁ (Rep.of σ),
        Ω (H1π _ u) (H1π _ v) =
          z.sum fun ab n => n • B (u ab.1.unop⁻¹) (σ ab.1.unop⁻¹ (v ab.2.unop⁻¹)) := by
  let σ' : Representation k (FundamentalGroup S x)ᵐᵒᵖ V :=
    σ.comp (MulEquiv.inv' (FundamentalGroup S x)).symm.toMonoidHom
  obtain ⟨ι, hι⟩ := exists_H1_equiv_mulOpposite σ
  obtain ⟨hfin, Ω, halt, hnd, hΩ⟩ := exists_cupForm o σ' (B := B) hS hg (fun γ => hB _) hs hn
  refine ⟨Module.Finite.equiv ι.symm, Ω.compl₁₂ ι.toLinearMap ι.toLinearMap, fun a => halt _,
    ⟨fun a ha => ι.map_eq_zero_iff.1 (hnd.1 _ fun b => ?_),
      fun b hb => ι.map_eq_zero_iff.1 (hnd.2 _ fun a => ?_)⟩, fun z hz u v => ?_⟩
  · rw [← ι.apply_symm_apply b]
    exact ha _
  · rw [← ι.apply_symm_apply a]
    exact hb _
  · obtain ⟨u', hu', hu⟩ := hι u
    obtain ⟨v', hv', hv⟩ := hι v
    show Ω (ι (H1π _ u)) (ι (H1π _ v)) = _
    rw [hu, hv, hΩ z hz, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun ab _ => ?_
    rw [hu', hv']
    rfl

end ComparisonTheorems.GoldmanBracket

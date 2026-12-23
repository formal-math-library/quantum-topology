import Canon.Geometry.Manifold.ChernSimons.Form
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Topology.ContinuousMap.Bounded.Normed


open Bundle MulOpposite
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

namespace ChernSimonsFormInfiniteDimUnits

@[instance_reducible]
def prodRightAction (G X : Type*) [Group G] : MulAction Gᵐᵒᵖ (X × G) where
  smul g q := (q.1, q.2 * g.unop)
  one_smul q := Prod.ext rfl (mul_one q.2)
  mul_smul g h q := Prod.ext rfl (by
    change q.2 * (g * h).unop = q.2 * h.unop * g.unop
    rw [unop_mul, mul_assoc])

attribute [local instance] prodRightAction

abbrev bundle : PrincipalBundle (ℕ →ᵇ ℝ)ˣ ℝ :=
  { E := ℝ × (ℕ →ᵇ ℝ)ˣ
    mulAction := prodRightAction (ℕ →ᵇ ℝ)ˣ ℝ
    continuousSMul := ⟨(continuous_fst.comp continuous_snd).prodMk
      ((contMDiff_mul (I := 𝓘(ℝ, ℕ →ᵇ ℝ)) (n := ∞)).continuous.comp
        ((continuous_snd.comp continuous_snd).prodMk (continuous_unop.comp continuous_fst)))⟩
    proj := Prod.fst
    proj_smul := fun _ _ ↦ rfl
    exists_trivialization := fun _ ↦
      ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (ℝ × (ℕ →ᵇ ℝ)ˣ)).toOpenPartialHomeomorph
         baseSet := Set.univ
         open_baseSet := isOpen_univ
         source_eq := by simp
         target_eq := by simp
         proj_toFun := fun _ _ ↦ rfl }, trivial, fun _ _ _ ↦ rfl⟩ }

theorem diagonalConnection_apply_one (p : bundle.E) (u : ℝ × (ℕ →ᵇ ℝ)) (ξ : ℕ →ᵇ ℝ) :
    bundle.diagonalConnection 𝓘(ℝ, ℕ →ᵇ ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℕ →ᵇ ℝ)) (p, 1)
      ((u, ξ) : (ℝ × (ℕ →ᵇ ℝ)) × (ℕ →ᵇ ℝ)) = ξ := by
  have e : (fun h : (ℕ →ᵇ ℝ)ˣ ↦ ((p, (1 : (ℕ →ᵇ ℝ)ˣ)).2)⁻¹ * h) = id := by
    funext h
    simp
  show mfderiv 𝓘(ℝ, ℕ →ᵇ ℝ) 𝓘(ℝ, ℕ →ᵇ ℝ)
    (fun h : (ℕ →ᵇ ℝ)ˣ ↦ ((p, (1 : (ℕ →ᵇ ℝ)ˣ)).2)⁻¹ * h) 1 ξ = ξ
  rw [e, mfderiv_id]
  rfl

theorem pullbackConnection_apply_one
    (Θ : ∀ p : bundle.E, TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℕ →ᵇ ℝ)) p →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, ℕ →ᵇ ℝ) (ℕ →ᵇ ℝ)ˣ)
    (p : bundle.E) (v : ℝ × (ℕ →ᵇ ℝ)) :
    PrincipalBundle.pullbackConnection Θ (p, 1) ((v, 0) : (ℝ × (ℕ →ᵇ ℝ)) × (ℕ →ᵇ ℝ)) =
      Θ p v := by
  have hact : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℕ →ᵇ ℝ)).prod 𝓘(ℝ, ℕ →ᵇ ℝ))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℕ →ᵇ ℝ)) ∞ fun q : bundle.E × (ℕ →ᵇ ℝ)ˣ ↦ op q.2 • q.1 :=
    show ContMDiff _ _ ∞ (fun q : (ℝ × (ℕ →ᵇ ℝ)ˣ) × (ℕ →ᵇ ℝ)ˣ ↦ (q.1.1, q.1.2 * q.2)) from
      (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd)
  have hv : ((v, 0) : (ℝ × (ℕ →ᵇ ℝ)) × (ℕ →ᵇ ℝ)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℕ →ᵇ ℝ))
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℕ →ᵇ ℝ)).prod 𝓘(ℝ, ℕ →ᵇ ℝ))
        (fun x : bundle.E ↦ (x, (1 : (ℕ →ᵇ ℝ)ˣ))) p v := by
    rw [mfderiv_prod_left]; rfl
  have e : ((fun q : bundle.E × (ℕ →ᵇ ℝ)ˣ ↦ op q.2 • q.1) ∘
      fun x : bundle.E ↦ (x, (1 : (ℕ →ᵇ ℝ)ˣ))) = id := by
    funext x; simp
  have hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℕ →ᵇ ℝ))
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℕ →ᵇ ℝ)).prod 𝓘(ℝ, ℕ →ᵇ ℝ))
      (fun x : bundle.E ↦ (x, (1 : (ℕ →ᵇ ℝ)ˣ))) p :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  show Θ (op (1 : (ℕ →ᵇ ℝ)ˣ) • p)
    (mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℕ →ᵇ ℝ)).prod 𝓘(ℝ, ℕ →ᵇ ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℕ →ᵇ ℝ))
      (fun q : bundle.E × (ℕ →ᵇ ℝ)ˣ ↦ op q.2 • q.1) (p, 1)
      ((v, 0) : (ℝ × (ℕ →ᵇ ℝ)) × (ℕ →ᵇ ℝ))) = Θ p v
  rw [hv, ← mfderiv_comp_apply_of_eq p (hact.mdifferentiableAt (x := (p, 1)) (by simp)) hf rfl v,
    e, mfderiv_id]
  exact (fun p' (hp : p' = p) ↦ by subst hp; rfl : ∀ p' : bundle.E, p' = p → Θ p' v = Θ p v) _
    (one_smul _ p)

theorem not_finiteDimensional_groupLieAlgebra :
    ¬ FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, ℕ →ᵇ ℝ) (ℕ →ᵇ ℝ)ˣ) := by
  intro hfin
  have hfin' : FiniteDimensional ℝ (ℕ →ᵇ ℝ) := hfin
  let δ : ℕ → (ℕ →ᵇ ℝ) := fun n ↦ BoundedContinuousFunction.mkOfDiscrete
    (fun m ↦ if m = n then (1 : ℝ) else 0) 1 (by intro x y; split_ifs <;> simp)
  have hδ (n m : ℕ) : δ n m = if m = n then 1 else 0 := rfl
  have hli : LinearIndependent ℝ δ := by
    rw [linearIndependent_iff']
    intro s g hs i hi
    have h := DFunLike.congr_fun hs i
    simp only [BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul,
      Finset.sum_apply, smul_eq_mul, hδ, BoundedContinuousFunction.coe_zero,
      Pi.zero_apply] at h
    simpa [Finset.sum_ite_eq, hi] using h
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

end ChernSimonsFormInfiniteDimUnits

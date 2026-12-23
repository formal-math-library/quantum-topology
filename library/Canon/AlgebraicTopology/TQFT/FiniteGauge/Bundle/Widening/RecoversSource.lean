import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle.Sanity


open CategoryTheory MulOpposite
open scoped ENNReal lp
noncomputable section


namespace PrincipalBundle

theorem isCoveringMap_proj_sierpinski :
    IsCoveringMap (trivialBundle (Γ := Multiplicative (ZMod 2)) Prop :
      PrincipalBundle.{0} (Multiplicative (ZMod 2)) Prop).proj ∧ ¬ T1Space Prop := by
  refine ⟨isCoveringMap_proj _, fun h => ?_⟩
  have h1 : ({True}ᶜ : Set Prop) ∈ nhds False :=
    isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.2 false_ne_true)
  rw [nhds_false, Filter.mem_top] at h1
  have h2 : True ∈ ({True}ᶜ : Set Prop) := h1 ▸ Set.mem_univ True
  exact h2 (Set.mem_singleton _)

theorem exists_bundleMap_int_fold_not_injective :
    ∃ φ : BundleMap (trivialBundle (Γ := Multiplicative ℤ) Bool)
        (trivialBundle (Γ := Multiplicative ℤ) PUnit), ¬ Function.Injective φ.toFun := by
  refine ⟨⟨⟨fun x : Bool × Multiplicative ℤ => (PUnit.unit, x.2), continuous_of_discreteTopology⟩,
    ContinuousMap.const Bool PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩, fun h => ?_⟩
  have := @h (false, 1) (true, 1) rfl
  exact Bool.false_ne_true (congrArg Prod.fst this)

theorem equivalent_trivialBundle_int_unit (P : PrincipalBundle.{0} (Multiplicative ℤ) Unit) :
    Equivalent (trivialBundle Unit) P ∧ Equivalent P (trivialBundle Unit) := by
  obtain ⟨α⟩ := CutPlumbing.nonempty_iso_trivialBundle_unit P
  exact ⟨⟨α.inv⟩, ⟨α.hom⟩⟩

end PrincipalBundle

theorem exists_stiefelEG_int_proj_smul :
    ∃ v : StiefelEG (Multiplicative ℤ),
      op (Multiplicative.ofAdd (1 : ℤ)) • v ≠ v ∧
        StiefelEG.proj _ (op (Multiplicative.ofAdd (1 : ℤ)) • v) = StiefelEG.proj _ v := by
  have : Countable (Multiplicative ℤ) := (inferInstance : Countable ℤ)
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Multiplicative ℤ)
  refine ⟨⟨_, (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)).orthonormal.comp f hf⟩,
    fun h => ?_, Quotient.sound (MulAction.mem_orbit _ _)⟩
  have h1 := (smul_eq_self_iff_stiefelEG _ _).1 h
  exact absurd h1 (by decide)

theorem isEmpty_stiefelEG_of_uncountable (Γ : Type) [Group Γ] [Uncountable Γ] :
    IsEmpty (StiefelEG Γ) ∧ IsEmpty (StiefelBG Γ) := by
  have hE : IsEmpty (StiefelEG Γ) := by
    refine ⟨fun v => ?_⟩
    let b : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := default
    have hcov : (Set.univ : Set Γ) ⊆
        ⋃ n, Function.support fun g => ‖inner ℂ (v.1 g) (b n)‖ ^ 2 := by
      intro g _
      by_contra hg
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not, pow_eq_zero_iff,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, norm_eq_zero] at hg
      have h0 : b.repr (v.1 g) = 0 := by
        ext n
        rw [b.repr_apply_apply, inner_eq_zero_symm.1 (hg n)]
        rfl
      have h1 := v.2.1 g
      rw [← b.repr.norm_map, h0, norm_zero] at h1
      exact zero_ne_one h1
    have hc : (Set.univ : Set Γ).Countable :=
      (Set.countable_iUnion fun n =>
        (v.2.inner_products_summable (x := b n)).countable_support).mono hcov
    exact not_countable (α := Γ) (Set.countable_univ_iff.1 hc)
  refine ⟨hE, ⟨fun x => ?_⟩⟩
  induction x using Quotient.inductionOn with | h v => exact hE.false v

end

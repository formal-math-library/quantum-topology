import Canon.AlgebraicTopology.HomotopyColimit.Borel

namespace BorelWidening.FreeOverMonoid

open CategoryTheory Limits

/-- For the multiplicative monoid `ℕ` and the one-point type `X`, the action of `0` on the free
`BG`-diagram `free ℕ X = ∐_{n ∈ ℕ} X` in `Type` is not a monomorphism (it sends the copies
indexed by `1` and by `0` to the copy indexed by `0`), the identity of `X` induces the identity
of `ℕ ⊗ X` under `copowerMap`, and `ℕ` is not a group: its element `0` is not a unit.
Catalogue: ht-con-free-bg-diagram-generated-by-an-object. -/
theorem not_mono_free_nat_rho_zero_and_not_isUnit_zero :
    ¬ Mono ((Action.free ℕ (PUnit.{1} : Type)).ρ 0) ∧
      (Action.copowerMap (G := ℕ) ℕ (𝟙 (PUnit.{1} : Type))).hom = 𝟙 _ ∧
      ¬ IsUnit (0 : ℕ) := by
  refine ⟨fun hm => ?_, ?_, not_isUnit_zero⟩
  · have h1 : Sigma.ι (fun _ : ℕ => (PUnit.{1} : Type)) 1 ≫
        (Action.free ℕ (PUnit.{1} : Type)).ρ 0 =
        Sigma.ι (fun _ : ℕ => (PUnit.{1} : Type)) 0 ≫ (Action.free ℕ (PUnit.{1} : Type)).ρ 0 := by
      change Sigma.ι _ 1 ≫ Sigma.desc (fun s : ℕ => Sigma.ι (fun _ : ℕ => (PUnit.{1} : Type))
          ((0 : ℕ) • s)) = Sigma.ι _ 0 ≫ Sigma.desc (fun s : ℕ =>
          Sigma.ι (fun _ : ℕ => (PUnit.{1} : Type)) ((0 : ℕ) • s))
      simp
    have h2 := congrArg (· ≫ (Types.coproductIso (fun _ : ℕ => (PUnit.{1} : Type))).hom)
      (hm.right_cancellation _ _ h1)
    simp only [Types.coproductIso_ι_comp_hom] at h2
    have h3 := congrArg (fun f => (ConcreteCategory.hom f PUnit.unit).1) h2
    exact one_ne_zero h3
  · change Limits.Sigma.map (fun _ : ℕ => 𝟙 (PUnit.{1} : Type)) = 𝟙 _
    exact Sigma.hom_ext _ _ fun s => by simp

/-- The printed case, all in `Type`: for a group `G`, each `g` acts on a copower `S ⊗ X` by an
isomorphism (its inverse is the action of `g⁻¹`); this holds of every `Action` over a group, by
`ρAut`.
Catalogue: ht-con-free-bg-diagram-generated-by-an-object. -/
theorem isIso_copower_rho_of_group (G : Type) [Group G] (S : Type) [MulAction G S]
    (X : Type) (g : G) : IsIso ((Action.copower (G := G) S X).ρ g) :=
  Iso.isIso_hom ((Action.copower (G := G) S X).ρAut g)

end BorelWidening.FreeOverMonoid

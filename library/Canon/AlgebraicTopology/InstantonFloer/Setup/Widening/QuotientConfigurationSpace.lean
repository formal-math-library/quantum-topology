import Canon.AlgebraicTopology.InstantonFloer.Setup

open InstantonFloer

namespace QuotientConfigurationSpaceWidening

theorem quotientConfigurationSpace_int_three :
    (Quotient.mk _ (0 : ℤ) : QuotientConfigurationSpace ℤ (AddSubgroup.zmultiples (3 : ℤ))) =
        Quotient.mk _ (3 : ℤ) ∧
      (Quotient.mk _ (0 : ℤ) : QuotientConfigurationSpace ℤ (AddSubgroup.zmultiples (3 : ℤ))) ≠
        Quotient.mk _ (1 : ℤ) ∧
      (Quotient.mk _ (0 : ℤ) : QuotientConfigurationSpace ℤ (AddSubgroup.zmultiples (3 : ℤ))) ≠
        Quotient.mk _ (2 : ℤ) ∧
      (Quotient.mk _ (1 : ℤ) : QuotientConfigurationSpace ℤ (AddSubgroup.zmultiples (3 : ℤ))) ≠
        Quotient.mk _ (2 : ℤ) := by
  have key : ∀ a b : ℤ,
      (Quotient.mk _ a : QuotientConfigurationSpace ℤ (AddSubgroup.zmultiples (3 : ℤ))) =
        Quotient.mk _ b → ∃ k : ℤ, k * 3 + b = a := by
    intro a b h
    obtain ⟨⟨g, hg⟩, hga⟩ := Quotient.exact h
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
    exact ⟨k, by simpa [AddSubgroup.vadd_def, vadd_eq_add, smul_eq_mul] using hga⟩
  refine ⟨Quotient.sound ⟨⟨-3, AddSubgroup.mem_zmultiples_iff.2 ⟨-1, by norm_num⟩⟩, ?_⟩,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [AddSubgroup.vadd_def, vadd_eq_add]
  · obtain ⟨k, hk⟩ := key _ _ h
    omega
  · obtain ⟨k, hk⟩ := key _ _ h
    omega
  · obtain ⟨k, hk⟩ := key _ _ h
    omega

theorem zmultiples_three_not_two_torsion :
    ∃ g ∈ AddSubgroup.zmultiples (3 : ℤ), g + g ≠ 0 :=
  ⟨3, AddSubgroup.mem_zmultiples 3, by norm_num⟩

theorem quotientModuli_int_three :
    (Quotient.mk _ (0 : ℤ) : AddAction.orbitRel.Quotient (AddSubgroup.zmultiples (3 : ℤ)) ℤ) ∈
        quotientModuli (AddSubgroup.zmultiples (3 : ℤ)) (fun τ : ℤ => (τ, τ + 1))
          (Quotient.mk _ 0) (Quotient.mk _ 1) ∧
      (Quotient.mk _ (0 : ℤ) : AddAction.orbitRel.Quotient (AddSubgroup.zmultiples (3 : ℤ)) ℤ) ∉
        quotientModuli (AddSubgroup.zmultiples (3 : ℤ)) (fun τ : ℤ => (τ, τ + 1))
          (Quotient.mk _ 1) (Quotient.mk _ 0) := by
  have key : ∀ a b : ℤ,
      (Quotient.mk _ a : AddAction.orbitRel.Quotient (AddSubgroup.zmultiples (3 : ℤ)) ℤ) =
        Quotient.mk _ b → ∃ k : ℤ, k * 3 + b = a := by
    intro a b h
    obtain ⟨⟨g, hg⟩, hga⟩ := Quotient.exact h
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
    exact ⟨k, by simpa [AddSubgroup.vadd_def, vadd_eq_add, smul_eq_mul] using hga⟩
  refine ⟨⟨0, rfl, rfl, by simp⟩, ?_⟩
  rintro ⟨τ, h, h1, -⟩
  obtain ⟨k, hk⟩ := key _ _ h
  obtain ⟨k₁, hk₁⟩ := key _ _ h1
  dsimp only at hk hk₁
  omega

theorem quotientConfigurationSpace_zmod_two :
    (∀ g : ZMod 2, g + g = 0) ∧ (∀ (g c : ZMod 2), g +ᵥ c = c → g = 0) ∧
      (Quotient.mk _ (0 : ZMod 2) :
          QuotientConfigurationSpace (ZMod 2) (⊤ : AddSubgroup (ZMod 2))) =
        Quotient.mk _ (1 : ZMod 2) := by
  refine ⟨by decide, fun g c h => by simpa [vadd_eq_add] using h, Quotient.sound ⟨⟨1, trivial⟩, ?_⟩⟩
  decide

end QuotientConfigurationSpaceWidening

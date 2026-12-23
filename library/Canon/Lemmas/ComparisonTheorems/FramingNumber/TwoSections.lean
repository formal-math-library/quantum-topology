/-
The second Chern class of a complex vector bundle of rank three from two sections.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernSections

/-!
# The second Chern class from two sections

Let `V` be a complex vector bundle of rank three over `X`, and let `s₁`, `s₂` be continuous sections
along a map `h : X₀ → X`.  Let `s₁` vanish nowhere, and let `s₁` and `s₂` be independent on a set
`A ⊆ X₀`.  The pull-back of the second Chern class of `V` along `h` comes from a class relative to
`A`: the obstruction to the independence of the two sections.  Where the pull-back of `V` has a
frame `(s₁, t₀, t₁)`, this class is the pull-back of the class of the complex orientation of `ℂ²`
along the coefficients of `s₂` at `t₀` and `t₁`.

## Main results

* `ComparisonTheorems.FramingNumber.exists_relative_chernClass_of_two`.
-/

open AlgebraicTopology Bundle Bundle.canonicalQuotient Module Set

namespace ComparisonTheorems.FramingNumber

variable {X X₀ : Type} {F : Type} {V : X → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
  [TopologicalSpace X] [TopologicalSpace X₀] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℂ F V]

/-- **The second Chern class from two sections.**  Let `V` have rank three, and let `s₁`, `s₂` be
sections along `h` of which the first vanishes nowhere and which are independent on `A`.  The
pull-back of the second Chern class comes from a class relative to `A`.  Along a map `g` with a
frame `(s₁, t₀, t₁)` this class is the pull-back of the class of the complex orientation of `ℂ²`
along the coefficients of `s₂` at `t₀` and `t₁`. -/
theorem exists_relative_chernClass_of_two (hF : finrank ℂ F = 3)
    {c : singularCohomologyB ℤ X ℤ 4} (hc : IsChernClass F V 2 c) (h : C(X₀, X))
    {s₁ s₂ : ∀ y : X₀, V (h y)}
    (h₁ : Continuous fun y => (⟨h y, s₁ y⟩ : TotalSpace F V))
    (h₂ : Continuous fun y => (⟨h y, s₂ y⟩ : TotalSpace F V))
    (h0 : ∀ y, s₁ y ≠ 0) {A : Set X₀} (hA : ∀ y ∈ A, LinearIndependent ℂ ![s₁ y, s₂ y]) :
    ∃ e : relativeCohomology ℤ X₀ ℤ A 4,
      relativeCohomology.forget ℤ X₀ ℤ A 4 e = singularCohomologyB.map ℤ ℤ 4 h c ∧
      ∀ {Y : Type} [TopologicalSpace Y] (g : C(Y, X₀)) {S : Set Y} (hg : MapsTo g S A)
        (t : Fin 2 → ∀ y, V (h (g y)))
        (_ : ∀ i, Continuous fun y => (⟨h (g y), t i y⟩ : TotalSpace F V))
        (_ : ∀ y, LinearIndependent ℂ ![s₁ (g y), t 0 y, t 1 y])
        (f : C(Y, Fin 2 → ℂ)) (hf : MapsTo f S {0}ᶜ) (a : Y → ℂ)
        (_ : ∀ y, s₂ (g y) = f y 0 • t 0 y + f y 1 • t 1 y + a y • s₁ (g y)),
        relativeCohomology.map ℤ ℤ 4 g hg e =
          relativeCohomology.map ℤ ℤ 4 f hf (relativeCohomology.complexGenerator 2) := by
  obtain ⟨k, hk, hc⟩ : ∃ k, finrank ℂ F = 2 + k ∧ IsChernClassOfCorank k F V 2 c :=
    hc.resolve_right fun h => by omega
  obtain rfl : k = 1 := by omega
  obtain ⟨c₀, ⟨hfin, u, hu, hu'⟩, hc₀⟩ := hc
  let σ₁ : C(X₀, nonzeroVectors F V) := nonzeroMap h s₁ h₁ h0
  let σ₂ : C(X₀, TotalSpace (ModelFiber F) (Fiber F V)) :=
    ⟨fun x => ⟨σ₁ x, mkQ (σ₁ x) (s₂ x)⟩, continuous_mkQ h₁ h0 h₂⟩
  have hσ₂ : MapsTo σ₂ A (nonzeroVectors _ _) := fun x hx =>
    (linearIndependent_mkQ (σ₁ x) (w := ![s₂ x]) (w' := ![mkQ (σ₁ x) (s₂ x)]) (hA x hx)
      fun i => by fin_cases i; rfl).ne_zero 0
  refine ⟨relativeCohomology.map ℤ ℤ 4 σ₂ hσ₂ u, ?_, ?_⟩
  · refine (relativeCohomology.forget_map ℤ ℤ 4 σ₂ hσ₂ u).trans ?_
    have h2 : singularCohomologyB.map ℤ ℤ 4 σ₁ c₀ =
        singularCohomologyB.map ℤ ℤ 4 σ₂ (relativeCohomology.forget ℤ _ ℤ _ 4 u) :=
      (LinearMap.congr_fun (singularCohomologyB.map_comp ℤ ℤ 4 ⟨π _ _, _⟩ σ₂) c₀).trans
        (congrArg (singularCohomologyB.map ℤ ℤ 4 σ₂) ((hu' c₀).2 rfl))
    have h1 : singularCohomologyB.map ℤ ℤ 4 h c = singularCohomologyB.map ℤ ℤ 4 σ₁ c₀ :=
      (LinearMap.congr_fun (singularCohomologyB.map_comp ℤ ℤ 4 (nonzeroProjection F V) σ₁)
          c).trans (congrArg (singularCohomologyB.map ℤ ℤ 4 σ₁) ((hc₀ c).2 rfl))
    exact (h1.trans h2).symm
  · intro Y _ g S hg t ht hlt f hf a hs
    have hc₂ : ∀ i, Continuous fun y => (⟨σ₁ (g y), mkQ (σ₁ (g y)) (t i y)⟩ :
        TotalSpace (ModelFiber F) (Fiber F V)) := fun i =>
      continuous_mkQ (g := h.comp g) (v := fun y => s₁ (g y)) (h₁.comp g.continuous)
        (fun y => h0 (g y)) (ht i)
    have hli₂ : ∀ y, LinearIndependent ℂ fun i => mkQ (σ₁ (g y)) (t i y) := fun y =>
      linearIndependent_mkQ (σ₁ (g y)) (w := ![t 0 y, t 1 y]) (hlt y)
        fun i => by fin_cases i <;> rfl
    refine (relativeCohomology.map_map ℤ ℤ 4 σ₂ g hσ₂ hg u (hσ₂.comp hg)).trans
      (((hu u).2 rfl).map_eq (m := 1) hfin (σ₁.continuous.comp g.continuous) hc₂ hli₂ f hf
        (σ₂.comp g) (fun y => ?_) (hσ₂.comp hg))
    refine congrArg (TotalSpace.mk (σ₁ (g y))) ?_
    let L : V (h (g y)) →ₗ[ℂ] Fiber F V (σ₁ (g y)) := mkQ (σ₁ (g y))
    have hL : L (s₁ (g y)) = 0 :=
      (mkQ_eq_zero_iff (σ₁ (g y)) _).2 (Submodule.mem_span_singleton_self _)
    change L (s₂ (g y)) = ∑ i, f y i • L (t i y)
    rw [hs, map_add, map_add, map_smul, map_smul, map_smul, hL, smul_zero, add_zero,
      Fin.sum_univ_two]

end ComparisonTheorems.FramingNumber

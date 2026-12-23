/-
The first Pontryagin class of a real bundle of rank four from three complex one-forms.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernSections
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexSections

/-!
# The first Pontryagin class from three complex one-forms

Let `E` be a real vector bundle of rank four over a compact Hausdorff space with continuous families
`φ₁`, `φ₂`, `φ₃` of real linear maps `E x → ℂ`, the first two independent over `ℂ` everywhere and
all three on a set `A`.  Then minus the first Pontryagin class, the class `c₂(E ⊗ ℂ)`, comes from a
class relative to `A`.  Where there is a frame `(φ₁, φ₂, θ₀, θ₁)`, this class is the pull-back of
the class of the complex orientation of `ℂ²` along the coefficients of `φ₃` at `θ₀` and `θ₁`.

## Main results

* `ComparisonTheorems.FramingNumber.IsContinuousForm`: continuous families of one-forms.
* `ComparisonTheorems.FramingNumber.exists_relative_chernClass_forms`.
-/

open AlgebraicTopology Bundle Module Set

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

variable {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] {Y : Type} [TopologicalSpace Y]

/-- A family of complex one-forms on the fibres `E (g y)` is continuous if its values on continuous
families of vectors are. -/
def IsContinuousForm (g : Y → X) (φ : ∀ y, E (g y) →L[ℝ] ℂ) : Prop :=
  ∀ v : ∀ y, E (g y), (Continuous fun y => (⟨g y, v y⟩ : TotalSpace F E)) →
    Continuous fun y => φ y (v y)

variable [FiniteDimensional ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The class `c₂(E ⊗ ℂ)` from three complex one-forms.** -/
theorem exists_relative_chernClass_forms [CompactSpace X] [T2Space X] (hF : finrank ℝ F = 4)
    {c : singularCohomologyB ℤ X ℤ 4}
    (hc : IsChernClass (Complexified F) (fun x => Complexified (E x)) 2 c)
    {φ₁ φ₂ φ₃ : ∀ x, E x →L[ℝ] ℂ} (h₁ : IsContinuousForm F id φ₁) (h₂ : IsContinuousForm F id φ₂)
    (h₃ : IsContinuousForm F id φ₃) (hli : ∀ x, LinearIndependent ℂ ![φ₁ x, φ₂ x]) {A : Set X}
    (hA : ∀ x ∈ A, LinearIndependent ℂ ![φ₁ x, φ₂ x, φ₃ x]) :
    ∃ e : relativeCohomology ℤ X ℤ A 4, relativeCohomology.forget ℤ X ℤ A 4 e = c ∧
      ∀ {Y : Type} [TopologicalSpace Y] (g : C(Y, X)) {S : Set Y} (hg : MapsTo g S A)
        (θ : Fin 2 → ∀ y, E (g y) →L[ℝ] ℂ) (_ : ∀ i, IsContinuousForm F g (θ i))
        (_ : ∀ y, LinearIndependent ℂ ![φ₁ (g y), φ₂ (g y), θ 0 y, θ 1 y])
        (f : C(Y, Fin 2 → ℂ)) (hf : MapsTo f S {0}ᶜ) (a b : Y → ℂ)
        (_ : ∀ y, φ₃ (g y) =
          f y 0 • θ 0 y + f y 1 • θ 1 y + (a y • φ₁ (g y) + b y • φ₂ (g y))),
        relativeCohomology.map ℤ ℤ 4 g hg e =
          relativeCohomology.map ℤ ℤ 4 f hf (relativeCohomology.complexGenerator 2) := by
  have : ∀ b, ContinuousSMul ℝ (E b) := continuousSMul_fibre F E
  obtain ⟨ι, _, u, hu, hspan⟩ := exists_spanning_sections (F := F) (E := E)
  have hs (φ : ∀ x, E x →L[ℝ] ℂ) (h : IsContinuousForm F id φ) :
      Continuous fun x => (⟨x, sharp (fun a => u a x) (φ x)⟩ :
        TotalSpace (Complexified F) fun b => Complexified (E b)) :=
    continuous_sharp hu continuous_id fun a => h (u a) (hu a)
  obtain ⟨e, he, h⟩ := exists_relative_chernClass (F := Complexified F)
    (V := fun b => Complexified (E b)) ((finrank_complexified F).trans hF) hc (hs φ₁ h₁) (hs φ₂ h₂)
    (hs φ₃ h₃) (fun x => linearIndependent_sharp (hspan x) (hli x) fun i => by fin_cases i <;> rfl)
    (fun x hx => linearIndependent_sharp (hspan x) (hA x hx) fun i => by fin_cases i <;> rfl)
  refine ⟨e, he, fun g S hg θ hθ hlθ f hf a b hφ => h g hg
    (fun i y => sharp (fun c => u c (g y)) (θ i y))
    (fun i => continuous_sharp hu g.continuous fun c => hθ i _ ((hu c).comp g.continuous))
    (fun y => linearIndependent_sharp (hspan (g y)) (hlθ y) fun i => by fin_cases i <;> rfl)
    f hf a b fun y => ?_⟩
  rw [hφ, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]

end ComparisonTheorems.FramingNumber

/-
The second Chern class of a complex vector bundle of rank four from three linear forms.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernSections
import Canon.Lemmas.ComparisonTheorems.FramingNumber.RealThom
import Canon.Lemmas.ComparisonTheorems.FramingNumber.SpanningSections
import Canon.Lemmas.RelativeCohomology.Homotopy

/-!
# The second Chern class from three linear forms

Let `E` be a complex vector bundle of rank four over a compact Hausdorff space with continuous
families `φ₀`, `φ₁`, `φ₂` of linear forms, the first two independent everywhere and all three on a
set `A`.  The second Chern class of `E` comes from a class relative to `A`.  Where there is a
coframe `(φ₀, φ₁, θ₀, θ₁)`, this class is the pull-back of the class of the complex orientation of
`ℂ²` along the coefficients of `φ₂` at `θ₀` and `θ₁`.

A linear form is turned into a vector by a Hermitian metric.  This is conjugate linear, and the
complex orientation of `ℂ²` does not change under conjugation of both coordinates.

## Main results

* `ComparisonTheorems.FramingNumber.map_conj_complexGenerator`: conjugation of both coordinates.
* `ComparisonTheorems.FramingNumber.conjSharp`: the vector of a linear form.
* `ComparisonTheorems.FramingNumber.exists_relative_chernClass_linearForms`: the class.
-/

open AlgebraicTopology Bundle Complex Module Set
open scoped Real

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- The rotation of the imaginary parts of the two coordinates of `ℂ²` by an angle. -/
def turnImaginary (t : ℝ) (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![(z 0).re + (Real.cos t * (z 0).im - Real.sin t * (z 1).im : ℝ) * I,
    (z 1).re + (Real.sin t * (z 0).im + Real.cos t * (z 1).im : ℝ) * I]

/-- The rotation takes no other vector to zero. -/
theorem eq_zero_of_turnImaginary {t : ℝ} {z : Fin 2 → ℂ} (h : turnImaginary t z = 0) : z = 0 := by
  have key : ∀ a b : ℝ, (a + b * I : ℂ) = 0 → a = 0 ∧ b = 0 := fun a b h =>
    ⟨by simpa using congrArg re h, by simpa using congrArg im h⟩
  obtain ⟨hr0, hi0⟩ := key _ _ (congrFun h 0)
  obtain ⟨hr1, hi1⟩ := key _ _ (congrFun h 1)
  have hs := Real.sin_sq_add_cos_sq t
  funext i
  fin_cases i
  · refine Complex.ext hr0 ?_
    change (z 0).im = 0
    linear_combination Real.cos t * hi0 + Real.sin t * hi1 - (z 0).im * hs
  · refine Complex.ext hr1 ?_
    change (z 1).im = 0
    linear_combination Real.cos t * hi1 - Real.sin t * hi0 - (z 1).im * hs

/-- **Conjugation of both coordinates keeps the complex orientation of `ℂ²`.** -/
theorem map_conj_complexGenerator {Y : Type} [TopologicalSpace Y] {S : Set Y}
    {f f' : C(Y, Fin 2 → ℂ)} (h : ∀ y i, f' y i = starRingEnd ℂ (f y i))
    (hf : MapsTo f S {0}ᶜ) (hf' : MapsTo f' S {0}ᶜ) :
    relativeCohomology.map ℤ ℤ 4 f' hf' (relativeCohomology.complexGenerator 2) =
      relativeCohomology.map ℤ ℤ 4 f hf (relativeCohomology.complexGenerator 2) := by
  refine LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy ℤ ℤ 4 hf hf'
    ⟨fun p => turnImaginary (π * p.1) (f p.2), ?_⟩ (fun y => ?_) (fun y => ?_)
    fun t y hy h0 => hf hy (eq_zero_of_turnImaginary h0)).symm _
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [turnImaginary] <;> fun_prop
  · funext i
    fin_cases i <;> simp [turnImaginary, re_add_im]
  · funext i
    rw [h]
    fin_cases i <;> apply Complex.ext <;> simp [turnImaginary]

section Fibre

variable {T : Type} [AddCommGroup T] [Module ℂ T] {ι : Type} [Fintype ι]

/-- The vector that a Hermitian metric assigns to a linear form `φ`, for the metric of a finite
family `u` that spans the space: the sum of the vectors `u a` with the conjugates of the numbers
`φ (u a)`. -/
def conjSharp (u : ι → T) : (T →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] T where
  toFun φ := ∑ a, starRingEnd ℂ (φ (u a)) • u a
  map_add' φ ψ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c φ := by simp [mul_smul, Finset.smul_sum]

/-- **The vectors determine the forms.** -/
theorem conjSharp_injective {u : ι → T} (hu : Submodule.span ℂ (range u) = ⊤) :
    Function.Injective (conjSharp u) := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ => LinearMap.ext_on_range hu fun a => ?_
  have h : ∑ a, normSq (φ (u a)) = 0 := by
    have h1 := congrArg φ hφ
    rw [map_zero] at h1
    refine ofReal_injective ?_
    rw [ofReal_sum, ofReal_zero, ← h1]
    change _ = φ (∑ a, starRingEnd ℂ (φ (u a)) • u a)
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, normSq_eq_conj_mul_self]
  exact normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => normSq_nonneg _).1 h a
    (Finset.mem_univ a))

/-- Independent forms give independent vectors. -/
theorem linearIndependent_conjSharp {u : ι → T} (hu : Submodule.span ℂ (range u) = ⊤) {n : ℕ}
    {w : Fin n → T →ₗ[ℂ] ℂ} {w' : Fin n → T} (h : LinearIndependent ℂ w)
    (hw : ∀ i, w' i = conjSharp u (w i)) : LinearIndependent ℂ w' := by
  refine Fintype.linearIndependent_iff.2 fun c hc i => (map_eq_zero (starRingEnd ℂ)).1 ?_
  refine Fintype.linearIndependent_iff.1 h (fun i => starRingEnd ℂ (c i)) ?_ i
  refine conjSharp_injective hu ?_
  rw [map_sum, map_zero, ← hc]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ, conj_conj, hw]

end Fibre

variable {X : Type} (F : Type) {E : X → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [TopologicalSpace (TotalSpace F E)]

/-- A family of linear forms on the fibres `E (g y)` is continuous if its values on continuous
families of vectors are. -/
def IsContinuousLinearForm {Y : Type} [TopologicalSpace Y] (g : Y → X)
    (φ : ∀ y, E (g y) →ₗ[ℂ] ℂ) : Prop :=
  ∀ v : ∀ y, E (g y), (Continuous fun y => (⟨g y, v y⟩ : TotalSpace F E)) →
    Continuous fun y => φ y (v y)

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]

attribute [local instance] vectorBundle_real in
/-- **The second Chern class from three linear forms.**  If `φ₀` and `φ₁` are independent everywhere
and `φ₀`, `φ₁`, `φ₂` on `A`, the second Chern class comes from a class relative to `A`.  Along a map
`g` with a coframe `(φ₀, φ₁, θ₀, θ₁)` this class is the pull-back of the class of the complex
orientation of `ℂ²` along the coefficients of `φ₂` at `θ₀` and `θ₁`. -/
theorem exists_relative_chernClass_linearForms [CompactSpace X] [T2Space X] (hF : finrank ℂ F = 4)
    {c : singularCohomologyB ℤ X ℤ 4} (hc : IsChernClass F E 2 c)
    {φ : Fin 3 → ∀ x, E x →ₗ[ℂ] ℂ} (hφ : ∀ i, IsContinuousLinearForm F id (φ i))
    (hli : ∀ x, LinearIndependent ℂ ![φ 0 x, φ 1 x]) {A : Set X}
    (hA : ∀ x ∈ A, LinearIndependent ℂ ![φ 0 x, φ 1 x, φ 2 x]) :
    ∃ e : relativeCohomology ℤ X ℤ A 4, relativeCohomology.forget ℤ X ℤ A 4 e = c ∧
      ∀ {Y : Type} [TopologicalSpace Y] (g : C(Y, X)) {S : Set Y} (hg : MapsTo g S A)
        (θ : Fin 2 → ∀ y, E (g y) →ₗ[ℂ] ℂ) (_ : ∀ i, IsContinuousLinearForm F g (θ i))
        (_ : ∀ y, LinearIndependent ℂ ![φ 0 (g y), φ 1 (g y), θ 0 y, θ 1 y])
        (f : C(Y, Fin 2 → ℂ)) (hf : MapsTo f S {0}ᶜ) (a b : Y → ℂ)
        (_ : ∀ y, φ 2 (g y) =
          f y 0 • θ 0 y + f y 1 • θ 1 y + (a y • φ 0 (g y) + b y • φ 1 (g y))),
        relativeCohomology.map ℤ ℤ 4 g hg e =
          relativeCohomology.map ℤ ℤ 4 f hf (relativeCohomology.complexGenerator 2) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  obtain ⟨ι, _, u, hu, hspan⟩ := exists_spanning_sections (F := F) (E := E)
  have hspan' : ∀ x, Submodule.span ℂ (range fun a => u a x) = ⊤ := fun x =>
    eq_top_iff.2 fun v _ => Submodule.span_le_restrictScalars ℝ ℂ _ (hspan x ▸ Submodule.mem_top)
  have hs : ∀ {Y : Type} [TopologicalSpace Y] {g : Y → X} (_ : Continuous g)
      {θ : ∀ y, E (g y) →ₗ[ℂ] ℂ} (_ : IsContinuousLinearForm F g θ),
      Continuous fun y => (⟨g y, conjSharp (fun a => u a (g y)) (θ y)⟩ : TotalSpace F E) :=
    fun {Y} _ {g} hg {θ} hθ => continuous_sum_smul hg
      (fun a => continuous_conj.comp (hθ _ ((hu a).comp hg))) fun a => (hu a).comp hg
  obtain ⟨e, he, h⟩ := exists_relative_chernClass (F := F) (V := E) hF hc
    (hs continuous_id (hφ 0)) (hs continuous_id (hφ 1)) (hs continuous_id (hφ 2))
    (fun x => linearIndependent_conjSharp (hspan' x) (hli x) fun i => by fin_cases i <;> rfl)
    (fun x hx => linearIndependent_conjSharp (hspan' x) (hA x hx) fun i => by fin_cases i <;> rfl)
  refine ⟨e, he, fun {Y} _ g S hg θ hθ hlθ f hf a b hφ => ?_⟩
  let f' : C(Y, Fin 2 → ℂ) := ⟨fun y i => starRingEnd ℂ (f y i), continuous_pi fun i =>
    continuous_conj.comp ((continuous_apply i).comp f.continuous)⟩
  have hf' : MapsTo f' S {0}ᶜ := fun y hy h0 => hf hy (funext fun i =>
    (map_eq_zero (starRingEnd ℂ)).1 (congrFun h0 i))
  rw [← map_conj_complexGenerator (f := f) (f' := f') (fun _ _ => rfl) hf hf']
  refine h g hg (fun i y => conjSharp (fun c => u c (g y)) (θ i y))
    (fun i => hs g.continuous (hθ i))
    (fun y => linearIndependent_conjSharp (hspan' (g y)) (hlθ y) fun i => by fin_cases i <;> rfl)
    f' hf' (fun y => starRingEnd ℂ (a y)) (fun y => starRingEnd ℂ (b y)) fun y => ?_
  rw [hφ, map_add, map_add, map_add, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ]
  rfl

end ComparisonTheorems.FramingNumber

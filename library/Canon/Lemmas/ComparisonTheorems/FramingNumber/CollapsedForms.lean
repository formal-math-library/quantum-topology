/-
The relative first Pontryagin class of a bundle that descends to a collapsed space.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollapsedBundleMap
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PontryaginForms
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.SingularCohomology.Basic

/-!
# The first Pontryagin class relative to a frame from three complex one-forms

Let `V` be a real vector bundle of rank four over a compact Hausdorff space `X` that descends to a
bundle `E` over the space `X/M` in which the closed set `M` is collapsed to a point.  Let `φ₀`,
`φ₁`, `φ₂` be continuous complex one-forms on `V` that descend to `E`, the first two independent
everywhere and all three on a set `A` that contains `M`.  Then minus the first Pontryagin class of
`E`, the class `c₂(E ⊗ ℂ)`, pulled back to `X` relative to `M`, comes from a class relative to `A`,
which is given by the coefficients of `φ₂` wherever `φ₀` and `φ₁` are part of a frame.

## Main results

* `ComparisonTheorems.FramingNumber.exists_relative_chernClass_collapse`.
-/

open AlgebraicTopology Bundle KTheory Module Set

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

/-- One-forms whose values at the images of vectors are those of independent one-forms are
independent. -/
theorem linearIndependent_of_apply_eq {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V'] {n : ℕ}
    {φ : Fin n → V →L[ℝ] ℂ} (hφ : LinearIndependent ℂ φ) (L : V → V') {ψ : Fin n → V' →L[ℝ] ℂ}
    (h : ∀ i v, ψ i (L v) = φ i v) : LinearIndependent ℂ ψ := by
  refine Fintype.linearIndependent_iff.2 fun c hc => Fintype.linearIndependent_iff.1 hφ c ?_
  ext v
  have h0 := DFunLike.congr_fun hc (L v)
  simpa [h] using h0

/-- There are three independent complex one-forms on a real vector space of dimension four. -/
theorem exists_linearIndependent_forms {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hF : finrank ℝ F = 4) :
    ∃ κ : Fin 3 → F →L[ℝ] ℂ, LinearIndependent ℂ κ := by
  let b := finBasisOfFinrankEq ℝ F hF
  refine ⟨fun i => Complex.ofRealCLM.comp (LinearMap.toContinuousLinearMap (b.coord i.castSucc)),
    Fintype.linearIndependent_iff.2 fun c hc i => ?_⟩
  have h := DFunLike.congr_fun hc (b i.castSucc)
  simpa [Finsupp.single_apply, apply_ite Complex.ofReal] using h

variable {X : Type} [TopologicalSpace X] {M : Set X}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {E : Collapse X M → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F' E)] [FiberBundle F' E]
  [VectorBundle ℝ F' E] (Φ : ∀ x, V x ≃ₗ[ℝ] E (collapseIncl M x))
  (hΦ : Continuous fun v : TotalSpace F V =>
    (⟨collapseIncl M v.proj, Φ v.proj v.2⟩ : TotalSpace F' E))
  {φ : Fin 3 → ∀ x, V x →L[ℝ] ℂ} (hc : ∀ i, IsContinuousForm F id (φ i))
  (hφ : ∀ v v' : TotalSpace F V, (⟨collapseIncl M v.proj, Φ v.proj v.2⟩ : TotalSpace F' E) =
    ⟨collapseIncl M v'.proj, Φ v'.proj v'.2⟩ → ∀ i, φ i v.proj v.2 = φ i v'.proj v'.2)

include hΦ hc hφ in
/-- Complex one-forms on `V` with equal values at vectors with the same image in `E` descend to `E`.
Over an isolated base point they may be taken independent. -/
theorem exists_descended_forms (hF' : finrank ℝ F' = 4) :
    ∃ ψ : Fin 3 → ∀ y, E y →L[ℝ] ℂ, (∀ i, IsContinuousForm F' id (ψ i)) ∧
      (∀ i x v, ψ i (collapseIncl M x) (Φ x v) = φ i x v) ∧
      ∀ y ∉ range (collapseIncl M), LinearIndependent ℂ fun i => ψ i y := by
  let Ψ : BundleMap ℝ F V F' E := ⟨collapseIncl M, Φ, hΦ⟩
  have key : ∀ y, ∃ ψ : Fin 3 → E y →L[ℝ] ℂ, (∀ x (v : V x) (w : E y),
      (⟨collapseIncl M x, Φ x v⟩ : TotalSpace F' E) = ⟨y, w⟩ → ∀ i, ψ i w = φ i x v) ∧
      (y ∉ range (collapseIncl M) → LinearIndependent ℂ ψ) := fun y => by
    by_cases hy : y ∈ range (collapseIncl M)
    · obtain ⟨x₀, rfl⟩ := hy
      let L : V x₀ ≃L[ℝ] E (collapseIncl M x₀) := BundleMap.fiberL Ψ x₀
      refine ⟨fun i => (φ i x₀).comp (L.symm : E (collapseIncl M x₀) →L[ℝ] V x₀),
        fun x v w h i => hφ ⟨x₀, L.symm w⟩ ⟨x, v⟩ (Eq.trans ?_ h.symm) i,
        fun h => absurd (mem_range_self _) h⟩
      exact congrArg (TotalSpace.mk _)
        ((BundleMap.fiberL_apply Ψ x₀ (L.symm w)).symm.trans (L.apply_symm_apply w))
    · obtain ⟨κ, hκ⟩ := exists_linearIndependent_forms hF'
      let L := (trivializationAt F' E y).continuousLinearEquivAt ℝ y
        (mem_baseSet_trivializationAt F' E y)
      refine ⟨fun i => (κ i).comp (L : E y →L[ℝ] F'), fun x v w h => absurd
        ⟨x, congrArg TotalSpace.proj h⟩ hy, fun _ => linearIndependent_of_apply_eq hκ L.symm
          fun i v => congrArg (κ i) (L.apply_symm_apply v)⟩
  choose ψ hψ hψ' using key
  have h1 : ∀ i x v, ψ (collapseIncl M x) i (Φ x v) = φ i x v := fun i x v => hψ _ x v _ rfl i
  refine ⟨fun i y => ψ y i, fun i s hs => continuous_def.2 fun O hO => isOpen_collapse_iff.2 ?_, h1,
    hψ'⟩
  refine hO.preimage (f := fun x => ψ (collapseIncl M x) i (s (collapseIncl M x))) ?_
  refine (hc i _ (continuous_iff_continuousAt.2 fun x =>
    BundleMap.continuousAt_fiberEquiv_symm Ψ (b := id) continuousAt_id
      (hs.comp (collapseIncl M).continuous).continuousAt)).congr fun x => ?_
  refine (h1 i x _).symm.trans (congrArg _ ?_)
  exact (Φ x).apply_symm_apply _

include hΦ hc hφ in
/-- **The class `c₂(E ⊗ ℂ)` relative to a frame from three complex one-forms.** -/
theorem exists_relative_chernClass_collapse [CompactSpace X] [T2Space X] (hM : IsClosed M)
    (hF' : finrank ℝ F' = 4) {e₀ : relativeCohomology ℤ (Collapse X M) ℤ {collapsePoint M} 4}
    (he₀ : IsChernClass (Complexified F') (fun y => Complexified (E y)) 2
      (relativeCohomology.forget ℤ (Collapse X M) ℤ {collapsePoint M} 4 e₀))
    (hli : ∀ x, LinearIndependent ℂ ![φ 0 x, φ 1 x]) {A : Set X} (hMA : M ⊆ A)
    (hA : ∀ x ∈ A, LinearIndependent ℂ ![φ 0 x, φ 1 x, φ 2 x]) :
    ∃ e : relativeCohomology ℤ X ℤ A 4,
      relativeCohomology.map ℤ ℤ 4 (ContinuousMap.id X) hMA e =
        relativeCohomology.map ℤ ℤ 4 (collapseIncl M) (fun _ hx => collapseIncl_of_mem hx) e₀ ∧
      ∀ {Y : Type} [TopologicalSpace Y] (g : C(Y, X)) {S : Set Y} (hg : MapsTo g S A)
        (θ : Fin 2 → ∀ y, V (g y) →L[ℝ] ℂ) (_ : ∀ i, IsContinuousForm F g (θ i))
        (_ : ∀ y, LinearIndependent ℂ ![φ 0 (g y), φ 1 (g y), θ 0 y, θ 1 y])
        (f : C(Y, Fin 2 → ℂ)) (hf : MapsTo f S {0}ᶜ) (a b : Y → ℂ)
        (_ : ∀ y, φ 2 (g y) =
          f y 0 • θ 0 y + f y 1 • θ 1 y + (a y • φ 0 (g y) + b y • φ 1 (g y))),
        relativeCohomology.map ℤ ℤ 4 g hg e =
          relativeCohomology.map ℤ ℤ 4 f hf (relativeCohomology.complexGenerator 2) := by
  have := t2Space_collapse hM
  obtain ⟨ψ, hψc, hψ, hψ0⟩ := exists_descended_forms Φ hΦ hc hφ hF'
  let Ψ : BundleMap ℝ F V F' E := ⟨collapseIncl M, Φ, hΦ⟩
  have hli' : ∀ y, LinearIndependent ℂ ![ψ 0 y, ψ 1 y] := fun y => by
    by_cases hy : y ∈ range (collapseIncl M)
    · obtain ⟨x, rfl⟩ := hy
      exact linearIndependent_of_apply_eq (hli x) (Φ x) fun i v => by
        fin_cases i
        exacts [hψ 0 x v, hψ 1 x v]
    · exact linearIndependent_of_apply_eq ((hψ0 y hy).comp _ (Fin.castSucc_injective 2)) id
        fun i v => by fin_cases i <;> rfl
  let A' : Set (Collapse X M) := {y | LinearIndependent ℂ ![ψ 0 y, ψ 1 y, ψ 2 y]}
  have hA' : MapsTo (collapseIncl M) A A' := fun x hx =>
    linearIndependent_of_apply_eq (hA x hx) (Φ x) fun i v => by
      fin_cases i
      exacts [hψ 0 x v, hψ 1 x v, hψ 2 x v]
  have hpt : MapsTo (ContinuousMap.id (Collapse X M)) {collapsePoint M} A' := by
    rintro _ rfl
    by_cases hy : collapsePoint M ∈ range (collapseIncl M)
    · obtain ⟨x, hx⟩ := hy
      exact hx ▸ hA' (hMA (collapseIncl_eq_point_iff.1 hx))
    · exact linearIndependent_of_apply_eq (hψ0 _ hy) id fun i v => by fin_cases i <;> rfl
  obtain ⟨e', he', h⟩ := exists_relative_chernClass_forms F' hF' he₀ (hψc 0) (hψc 1) (hψc 2)
    hli' (A := A') fun y hy => hy
  refine ⟨relativeCohomology.map ℤ ℤ 4 (collapseIncl M) hA' e', ?_, ?_⟩
  · have h3 : Subsingleton (singularCohomologyB ℤ ↥({collapsePoint M} : Set (Collapse X M)) ℤ 3) :=
      subsingleton_singularCohomology_of_contractibleSpace ℤ _ ℤ (by norm_num)
    have h4 : Subsingleton
        (singularCohomologyB ℤ ↥({collapsePoint M} : Set (Collapse X M)) ℤ (3 + 1)) :=
      subsingleton_singularCohomology_of_contractibleSpace ℤ _ ℤ (by norm_num)
    have h0 : relativeCohomology.map ℤ ℤ 4 (ContinuousMap.id _) hpt e' = e₀ :=
      (relativeCohomology.forget_bijective_of_subsingleton ℤ ℤ).1
        ((relativeCohomology.forget_map_id ℤ ℤ 4 hpt e').trans he')
    have hM' : MapsTo (collapseIncl M) M {collapsePoint M} := fun _ hx => collapseIncl_of_mem hx
    have hMA' : MapsTo ((collapseIncl M).comp (ContinuousMap.id X)) M A' := hA'.comp hMA
    rw [← h0]
    exact (relativeCohomology.map_map ℤ ℤ 4 (collapseIncl M) (ContinuousMap.id X) hA' hMA e'
      hMA').trans (relativeCohomology.map_map ℤ ℤ 4 (ContinuousMap.id _) (collapseIncl M) hpt hM' e'
        hMA').symm
  · intro Y _ g S hg θ hθ hlθ f hf a b hf'
    have hg' : MapsTo ((collapseIncl M).comp g) S A' := hA'.comp hg
    refine (relativeCohomology.map_map ℤ ℤ 4 (collapseIncl M) g hA' hg e' hg').trans ?_
    let L : ∀ y, V (g y) ≃L[ℝ] E (collapseIncl M (g y)) := fun y => BundleMap.fiberL Ψ (g y)
    have hL : ∀ y v, L y v = Φ (g y) v := fun y v => BundleMap.fiberL_apply Ψ (g y) v
    have hL' : ∀ y w, (L y).symm w = (Φ (g y)).symm w := fun y w => (L y).injective (by
      rw [(L y).apply_symm_apply, hL, LinearEquiv.apply_symm_apply])
    have hψL : ∀ i y v, ψ i (collapseIncl M (g y)) (L y v) = φ i (g y) v := fun i y v =>
      (congrArg _ (hL y v)).trans (hψ i _ v)
    refine h ((collapseIncl M).comp g) hg'
      (fun i y => (θ i y).comp ((L y).symm : E (collapseIncl M (g y)) →L[ℝ] V (g y)))
      (fun i s hs => ?_) (fun y => ?_) f hf a b fun y => ?_
    · exact (hθ i _ (continuous_iff_continuousAt.2 fun y =>
        BundleMap.continuousAt_fiberEquiv_symm Ψ g.continuous.continuousAt
          hs.continuousAt)).congr fun y => congrArg (θ i y) (hL' y (s y)).symm
    · refine linearIndependent_of_apply_eq (hlθ y) (L y) fun i v => ?_
      fin_cases i
      exacts [hψL 0 y v, hψL 1 y v, congrArg (θ 0 y) ((L y).symm_apply_apply v),
        congrArg (θ 1 y) ((L y).symm_apply_apply v)]
    · ext w
      obtain ⟨v, rfl⟩ := (L y).surjective w
      simpa [hψL] using DFunLike.congr_fun (hf' y) v

end ComparisonTheorems.FramingNumber

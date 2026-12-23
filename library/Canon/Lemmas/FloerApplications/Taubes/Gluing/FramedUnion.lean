/-
Normal sections along finitely many framed curves as functions on the union of the curves.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.SectionModel
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedFunctions

/-!
# Functions along finitely many framed curves

In the frames of finitely many framed curves the normal sections and the forms of type `(0,1)` along
them are functions on the union of the curves.

## Main results

* `FarFloer.Taubes.IsFramedCurve.normalOperator_eq_partlyComplex`: the deformed normal operator.
* `FarFloer.Taubes.exists_isIdentification_frames`: sections and forms as functions.
-/

universe u

open Complex EmbeddedContact Manifold3
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

/-- The operator with a potential that is partly complex linear. -/
theorem surfaceOperator_partlyComplex {M : Type u} {v : Parametrisation M} {X : v.Domain → ℂ}
    {T : v.Domain → ℂ →L[ℝ] ℂ} {f : v.Domain → ℂ} {z : v.Domain}
    (hf : z ∈ v.interior → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (b : v.Domain → ℝ) :
    surfaceOperator v X (fun z => partlyComplex (b z) (T z)) f z = surfaceOperator v X T f z -
      b z / 2 * (surfaceOperator v X T f z + I * surfaceOperator v X T (fun z => I * f z) z) := by
  by_cases hz : z ∈ v.punctures
  · have h (S : v.Domain → ℂ →L[ℝ] ℂ) (f : v.Domain → ℂ) : surfaceOperator v X S f z = 0 :=
      if_pos hz
    simp only [h]
    ring
  obtain ⟨L, hL, h1⟩ := surfaceOperator_of_mem (X := X) (T := T) (f := f) hz
  obtain ⟨L₁, hL₁, h2⟩ := surfaceOperator_of_mem (X := X) (T := T) (f := fun z => I * f z) hz
  obtain ⟨L₂, hL₂, h3⟩ :=
    surfaceOperator_of_mem (X := X) (T := fun z => partlyComplex (b z) (T z)) (f := f) hz
  obtain rfl : L₂ = L := hL₂.trans hL.symm
  have h4 (w : ℂ) : L₁ w = I * L₂ w := by
    have h5 := ((ContinuousLinearMap.mul ℝ ℂ I).hasMFDerivAt.comp z (hf hz).hasMFDerivAt).mfderiv
    rw [hL₁, hL]
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L w) h5
  rw [h1, h2, h3, h4, h4, partlyComplex]
  simp only [mulI, smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, real_smul, smul_eq_mul]
  push_cast
  linear_combination b z / 2 * (L₂ (X z) + I * L₂ (I * X z)) * I_mul_I

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The deformed normal operator** of a framed curve. -/
theorem IsFramedCurve.normalOperator_eq_partlyComplex (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
    {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
    {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hv : IsFramedCurve α J v σ l e X T A) (b : v.Domain → ℝ)
    {f : v.Domain → ℂ} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) :
    normalOperator α J (fun _ : Unit => v) (fun _ => b) (frameSection α J v e f) =
      frameForm α J v e X (surfaceOperator v X (fun z => partlyComplex (b z) (T z)) f) := by
  have : T2Space v.Domain := hv.isCurve.2.1
  have h0 (η : SectionAlong fun _ : Unit => v) :
      normalOperator α J (fun _ : Unit => v) 0 η = normalEquation α J (fun _ : Unit => v) η := by
    refine funext fun k => funext fun z => ContinuousLinearMap.ext fun w => ?_
    simp [normalOperator]
  have hIf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => I * f z) v.interior :=
    (ContinuousLinearMap.mul ℝ ℂ I).contMDiff.comp_contMDiffOn hf
  have h1 := (h0 _).symm.trans (hv.normalOperator_eq f hf)
  have h2 := (h0 _).symm.trans (hv.normalOperator_eq _ hIf)
  have h3 : rotateSection α J (fun _ : Unit => v) (frameSection α J v e f) =
      frameSection α J v e fun z => I * f z :=
    funext fun _ => funext fun z => complexStructure_complexLine hα hJ _ _ _
  refine funext fun k => funext fun z => ContinuousLinearMap.ext fun a => ?_
  have h4 : surfaceOperator v X (fun z => partlyComplex (b z) (T z)) f z = _ :=
    surfaceOperator_partlyComplex (fun hz => (hf.contMDiffAt
      (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)) b
  rw [normalOperator, h3, h1, h2]
  let E := complexLine α J (v.map z).2 (e z)
  set c := conj ((X z)⁻¹ * a)
  change E (surfaceOperator v X T f z * c) - (b z / 2) • (E (surfaceOperator v X T f z * c) +
    complexStructure α J (v.map z).2 (E (surfaceOperator v X T (fun z => I * f z) z * c))) =
      E (surfaceOperator v X (fun z => partlyComplex (b z) (T z)) f z * c)
  rw [complexStructure_complexLine hα hJ, ← map_add, ← map_smul, ← map_sub, h4, real_smul]
  push_cast
  exact congrArg E (by ring)

/-- **Normal sections and forms along framed curves as functions.** -/
theorem exists_isIdentification_frames [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) {ι : Type*}
    {u : ι → Parametrisation M} {σ : (k : ι) → (u k).Domain → ℤˣ} {l : (k : ι) → (u k).Domain → ℤ}
    {E : (k : ι) → (u k).Domain → ℝ × Space} {X : (k : ι) → (u k).Domain → ℂ}
    {T : (k : ι) → (u k).Domain → ℂ →L[ℝ] ℂ} {A : (k : ι) → (u k).Domain → ℝ → ℂ →L[ℝ] ℂ}
    (h : ∀ k, IsFramedCurve α J (u k) (σ k) (l k) (E k) (X k) (T k) (A k)) {n : ℕ}
    (e : Fin n ≃ ι) : ∃ (F : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] SectionAlong u)
      (G : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] FormAlong u),
      (∀ f i z, F f (e i) z = complexLine α J ((u (e i)).map z).2 (E (e i) z) (f ⟨i, z⟩)) ∧
      (∀ f i z a, G f (e i) z a = complexLine α J ((u (e i)).map z).2 (E (e i) z)
        (f ⟨i, z⟩ * conj ((X (e i) z)⁻¹ * a))) ∧
      IsIdentification F G (surfaceSpace (sumCurve e u) (onSum e σ))
        (surfaceSpace (sumCurve e u) (onSum e σ)) (surfaceForms (sumCurve e u))
        (normalSections α J u) (normalTargets α J u) (normalForms u) ∧
      ∀ (b : (k : ι) → (u k).Domain → ℝ), ∀ f ∈ surfaceSpace (sumCurve e u) (onSum e σ),
        let D := surfaceOperator (sumCurve e u) (onSum e X)
          (fun z => partlyComplex (onSum e b z) (onSum e T z)) f
        normalOperator α J u b (F f) = G D ∧
          (G D ∈ normalTargets α J u → D ∈ surfaceSpace (sumCurve e u) (onSum e σ)) := by
  obtain ⟨F, hF⟩ := exists_linearMap_onSum (e := e) (u := u) fun k =>
    ({ toFun := fun f => frameSection α J (u k) (E k) f ()
       map_add' := fun f g => congrFun (frameSection_add α J (u k) (E k) f g) ()
       map_smul' := fun c f => congrFun (frameSection_smul α J (u k) (E k) c f) () } :
      ((u k).Domain → ℂ) →ₗ[ℝ] (u k).Domain → ℝ × Space)
  obtain ⟨G, hG⟩ := exists_linearMap_onSum (e := e) (u := u) fun k =>
    LinearMap.proj () ∘ₗ frameFormMap α J (u k) (E k) (X k)
  replace hF (f i) : F f (e i) =
    frameSection α J (u (e i)) (E (e i)) (fun z => f ⟨i, z⟩) () := hF f i
  replace hG (f i) : G f (e i) =
    frameForm α J (u (e i)) (E (e i)) (X (e i)) (fun z => f ⟨i, z⟩) () := hG f i
  have hI := isIdentification_onSum hF hG fun k => (h k).bijOn hα hn hJ
  have hG' (f i z a) : G f (e i) z a = complexLine α J ((u (e i)).map z).2 (E (e i) z)
      (f ⟨i, z⟩ * conj ((X (e i) z)⁻¹ * a)) :=
    congrArg (fun L : (u (e i)).Domain → ℂ →L[ℝ] ℝ × Space => L z a) (hG f i)
  refine ⟨F, G, fun f i z => congrFun (hF f i) z, hG', hI, fun b f hf => ⟨?_, fun hD => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := surjective_onSum f
    funext k
    obtain ⟨i, rfl⟩ := e.surjective k
    refine (congrArg (fun η => normalOperator α J (fun _ : Unit => u (e i)) (fun _ => b (e i))
      (fun _ => η) ()) (hF _ i)).trans ((congrFun ((h (e i)).normalOperator_eq_partlyComplex hα hJ
        (b (e i)) (onSum_mem_surfaceFields.1 hf _).2.1) ()).trans ?_)
    exact ((congrArg (fun q => G q (e i)) (surfaceOperator_onSum (e := e)
      (T := fun k z => partlyComplex (b k z) (T k z)))).trans (hG _ i)).symm
  · obtain ⟨g, hg, h1⟩ := hI.bijOn'.surjOn hD
    refine (congrArg (· ∈ surfaceSpace (sumCurve e u) (onSum e σ)) (funext fun ⟨i, z⟩ => ?_)).mp hg
    by_cases hz : toSum e u i z ∈ (sumCurve e u).punctures
    · exact (hg.1 _ hz).trans (if_pos hz).symm
    have hz' : z ∈ (u (e i)).interior := toSum_mem_interior.1 hz
    have h2 := congrArg (fun η : FormAlong u => quotientMap α J ((u (e i)).map z).2 (E (e i) z)
      (η (e i) z (X (e i) z))) h1
    have h3 := (h (e i)).isSurfaceField.ne_zero z hz'
    simpa only [hG', quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ ((h _).ne_zero z hz'),
      inv_mul_cancel₀ h3, map_one, mul_one] using h2

end FarFloer.Taubes

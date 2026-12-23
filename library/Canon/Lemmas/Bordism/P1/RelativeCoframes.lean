/-
The relative first Pontryagin class of a p₁-structure from two complex coframes.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CoframeClass
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ConjugateForms
import Canon.Lemmas.Bordism.P1.RelativeClassUnique

/-!
# The relative first Pontryagin class of a p₁-structure from two complex coframes

Let `W` be a compact oriented four-manifold bounded by `M`, and `E` the complex bundle over `W/M` to
which the complexified tangent bundle of `W` descends by the outward normal and a p₁-structure `α`
on `M`.  Complex coordinates of the tangent vectors of `W` which along `M` are those given by the
outward normal and `α` descend to `E`.  So two smooth families `T` and `T'` of complex coframes with
the last two forms in common, of which `T` is independent near `M` and given there by the outward
normal and `α`, determine the class `c₂(E)` relative to the set where `T` is independent: where `T'`
is independent, it is given by the coefficients of the second form of `T` at the first two forms of
`T'`.

## Main results

* `BordismB.complexifyForm`: the complex linear form on `T ⊗ ℂ` of a real linear map `T → ℂ`.
* `BordismB.CollapsedComplexTangentBundle.exists_descended`: coframes descend.
* `BordismB.CollapsedComplexTangentBundle.exists_relative_chernClass`: the relative class.
-/

open AlgebraicTopology Bundle KTheory Manifold Module Set
open ComparisonTheorems.FramingNumber
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

section Fibre

variable {T : Type} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]

/-- The complex linear form on `T ⊗ ℂ` given by a real linear map `T → ℂ`. -/
def complexifyForm (φ : T →L[ℝ] ℂ) : Complexified T →ₗ[ℂ] ℂ where
  toFun L := L (Complex.reCLM.comp φ) + Complex.I * L (Complex.imCLM.comp φ)
  map_add' L L' := by
    rw [add_apply, add_apply]
    ring
  map_smul' c L := by
    rw [smul_apply, smul_apply, RingHom.id_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring

/-- Its value on the vector `v ⊗ 1`. -/
theorem complexifyForm_realVector [ContinuousSMul ℝ T] (φ : T →L[ℝ] ℂ) (v : T) :
    complexifyForm φ (realVector v) = φ v := by
  change ((φ v).re : ℂ) + Complex.I * ((φ v).im : ℂ) = φ v
  rw [mul_comm]
  exact Complex.re_add_im _

/-- Linear forms whose values at the images of vectors are those of independent ones are
independent. -/
theorem linearIndependent_linearForms {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {n : ℕ}
    {φ : Fin n → T →L[ℝ] ℂ} (hφ : LinearIndependent ℂ φ) (L : T → V') {ψ : Fin n → V' →ₗ[ℂ] ℂ}
    (h : ∀ i v, ψ i (L v) = φ i v) : LinearIndependent ℂ ψ := by
  refine Fintype.linearIndependent_iff.2 fun c hc => Fintype.linearIndependent_iff.1 hφ c ?_
  ext v
  have h0 := DFunLike.congr_fun hc (L v)
  simpa [h] using h0

end Fibre

/-- A continuous family of linear forms on a complex bundle gives one on every bundle to which it is
mapped by isomorphisms of the fibres. -/
theorem isContinuousLinearForm_comp_symm {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace Y] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℂ G E]
    (Φ : BundleMap ℂ F V G E) {φ : ∀ x, V x →ₗ[ℂ] ℂ}
    (hφ : Continuous fun p : TotalSpace F V => φ p.proj p.2) {g : Y → X} (hg : Continuous g) :
    IsContinuousLinearForm G (fun y => Φ.baseMap (g y))
      fun y => (φ (g y)).comp (Φ.fiberEquiv (g y)).symm.toLinearMap := fun _ hs =>
  hφ.comp (continuous_iff_continuousAt.2 fun _ =>
    BundleMap.continuousAt_fiberEquiv_symm Φ hg.continuousAt hs.continuousAt)

/-- A continuous family of complex-valued one-forms on a real bundle gives a continuous family of
linear forms on its complexification. -/
theorem continuous_complexifyForm {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : X → Type} [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    {φ : ∀ x, V x →L[ℝ] ℂ} (hφ : Continuous fun p : TotalSpace F V => φ p.proj p.2) :
    Continuous fun p : TotalSpace (Complexified F) (fun x => Complexified (V x)) =>
      complexifyForm (φ p.proj) p.2 := by
  have h : Continuous fun p : TotalSpace (Complexified F) (fun x => Complexified (V x)) =>
      (⟨p.proj, complexifyForm (φ p.proj) p.2⟩ : TotalSpace ℂ (Trivial X ℂ)) :=
    continuous_complexified_total (g := id) (V := Trivial X ℂ) (fun x => complexifyForm (φ x))
      ((Trivial.homeomorphProd X ℂ).symm.continuous.comp
        ((FiberBundle.continuous_proj F V).prodMk
          (hφ.congr fun p => (complexifyForm_realVector (φ p.proj) p.2).symm)))
  exact continuous_snd.comp ((Trivial.homeomorphProd X ℂ).continuous.comp h)

/-- Let the complexification of a real bundle be mapped to a complex bundle by isomorphisms of the
fibres.  A continuous family of complex-valued one-forms on the first gives a continuous family of
linear forms on the second. -/
theorem isContinuousLinearForm_complexifyForm {X B Y : Type} [TopologicalSpace X]
    [TopologicalSpace B] [TopologicalSpace Y] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, ContinuousSMul ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V] {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℂ G E]
    (Φ : BundleMap ℂ (Complexified F) (fun x => Complexified (V x)) G E)
    {φ : ∀ x, V x →L[ℝ] ℂ} (hφ : Continuous fun p : TotalSpace F V => φ p.proj p.2) {g : Y → X}
    (hg : Continuous g) : IsContinuousLinearForm G (fun y => Φ.baseMap (g y))
      fun y => (complexifyForm (φ (g y))).comp (Φ.fiberEquiv (g y)).symm.toLinearMap := by
  let _ : ∀ x, AddCommGroup (Complexified (V x)) := fun _ => ContinuousLinearMap.addCommGroup
  exact isContinuousLinearForm_comp_symm Φ (φ := fun x => complexifyForm (φ x))
    (continuous_complexifyForm hφ) hg

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {W : Bounding (𝓡 3) M o} {α : P1Lift o 0}

namespace CollapsedComplexTangentBundle

variable (X : CollapsedComplexTangentBundle W α)

/-- The linear form on a fibre of the collapsed bundle given by a complex-valued one-form of the
tangent space. -/
def linearForm {x : W.carrier} (φ : TangentSpace boundingCorners x →L[ℝ] ℂ) :
    X.E (collapse W x) →ₗ[ℂ] ℂ :=
  (complexifyForm φ).comp (X.fiberEquiv x).symm.toLinearMap

/-- Its value at the image of a tangent vector. -/
theorem linearForm_fiberEquiv {x : W.carrier} (φ : TangentSpace boundingCorners x →L[ℝ] ℂ)
    (v : TangentSpace boundingCorners x) :
    X.linearForm φ (X.fiberEquiv x (realVector v)) = φ v :=
  (congrArg (complexifyForm φ) ((X.fiberEquiv x).symm_apply_apply _)).trans
    (complexifyForm_realVector φ v)

/-- Linear maps of a fibre that agree at the images of the tangent vectors are equal. -/
theorem hom_ext {x : W.carrier} {P : Type*} [AddCommGroup P] [Module ℂ P]
    {f g : X.E (collapse W x) →ₗ[ℂ] P}
    (h : ∀ v : TangentSpace boundingCorners x,
      f (X.fiberEquiv x (realVector v)) = g (X.fiberEquiv x (realVector v))) : f = g := by
  have h1 := hom_ext_tangent (f := f.comp (X.fiberEquiv x).toLinearMap)
    (g := g.comp (X.fiberEquiv x).toLinearMap) h
  refine LinearMap.ext fun w => ?_
  obtain ⟨L, rfl⟩ := (X.fiberEquiv x).surjective w
  exact DFunLike.congr_fun h1 L

/-- A continuous family of one-forms gives a continuous family of linear forms. -/
theorem isContinuousLinearForm_linearForm
    {φ : ∀ x : W.carrier, TangentSpace boundingCorners x →L[ℝ] ℂ}
    (hφ : Continuous fun p : TangentBundle boundingCorners W.carrier => φ p.proj p.2)
    {Y : Type} [TopologicalSpace Y] {g : Y → W.carrier} (hg : Continuous g) :
    IsContinuousLinearForm (EuclideanSpace ℂ (Fin 4)) (fun y => collapse W (g y))
      fun y => X.linearForm (φ (g y)) := by
  have (x : W.carrier) : ContinuousSMul ℝ (TangentSpace boundingCorners x) :=
    continuousSMul_fibre BoundingModel (TangentSpace boundingCorners) x
  exact isContinuousLinearForm_complexifyForm (F := BoundingModel)
    (V := (TangentSpace boundingCorners : W.carrier → Type)) X.bundleMap hφ hg

/-- **Coframes descend.**  Complex coordinates of the tangent vectors which along the boundary are
those given by the outward normal and the p₁-structure descend to the collapsed bundle. -/
theorem exists_descended {T : ∀ x : W.carrier, TangentSpace boundingCorners x →L[ℝ] (Fin 4 → ℂ)}
    (hT : ∀ i, Continuous fun p : TangentBundle boundingCorners W.carrier => T p.proj p.2 i)
    (hα : ∀ p w, T (W.collar (halfLineMk 0, p)) w = collarValue W α (halfLineMk 0, p) w) :
    ∃ ψ : Fin 4 → ∀ b, X.E b →ₗ[ℂ] ℂ,
      (∀ i, IsContinuousLinearForm (EuclideanSpace ℂ (Fin 4)) id (ψ i)) ∧
      (∀ i x v, ψ i (collapse W x) (X.fiberEquiv x (realVector v)) = T x v i) ∧
      ∀ i z, ψ i (collapsePoint _) (X.framePoint z) = z i := by
  have key : ∀ b, ∃ ψ : X.E b →ₗ[ℂ] (Fin 4 → ℂ), (∀ x v (w : X.E b),
      TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) (collapse W x) (X.fiberEquiv x (realVector v)) =
        TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) b w → ψ w = T x v) ∧
      ∀ z (w : X.E b), TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) (collapsePoint _)
        (X.framePoint z) = TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) b w → ψ w = z := by
    have hpt : ∃ ψ : X.E (collapsePoint _) →ₗ[ℂ] (Fin 4 → ℂ), (∀ x v (w : X.E (collapsePoint _)),
      TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) (collapse W x) (X.fiberEquiv x (realVector v)) =
        TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) (collapsePoint _) w → ψ w = T x v) ∧
      ∀ z (w : X.E (collapsePoint _)), TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) (collapsePoint _)
        (X.framePoint z) = TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) (collapsePoint _) w →
          ψ w = z := by
      refine ⟨X.framePoint.symm, fun x v w h => ?_, fun z w h => ?_⟩
      · obtain ⟨p, rfl⟩ := exists_collar_zero
          (collapseIncl_eq_point_iff.1 (congrArg TotalSpace.proj h))
        rw [← TotalSpace.mk_inj.1 ((X.fiberEquiv_collar p v).symm.trans h), hα]
        exact X.framePoint.symm_apply_apply _
      · rw [← TotalSpace.mk_inj.1 h]
        exact X.framePoint.symm_apply_apply _
    refine collapse_cases (fun x₀ => ?_) hpt
    by_cases hx₀ : x₀ ∈ boundingCorners.boundary W.carrier
    · exact (collapseIncl_of_mem hx₀).symm ▸ hpt
    · refine ⟨LinearMap.pi fun i => X.linearForm
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) i).comp (T x₀)),
        fun x v w h => ?_, fun z w h => absurd
          (collapseIncl_eq_point_iff.1 (congrArg TotalSpace.proj h).symm) hx₀⟩
      obtain rfl := (collapseIncl_eq_iff.1 (congrArg TotalSpace.proj h)).resolve_right
        fun h => hx₀ h.2
      rw [← TotalSpace.mk_inj.1 h]
      exact funext fun i => X.linearForm_fiberEquiv _ v
  choose ψ hψ hψ' using key
  have h1 : ∀ x v, ψ (collapse W x) (X.fiberEquiv x (realVector v)) = T x v := fun x v =>
    hψ _ x v _ rfl
  refine ⟨fun i b => (LinearMap.proj i).comp (ψ b), fun i s hs => ?_,
    fun i x v => congrFun (h1 x v) i, fun i z => congrFun (hψ' _ z _ rfl) i⟩
  refine continuousOn_univ.1 ((continuousOn_collapse_iff isOpen_univ).2
    (Continuous.continuousOn ?_))
  refine (X.isContinuousLinearForm_linearForm (φ := fun x => (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 4 => ℂ) i).comp (T x)) (hT i) continuous_id _
    (hs.comp (collapse W).continuous)).congr fun x => ?_
  refine DFunLike.congr_fun (X.hom_ext (x := x) fun v => ?_) (s (collapse W x))
  exact (X.linearForm_fiberEquiv _ v).trans (congrFun (h1 x v) i).symm

/-- **The relative class `c₂(TW ⊗ ℂ; α)` from two complex coframes.** -/
theorem exists_relative_chernClass
    {e₀ : relativeCohomology ℤ (CollapsedSpace W) ℤ {collapsePoint _} 4}
    (he₀ : IsChernClass (EuclideanSpace ℂ (Fin 4)) X.E 2
      (relativeCohomology.forget ℤ (CollapsedSpace W) ℤ {collapsePoint _} 4 e₀))
    {T T' : W.carrier → BoundingModel →L[ℝ] (Fin 4 → ℂ)} {U U' : Set W.carrier}
    (hT : ∀ x, IsSmoothCoframeAt boundingCorners T x)
    (hT' : ∀ x, IsSmoothCoframeAt boundingCorners T' x)
    (h2 : ∀ x v, T' x v 2 = T x v 2) (h3 : ∀ x v, T' x v 3 = T x v 3)
    (hU : ∀ x ∈ U, (Matrix.of fun i j => T x (boundingBasis j) i).det ≠ 0)
    (hU' : ∀ x ∈ U', (Matrix.of fun i j => T' x (boundingBasis j) i).det ≠ 0)
    (hUU' : U ∪ U' = univ) (hM : boundingCorners.boundary W.carrier ⊆ U)
    (hα : ∀ p w, T (W.collar (halfLineMk 0, p)) w = collarValue W α (halfLineMk 0, p) w) :
    ∃ e : relativeCohomology ℤ W.carrier ℤ U 4,
      relativeCohomology.map ℤ ℤ 4 (ContinuousMap.id W.carrier) hM e =
        relativeCohomology.map ℤ ℤ 4 (collapse W) (fun _ hx => collapseIncl_of_mem hx) e₀ ∧
      ∀ {S : Set U'} (hS : MapsTo Subtype.val S U) (f : C(U', Fin 2 → ℂ))
        (_ : ∀ x : U', f x = secondRow T T' x) (hf : MapsTo f S {0}ᶜ),
        relativeCohomology.map ℤ ℤ 4 (⟨Subtype.val, continuous_subtype_val⟩ : C(U', W.carrier))
            hS e = relativeCohomology.map ℤ ℤ 4 f hf (relativeCohomology.complexGenerator 2) := by
  have := t2Space_collapse (isClosed_boundary W)
  have hcont : ∀ {T : W.carrier → BoundingModel →L[ℝ] (Fin 4 → ℂ)}
      (_ : ∀ x, IsSmoothCoframeAt boundingCorners T x) (i : Fin 4),
      Continuous fun p : TangentBundle boundingCorners W.carrier => T p.proj p.2 i := fun hT i =>
    isContinuousForm_coframe hT (FiberBundle.continuous_proj BoundingModel _) i
      (fun p : TangentBundle boundingCorners W.carrier => p.2) continuous_id
  obtain ⟨ψ, hψc, hψ, hψ0⟩ := X.exists_descended (T := T) (hcont hT) hα
  have hli0 : LinearIndependent ℂ fun i => ψ i (collapsePoint _) :=
    Fintype.linearIndependent_iff.2 fun c hc i => by
      have h := DFunLike.congr_fun hc (X.framePoint (Pi.single i 1))
      simpa [hψ0, Pi.single_apply] using h
  have hliU : ∀ x ∈ U, LinearIndependent ℂ fun i => ψ i (collapse W x) := fun x hx =>
    linearIndependent_linearForms (linearIndependent_of_coframeDet_ne_zero boundingBasis (hU x hx))
      (fun v => X.fiberEquiv x (realVector v)) fun i v => hψ i x v
  let θ (i : Fin 4) (x : W.carrier) : TangentSpace boundingCorners x →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) i).comp (T' x)
  have hliU' : ∀ x ∈ U', LinearIndependent ℂ ![ψ 2 (collapse W x), ψ 3 (collapse W x),
      X.linearForm (θ 0 x), X.linearForm (θ 1 x)] := fun x hx =>
    linearIndependent_linearForms ((linearIndependent_of_coframeDet_ne_zero boundingBasis
      (hU' x hx)).comp ![2, 3, 0, 1] (by decide)) (fun v => X.fiberEquiv x (realVector v))
        fun i v => by
          fin_cases i
          exacts [(hψ 2 x v).trans (h2 x v).symm, (hψ 3 x v).trans (h3 x v).symm,
            X.linearForm_fiberEquiv _ v, X.linearForm_fiberEquiv _ v]
  let φ : Fin 3 → ∀ b, X.E b →ₗ[ℂ] ℂ := fun i => ψ (![2, 3, 1] i)
  have hφ : ∀ b, (LinearIndependent ℂ fun i => ψ i b) → LinearIndependent ℂ ![φ 0 b, φ 1 b] ∧
      LinearIndependent ℂ ![φ 0 b, φ 1 b, φ 2 b] := fun b h => by
    refine ⟨?_, ?_⟩
    · convert h.comp ![2, 3] (by decide) using 1
      exact funext fun i => by fin_cases i <;> rfl
    · convert h.comp ![2, 3, 1] (by decide) using 1
      exact funext fun i => by fin_cases i <;> rfl
  have hli : ∀ b, LinearIndependent ℂ ![φ 0 b, φ 1 b] := by
    refine collapse_cases (fun x => ?_) (hφ _ hli0).1
    rcases (hUU' ▸ mem_univ x : x ∈ U ∪ U') with hx | hx
    · exact (hφ _ (hliU x hx)).1
    · convert (hliU' x hx).comp ![0, 1] (by decide) using 1
      exact funext fun i => by fin_cases i <;> rfl
  let A' : Set (CollapsedSpace W) := {b | LinearIndependent ℂ ![φ 0 b, φ 1 b, φ 2 b]}
  have hA' : MapsTo (collapse W) U A' := fun x hx => (hφ _ (hliU x hx)).2
  have hpt : MapsTo (ContinuousMap.id (CollapsedSpace W)) {collapsePoint _} A' := by
    rintro _ rfl
    exact (hφ _ hli0).2
  obtain ⟨e', he', h⟩ := exists_relative_chernClass_linearForms (EuclideanSpace ℂ (Fin 4))
    (finrank_euclideanSpace_fin) he₀ (φ := φ) (fun i => hψc _) hli (A := A') fun b hb => hb
  refine ⟨relativeCohomology.map ℤ ℤ 4 (collapse W) hA' e', ?_, fun {S} hS f hf' hf => ?_⟩
  · have h3 : Subsingleton
        (singularCohomologyB ℤ ↥({collapsePoint _} : Set (CollapsedSpace W)) ℤ 3) :=
      subsingleton_singularCohomology_of_contractibleSpace ℤ _ ℤ (by norm_num)
    have h4 : Subsingleton
        (singularCohomologyB ℤ ↥({collapsePoint _} : Set (CollapsedSpace W)) ℤ (3 + 1)) :=
      subsingleton_singularCohomology_of_contractibleSpace ℤ _ ℤ (by norm_num)
    have h0 : relativeCohomology.map ℤ ℤ 4 (ContinuousMap.id _) hpt e' = e₀ :=
      (relativeCohomology.forget_bijective_of_subsingleton ℤ ℤ).1
        ((relativeCohomology.forget_map_id ℤ ℤ 4 hpt e').trans he')
    have hM' : MapsTo (collapse W) (boundingCorners.boundary W.carrier) {collapsePoint _} :=
      fun _ hx => collapseIncl_of_mem hx
    have hMA' : MapsTo ((collapse W).comp (ContinuousMap.id W.carrier))
      (boundingCorners.boundary W.carrier) A' := hA'.comp hM
    rw [← h0]
    exact (relativeCohomology.map_map ℤ ℤ 4 (collapse W) (ContinuousMap.id _) hA' hM e'
      hMA').trans (relativeCohomology.map_map ℤ ℤ 4 (ContinuousMap.id _) (collapse W) hpt hM' e'
        hMA').symm
  · let ι : C(U', W.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
    refine (relativeCohomology.map_map ℤ ℤ 4 (collapse W) ι hA' hS e' (hA'.comp hS)).trans ?_
    refine h ((collapse W).comp ι) (hA'.comp hS) (fun i y => X.linearForm (θ (![0, 1] i) y))
      (fun i => X.isContinuousLinearForm_linearForm (φ := θ (![0, 1] i)) (hcont hT' _)
        continuous_subtype_val) (fun y => hliU' y y.2) f hf
      (fun y => frameChange T' T y (Pi.single 2 1) 1)
      (fun y => frameChange T' T y (Pi.single 3 1) 1) fun y => X.hom_ext fun v => ?_
    have h1 := apply_one_eq_secondRow (hU' y y.2) (h2 y) (h3 y) v
    rw [← hf'] at h1
    have e (i : Fin 4) : X.linearForm (θ i y) (X.fiberEquiv y (realVector v)) = T' y v i :=
      X.linearForm_fiberEquiv _ v
    exact (hψ 1 y v).trans (h1.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg (f y 0 * ·) (e 0)) (congrArg (f y 1 * ·) (e 1))) (congrArg₂ (· + ·)
        (congrArg (_ * ·) (hψ 2 y v)) (congrArg (_ * ·) (hψ 3 y v)))).symm)

end CollapsedComplexTangentBundle

end BordismB

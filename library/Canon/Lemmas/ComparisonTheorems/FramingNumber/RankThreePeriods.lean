/-
The periods of the first Pontryagin form of a real bundle of rank three from complex sections.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ColumnTransition
import Canon.Lemmas.ComparisonTheorems.FramingNumber.FormDegree
import Canon.Lemmas.ComparisonTheorems.FramingNumber.SectionsClass
import Canon.Lemmas.ComparisonTheorems.FramingNumber.TwoPrimitives
import Canon.Lemmas.Manifold.ChernWeil.FramePrimitive
import Canon.Lemmas.Manifold.ChernWeil.RealForm

/-!
# The first Pontryagin form and complex sections

Let `Z` be a real vector bundle of rank three with the group `SO(3)` and `s₀`, `s₁`, `s₂` sections
of its complexification such that at each point `s₀` is independent of `s₁` or of `s₂`.  The
integrals of the first Pontryagin form of a connection over the four-cycles are minus the values of
the second Chern class of the complexification.

## Main results

* `ComparisonTheorems.FramingNumber.exists_chainIntegral_eq_neg_evalChain`
-/

open AlgebraicTopology Bundle ChernWeil Filter Manifold Matrix Module Set TopologicalSpace
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {ι : Type*}
  {Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin 3)) ι} [Z.IsContMDiff I ∞]
  {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N] {j : N → M}

/-- **The periods of the first Pontryagin form from two complex frames** are integrals of the cubic
form of the change of frame. -/
theorem exists_chainIntegral_eq_realCubicForm {n : ℕ}
    {Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin n)) ι} [Z.IsContMDiff I ∞]
    {A : FrameForms I Z} (htr : ∀ i, ∀ x ∈ Z.baseSet i, ∀ v : TangentSpace I x,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (A.form i x v) = 0)
    {κ : Type*} [Fintype κ] {η : (q : ℕ) → (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : A.connection.IsRealChernWeilForm (MvPolynomial.C (-(1 / (8 * π ^ 2))) *
      ∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i) : MvPolynomial (κ × κ) ℝ) η)
    (hj : ContMDiff J I ∞ j) {O O' U : Opens N} (hcov : (O : Set N) ∪ O' = univ)
    (hO : U ≤ O) (hO' : U ≤ O') (hU : O ⊓ O' ≤ U)
    {T : ι → O → Matrix (Fin n) (Fin n) ℂ} {T' : ι → O' → Matrix (Fin n) (Fin n) ℂ}
    (hT : IsComplexFrame J Z (fun y : O => j y) T) (hT' : IsComplexFrame J Z (fun y : O' => j y) T')
    {c : SmoothSimplex J N 4 →₀ ℤ} (hc : chainBoundary 3 c = 0) :
    ∃ (b : SmoothSimplex J O' 4 →₀ ℤ) (z : SmoothSimplex J U 3 →₀ ℤ),
      pushChain (contMDiff_subtype_val (I := J) (n := ∞) (U := U)) 3 z =
        pushChain (contMDiff_subtype_val (I := J) (n := ∞) (U := O')) 3 (chainBoundary 3 b) ∧
      chainBoundary 2 z = 0 ∧
      HomologousRel (O : Set N)
        (singularChainPush 4 (opensIncl O') (toSingularChain 4 b)) (toSingularChain 4 c) ∧
      ∀ g : Gauge.GaugeTransformation J U (Gauge.specialLinearMker n),
        (∀ i (y : U), j y ∈ Z.baseSet i →
          T i (Opens.inclusion hO y) = T' i (Opens.inclusion hO' y) * g y) →
        chainIntegral J (pullback J I j (η 4)) c =
          -(1 / (24 * π ^ 2)) * chainIntegral J (Gauge.realCubicForm Complex.reCLM g) z := by
  have hjO (V : Opens N) : ContMDiff J I ∞ fun y : V => j y := hj.comp contMDiff_subtype_val
  obtain ⟨θ, hθ, hdθ⟩ := A.exists_primitive_of_frame htr (hjO O) hT hη
  obtain ⟨θ', hθ', hdθ'⟩ := A.exists_primitive_of_frame htr (hjO O') hT' hη
  obtain ⟨b, z, hzb, hz, hbc, hint⟩ := exists_chain_chainIntegral_eq_sub (I := J) (k := 2) hcov
    hO hO' hU hc
  refine ⟨b, z, hzb, hz, hbc, fun g hg => ?_⟩
  have hφ := contMDiff_inclusion (I := J) (n := ∞) hO
  have hφ' := contMDiff_inclusion (I := J) (n := ∞) hO'
  have hη4 := hη.isSmoothForm 4
  have hd (V : Opens N) (β : (y : V) → TangentSpace J y [⋀^Fin 3]→L[ℝ] ℝ)
      (hβ : extDeriv J β = pullback J I (fun y : V => j y) (η 4)) :
      extDeriv J β = pullback J J (Subtype.val : V → N) (pullback J I j (η 4)) :=
    hβ.trans (funext fun y => (pullback_pullback_apply
      ((contMDiff_subtype_val (n := ∞) y).mdifferentiableAt (by simp))
      ((hj y).mdifferentiableAt (by simp)) (η 4)).symm)
  have h1 := hint (pullback J I j (η 4)) _ _ (hη4.pullback hj)
    (by rw [extDeriv_pullback hη4 hj, hη.extDeriv_eq_zero, pullback_zero])
    ((θ.isSmoothForm_csFormOf_comp Complex.reCLM (2 / 3)).const_smul _)
    ((θ'.isSmoothForm_csFormOf_comp Complex.reCLM (2 / 3)).const_smul _) (hd O _ hdθ)
    (hd O' _ hdθ')
  have h2 := A.chainIntegral_csFormOf_of_frames (hjO U).continuous (hT'.comp hφ')
    (A.comap_apply_of_frame (hjO O) hT hθ hφ) (A.comap_apply_of_frame (hjO O') hT' hθ' hφ') hg hz
    Complex.reCLM
  rw [Gauge.Connection.csFormOf_comap, Gauge.Connection.csFormOf_comap] at h2
  rw [h1, pullback_smul, pullback_smul, chainIntegral_const_smul, chainIntegral_const_smul, h2]
  have hpi := Real.pi_ne_zero
  field_simp
  ring

/-- **The periods of the first Pontryagin form from three complex sections** are integrals over the
three-sphere along the coefficients of the second section in the frame of the third. -/
theorem exists_chainIntegral_eq_sphereDirection
    (hZ : ∀ i k, ∀ x ∈ Z.baseSet i ∩ Z.baseSet k, (∀ w, ‖Z.coordChange i k x w‖ = ‖w‖) ∧
      LinearMap.det (Z.coordChange i k x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1)
    {A : FrameForms I Z} (htr : ∀ i, ∀ x ∈ Z.baseSet i, ∀ v : TangentSpace I x,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (A.form i x v) = 0)
    {κ : Type*} [Fintype κ] {η : (q : ℕ) → (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : A.connection.IsRealChernWeilForm (MvPolynomial.C (-(1 / (8 * π ^ 2))) *
      ∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i) : MvPolynomial (κ × κ) ℝ) η)
    (hj : ContMDiff J I ∞ j) {s : Fin 3 → ι → N → Fin 3 → ℂ}
    (hs : ∀ k, IsComplexSection J Z j (s k)) {O O' U : Opens N} (hcov : (O : Set N) ∪ O' = univ)
    (hO : U ≤ O) (hO' : U ≤ O') (hU : O ⊓ O' ≤ U)
    (h : ∀ y ∈ O, ∀ i, j y ∈ Z.baseSet i → LinearIndependent ℂ ![s 0 i y, s 1 i y])
    (h' : ∀ y ∈ O', ∀ i, j y ∈ Z.baseSet i → LinearIndependent ℂ ![s 0 i y, s 2 i y])
    {f : O' → Fin 3 → ℂ} (hf : ∀ i (y : O'), j y ∈ Z.baseSet i →
      s 1 i y = crossFrame (s 0 i y) (s 2 i y) *ᵥ f y)
    {c : SmoothSimplex J N 4 →₀ ℤ} (hc : chainBoundary 3 c = 0) :
    ∃ (b : SmoothSimplex J O' 4 →₀ ℤ) (z : SmoothSimplex J U 3 →₀ ℤ),
      pushChain (contMDiff_subtype_val (I := J) (n := ∞) (U := U)) 3 z =
        pushChain (contMDiff_subtype_val (I := J) (n := ∞) (U := O')) 3 (chainBoundary 3 b) ∧
      HomologousRel (O : Set N)
        (singularChainPush 4 (opensIncl O') (toSingularChain 4 b)) (toSingularChain 4 c) ∧
      chainIntegral J (pullback J I j (η 4)) c = -(1 / (2 * π ^ 2)) *
        chainIntegral J (pullback J 𝓘(ℝ, Fin 4 → ℝ) (fun y : U => sphereDirection
          ![f (Opens.inclusion hO' y) 1, f (Opens.inclusion hO' y) 2])
            (coordForm RadialCone.sphereForm)) z := by
  have hT : IsComplexFrame J Z (fun y : O => j y) fun i y => crossFrame (s 0 i y) (s 1 i y) :=
    ((hs 0).comp contMDiff_subtype_val).isComplexFrame_crossFrame hZ
      ((hs 1).comp contMDiff_subtype_val) fun i y hi => h y y.2 i hi
  have hT' : IsComplexFrame J Z (fun y : O' => j y) fun i y => crossFrame (s 0 i y) (s 2 i y) :=
    ((hs 0).comp contMDiff_subtype_val).isComplexFrame_crossFrame hZ
      ((hs 2).comp contMDiff_subtype_val) fun i y hi => h' y y.2 i hi
  obtain ⟨b, z, hzb, hz, hbc, hint⟩ := exists_chainIntegral_eq_realCubicForm htr hη hj hcov hO hO'
    hU hT hT' hc
  refine ⟨b, z, hzb, hbc, ?_⟩
  have hφ := contMDiff_inclusion (I := J) (n := ∞) hO
  have hφ' := contMDiff_inclusion (I := J) (n := ∞) hO'
  have hjU : ContMDiff J I ∞ fun y : U => j y := hj.comp contMDiff_subtype_val
  obtain ⟨g, hg⟩ := (hT.comp hφ).exists_eq_mul hjU.continuous (hT'.comp hφ')
  have key (y : U) (k : Fin 3) {w : Fin 3 → ℂ} (hw :
      crossFrame (s 0 (Z.indexAt (j y)) y) (s 1 (Z.indexAt (j y)) y) *ᵥ Pi.single k 1 =
        crossFrame (s 0 (Z.indexAt (j y)) y) (s 2 (Z.indexAt (j y)) y) *ᵥ w) (i : Fin 3) :
      g y i k = w i := by
    have hi := Z.mem_baseSet_at (j y)
    have h1 := hT'.det_eq_one (Z.indexAt (j y)) (Opens.inclusion hO' y) hi
    have h2 := congrArg (· *ᵥ Pi.single k (1 : ℂ)) (hg _ y hi)
    have h3 (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.det = 1) {v w : Fin 3 → ℂ}
        (h : A *ᵥ v = A *ᵥ w) : v = w := by
      have h4 := congrArg (A.adjugate *ᵥ ·) h
      simpa [mulVec_mulVec, adjugate_mul, hA] using h4
    have h5 : (g y : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ Pi.single k 1 = w :=
      h3 _ h1 ((mulVec_mulVec _ _ _).trans (h2.symm.trans hw))
    rw [← h5, mulVec_single_one]
    rfl
  have hcol (y : U) (i : Fin 3) : g y i 0 = if i = 0 then 1 else 0 := by
    refine (key y 0 (w := Pi.single 0 1) ?_ i).trans (Pi.single_apply _ _ _)
    rw [crossFrame_mulVec_single_zero, crossFrame_mulVec_single_zero]
  have hsec (y : U) (i : Fin 3) : g y i 1 = f (Opens.inclusion hO' y) i := by
    refine key y 1 ?_ i
    rw [crossFrame_mulVec_single_one]
    exact hf _ (Opens.inclusion hO' y) (Z.mem_baseSet_at _)
  rw [hint g hg, chainIntegral_realCubicForm_of_column g hcol hz]
  simp only [hsec]
  have hpi := Real.pi_ne_zero
  field_simp
  ring

/-- **The periods of the first Pontryagin form from complex sections.** -/
theorem exists_chainIntegral_eq_neg_evalChain
    (hZ : ∀ i k, ∀ x ∈ Z.baseSet i ∩ Z.baseSet k, (∀ w, ‖Z.coordChange i k x w‖ = ‖w‖) ∧
      LinearMap.det (Z.coordChange i k x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1)
    {A : FrameForms I Z} (htr : ∀ i, ∀ x ∈ Z.baseSet i, ∀ v : TangentSpace I x,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (A.form i x v) = 0)
    {κ : Type*} [Fintype κ] {η : (q : ℕ) → (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : A.connection.IsRealChernWeilForm (MvPolynomial.C (-(1 / (8 * π ^ 2))) *
      ∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i) : MvPolynomial (κ × κ) ℝ) η)
    (hj : ContMDiff J I ∞ j) {s : Fin 3 → ι → N → Fin 3 → ℂ}
    (hs : ∀ k, IsComplexSection J Z j (s k))
    (hli : ∀ y, LinearIndependent ℂ ![s 0 (Z.indexAt (j y)) y, s 1 (Z.indexAt (j y)) y] ∨
      LinearIndependent ℂ ![s 0 (Z.indexAt (j y)) y, s 2 (Z.indexAt (j y)) y])
    {p : singularCohomologyB ℤ M ℤ 4} (hp : IsChernClass (Complexified (EuclideanSpace ℝ (Fin 3)))
      (fun x => Complexified (Z.Fiber x)) 2 p)
    {c : SmoothSimplex J N 4 →₀ ℤ} (hc : chainBoundary 3 c = 0) :
    ∃ (O : Set N) (e : relativeCohomology ℤ N ℤ O 4)
      (hcO : singularChainBoundary N 4 (toSingularChain 4 c) ∈ singularChainsIn N O 3),
      relativeCohomology.forget ℤ N ℤ O 4 e =
        singularCohomologyB.map ℤ ℤ 4 (⟨j, hj.continuous⟩ : C(N, M)) p ∧
      chainIntegral J (pullback J I j (η 4)) c =
        -(relativeCohomology.evalChain ℤ ℤ (toSingularChain 4 c) hcO e : ℤ) := by
  let O : Opens N := ⟨_, (hs 0).isOpen_setOf_linearIndependent hj.continuous (hs 1)⟩
  let O' : Opens N := ⟨_, (hs 0).isOpen_setOf_linearIndependent hj.continuous (hs 2)⟩
  have hcov : (O : Set N) ∪ O' = univ := eq_univ_of_forall hli
  have hT' : IsComplexFrame J Z (fun y : O' => j y) fun i y => crossFrame (s 0 i y) (s 2 i y) :=
    ((hs 0).comp contMDiff_subtype_val).isComplexFrame_crossFrame hZ
      ((hs 2).comp contMDiff_subtype_val) fun i y hi =>
        (hs 0).linearIndependent_of_mem (hs 2) (Z.mem_baseSet_at _) hi y.2
  have hjO' : ContMDiff J I ∞ fun y : O' => j y := hj.comp contMDiff_subtype_val
  obtain ⟨f, hf, hsf⟩ := hT'.exists_eq_mulVec hjO'.continuous
    ((hs 1).comp (contMDiff_subtype_val (U := O')))
  obtain ⟨b, z, hzb, hbc, hint⟩ := exists_chainIntegral_eq_sphereDirection hZ htr hη hj hs hcov
    (inf_le_left : O ⊓ O' ≤ O) inf_le_right le_rfl
    (fun y hy i hi => (hs 0).linearIndependent_of_mem (hs 1) (Z.mem_baseSet_at _) hi hy)
    (fun y hy i hi => (hs 0).linearIndependent_of_mem (hs 2) (Z.mem_baseSet_at _) hi hy) hsf hc
  have hF : ContMDiff J 𝓘(ℝ, Fin 2 → ℂ) ∞ fun y => ![f y 1, f y 2] :=
    contMDiff_pi_space.2 fun k => by
      fin_cases k
      exacts [contMDiff_pi_space.1 hf 1, contMDiff_pi_space.1 hf 2]
  have h0 (y : N) : s 0 (Z.indexAt (j y)) y ≠ 0 :=
    (hli y).elim (fun h => h.ne_zero 0) fun h => h.ne_zero 0
  obtain ⟨e, hFO, he, he'⟩ := exists_relative_chernClass_of_sections hj.continuous hs h0 (O := O)
    (fun _ hy => hy) hT' hsf (F := ⟨_, hF.continuous⟩) (fun _ => rfl) hp
  have hcO : singularChainBoundary N 4 (toSingularChain 4 c) ∈ singularChainsIn N O 3 := by
    rw [singularChainBoundary_toSingularChain, hc, map_zero]
    exact Submodule.zero_mem _
  refine ⟨O, e, hcO, he, ?_⟩
  classical
  let f' (y : N) : Fin 2 → ℂ := if h : y ∈ O' then ![f ⟨y, h⟩ 1, f ⟨y, h⟩ 2] else 0
  have hf' (y : O') : ![f y 1, f y 2] = f' y := by
    simp only [f', dif_pos y.2]
  have hs' (y : N) (hy : y ∈ O') : ContMDiffAt J 𝓘(ℝ, Fin 2 → ℂ) ∞ f' y :=
    (contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : O'))).1
      ((hF _).congr_of_eventuallyEq (Eventually.of_forall fun y => (hf' y).symm))
  have h1 := chainIntegral_sphereDirection_eq_evalChain (U := O ⊓ O') (fun _ hx => hx) hs' hf' hFO
    he' hzb hcO hbc
  have h2 (y : ↑(O ⊓ O')) : ![f (Opens.inclusion inf_le_right y) 1,
      f (Opens.inclusion inf_le_right y) 2] = f' y := hf' (Opens.inclusion inf_le_right y)
  simp only [h2] at hint
  rw [hint, h1]
  have hpi := Real.pi_ne_zero
  field_simp

end ComparisonTheorems.FramingNumber

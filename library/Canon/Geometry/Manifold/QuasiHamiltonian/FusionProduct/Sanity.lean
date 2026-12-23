/-
Tests for doubles, conjugacy class forms and fusion products.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.FusionProduct
import Canon.Geometry.Manifold.QuasiHamiltonian.Sanity
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ConjugacyClass
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Double
import Canon.Lemmas.Geometry.Manifold.Slice.Orbit
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.WordForm
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.FusedWord

/-!
# Tests for fusion products

The double is quasi-Hamiltonian, and so is the fused double; fusion products are associative;
values on the units of the quaternions.
-/

namespace LieGroup.FusionProductSanity

open QuasiHamiltonianSanity QuasiHamiltonian
open scoped Manifold ContDiff Quaternion

universe u v w

noncomputable section

section General

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] (m : OrthogonalStructure I G)
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  (J : ModelWithCorners ℝ F K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]

/-- Two two-forms with the same bilinear forms at every point are equal. -/
theorem form_ext {σ τ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ x v w, (σ x).toBilin v w = (τ x).toBilin v w) : σ = τ := by
  funext x
  ext z
  rw [show z = ![z 0, z 1] from funext fun i => by fin_cases i <;> rfl,
    ← ContinuousAlternatingMap.toBilin_apply, ← ContinuousAlternatingMap.toBilin_apply, h]

/-- The fused double is the form fused from the word `a, b, a⁻¹, b⁻¹`. -/
theorem fusedDoubleForm_eq_doubleTwoForm : m.fusedDoubleForm = m.doubleTwoForm := by
  refine congrArg (fun σ => m.fusionForm (I.prod I) σ _ _) (form_ext _ fun x v w => ?_)
  have h₁ : MDifferentiableAt (I.prod I) I (Prod.fst : G × G → G) x := mdifferentiableAt_fst
  have h₂ : MDifferentiableAt (I.prod I) I (Prod.snd : G × G → G) x := mdifferentiableAt_snd
  rw [fusionForm_toBilin, fusionForm_toBilin, momentDeriv_inv h₁, momentDeriv_inv h₁,
    momentDeriv_inv h₂, momentDeriv_inv h₂, ContinuousAlternatingMap.toBilin_apply]
  show (1 / 2 : ℝ) * (Manifold.wedgeOne _ m.formCLM _ _ x ![v, w] +
    Manifold.wedgeOne _ m.formCLM _ _ x ![v, w]) = _
  rw [Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one]
  simp only [OrthogonalStructure.formCLM_apply, pullback_leftMaurerCartan_eq_momentDeriv,
    pullback_rightMaurerCartan_eq_adjointEquiv, map_neg, LinearMap.neg_apply, neg_neg]
  have e : ∀ X, adjointEquiv I (x.2⁻¹) (adjointEquiv I x.2 X) = X := fun X =>
    adjointRep_inv_apply (I := I) x.2 X
  simp only [e, ContinuousAlternatingMap.toBilin_apply]
  show _ = (0 : ℝ) + _ + _
  ring

variable [I.Boundaryless] in
/-- The fused double is quasi-Hamiltonian for simultaneous conjugation, with moment map the
commutator. -/
theorem isQuasiHamiltonian_fusedDouble (hm : ∀ X, X ≠ 0 → 0 < m.form X X) :
    letI : MulAction G (G × G) := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
    IsQuasiHamiltonian (I.prod I) m m.fusedDoubleForm
      (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) := by
  rw [fusedDoubleForm_eq_doubleTwoForm]
  exact isQuasiHamiltonian_double m hm

/-- The empty fusion product has the zero form. -/
theorem fusionProductForm_nil : m.fusionProductForm J ([] :
    List (((x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) × (M → G))) = 0 :=
  rfl

/-- The fusion product of one space is that space. -/
theorem fusionProductForm_singleton (σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ)
    (Φ : M → G) : m.fusionProductForm J [(σ, Φ)] = σ := by
  refine form_ext _ fun x v w => ?_
  show (m.fusionForm J (σ + 0) Φ (fun _ : M => (1 : G)) x).toBilin v w = _
  rw [fusionForm_toBilin, momentDeriv_const, momentDeriv_const, add_zero]
  rw [map_zero (adjointEquiv I ((fun _ : M => (1 : G)) x)), map_zero, map_zero, sub_self, mul_zero,
    add_zero]

/-- Fusion of three spaces does not depend on the bracketing. -/
theorem fusionProductForm_assoc (σ τ ρ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ)
    {Φ Ψ X : M → G} (hΦ : MDifferentiable J I Φ) (hΨ : MDifferentiable J I Ψ)
    (hX : MDifferentiable J I X) :
    m.fusionProductForm J [(σ, Φ), (τ, Ψ), (ρ, X)] =
      m.fusionForm J (m.fusionForm J (σ + τ) Φ Ψ + ρ) (Φ * Ψ) X := by
  refine form_ext _ fun x v w => ?_
  have hadd : ∀ α β : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ,
      ((α + β) x).toBilin v w = (α x).toBilin v w + (β x).toBilin v w := fun α β => by
    simp [ContinuousAlternatingMap.toBilin_apply]
  have s : ∀ f : M → G, m.momentPairing J [f] x v w = 0 := fun f =>
    wordPairing_singleton _ _ _ _ _ f
  have dX : ∀ f ∈ [X], MDifferentiableAt J I f x := by simpa using hX x
  have dΨ : ∀ f ∈ [Ψ], MDifferentiableAt J I f x := by simpa using hΨ x
  have dΦ : ∀ f ∈ [Φ], MDifferentiableAt J I f x := by simpa using hΦ x
  have d₁ := fusionForm_toBilin_prod (m := m) (σ := τ + m.fusionProductForm J [(ρ, X)])
    (L₁ := [Ψ]) (L₂ := [X]) (v := v) (w := w)
    (R := (τ x).toBilin v w + (ρ x).toBilin v w) dΨ dX
    (by rw [fusionProductForm_singleton, hadd, s, s]; ring)
  have d₂ := fusionForm_toBilin_prod (m := m) (σ := σ + m.fusionForm J
      (τ + m.fusionProductForm J [(ρ, X)]) [Ψ].prod [X].prod) (L₁ := [Φ]) (L₂ := [Ψ, X])
    (v := v) (w := w) (R := (σ x).toBilin v w + (τ x).toBilin v w + (ρ x).toBilin v w) dΦ
    (by simp [hΨ x, hX x]) (by rw [hadd, d₁, s]; simp only [List.cons_append, List.nil_append]; ring)
  have d₃ := fusionForm_toBilin_prod (m := m) (σ := σ + τ)
    (L₁ := [Φ]) (L₂ := [Ψ]) (v := v) (w := w)
    (R := (σ x).toBilin v w + (τ x).toBilin v w) dΦ dΨ (by rw [hadd, s, s]; ring)
  have d₄ := fusionForm_toBilin_prod (m := m) (σ := m.fusionForm J (σ + τ) [Φ].prod [Ψ].prod + ρ)
    (L₁ := [Φ, Ψ]) (L₂ := [X]) (v := v) (w := w)
    (R := (σ x).toBilin v w + (τ x).toBilin v w + (ρ x).toBilin v w) (by simp [hΦ x, hΨ x]) dX
    (by rw [hadd, d₃, s]; simp only [List.cons_append, List.nil_append]; ring)
  simp only [List.cons_append, List.nil_append, List.prod_cons, List.prod_nil, mul_one] at d₂ d₄
  refine Eq.trans ?_ (d₂.trans d₄.symm)
  simp [OrthogonalStructure.fusionProductForm]

end General

/-- The form `doubleForm` of the units of the quaternions is the one tested with quasi-Hamiltonian
spaces. -/
theorem doubleForm_quaternion : quatForm.doubleForm = QuasiHamiltonianSanity.doubleForm :=
  rfl

/-- The double of the units of the quaternions is a quasi-Hamiltonian space for two factors. -/
theorem isQuasiHamiltonian_doubleForm :
    @IsQuasiHamiltonian (ℍ[ℝ] × ℍ[ℝ]) (ModelProd ℍ[ℝ] ℍ[ℝ]) (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) _ _ _
      (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) _ _ _ _ (ℍ[ℝ] × ℍ[ℝ]) (ModelProd ℍ[ℝ] ℍ[ℝ])
      (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) _ _ _ (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) _ _ doubleAction _ _
      quatPairForm quatForm.doubleForm doubleMoment :=
  QuasiHamiltonianSanity.isQuasiHamiltonian_double

/-- The unit quaternion `j`. -/
def unitJ : ℍ[ℝ]ˣ :=
  ⟨Quaternion.ofFour 0 0 1 0, Quaternion.ofFour 0 0 (-1) 0, by ext <;> simp, by ext <;> simp⟩

/-- A value of the double at `(i, j)`, where left and right forms differ. -/
theorem doubleForm_value :
    quatForm.doubleForm (unitI, unitJ)
      ![((Quaternion.ofFour 0 0 1 0 : ℍ[ℝ]), (0 : ℍ[ℝ])),
        ((0 : ℍ[ℝ]), (Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]))] = -1 := by
  rw [doubleForm_quaternion]
  refine (doubleForm_apply (unitI, unitJ) _ _).trans ?_
  norm_num [unitI, unitJ, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]

/-- At the unit of `ℍˣ × ℍˣ` the double pairs `(i, 0)` with `(0, i)` to `Re (i i) = -1`, for the
form `Re (X Y)`. -/
theorem doubleForm_unit_value :
    ∀ (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ), (∀ X Y : ℍ[ℝ], m.form X Y = (X * Y).re) →
      m.doubleForm ((1 : ℍ[ℝ]ˣ), (1 : ℍ[ℝ]ˣ))
        ![((Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]), (0 : ℍ[ℝ])),
          ((0 : ℍ[ℝ]), (Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]))] = -1 := by
  intro m hm
  show (1 / 2 : ℝ) * (Manifold.wedgeOne _ _ _ _ _ _ + Manifold.wedgeOne _ _ _ _ _ _) = _
  erw [Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one]
  have hl : ∀ x : ℍ[ℝ], @id ℍ[ℝ] (leftMaurerCartan 𝓘(ℝ, ℍ[ℝ]) (1 : ℍ[ℝ]ˣ) ![x]) = x :=
    fun x => (leftMaurerCartan_units 1 x).trans (by simp)
  have hr : ∀ x : ℍ[ℝ], @id ℍ[ℝ] (rightMaurerCartan 𝓘(ℝ, ℍ[ℝ]) (1 : ℍ[ℝ]ˣ) ![x]) = x :=
    fun x => (rightMaurerCartan_units 1 x).trans (by simp)
  have hf : ∀ a b : ℍ[ℝ], m.formCLM a b = (a * b).re := hm
  have sum_eq : ∀ {a b c d a' b' c' d' A B C D A' B' C' D' : ℍ[ℝ]},
      a = A → b = B → c = C → d = D → a' = A' → b' = B' → c' = C' → d' = D' →
      (1 / 2 : ℝ) * (m.formCLM a b - m.formCLM c d + (m.formCLM a' b' - m.formCLM c' d')) =
        1 / 2 * ((A * B).re - (C * D).re + ((A' * B').re - (C' * D').re)) := by
    intros
    subst_vars
    simp only [hf]
  refine (sum_eq ((pullback_fst_apply _ _ _).trans (hl _)) ((pullback_snd_apply _ _ _).trans (hr _))
    ((pullback_fst_apply _ _ _).trans (hl _)) ((pullback_snd_apply _ _ _).trans (hr _))
    ((pullback_fst_apply _ _ _).trans (hr _)) ((pullback_snd_apply _ _ _).trans (hl _))
    ((pullback_fst_apply _ _ _).trans (hr _)) ((pullback_snd_apply _ _ _).trans (hl _))).trans ?_
  norm_num [Quaternion.re_mul]

/-- The values of a fusion form on `ℍˣ × ℍˣ`, from the derivatives of the two maps. -/
theorem fusionForm_pair_apply
    (σ : (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) →
      TangentSpace (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) p [⋀^Fin 2]→L[ℝ] ℝ)
    (f g : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v w : ℍ[ℝ] × ℍ[ℝ]) (fv fw gv gw : ℍ[ℝ])
    (hfv : @id ℍ[ℝ] (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) f p v) = fv)
    (hfw : @id ℍ[ℝ] (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) f p w) = fw)
    (hgv : @id ℍ[ℝ] (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) g p v) = gv)
    (hgw : @id ℍ[ℝ] (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) g p w) = gw) :
    quatForm.fusionForm (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) σ f g p ![v, w] =
      σ p ![v, w] + 1 / 2 *
        (((((f p)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * fv * (gw * (((g p)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]))).re -
          ((((f p)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * fw * (gv * (((g p)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]))).re) := by
  let II := 𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])
  show σ p ![v, w] + (1 / 2 : ℝ) * Manifold.wedgeOne II quatForm.formCLM _ _ p _ = _
  erw [Manifold.wedgeOne_apply_one]
  have hl : ∀ (x : ℍ[ℝ] × ℍ[ℝ]) (y : ℍ[ℝ]), @id ℍ[ℝ] (mfderiv II 𝓘(ℝ, ℍ[ℝ]) f p x) = y →
      @id ℍ[ℝ] (Manifold.pullback II 𝓘(ℝ, ℍ[ℝ]) f (leftMaurerCartan 𝓘(ℝ, ℍ[ℝ])) p ![x]) =
        (((f p)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * y := fun x y h => by
    subst h
    refine Eq.trans ?_ (leftMaurerCartan_units (f p) _)
    show leftMaurerCartan 𝓘(ℝ, ℍ[ℝ]) (f p) (fun i => mfderiv II 𝓘(ℝ, ℍ[ℝ]) f p (![x] i)) = _
    refine congrArg _ (funext fun i => ?_)
    fin_cases i
    rfl
  have hr : ∀ (x : ℍ[ℝ] × ℍ[ℝ]) (y : ℍ[ℝ]), @id ℍ[ℝ] (mfderiv II 𝓘(ℝ, ℍ[ℝ]) g p x) = y →
      @id ℍ[ℝ] (Manifold.pullback II 𝓘(ℝ, ℍ[ℝ]) g (rightMaurerCartan 𝓘(ℝ, ℍ[ℝ])) p ![x]) =
        y * (((g p)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) := fun x y h => by
    subst h
    refine Eq.trans ?_ (rightMaurerCartan_units (g p) _)
    show rightMaurerCartan 𝓘(ℝ, ℍ[ℝ]) (g p) (fun i => mfderiv II 𝓘(ℝ, ℍ[ℝ]) g p (![x] i)) = _
    refine congrArg _ (funext fun i => ?_)
    fin_cases i
    rfl
  have key : ∀ {a b c d A B C D : ℍ[ℝ]}, a = A → b = B → c = C → d = D →
      σ p ![v, w] + 1 / 2 * (quatForm.formCLM a b - quatForm.formCLM c d) =
        σ p ![v, w] + 1 / 2 * ((A * B).re - (C * D).re) := by
    intros
    subst_vars
    rfl
  exact key (hl v fv hfv) (hr w gw hgw) (hl w fw hfw) (hr v gv hgv)

/-- The derivatives of the projections of `ℍˣ × ℍˣ`. -/
theorem mfderiv_projections (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) (v : ℍ[ℝ] × ℍ[ℝ]) :
    @id ℍ[ℝ] (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ])
        (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1) p v) = v.1 ∧
      @id ℍ[ℝ] (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ])
        (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.2) p v) = v.2 := by
  constructor
  · rw [show (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1) = Prod.fst from rfl, mfderiv_fst]
    rfl
  · rw [show (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.2) = Prod.snd from rfl, mfderiv_snd]
    rfl

/-- A value of the fused double where the fusion term matters: the double takes the value `0`
there. -/
theorem fusedDoubleForm_value :
    quatForm.fusedDoubleForm (unitI, 1)
        ![((Quaternion.ofFour 0 0 0 1 : ℍ[ℝ]), (0 : ℍ[ℝ])),
          ((0 : ℍ[ℝ]), (Quaternion.ofFour 0 0 1 0 : ℍ[ℝ]))] = -1 := by
  refine (fusionForm_pair_apply quatForm.doubleForm (fun q => q.1 * q.2)
    (fun q => q.1⁻¹ * q.2⁻¹) (unitI, 1) _ _ _ _ _ _
    ((mfderiv_mul_pair contMDiff_fst contMDiff_snd _ _).trans
      (congrArg₂ (fun s t : ℍ[ℝ] => s * _ + _ * t) (mfderiv_projections _ _).1
        (mfderiv_projections _ _).2))
    ((mfderiv_mul_pair contMDiff_fst contMDiff_snd _ _).trans
      (congrArg₂ (fun s t : ℍ[ℝ] => s * _ + _ * t) (mfderiv_projections _ _).1
        (mfderiv_projections _ _).2))
    ((mfderiv_mul_pair contMDiff_fst.inv contMDiff_snd.inv _ _).trans
      (congrArg₂ (fun s t : ℍ[ℝ] => s * _ + _ * t)
        ((mfderiv_inv_pair contMDiff_fst _ _).trans
          (congrArg (fun s : ℍ[ℝ] => -(_ * s * _)) (mfderiv_projections _ _).1))
        ((mfderiv_inv_pair contMDiff_snd _ _).trans
          (congrArg (fun s : ℍ[ℝ] => -(_ * s * _)) (mfderiv_projections _ _).2))))
    ((mfderiv_mul_pair contMDiff_fst.inv contMDiff_snd.inv _ _).trans
      (congrArg₂ (fun s t : ℍ[ℝ] => s * _ + _ * t)
        ((mfderiv_inv_pair contMDiff_fst _ _).trans
          (congrArg (fun s : ℍ[ℝ] => -(_ * s * _)) (mfderiv_projections _ _).1))
        ((mfderiv_inv_pair contMDiff_snd _ _).trans
          (congrArg (fun s : ℍ[ℝ] => -(_ * s * _)) (mfderiv_projections _ _).2))))).trans ?_
  rw [doubleForm_quaternion]
  erw [doubleForm_apply]
  norm_num [unitI, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]

/-- The fusion term of the fused double at `(i, 1)`, for every orthogonal structure of `ℍˣ` with
the form `Re (X Y)`. -/
theorem fusedDoubleForm_trace_value :
    ∀ (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ), (∀ X Y : ℍ[ℝ], m.form X Y = (X * Y).re) →
      m.fusedDoubleForm ((⟨Quaternion.ofFour 0 1 0 0, Quaternion.ofFour 0 (-1) 0 0,
          by ext <;> simp, by ext <;> simp⟩ : ℍ[ℝ]ˣ), (1 : ℍ[ℝ]ˣ))
        ![((Quaternion.ofFour 0 0 0 1 : ℍ[ℝ]), (0 : ℍ[ℝ])),
          ((0 : ℍ[ℝ]), (Quaternion.ofFour 0 0 1 0 : ℍ[ℝ]))] = -1 := by
  intro m hm
  have e : m = quatForm := by
    have h : m.form = quatForm.form :=
      LinearMap.ext fun X => LinearMap.ext fun Y => hm X Y
    cases m
    simp only at h
    subst h
    rfl
  subst e
  exact fusedDoubleForm_value

/-- A value of a fusion product of three spaces: the first is fused with the product of the
others. -/
theorem fusionProductForm_value :
    quatForm.fusionProductForm (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))
      [((0 : (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) →
          TangentSpace (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) p [⋀^Fin 2]→L[ℝ] ℝ),
        fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1), (0, fun q => q.2), (0, fun q => q.2)] (1, 1)
      ![((Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]), (0 : ℍ[ℝ])),
        ((0 : ℍ[ℝ]), (Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]))] = -1 := by
  rw [fusionProductForm_assoc quatForm _ _ _ _
    (contMDiff_fst.mdifferentiable (n := ∞) (by simp))
    (contMDiff_snd.mdifferentiable (n := ∞) (by simp))
    (contMDiff_snd.mdifferentiable (n := ∞) (by simp)), add_zero, add_zero]
  refine (fusionForm_pair_apply _ _ _ (1, 1) _ _ _ _ _ _
    ((mfderiv_mul_pair contMDiff_fst contMDiff_snd _ _).trans
      (congrArg₂ (fun s t : ℍ[ℝ] => s * _ + _ * t) (mfderiv_projections _ _).1
        (mfderiv_projections _ _).2))
    ((mfderiv_mul_pair contMDiff_fst contMDiff_snd _ _).trans
      (congrArg₂ (fun s t : ℍ[ℝ] => s * _ + _ * t) (mfderiv_projections _ _).1
        (mfderiv_projections _ _).2))
    (mfderiv_projections _ _).2 (mfderiv_projections _ _).2).trans ?_
  rw [fusionForm_pair_apply _ _ _ (1, 1) _ _ _ _ _ _ (mfderiv_projections _ _).1
    (mfderiv_projections _ _).1 (mfderiv_projections _ _).2 (mfderiv_projections _ _).2]
  norm_num [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-- Two spaces are fused in their order: at `(1, 1)` on `(i, 0)`, `(0, i)` the value is `-1/2`, in the other order it would be `1/2`. -/
theorem fusionProductForm_pair_value :
    ∀ (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ), (∀ X Y : ℍ[ℝ], m.form X Y = (X * Y).re) →
      m.fusionProductForm (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))
          [(0, fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1), (0, fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.2)] (1, 1)
        ![((Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]), (0 : ℍ[ℝ])),
          ((0 : ℍ[ℝ]), (Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]))] = -(1 / 2) := by
  intro m hm
  let II := 𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])
  have ha : ∀ (f : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) (x : TangentSpace II ((1 : ℍ[ℝ]ˣ), (1 : ℍ[ℝ]ˣ))),
      f (1, 1) = 1 →
      momentDeriv 𝓘(ℝ, ℍ[ℝ]) II f (1, 1) x = @id ℍ[ℝ] (mfderiv II 𝓘(ℝ, ℍ[ℝ]) f (1, 1) x) := by
    intro f x hf
    show mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun h : ℍ[ℝ]ˣ => (f (1, 1))⁻¹ * h) (f (1, 1))
      (mfderiv II 𝓘(ℝ, ℍ[ℝ]) f (1, 1) x) = _
    rw [hf, show (fun h : ℍ[ℝ]ˣ => (1 : ℍ[ℝ]ˣ)⁻¹ * h) = id from funext fun h => by simp,
      mfderiv_id]
    rfl
  have h1 : ∀ X : ℍ[ℝ], adjointEquiv 𝓘(ℝ, ℍ[ℝ]) (1 : ℍ[ℝ]ˣ) X = X := fun X => by
    show adjointRep 𝓘(ℝ, ℍ[ℝ]) (1 : ℍ[ℝ]ˣ) X = X
    exact adjointRep_one (I := 𝓘(ℝ, ℍ[ℝ])) X
  have hf : ∀ x : ℍ[ℝ] × ℍ[ℝ],
      momentDeriv 𝓘(ℝ, ℍ[ℝ]) II (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1) (1, 1) x = x.1 := fun x => by
    refine (ha Prod.fst x rfl).trans ?_
    rw [mfderiv_fst]
    rfl
  have hs : ∀ x : ℍ[ℝ] × ℍ[ℝ],
      momentDeriv 𝓘(ℝ, ℍ[ℝ]) II (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.2) (1, 1) x = x.2 := fun x => by
    refine (ha Prod.snd x rfl).trans ?_
    rw [mfderiv_snd]
    rfl
  have hz : ∀ σ : (p : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) → TangentSpace II p [⋀^Fin 2]→L[ℝ] ℝ, ∀ a b,
      (m.fusionForm II σ (fun q => q.2) 1 (1, 1)).toBilin a b =
        (σ (1, 1)).toBilin a b := fun σ a b => by
    rw [fusionForm_toBilin, show (1 : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) = fun _ => 1 from rfl,
      momentDeriv_const, momentDeriv_const]
    rw [h1, map_zero, map_zero, sub_self, mul_zero, add_zero]
  simp only [OrthogonalStructure.fusionProductForm, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  suffices key : ∀ (a b : ℍ[ℝ] × ℍ[ℝ]), (m.fusionForm II
      (0 + m.fusionForm II (0 + 0) (fun q => q.2) 1) (fun q => q.1) (fun q => q.2) (1, 1)).toBilin
        a b = 2⁻¹ * (m.form a.1 b.2 - m.form b.1 a.2) by
    refine ((ContinuousAlternatingMap.toBilin_apply _ _ _).symm.trans (key _ _)).trans ?_
    rw [hm, hm]
    norm_num [Quaternion.re_mul]
  intro a b
  refine (fusionForm_toBilin _ _ _).trans ?_
  rw [zero_add, zero_add]
  refine (congrArg₂ (· + ·) (hz 0 _ _) rfl).trans ?_
  refine (congrArg₂ (fun s t : ℝ => s + 2⁻¹ * t) rfl (congrArg₂ (· - ·)
    (congrArg₂ (fun s t => m.bilin s t) (hf a) ((h1 _).trans (hs b)))
    (congrArg₂ (fun s t => m.bilin s t) (hf b) ((h1 _).trans (hs a))))).trans ?_
  exact zero_add _

/-- On `ℍˣ` every form of the classes takes the value `-1` on the fields of `j` and `k` at
`1 + i`, where `Ad` turns `j` into `k` and `k` into `-j`. -/
theorem isConjugacyClassForm_value
    (τ : (u : ℍ[ℝ]ˣ) → TangentSpace 𝓘(ℝ, ℍ[ℝ]) u [⋀^Fin 2]→L[ℝ] ℝ)
    (hτ : quatForm.IsConjugacyClassForm 𝓘(ℝ, ℍ[ℝ]) (fun u : ℍ[ℝ]ˣ => u) τ) :
    τ LieGroup.Sanity.unitOnePlusI
      ![((Quaternion.ofFour (0) (0) (1) (0) : ℍ[ℝ]) * (Quaternion.ofFour (1) (1) (0) (0) : ℍ[ℝ]) -
          (Quaternion.ofFour (1) (1) (0) (0) : ℍ[ℝ]) * (Quaternion.ofFour (0) (0) (1) (0) : ℍ[ℝ])),
        ((Quaternion.ofFour (0) (0) (0) (1) : ℍ[ℝ]) * (Quaternion.ofFour (1) (1) (0) (0) : ℍ[ℝ]) -
          (Quaternion.ofFour (1) (1) (0) (0) : ℍ[ℝ]) * (Quaternion.ofFour (0) (0) (0) (1) : ℍ[ℝ]))] = -1 := by
  have hd : ∀ ξ : ℍ[ℝ],
      @id ℍ[ℝ] (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun u : ℍ[ℝ]ˣ => u) LieGroup.Sanity.unitOnePlusI
          (ξ * (Quaternion.ofFour (1) (1) (0) (0) : ℍ[ℝ]) - (Quaternion.ofFour (1) (1) (0) (0) : ℍ[ℝ]) * ξ)) =
        @id ℍ[ℝ] (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun h : ℍ[ℝ]ˣ =>
          h * LieGroup.Sanity.unitOnePlusI * h⁻¹) 1 ξ) := fun ξ => by
    refine Eq.trans ?_ (generatingVectorField_conj LieGroup.Sanity.unitOnePlusI ξ).symm
    rw [show (fun u : ℍ[ℝ]ˣ => u) = id from rfl, mfderiv_id]
    rfl
  refine (hτ _ _ _ _ _ (hd (Quaternion.ofFour (0) (0) (1) (0) : ℍ[ℝ])) (hd (Quaternion.ofFour (0) (0) (0) (1) : ℍ[ℝ]))).trans ?_
  have key : ∀ a b : ℍ[ℝ],
      a = (Quaternion.ofFour (1) (1) (0) (0) : ℍ[ℝ]) * (Quaternion.ofFour (0) (0) (1) (0) : ℍ[ℝ]) * (Quaternion.ofFour (1 / 2) (-1 / 2) (0) (0) : ℍ[ℝ]) →
      b = (Quaternion.ofFour (1) (1) (0) (0) : ℍ[ℝ]) * (Quaternion.ofFour (0) (0) (0) (1) : ℍ[ℝ]) * (Quaternion.ofFour (1 / 2) (-1 / 2) (0) (0) : ℍ[ℝ]) →
      1 / 2 * ((a * (Quaternion.ofFour (0) (0) (0) (1) : ℍ[ℝ])).re - (b * (Quaternion.ofFour (0) (0) (1) (0) : ℍ[ℝ])).re) = (-1 : ℝ) := by
    rintro _ _ rfl rfl
    norm_num [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  exact key _ _ (LieGroup.Sanity.adjointRep_units LieGroup.Sanity.unitOnePlusI _)
    (LieGroup.Sanity.adjointRep_units LieGroup.Sanity.unitOnePlusI _)

/-- The value of a class form at `1 + i` for any invariant form given by `Re (X Y)`. -/
theorem isConjugacyClassForm_trace_value :
    ∀ (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ), (∀ X Y : ℍ[ℝ], m.form X Y = (X * Y).re) →
      ∀ (τ : (u : ℍ[ℝ]ˣ) → TangentSpace 𝓘(ℝ, ℍ[ℝ]) u [⋀^Fin 2]→L[ℝ] ℝ),
      m.IsConjugacyClassForm 𝓘(ℝ, ℍ[ℝ]) (fun u : ℍ[ℝ]ˣ => u) τ →
      ∀ u : ℍ[ℝ]ˣ, (u : ℍ[ℝ]) = Quaternion.ofFour 1 1 0 0 →
        τ u ![(Quaternion.ofFour 0 0 0 (-2) : ℍ[ℝ]),
          (Quaternion.ofFour 0 0 2 0 : ℍ[ℝ])] = -1 := by
  intro m hm τ hτ u hu
  obtain rfl : u = LieGroup.Sanity.unitOnePlusI := Units.ext hu
  have hq : quatForm.IsConjugacyClassForm 𝓘(ℝ, ℍ[ℝ]) (fun u : ℍ[ℝ]ˣ => u) τ :=
    fun x v w ξ η hv hw => (hτ x v w ξ η hv hw).trans
      (congrArg (_ * ·) (congrArg₂ (· - ·) (hm _ _) (hm _ _)))
  have e₁ : (Quaternion.ofFour 0 0 0 (-2) : ℍ[ℝ]) =
      Quaternion.ofFour 0 0 1 0 * Quaternion.ofFour 1 1 0 0 -
        Quaternion.ofFour 1 1 0 0 * Quaternion.ofFour 0 0 1 0 := by
    ext <;> norm_num [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  have e₂ : (Quaternion.ofFour 0 0 2 0 : ℍ[ℝ]) =
      Quaternion.ofFour 0 0 0 1 * Quaternion.ofFour 1 1 0 0 -
        Quaternion.ofFour 1 1 0 0 * Quaternion.ofFour 0 0 0 1 := by
    ext <;> norm_num [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  rw [e₁, e₂]
  exact isConjugacyClassForm_value τ hq

/-- The zero form is not a form of the classes of `ℍˣ`. -/
theorem not_isConjugacyClassForm_zero :
    ¬ quatForm.IsConjugacyClassForm 𝓘(ℝ, ℍ[ℝ]) (fun u : ℍ[ℝ]ˣ => u) 0 := fun h => by
  have h' := isConjugacyClassForm_value 0 h
  norm_num at h'

/-- On the abelian group `ℝˣ` the classes are points and their forms vanish. -/
theorem isConjugacyClassForm_zero_real {F K M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [TopologicalSpace M] [ChartedSpace K M]
    (f : M → ℝˣ) : realForm.IsConjugacyClassForm J f 0 := fun x v w ξ η _ _ => by
  show (0 : ℝ) = _
  rw [LieGroup.Sanity.adjointRep_eq_id_of_comm]
  show (0 : ℝ) = 1 / 2 * (realForm.form ξ η - realForm.form η ξ)
  rw [realForm.isSymm.eq η ξ]
  simp

/-- A form of the classes is determined when all velocities of the map are tangent to classes. -/
theorem isConjugacyClassForm_unique {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (m : OrthogonalStructure I G)
    {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
    {f : M → G} {τ τ' : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
    (hf : ∀ x v, ∃ ξ : GroupLieAlgebra I G,
      mfderiv J I f x v = mfderiv I I (fun h : G => h * f x * h⁻¹) 1 ξ)
    (hτ : m.IsConjugacyClassForm J f τ) (hτ' : m.IsConjugacyClassForm J f τ') : τ = τ' :=
  form_ext _ fun x v w => by
    obtain ⟨ξ, hξ⟩ := hf x v
    obtain ⟨η, hη⟩ := hf x w
    rw [ContinuousAlternatingMap.toBilin_apply, ContinuousAlternatingMap.toBilin_apply,
      hτ x v w ξ η hξ hη, hτ' x v w ξ η hξ hη]

/-- The proposition on conjugacy classes: for every class of a compact group exactly one form is
its form, and with it the class is quasi-Hamiltonian with the inclusion as moment map. -/
theorem exists_isConjugacyClassForm {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    [CompactSpace G] (m : OrthogonalStructure I G) (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (c : G) :
    letI : MulAction G (MulAction.orbit (ConjAct G) c) :=
      MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
    ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MulAction.orbit (ConjAct G) c))
      (_ : IsManifold (𝓡 n) ∞ (MulAction.orbit (ConjAct G) c))
      (σ : (p : MulAction.orbit (ConjAct G) c) → TangentSpace (𝓡 n) p [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ σ', m.IsConjugacyClassForm (𝓡 n) Subtype.val σ' ↔ σ' = σ) ∧
        IsQuasiHamiltonian (𝓡 n) m σ Subtype.val := by
  let act : MulAction G (MulAction.orbit (ConjAct G) c) :=
    MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
  let _ : MulAction G G := MulAction.compHom G (ConjAct.toConjAct (G := G)).toMonoidHom
  let _ : SMul G G := MulAction.toSemigroupAction.toSMul
  let _ : SMul G (MulAction.orbit (ConjAct G) c) := act.toSemigroupAction.toSMul
  have hsmul : ContMDiffSMul I I ∞ G G := by
    have hg : ContMDiff (I.prod I) I ∞ (Prod.fst : G × G → G) := contMDiff_fst
    exact ⟨(hg.mul contMDiff_snd).mul hg.inv⟩
  let n := Module.finrank ℝ (LinearMap.range (Manifold.orbitMapDeriv I I c (1 : G)))
  let d : ∀ p : MulAction.orbit (ConjAct G) c,
      Manifold.SliceAt I (EuclideanSpace ℝ (Fin n)) (MulAction.orbit (ConjAct G) c) p.1 := fun p =>
    Classical.choice (Manifold.nonempty_sliceAt_orbit (G := G) (I := I) (J := I) c rfl p.2)
  let i₁ := Manifold.sliceChartedSpace d
  have i₂ := Manifold.isManifold_slice d
  have hval := Manifold.contMDiff_slice_val d
  have hsm : ContMDiffSMul I (𝓡 n) ∞ G (MulAction.orbit (ConjAct G) c) := by
    have hg : ContMDiff (I.prod (𝓡 n)) I ∞
        (Prod.fst : G × MulAction.orbit (ConjAct G) c → G) := contMDiff_fst
    exact ⟨Manifold.contMDiff_slice_of_comp_val d
      ((hg.mul (hval.comp contMDiff_snd)).mul hg.inv)⟩
  obtain ⟨σ, hσ, -, hq⟩ := exists_isQuasiHamiltonian_of_homogeneous m hm hval
    (fun g p => rfl) (Manifold.injective_mfderiv_slice_val d)
    (fun p => Manifold.surjective_mfderiv_orbitMap (G := G) (I := I) (J := I) c rfl d p)
    ⟨c, MulAction.mem_orbit_self c⟩
    fun p => by
      obtain ⟨g, hg⟩ := p.2
      exact ⟨ConjAct.ofConjAct g, Subtype.ext hg⟩
  have hrange : ∀ (p : MulAction.orbit (ConjAct G) c) (u : TangentSpace (𝓡 n) p),
      ∃ ξ : GroupLieAlgebra I G, mfderiv (𝓡 n) I Subtype.val p u =
        mfderiv I I (fun h : G => h * p.1 * h⁻¹) 1 ξ := fun p u => by
    obtain ⟨ξ, hξ⟩ :=
      Manifold.surjective_mfderiv_orbitMap (G := G) (I := I) (J := I) c rfl d p u
    have := hq.contMDiffSMul
    have hg : MDifferentiableAt I (𝓡 n) (fun g : G => g • p) 1 :=
      ((contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable
        (n := ∞) (by simp)) 1
    have hc := mfderiv_comp_apply (g := (Subtype.val : MulAction.orbit (ConjAct G) c → G))
      (f := fun g : G => g • p) 1 ((hval.mdifferentiable (n := ∞) (by simp)) _) hg ξ
    rw [show (1 : G) • p = p from one_smul G p] at hc
    exact ⟨ξ, (congrArg _ hξ.symm).trans hc.symm⟩
  suffices hcf : m.IsConjugacyClassForm (𝓡 n) Subtype.val σ from
    ⟨n, i₁, i₂, σ, fun σ' => ⟨fun h => isConjugacyClassForm_unique m hrange h hcf,
      fun h => h ▸ hcf⟩, hq⟩
  intro p v w ξ η hv hw
  have key : ∀ (u : TangentSpace (𝓡 n) p) (ζ : GroupLieAlgebra I G),
      mfderiv (𝓡 n) I Subtype.val p u = mfderiv I I (fun h : G => h * p.1 * h⁻¹) 1 ζ →
      u = generatingVectorField I (𝓡 n) ζ p := fun u ζ h => by
    refine Manifold.injective_mfderiv_slice_val d p (h.trans ?_)
    have := hq.contMDiffSMul
    have hg : MDifferentiableAt I (𝓡 n) (fun g : G => g • p) 1 :=
      ((contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable
        (n := ∞) (by simp)) 1
    have hc := mfderiv_comp_apply (g := (Subtype.val : MulAction.orbit (ConjAct G) c → G))
      (f := fun g : G => g • p) 1 ((hval.mdifferentiable (n := ∞) (by simp)) _) hg ζ
    rw [show (1 : G) • p = p from one_smul G p] at hc
    exact hc
  rw [key v ξ hv, key w η hw]
  exact hσ p ξ η

end

end LieGroup.FusionProductSanity

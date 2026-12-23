/-
The cylinder transports as a unitary connection with the curvature of Atiyah and Bott.
-/
import Canon.ChernSimons.Classical.PrequantumBundle
import Canon.Lemmas.ChernSimons.Prequantum.RadialFrame

/-!
# The connection of the cylinders and its curvature

The actions of cylinders are the parallel transports of a unitary connection on the Chern–Simons
lines, and `i/2π` times its curvature is `-2 ∫ ⟨· ∧ ·⟩`.

## Main results

* `ChernSimons.hasCurvatureForm_isTransport`
* `ChernSimons.isUnitaryConnection_isTransport`
* `ChernSimons.isClosedTwoForm_neg`, `ChernSimons.isSmoothHermitianLineBundle_of_isAtiyahBottForm`
* `ChernSimons.not_hasCurvatureForm_zero`: it is not flat where the form takes the value `1/2`.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}

/-- The curvature formula on a smooth square, with the variations of the square. -/
theorem exists_square_transport (hw : IsAtiyahBottForm P D.form (-w)) {Γ : ℝ × ℝ → P.Connection}
    (hΓ : P.IsSmoothFamily Γ) :
    ∃ a b : ℝ × ℝ → P.Variation,
      (∀ z, P.HasVariation Γ z (1, 0) (a z) ∧ P.HasVariation Γ z (0, 1) (b z)) ∧
      ∀ Tb Tr Tl Tt, IsTransport D P (fun s => Γ (s, 0)) 0 1 Tb →
        IsTransport D P (fun t => Γ (1, t)) 0 1 Tr →
        IsTransport D P (fun t => Γ (0, t)) 0 1 Tl →
        IsTransport D P (fun s => Γ (s, 1)) 0 1 Tt → ∀ σ,
          Tr (Tb σ) = Complex.exp (-2 * Real.pi * Complex.I *
            ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, w (a (s, t)) (b (s, t)) : ℝ) : ℂ)) •
              Tt (Tl σ) := by
  obtain ⟨d, hd, -⟩ := SurfaceBundle.exists_hasVariation hΓ
  exact ⟨_, _, fun z => ⟨hd z (1, 0), hd z (0, 1)⟩,
    square_transport hw hΓ (a := fun z => d z (1, 0)) (b := fun z => d z (0, 1))
      (fun z => hd z (1, 0)) fun z => hd z (0, 1)⟩

/-- The two-form of Atiyah and Bott is closed. -/
theorem isClosedTwoForm_neg (hw : IsAtiyahBottForm P D.form (-w)) :
    P.IsClosedTwoForm fun _ => w := by
  refine ⟨fun _ a => hw.apply_self a, fun V _ _ _ γ d hγ hd =>
    ⟨fun x y => ?_, fun v x y z => hw.cyclic_fderiv_eq_zero hγ hd v x y z⟩⟩
  obtain ⟨d', hd', hsm⟩ := SurfaceBundle.exists_hasVariation hγ
  have e : ∀ v u, d v u = d' v u := fun v u => (hd v u).unique (hd' v u)
  simp only [e]
  exact hw.contDiff (hsm x) (hsm y)

/-- The Chern–Simons lines are a smooth Hermitian line bundle. -/
theorem isSmoothHermitianLineBundle_of_isAtiyahBottForm (hw : IsAtiyahBottForm P D.form (-w)) :
    P.IsSmoothHermitianLineBundle
      (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
          IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) :=
  let ⟨_, _, he⟩ := exists_radialFrame hw
  isSmoothHermitianLineBundle_lineOf D P fun _ _ _ _ _ hγ =>
    ⟨_, fun _ => he.isUnitVector _, he.isSmoothSection hγ⟩

/-- **The cylinder transports are a unitary connection.** -/
theorem isUnitaryConnection_isTransport (hw : IsAtiyahBottForm P D.form (-w)) :
    IsUnitaryConnection P (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
          IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) (IsTransport D P) :=
  let ⟨e, θ, he⟩ := exists_radialFrame hw
  ⟨isSmoothHermitianLineBundle_of_isAtiyahBottForm hw, e, θ, he.isUnitVector,
    fun V _ _ _ γ d hγ hd => ⟨he.isSmoothSection hγ, he.isSmoothOneForm V γ d hγ hd⟩,
    fun _ hγ _ _ _ => he.isTransport_iff hγ⟩

/-- **The curvature of the cylinder transports.** -/
theorem hasCurvatureForm_isTransport (hw : IsAtiyahBottForm P D.form (-w)) :
    HasCurvatureForm P (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
          IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) (IsTransport D P) (fun _ => -w) := by
  have hclosed := isClosedTwoForm_neg hw
  refine ⟨isUnitaryConnection_isTransport hw, ⟨fun A a => neg_eq_zero.2 (hclosed.1 A a),
    fun V _ _ _ γ d hγ hd =>
      ⟨fun x y => ((hclosed.2 V γ d hγ hd).1 x y).neg, fun v x y z => ?_⟩⟩, fun Γ hΓ => ?_⟩
  · simp only [LinearMap.neg_apply, fderiv_fun_neg, neg_apply]
    linear_combination -(hclosed.2 V γ d hγ hd).2 v x y z
  obtain ⟨a, b, hab, h⟩ := exists_square_transport (D := D) hw hΓ
  refine ⟨a, b, hab, fun Tb Tr Tl Tt hb hr hl ht σ => (h Tb Tr Tl Tt hb hr hl ht σ).trans ?_⟩
  simp only [LinearMap.neg_apply, intervalIntegral.integral_neg, Complex.ofReal_neg, mul_neg,
    neg_mul]

set_option maxHeartbeats 400000 in
/-- The transports are not flat if the two-form takes the value `1/2`: around that affine square
they differ by `-1`. -/
theorem not_hasCurvatureForm_zero_of_square (hw : IsAtiyahBottForm P D.form (-w))
    {Γ : ℝ × ℝ → P.Connection} (hΓ : P.IsSmoothFamily Γ) {a b : P.Variation}
    (ha : ∀ z, P.HasVariation Γ z (1, 0) a) (hb₀ : ∀ z, P.HasVariation Γ z (0, 1) b)
    (hab : w a b = 1 / 2) :
    ¬ HasCurvatureForm P (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
          IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) (IsTransport D P) 0 := fun h => by
  obtain ⟨a', b', -, hsq⟩ := h.2.2 Γ hΓ
  have hline₁ : ∀ t : ℝ, P.IsSmoothFamily fun s => Γ (s, t) := fun t =>
    hΓ.comp (contDiff_id.prodMk contDiff_const)
  have hline₂ : ∀ s : ℝ, P.IsSmoothFamily fun t => Γ (s, t) := fun s =>
    hΓ.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨Tb, hb, -⟩ := exists_isTransport (D := D) (hline₁ 0) 0 1
  obtain ⟨Tr, hr, -⟩ := exists_isTransport (D := D) (hline₂ 1) 0 1
  obtain ⟨Tl, hl, -, hliso⟩ := exists_isTransport (D := D) (hline₂ 0) 0 1
  obtain ⟨Tt, ht, -, htiso⟩ := exists_isTransport (D := D) (hline₁ 1) 0 1
  obtain ⟨u, hu, -⟩ := exists_isUnitVector D (P.field (Γ (0, 0)))
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (Γ (1, 1)))
  have e1 := square_transport hw hΓ ha hb₀
    Tb Tr Tl Tt hb hr hl ht u
  have e2 := hsq Tb Tr Tl Tt hb hr hl ht u
  simp only [Pi.zero_apply, LinearMap.zero_apply, intervalIntegral.integral_zero,
    Complex.ofReal_zero, mul_zero,
    Complex.exp_zero] at e2
  simp only [hab, intervalIntegral.integral_const, sub_zero, one_smul] at e1
  rw [show -2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I] at e1
  have e3 : (-1 : ℂ)⁻¹ * (Tt (Tl u)).1 F y = 1 * (Tt (Tl u)).1 F y :=
    congrArg (fun v : D.line (P.field (Γ (1, 1))).surface.orientation
      (P.field (Γ (1, 1))).connection => v.1 F y) (e1.symm.trans e2)
  have hn := htiso.2.2 _ (hliso.2.2 u hu) F y
  rw [inv_neg, inv_one] at e3
  have e4 : (Tt (Tl u)).1 F y = 0 := by linear_combination (-1 / 2 : ℂ) * e3
  rw [e4, norm_zero] at hn
  exact zero_ne_one hn

/-- The transports are not flat if the two-form takes the value `1/2`. -/
theorem not_hasCurvatureForm_zero (hw : IsAtiyahBottForm P D.form (-w)) (A : P.Connection)
    {a b : P.Variation} (hab : w a b = 1 / 2) :
    ¬ HasCurvatureForm P (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
          IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) (IsTransport D P) 0 :=
  not_hasCurvatureForm_zero_of_square hw (SurfaceBundle.affineSquare_spec A a b).1
    (fun z => ((SurfaceBundle.affineSquare_spec A a b).2 z).1)
    (fun z => ((SurfaceBundle.affineSquare_spec A a b).2 z).2) hab

end ChernSimons

end

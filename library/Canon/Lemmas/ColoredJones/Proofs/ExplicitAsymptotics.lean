/-
The conjecture of Borot and Eynard with the explicit formula for its series.
-/
import Canon.ColoredJones.NonperturbativeRecursion.Statements
import Canon.Lemmas.TopologicalRecursion.ExplicitRoot
import Canon.Lemmas.TopologicalRecursion.SpecialGeometry

/-!
# The conjecture of Borot and Eynard with the explicit formula for its series

The statement `ColoredJones.asymptotics_eq_topologicalRecursion` compares the coloured Jones
polynomials of a hyperbolic knot with the series `J^np` that the relation
`FurtherTheory.IsRamifiedRoot` describes.  Here the explicit formula of Borot and Eynard takes the
place of this relation.

## Main definition

* `ColoredJones.AsymptoticsWith`: part (a) of the statement with any relation that describes `J^np`.

## Main result

* `ColoredJones.asymptotics_eq_topologicalRecursion.iff_explicitKernel`: **part (a) is the same with
  the explicit formula.**
-/

noncomputable section

namespace ColoredJones

open Filter PowerSeries TopologicalRecursion FurtherTheory
open scoped Topology Manifold ContDiff Real

/-- Part (a) of the conjecture of Borot and Eynard, with the series `J^np` described by the relation
`R` in place of `FurtherTheory.IsRamifiedRoot`. -/
def AsymptoticsWith (R : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X},
    EynardOrantin.SpectralCurve x ℓ A B → (Fin g → X → ℂ) → Matrix (Fin g) (Fin g) ℂ → (X → X) →
      (vA vB : Fin g → ℝ → ℂ) → (μ ν : Fin g → ℂ) → (γ : ℝ → X) → (v z : ℝ → ℂ) → (ħ r : ℂ) →
        PowerSeries ℂ → Prop) : Prop :=
  ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
  Knot.Link.IsHyperbolic K →
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
    (_ : CompactSpace X) (_ : ConnectedSpace X) (mSq ℓ : X → ℂ) (c : X) (σ : X → X)
    (_ : IsInversion mSq ℓ σ), Knot.IsGeometricCurve K mSq ℓ c ∧
    ((∀ a r, meromorphicOrderAt (logDeriv (mSq ∘ (chartAt ℂ a).symm)) (chartAt ℂ a a) = r →
        0 < r → r = 1 ∧ logDeriv (ℓ ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) ≠ 0) →
      (∃ (g : ℕ) (A B : Fin g → ℝ → X) (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
        IsPeriodData A B η τ) ∧
      ∀ (g : ℕ) (A₀ B₀ : Fin g → ℝ → X) (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
        IsPeriodData A₀ B₀ η τ →
        ∃ (A B : Fin g → ℝ → X) (S : EynardOrantin.SpectralCurve mSq ℓ A B)
          (_ : IsPeriodData A B η τ) (vA vB : Fin g → ℝ → ℂ) (μ ν : Fin g → ℂ)
          (D : Determination mSq ℓ) (o : X) (Vol CS : X → ℝ) (K₀ : ℂ) (C Bu : ℂ → ℂ),
          (∀ i t, ∀ p ∈ ({A i t, B i t} : Set X),
            mSq p * ℓ p ≠ 0 ∧ p ∉ S.ramification) ∧
          (∃ k : ℕ, 0 < k ∧ ∀ i, ∀ w ∈ ({(A i, vA i), (B i, vB i)} : Set ((ℝ → X) × (ℝ → ℂ))),
            ∃ s : ℤ, ∫ t in (0 : ℝ)..1,
              w.2 t * (deriv (mSq ∘ w.1) t / (2 * mSq (w.1 t))) = 2 * π ^ 2 / k * s) ∧
          2 * π * Complex.I ∈ D.range ∧ D.point (2 * π * Complex.I) = c ∧ o ∈ S.ramification ∧
          D.IsAnalyticVolume K c Vol CS ∧
          (∀ᶠ a : ℝ in 𝓝 0, Vol (D.point (2 * π * Complex.I * (1 + a))) =
            (Hyperbolic.deformedVolume (Sing := K.carrier) a).toReal -
              (Hyperbolic.deformedVolume (Sing := K.carrier) 0).toReal) ∧
          ∀ᶠ u in 𝓝[≠] (π * Complex.I), ∃ P : Set (ℝ → X),
            (∀ γ, γ ∈ P ↔ ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ γ 0 = o ∧ γ 1 = D.point (2 * u) ∧
              Set.InjOn γ unitInterval ∧ (∀ t ∈ Set.Ioc 0 1, γ t ∈ D.sheet) ∧
              ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, σ (γ s) ≠ γ t) ∧
            P.Nonempty ∧ ∀ γ ∈ P, ∃ v z : ℝ → ℂ, v 1 = D.logL (γ 1) ∧
              ∫ t in (0 : ℝ)..1, v t * (deriv (mSq ∘ γ) t / (2 * mSq (γ t))) =
                Complex.I / 2 * (Vol (γ 1) + Complex.I * CS (γ 1)) + K₀ ∧
              ∃ (E : ℂ) (r : ℕ → ℂ) (J : ℕ → PowerSeries ℂ),
                (∀ᶠ N : ℕ in atTop, R S η τ σ vA vB μ ν γ v z (u / N) (r N) (J N) ∧
                  IsContinuedFactor S η τ σ vA vB μ ν γ v E (u / N) (r N)) ∧
                ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
                  (∃ k : ℕ, ∀ᶠ i in atTop, ∀ M : ℤ, M ≠ N i →
                    ((N i : ℝ) ^ k)⁻¹ ≤ ‖π * Complex.I / (u / N i) - M‖) →
                  HasAllOrderExpansion
                    (fun i => LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                      (Units.mk0 (Complex.exp (u / N i / 2)) (Complex.exp_ne_zero _))
                      (ofLink K (N i)))
                    (fun i => C (u / N i) * Bu u * r (N i)) (fun i => u / N i)
                    fun i => J (N i))

open Set in
/-- **The conjecture of Borot and Eynard with the explicit formula.**  Part (a) of
`asymptotics_eq_topologicalRecursion`, on the right, is the same as with

`J^np(p)² = exp (ħ⁻¹ ∫ v du) · E · {N} ϑ(ζ + a) / {N₀} ϑ(ζ)`

for the series `J^np = r T`.  The integral of `v du` is over the path `γ` from the ramification
point `o` to `p` and over its image under the involution `σ`, and `a` is that of the holomorphic
forms.  The factor `E` comes from the prime forms.  The operators `N` are
`exp (∑ (-ħ)^(2h-2+n+d) / (n! d!) ∫ ⋯ ∫ ω^(h,(d))_n (∇ / 2πi)^d)` with the `d`-th derivatives in the
filling fractions, which are integrals over the cycles `B`.  The others are over `γ` and its image,
and `N₀` is the same without these.  The linear map `D` applies them to `ϑ`.  The integrals from `o`
are taken as their finite parts in `z = √(u - u(o))`.

The forms `ω^h_n` are those of the recursion with the kernel as Borot and Eynard print it.  They are
taken at `-ħ`, because special geometry, from which the formula comes, needs the other sign of the
kernel.  The terms without derivatives of `ϑ` are there, as in their expansion of the kernels.  Both
sides take the root that is continued along `γ` from `o`. -/
theorem asymptotics_eq_topologicalRecursion.iff_explicitKernel :
    (AsymptoticsWith fun {X _ _ _ _ _ _ ℓ g A B} S η τ σ vA vB μ ν γ v z ħ r T =>
      ∃ (action : (ℝ → X) → (ℝ → ℂ) → ℂ) (ζ a : Fin g → ℂ)
        (N : ((n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ) → (k : ℕ) → (Fin k → ℝ → X) →
          PowerSeries (MvPolynomial (Fin g) ℂ))
        (D : MvPolynomial (Fin g) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ) (E : ℂ),
        (∀ γ v, action γ v = ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t) ∧
        ζ = thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ ∧
        (∀ i, a i = integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)) ∧
        (∀ I k Γ, N I k Γ = (exp (MvPolynomial (Fin g) ℂ)).subst (mk fun χ => if χ = 0 then 0 else
          (-1) ^ χ * ∑ h ∈ Finset.range ((χ + 3) / 2),
            ∑ m ∈ Finset.HasAntidiagonal.antidiagonal (χ + 2 - 2 * h),
              ∑ e : Fin m.1 → Fin k, ∑ j : Fin m.2 → Fin g,
                MvPolynomial.C (I _ (Fin.append (Γ ∘ e) (B ∘ j)) (S.form h _) /
                  (m.1.factorial * m.2.factorial)) * ∏ i, MvPolynomial.X (j i))) ∧
        (∀ (d : ℕ) (j : Fin d → Fin g) (w : Fin g → ℂ), D (∏ i, MvPolynomial.X (j i)) w =
          (2 * π * Complex.I)⁻¹ ^ d * iteratedFDeriv ℂ d
            (RiemannSurface.thetaWithCharacteristic τ μ ν) w fun i => Pi.single (j i) 1) ∧
        (∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) ∧ IsLogBranch ℓ γ v ∧
        ContinuousOn z (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) ∧
        Tendsto (fun s => z s * primeFactor S ![cut s γ, σ ∘ cut s γ]) (𝓝[>] 0) (𝓝 E) ∧
        r ≠ 0 ∧ constantCoeff T = 1 ∧
        (C r * T) ^ 2 = C (Complex.exp ((action γ v + action (σ ∘ γ) (-v)) / ħ) * E) *
          (mk fun χ => D (coeff χ (N (iteratedFinitePart z) 2 ![γ, σ ∘ γ])) (ζ + a)) *
            (mk fun χ => D (coeff χ (N iteratedIntegral 0 ![])) ζ)⁻¹) ↔
    ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.Link.IsHyperbolic K →
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
        (_ : CompactSpace X) (_ : ConnectedSpace X) (mSq ℓ : X → ℂ) (c : X) (σ : X → X)
        (hσ : IsInversion mSq ℓ σ), Knot.IsGeometricCurve K mSq ℓ c ∧
        ((∀ a r, meromorphicOrderAt (logDeriv (mSq ∘ (chartAt ℂ a).symm)) (chartAt ℂ a a) = r →
            0 < r → r = 1 ∧ logDeriv (ℓ ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) ≠ 0) →
          (∃ (g : ℕ) (A B : Fin g → ℝ → X) (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
            IsPeriodData A B η τ) ∧
          ∀ (g : ℕ) (A₀ B₀ : Fin g → ℝ → X) (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
            IsPeriodData A₀ B₀ η τ →
            ∃ (A B : Fin g → ℝ → X) (S : EynardOrantin.SpectralCurve mSq ℓ A B)
              (hη : IsPeriodData A B η τ) (vA vB : Fin g → ℝ → ℂ) (μ ν : Fin g → ℂ)
              (D : Determination mSq ℓ) (o : X) (Vol CS : X → ℝ) (K₀ : ℂ) (C Bu : ℂ → ℂ),
              (∀ i t, ∀ p ∈ ({A i t, B i t} : Set X),
                mSq p * ℓ p ≠ 0 ∧ p ∉ S.ramification) ∧
              (∃ k : ℕ, 0 < k ∧ ∀ i, ∀ w ∈ ({(A i, vA i), (B i, vB i)} : Set ((ℝ → X) × (ℝ → ℂ))),
                ∃ s : ℤ, ∫ t in (0 : ℝ)..1,
                  w.2 t * (deriv (mSq ∘ w.1) t / (2 * mSq (w.1 t))) = 2 * π ^ 2 / k * s) ∧
              2 * π * Complex.I ∈ D.range ∧ D.point (2 * π * Complex.I) = c ∧ o ∈ S.ramification ∧
              D.IsAnalyticVolume K c Vol CS ∧
              (∀ᶠ a : ℝ in 𝓝 0, Vol (D.point (2 * π * Complex.I * (1 + a))) =
                (Hyperbolic.deformedVolume K.carrier a).toReal -
                  (Hyperbolic.deformedVolume K.carrier 0).toReal) ∧
              ∀ᶠ u in 𝓝[≠] (π * Complex.I), ∃ P : Set (ℝ → X),
                (∀ γ, γ ∈ P ↔ ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ γ 0 = o ∧ γ 1 = D.point (2 * u) ∧
                  Set.InjOn γ unitInterval ∧ (∀ t ∈ Set.Ioc 0 1, γ t ∈ D.sheet) ∧
                  ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, σ (γ s) ≠ γ t) ∧
                P.Nonempty ∧ ∀ γ ∈ P, ∃ v z : ℝ → ℂ, v 1 = D.logL (γ 1) ∧
                  ∫ t in (0 : ℝ)..1, v t * (deriv (mSq ∘ γ) t / (2 * mSq (γ t))) =
                    Complex.I / 2 * (Vol (γ 1) + Complex.I * CS (γ 1)) + K₀ ∧
                  ∃ (E : ℂ) (r : ℕ → ℂ) (J : ℕ → PowerSeries ℂ),
                    (∀ᶠ N : ℕ in atTop,
                      IsRamifiedRoot S hη hσ vA vB μ ν γ v z (u / N) (r N) (J N) ∧
                        IsContinuedFactor S η τ σ vA vB μ ν γ v E (u / N) (r N)) ∧
                    ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
                      (∃ k : ℕ, ∀ᶠ i in atTop, ∀ M : ℤ, M ≠ N i →
                        ((N i : ℝ) ^ k)⁻¹ ≤ ‖π * Complex.I / (u / N i) - M‖) →
                      HasAllOrderExpansion
                        (fun i => LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                          (Units.mk0 (Complex.exp (u / N i / 2)) (Complex.exp_ne_zero _))
                          (ofLink K (N i)))
                        (fun i => C (u / N i) * Bu u * r (N i)) (fun i => u / N i)
                        fun i => J (N i)) := by
  unfold AsymptoticsWith
  refine forall₂_congr fun K _ => exists_congr fun X => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun mSq =>
    exists_congr fun ℓ => exists_congr fun c => exists_congr fun σ => exists_congr fun hσ =>
    and_congr_right fun _ => imp_congr_right fun _ => and_congr_right fun _ =>
    forall₃_congr fun g A₀ B₀ => forall₃_congr fun η τ _ => exists_congr fun A =>
    exists_congr fun B => exists_congr fun S => exists_congr fun hη => exists_congr fun vA =>
    exists_congr fun vB => exists_congr fun μ => exists_congr fun ν => exists_congr fun D =>
    exists_congr fun o => exists_congr fun Vol => exists_congr fun CS => exists_congr fun K₀ =>
    exists_congr fun C => exists_congr fun Bu => and_congr_right fun hB => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun ho =>
    and_congr_right fun _ => and_congr_right fun _ => eventually_congr (.of_forall fun u => ?_)
  refine exists_congr fun P => and_congr_right fun hP => and_congr_right fun _ =>
    forall₂_congr fun γ hγ => exists_congr fun v => exists_congr fun z => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun _ => exists_congr fun r => exists_congr fun J =>
    and_congr_left' <| eventually_congr (.of_forall fun N => and_congr_left' ?_)
  obtain ⟨h1, h2, -, -, h3, -⟩ := (hP γ).1 hγ
  refine Iff.trans ?_ (isRamifiedRoot_iff S h1 (h2 ▸ ho)
    (fun t ht => S.notMem_ramification_of_mem (D.sheet_regular (h3 t ht)))
    (fun i s => (hB i s _ (.inr rfl)).2) (fun _ _ => rfl) rfl (fun _ => rfl) fun _ _ _ => rfl).symm
  constructor
  · rintro ⟨action, ζ, a, N', D', E, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
    obtain rfl := funext₂ h4
    obtain rfl := funext h6
    obtain rfl := funext₃ h7
    subst h5
    exact ⟨h9, h10, h11, h12, h14, h15, D', E, h8, h13, h16⟩
  · rintro ⟨h9, h10, h11, h12, h14, h15, D', E, h8, h13, h16⟩
    exact ⟨_, _, _, fun _ _ _ => _, D', E, fun _ _ => rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, h8,
      h9, h10, h11, h12, h13, h14, h15, h16⟩

end ColoredJones

end

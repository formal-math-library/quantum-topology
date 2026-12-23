/-
Tests for principal symbols, ellipticity and families of symbols.
-/
import Canon.Geometry.Manifold.DifferentialOperator.Symbol
import Canon.Lemmas.Manifold.DifferentialOperator.AdjointSymbol
import Canon.Lemmas.Manifold.DifferentialOperator.LineDeriv
import Canon.Lemmas.Manifold.DifferentialOperator.LocalForm
import Canon.Lemmas.Manifold.DifferentialOperator.SymbolFamily
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Tactic

/-!
# Tests for symbols

On the line the derivative has the principal symbol `ξ(1)` in degree one and the second
derivative `ξ(1)²` in degree two, and these symbols are the only ones; both operators are
elliptic, while the zero operator, and the derivative seen as an operator of order two, are not.
The symbol of an operator is a constant continuous family, that of a formal adjoint is
`(-1)ᵐ σ*`, and an elliptic symbol forces equal ranks. A symbol that is injective but not
surjective, or the symbol of `∂/∂x₀` on the plane, is not elliptic. On every manifold the
definitions give the classical local form `∑ a α ∂ᵅ`, `|α| ≤ m`, and symbol `∑ a α ξᵅ`, `|α| = m`,
which is unique. The line segment between two multiples of a symbol is a continuous family; a jump
in the parameter, or the non-polynomial symbol `|ξ(1)|`, is none. The symbols of a continuous family
are homogeneous, and for smooth bundles of finite rank it is enough to test the continuity on
differentials of functions and on smooth sections.
-/

noncomputable section

namespace Manifold.SymbolSanity

open Bundle
open scoped Manifold ContDiff

/-- The cotangent vectors of the line, evaluated at the unit vector. -/
def unitValue {x : ℝ} (ξ : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) : ℝ :=
  ξ (show TangentSpace 𝓘(ℝ, ℝ) x from (1 : ℝ))

/-- The symbol `c ξ(1)ᵐ` on the trivial line bundle over the line. -/
def lineSymbol (c : ℝ) (m : ℕ) (x : ℝ) (ξ : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) :
    Bundle.Trivial ℝ ℝ x →ₗ[ℝ] Bundle.Trivial ℝ ℝ x :=
  (c * unitValue ξ ^ m) • LinearMap.id

/-- The differential of a function of a real variable is given by its derivative. -/
theorem unitValue_mvfderiv (f : ℝ → ℝ) (x : ℝ) :
    unitValue (mvfderiv 𝓘(ℝ, ℝ) f x) = deriv f x := by
  simp [unitValue, mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
  rfl

/-- A cotangent vector of the line is determined by its value at the unit vector. -/
theorem eq_of_unitValue_eq {x : ℝ} {ξ η : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ}
    (h : unitValue ξ = unitValue η) : ξ = η :=
  ContinuousLinearMap.ext_ring (f := (ξ : ℝ →L[ℝ] ℝ)) (g := (η : ℝ →L[ℝ] ℝ)) h

/-- The affine function vanishing at `x` with slope `a`. -/
def affineFun (a x : ℝ) : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun y => a * (y - x), (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff⟩

/-- The differential of the affine function has its slope as value. -/
theorem unitValue_affineFun (a x : ℝ) :
    unitValue (mvfderiv 𝓘(ℝ, ℝ) (affineFun a x) x) = a := by
  rw [unitValue_mvfderiv]
  change deriv (fun y => a * (y - x)) x = a
  simp

/-- The constant section with value `v`. -/
def constSec (v : ℝ) : LineFun ℝ :=
  ⟨fun _ => v, mem_contMDiffSections_trivial_iff.2 contMDiff_const⟩

/-- The derivative of a smooth function multiplied by one vanishing at the point. -/
theorem lineDeriv_smulFun_of_eq_zero {f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯} {x : ℝ}
    (hf : f x = 0) (s : LineFun ℝ) :
    (lineDeriv ℝ (contMDiffSections.smulFun f s)).1 x = deriv (f : ℝ → ℝ) x * s.1 x := by
  rw [lineDeriv_smulFun]
  simp [hf]

/-- The derivative has the principal symbol `ξ(1)`, and no other. -/
theorem isPrincipalSymbol_lineDeriv_iff
    (σ : ∀ x : ℝ, (TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) →
      (Bundle.Trivial ℝ ℝ x →ₗ[ℝ] Bundle.Trivial ℝ ℝ x)) :
    IsPrincipalSymbol 1 (lineDeriv ℝ) σ ↔ σ = lineSymbol 1 1 := by
  constructor
  · intro h
    funext x ξ
    refine LinearMap.ext fun v => ?_
    have h' := h x (affineFun (unitValue ξ) x) (by simp [affineFun]) (constSec v)
    rw [pow_one, lineDeriv_smulFun_of_eq_zero (by simp [affineFun]),
      ← unitValue_mvfderiv, unitValue_affineFun,
      eq_of_unitValue_eq (unitValue_affineFun (unitValue ξ) x)] at h'
    simp [constSec] at h'
    simp [lineSymbol, ← h']
  · rintro rfl x f hf s
    rw [pow_one, lineDeriv_smulFun_of_eq_zero hf]
    simp [lineSymbol, unitValue_mvfderiv]

/-- The second derivative of `f² s` at a zero of `f`. -/
theorem lineDeriv_lineDeriv_sq {f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯} {x : ℝ}
    (hf : f x = 0) (s : LineFun ℝ) :
    (lineDeriv ℝ (lineDeriv ℝ (contMDiffSections.smulFun (f ^ 2) s))).1 x =
      2 * deriv (f : ℝ → ℝ) x ^ 2 * s.1 x := by
  have hF : ContDiff ℝ ∞ (f : ℝ → ℝ) := contMDiff_iff_contDiff.1 f.contMDiff
  have hS := contDiff_lineFun s
  have hF' := (contDiff_infty_iff_deriv.1 hF).2
  have hS' := (contDiff_infty_iff_deriv.1 hS).2
  have h1 : ∀ y, (lineDeriv ℝ (contMDiffSections.smulFun (f ^ 2) s)).1 y =
      2 * (f y * deriv (f : ℝ → ℝ) y) * s.1 y + f y ^ 2 * deriv (s.1 : ℝ → ℝ) y := by
    intro y
    change deriv ((f : ℝ → ℝ) ^ 2 * (s.1 : ℝ → ℝ)) y = _
    have ha := ((hF.differentiable (by simp) y).hasDerivAt.pow 2).mul
      (hS.differentiable (by simp) y).hasDerivAt
    rw [ha.deriv]
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  change deriv ((lineDeriv ℝ (contMDiffSections.smulFun (f ^ 2) s)).1 : ℝ → ℝ) x = _
  rw [funext h1]
  have hf' := (hF.differentiable (by simp) x).hasDerivAt
  have hd := (hF'.differentiable (by simp) x).hasDerivAt
  have hs := (hS.differentiable (by simp) x).hasDerivAt
  have hs' := (hS'.differentiable (by simp) x).hasDerivAt
  have hall : HasDerivAt
      (fun z => 2 * (f z * deriv (f : ℝ → ℝ) z) * s.1 z + f z ^ 2 * deriv (s.1 : ℝ → ℝ) z) _ x :=
    (((hf'.mul hd).const_mul 2).mul hs).add ((hf'.pow 2).mul hs')
  rw [hall.deriv]
  simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, hf]
  ring

/-- The second derivative has the principal symbol `ξ(1)²`: the factor `2!` is divided out. -/
theorem isPrincipalSymbol_secondDeriv_iff
    (σ : ∀ x : ℝ, (TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) →
      (Bundle.Trivial ℝ ℝ x →ₗ[ℝ] Bundle.Trivial ℝ ℝ x)) :
    IsPrincipalSymbol 2 (lineDeriv ℝ ∘ₗ lineDeriv ℝ) σ ↔ σ = lineSymbol 1 2 := by
  constructor
  · intro h
    funext x ξ
    refine LinearMap.ext fun v => ?_
    have h' := h x (affineFun (unitValue ξ) x) (by simp [affineFun]) (constSec v)
    rw [LinearMap.comp_apply, lineDeriv_lineDeriv_sq (by simp [affineFun]),
      ← unitValue_mvfderiv, unitValue_affineFun,
      eq_of_unitValue_eq (unitValue_affineFun (unitValue ξ) x)] at h'
    simp [constSec, Nat.factorial] at h'
    simp [lineSymbol]
    linarith
  · rintro rfl x f hf s
    rw [LinearMap.comp_apply, lineDeriv_lineDeriv_sq hf]
    simp [lineSymbol, unitValue_mvfderiv, Nat.factorial]
    ring

/-- The symbol `ξ(1)ᵐ` is elliptic on the line. -/
theorem isEllipticSymbol_lineSymbol {c : ℝ} (hc : c ≠ 0) (m : ℕ) :
    IsEllipticSymbol (lineSymbol c m) := by
  intro x ξ hξ
  have hu : unitValue ξ ≠ 0 := fun h => hξ (eq_of_unitValue_eq (by rw [h]; rfl))
  have h : c * unitValue ξ ^ m ≠ 0 := mul_ne_zero hc (pow_ne_zero m hu)
  exact ((LinearEquiv.smulOfNeZero ℝ ℝ _ h)).bijective

/-- The derivative is elliptic of order one and the second derivative of order two. -/
theorem isEllipticOperator_derivatives :
    IsEllipticOperator 1 (lineDeriv ℝ) ∧
      IsEllipticOperator 2 (lineDeriv ℝ ∘ₗ lineDeriv ℝ) :=
  ⟨⟨isDifferentialOperator_lineDeriv, lineSymbol 1 1,
      (isPrincipalSymbol_lineDeriv_iff _).2 rfl, isEllipticSymbol_lineSymbol one_ne_zero 1⟩,
    ⟨isDifferentialOperator_lineDeriv.comp isDifferentialOperator_lineDeriv, lineSymbol 1 2,
      (isPrincipalSymbol_secondDeriv_iff _).2 rfl, isEllipticSymbol_lineSymbol one_ne_zero 2⟩⟩

/-- A non-zero cotangent vector at the origin. -/
theorem exists_ne_zero_covector :
    ∃ ξ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] ℝ, ξ ≠ 0 :=
  ⟨mvfderiv 𝓘(ℝ, ℝ) (affineFun 1 0) 0, fun h => by
    have h' := congrArg unitValue h
    rw [unitValue_affineFun] at h'
    exact one_ne_zero (h'.trans rfl)⟩

/-- The zero operator is not elliptic of order one. -/
theorem not_isEllipticOperator_zero :
    ¬ IsEllipticOperator 1 (0 : LineFun ℝ →ₗ[ℝ] LineFun ℝ) := by
  rintro ⟨-, σ, hσ, he⟩
  have h := hσ 0 (affineFun 1 0) (by simp [affineFun]) (constSec 1)
  have hne : mvfderiv 𝓘(ℝ, ℝ) (affineFun 1 0) 0 ≠ 0 := fun h' => by
    have h'' := congrArg unitValue h'
    rw [unitValue_affineFun] at h''
    exact one_ne_zero (h''.trans rfl)
  refine one_ne_zero (α := ℝ) ((he 0 _ hne).1 (a₁ := (1 : ℝ)) (a₂ := 0) ?_)
  rw [map_zero]
  simpa [constSec] using h.symm

/-- The derivative is not elliptic as an operator of order two: its symbol of degree two is
zero. -/
theorem not_isEllipticOperator_two : ¬ IsEllipticOperator 2 (lineDeriv ℝ) := by
  rintro ⟨-, σ, hσ, he⟩
  have h := hσ 0 (affineFun 1 0) (by simp [affineFun]) (constSec 1)
  rw [lineDeriv_smulFun_of_eq_zero
    (show ((affineFun 1 0 ^ 2 : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) : ℝ → ℝ) 0 = 0 by
      change (1 * ((0 : ℝ) - 0)) ^ 2 = 0
      simp)] at h
  have hne : mvfderiv 𝓘(ℝ, ℝ) (affineFun 1 0) 0 ≠ 0 := fun h' => by
    have h'' := congrArg unitValue h'
    rw [unitValue_affineFun] at h''
    exact one_ne_zero (h''.trans rfl)
  have hd : deriv ((affineFun 1 0 ^ 2 : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) : ℝ → ℝ) 0 = 0 := by
    change deriv (fun y : ℝ => (1 * (y - 0)) ^ 2) 0 = 0
    simp
  rw [hd, zero_mul] at h
  refine one_ne_zero (α := ℝ) ((he 0 _ hne).1 (a₁ := (1 : ℝ)) (a₂ := 0) ?_)
  rw [map_zero]
  simpa [constSec] using h.symm

/-- A symbol that is injective but not surjective is not elliptic. -/
theorem not_isEllipticSymbol_inl :
    ¬ IsEllipticSymbol (I := 𝓘(ℝ, ℝ)) (V := Bundle.Trivial ℝ ℝ) (W := Bundle.Trivial ℝ (ℝ × ℝ))
      (fun _ _ => LinearMap.inl ℝ ℝ ℝ) := by
  intro h
  obtain ⟨ξ, hξ⟩ := exists_ne_zero_covector
  obtain ⟨v, hv⟩ := (h 0 ξ hξ).2 ((0, 1) : ℝ × ℝ)
  exact zero_ne_one (congrArg Prod.snd hv)

/-- The symbol of `∂/∂x₀` on the plane is not elliptic. -/
theorem not_isEllipticSymbol_partial :
    ¬ IsEllipticSymbol (I := 𝓡 2) (V := Bundle.Trivial (EuclideanSpace ℝ (Fin 2)) ℝ)
      (W := Bundle.Trivial (EuclideanSpace ℝ (Fin 2)) ℝ)
      (fun x ξ => ((ξ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (EuclideanSpace.single 0 1)) •
        (LinearMap.id : Bundle.Trivial (EuclideanSpace ℝ (Fin 2)) ℝ x →ₗ[ℝ] _)) := by
  intro h
  have hne : (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ≠ 0 :=
    fun h' => by
      have h'' := congrArg
        (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L (EuclideanSpace.single 1 1)) h'
      simp at h''
  have h0 := (h 0 (EuclideanSpace.proj (1 : Fin 2)) hne).1 (a₁ := (1 : ℝ)) (a₂ := 0) (by
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 * (1 : ℝ) = _
    simp)
  exact one_ne_zero h0

/-- The value of a cotangent vector of the line at the unit vector is continuous. -/
theorem continuous_unitValue :
    Continuous fun p : TotalSpace (ℝ →L[ℝ] ℝ)
      (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] Bundle.Trivial ℝ ℝ x) => unitValue p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      fun y => (⟨y, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h := (contMDiffAt_id (x := p) (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
    (n := ∞)).clm_bundle_apply (h1.contMDiffAt.comp p (Bundle.contMDiff_proj _ p))
  exact ((Bundle.Trivial.homeomorphProd ℝ ℝ).continuous.continuousAt.comp h.continuousAt).snd

/-- On the line a family of symbols `a p x ξ(1)ᵐ` is continuous exactly when the coefficient `a`
is continuous in the parameter and the point together. -/
theorem isContinuousSymbolFamily_line_iff {P : Type*} [TopologicalSpace P] (m : ℕ)
    (a : P → ℝ → ℝ) :
    IsContinuousSymbolFamily (I := 𝓘(ℝ, ℝ)) (F := ℝ) (F' := ℝ) m
        (fun p x => lineSymbol (a p x) m x) ↔ Continuous fun q : P × ℝ => a q.1 q.2 := by
  constructor
  · intro h
    have h1 := ((Bundle.Trivial.homeomorphProd ℝ ℝ).continuous.comp
      (h.continuous_apply (affineFun 1 0) (constSec 1))).snd
    convert h1 using 1
    funext q
    have hd : deriv (affineFun 1 0 : ℝ → ℝ) q.2 = 1 := by
      change deriv (fun y => 1 * (y - 0)) q.2 = 1
      simp
    simp [lineSymbol, unitValue_mvfderiv, hd, constSec, Bundle.Trivial.homeomorphProd,
      Bundle.TotalSpace.toProd]
  · intro ha
    refine ⟨fun p x => ?_, ?_⟩
    · let L : (TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
        { toFun := unitValue
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine ⟨((MultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compLinearMap fun _ => L).smulRight
        (a p x • LinearMap.id), fun ξ => LinearMap.ext fun v => ?_⟩
      simp [lineSymbol, L, mul_assoc, mul_left_comm]
      exact Or.inl (Or.inl rfl)
    · have hp := (FiberBundle.Prod.isInducing_diag (ℝ →L[ℝ] ℝ)
        (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] Bundle.Trivial ℝ ℝ x) ℝ
        (Bundle.Trivial ℝ ℝ)).continuous.comp (continuous_snd (X := P))
      have hb := (Bundle.Trivial.homeomorphProd ℝ ℝ).continuous.comp (continuous_snd.comp hp)
      exact (Bundle.Trivial.homeomorphProd ℝ ℝ).symm.continuous.comp
        (hb.fst.prodMk (((ha.comp (continuous_fst.prodMk hb.fst)).mul
          ((continuous_unitValue.comp (continuous_fst.comp hp)).pow m)).mul hb.snd))

/-- The segment between multiples of the symbol of degree one is a continuous family. -/
theorem isContinuousSymbolFamily_segment :
    IsContinuousSymbolFamily (I := 𝓘(ℝ, ℝ)) (F := ℝ) (F' := ℝ) 1
      (fun t : ℝ => lineSymbol (1 + t) 1) :=
  (isContinuousSymbolFamily_line_iff 1 fun t _ => 1 + t).2
    (continuous_const.add continuous_fst)

/-- A family that jumps in the parameter is not continuous. -/
theorem not_isContinuousSymbolFamily_jump :
    ¬ IsContinuousSymbolFamily (I := 𝓘(ℝ, ℝ)) (F := ℝ) (F' := ℝ) 1
      (fun t : ℝ => lineSymbol (if t ≤ 0 then 1 else 2) 1) := by
  intro h
  have h2 : Continuous fun t : ℝ => if t ≤ 0 then (1 : ℝ) else 2 :=
    ((isContinuousSymbolFamily_line_iff 1 fun t _ => if t ≤ 0 then (1 : ℝ) else 2).1 h).comp
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
  obtain ⟨t, ht⟩ : (3 / 2 : ℝ) ∈ Set.range fun t : ℝ => if t ≤ 0 then (1 : ℝ) else 2 :=
    intermediate_value_univ 0 1 h2 (by norm_num)
  dsimp only at ht
  split_ifs at ht <;> norm_num at ht

/-- The symbol `|ξ(1)|` is not polynomial. -/
theorem not_isContinuousSymbolFamily_abs :
    ¬ IsContinuousSymbolFamily (I := 𝓘(ℝ, ℝ)) (F := ℝ) (F' := ℝ) 1
      (fun (_ : ℝ) x ξ => (|unitValue (x := x) ξ| •
        LinearMap.id : Bundle.Trivial ℝ ℝ x →ₗ[ℝ] Bundle.Trivial ℝ ℝ x)) := by
  rintro ⟨h, -⟩
  obtain ⟨T, hT⟩ := h 0 0
  obtain ⟨ξ, hξ⟩ := exists_ne_zero_covector
  have h1 := hT ξ
  have h2 := hT (-ξ)
  have h3 : T (fun _ => -ξ) = -T (fun _ => ξ) := by
    have h' := T.map_update_smul (fun _ => ξ) 0 (-1 : ℝ) ξ
    rw [Function.update_eq_self] at h'
    have hupd : Function.update (fun _ : Fin 1 => ξ) 0 ((-1 : ℝ) • ξ) = fun _ => -ξ := by
      funext i
      rw [Subsingleton.elim i 0, Function.update_self]
      exact neg_one_smul ℝ ξ
    rw [hupd] at h'
    rw [h']
    exact neg_one_smul ℝ _
  rw [h3, ← h1] at h2
  have hu : unitValue ξ ≠ 0 := fun h' => hξ (eq_of_unitValue_eq (by rw [h']; rfl))
  have hn : unitValue (-ξ) = -unitValue ξ := rfl
  have h4 := congrArg (fun L : Bundle.Trivial ℝ ℝ 0 →ₗ[ℝ] Bundle.Trivial ℝ ℝ 0 => L (1 : ℝ)) h2
  simp [hn] at h4
  exact hu (abs_eq_zero.1 (by linarith [abs_nonneg (unitValue ξ)]))

/-- An operator of order at most `m` is `∑ a α ∂ᵅ`, `|α| ≤ m`, with smooth matrices in every chart
and local frames, and its principal symbol is `∑ a α ξᵅ`, `|α| = m`, with no power of `i`. -/
theorem exists_classical_form {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {𝕜 : Type*} [RCLike 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [FiniteDimensional 𝕜 F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
    [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 n)]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
    [IsScalarTower ℝ 𝕜 F']
    {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, Module ℝ (W x)]
    [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
    [ContMDiffVectorBundle ∞ F' W (𝓡 n)]
    {m : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D) (P : EllipticPatch.Patch n M)
    (eV : Trivialization F (π F V)) [MemTrivializationAtlas eV]
    (eW : Trivialization F' (π F' W)) [MemTrivializationAtlas eW]
    (heV : P.chart.source ⊆ eV.baseSet) (heW : P.chart.source ⊆ eW.baseSet) :
    ∃ a : (Fin n → ℕ) → (Fin n → ℝ) → F →L[𝕜] F',
      (∀ α ∈ DifferentialOperator.multiIndices (Fin n) m,
        ContDiffOn ℝ ∞ (a α) P.chart.target) ∧
      (∀ (s : contMDiffSections (𝓡 n) 𝕜 F V) (y : Fin n → ℝ), y ∈ P.chart.target →
        P.read eW (D s).1 y = ∑ α ∈ DifferentialOperator.multiIndices (Fin n) m,
          a α y (EllipticTorus.multiPartial α (P.read eV s.1) y)) ∧
      ∀ σ, IsPrincipalSymbol m D σ → ∀ y ∈ P.chart.target,
        ∀ (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (v : F),
        (eW (TotalSpace.mk' F' (P.chart.symm y) (σ (P.chart.symm y)
            (ℓ.comp (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) P.chart (P.chart.symm y)))
            (eV.symm (P.chart.symm y) v)))).2 =
          ∑ α ∈ (DifferentialOperator.multiIndices (Fin n) m).filter
              (fun α => EllipticTorus.degree α = m),
            (EllipticTorus.realMonomial α (fun i => ℓ (Pi.single i 1)) : 𝕜) • a α y v :=
  hD.exists_localForm P eV eW heV heW

/-- The principal symbol is unique on every manifold, for bundles of finite rank: every covector
is a differential `df_x` with `f x = 0` and every vector the value of a section. -/
theorem isPrincipalSymbol_unique {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {𝕜 : Type*} [RCLike 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [FiniteDimensional 𝕜 F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ 𝕜 (V x)]
    [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 n)]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
    [IsScalarTower ℝ 𝕜 F']
    {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
    {m : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    {σ σ' : ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)}
    (h : IsPrincipalSymbol m D σ) (h' : IsPrincipalSymbol m D σ') : σ = σ' := by
  funext x ξ
  refine LinearMap.ext fun v => ?_
  obtain ⟨P, hx, -⟩ := EllipticPatch.exists_patch (n := n) x (Filter.univ_mem (f := nhds x))
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.1
    (P.chart.open_source.mem_nhds hx)
  let θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨b, b.contMDiff⟩
  let f₀ := cutLinear θ P hb fun i => ξ (patchVec P i x)
  let f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun y => f₀ y - f₀ x, f₀.contMDiff.sub contMDiff_const⟩
  have hf : mvfderiv (𝓡 n) f x = ξ := by
    change mvfderiv (𝓡 n) ((f₀ : M → ℝ) - fun _ => f₀ x) x = ξ
    rw [mvfderiv_sub (f₀.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const, sub_zero]
    refine sub_eq_zero.1 (eq_zero_of_apply_patchVec P hx _ fun i => ?_)
    rw [ContinuousLinearMap.sub_apply,
      mvfderiv_cutLinear_patchVec θ P hb _ i hx b.eventuallyEq_one, sub_self]
  obtain ⟨s, hs⟩ := exists_smoothSection_apply_eq (n := n) (F := F) (V := V) (𝕜 := 𝕜) x v
  have e := (h x f (sub_self _) s).symm.trans (h' x f (sub_self _) s)
  rw [hf, hs] at e
  exact (smul_right_injective _ (Nat.cast_ne_zero.2 m.factorial_ne_zero)) e

/-! ### Symbols of operators and of adjoints -/

section Operator

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)]
  {m : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
  {σ : ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ 𝕜 (V x)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)] [FiniteDimensional 𝕜 F']
  [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)] in
/-- The `m`-fold commutator with `f` is the section `m! σ (df) s`. -/
theorem iterate_commutatorFun_apply (h : IsPrincipalSymbol m D σ)
    (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (s : contMDiffSections (𝓡 n) 𝕜 F V) (x : M) :
    (((fun A => commutatorFun A f)^[m] D) s).1 x =
      (m.factorial : 𝕜) • σ x (mvfderiv (𝓡 n) f x) (s.1 x) := by
  let f' : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun y => f y - f x, f.contMDiff.sub contMDiff_const⟩
  have e : ∀ A : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W,
      commutatorFun A f = commutatorFun A f' := fun A => by
    refine LinearMap.ext fun t => Subtype.ext (funext fun y => ?_)
    have hs : contMDiffSections.smulFun f' t =
        contMDiffSections.smulFun f t - (f x : 𝕜) • t :=
      Subtype.ext (funext fun z => by
        show ((f z - f x : ℝ) : 𝕜) • t.1 z = (f z : 𝕜) • t.1 z - (f x : 𝕜) • t.1 z
        rw [RCLike.ofReal_sub, sub_smul])
    show (A (contMDiffSections.smulFun f t)).1 y - (f y : 𝕜) • (A t).1 y =
      (A (contMDiffSections.smulFun f' t)).1 y - ((f y - f x : ℝ) : 𝕜) • (A t).1 y
    rw [hs, map_sub, map_smul]
    show _ = ((A (contMDiffSections.smulFun f t)).1 y - (f x : 𝕜) • (A t).1 y) -
      ((f y - f x : ℝ) : 𝕜) • (A t).1 y
    rw [RCLike.ofReal_sub, sub_smul]
    abel
  have hd : mvfderiv (𝓡 n) f' x = mvfderiv (𝓡 n) f x := by
    change mvfderiv (𝓡 n) ((f : M → ℝ) - fun _ => f x) x = _
    rw [mvfderiv_sub (f.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const, sub_zero]
  rw [funext e, Manifold.iterate_commutatorFun_apply_of_eq_zero (sub_self (f x)) m D s,
    h x f' (sub_self _) s, hd]

omit [T2Space M] [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ 𝕜 (V x)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)] [FiniteDimensional 𝕜 F']
  [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W (𝓡 n)] in
/-- The symbols of a continuous family of degree `m` are homogeneous of degree `m`. -/
theorem symbolFamily_smul {Q : Type*} [TopologicalSpace Q]
    {τ : Q → ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)}
    (h : IsContinuousSymbolFamily (F := F) (F' := F') m τ) (q : Q) (x : M) (r : ℝ)
    (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) : τ q x (r • ξ) = r ^ m • τ q x ξ := by
  obtain ⟨T, hT⟩ := h.1 q x
  rw [hT, hT]
  simpa using T.map_smul_univ (fun _ => r) fun _ => ξ

omit [∀ x, IsScalarTower ℝ 𝕜 (V x)] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W (𝓡 n)] in
/-- For smooth bundles of finite rank a family of homogeneous polynomials is continuous in the
parameter, the point and the vectors together exactly when its values on the differentials of smooth
functions and on smooth sections are continuous. -/
theorem isContinuousSymbolFamily_iff_apply {Q : Type*} [TopologicalSpace Q]
    {τ : Q → ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)} :
    IsContinuousSymbolFamily (F := F) (F' := F') m τ ↔
      (∀ q x, ∃ T : MultilinearMap ℝ (fun _ : Fin m => TangentSpace (𝓡 n) x →L[ℝ] ℝ)
        (V x →ₗ[𝕜] W x), ∀ ξ, τ q x ξ = T fun _ => ξ) ∧
      ∀ (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (s : contMDiffSections (𝓡 n) 𝕜 F V),
        Continuous fun q : Q × M =>
          TotalSpace.mk' F' q.2 (τ q.1 q.2 (mvfderiv (𝓡 n) f q.2) (s.1 q.2)) :=
  isContinuousSymbolFamily_iff

omit [∀ x, IsScalarTower ℝ 𝕜 (V x)] in
/-- The principal symbol of an operator is homogeneous polynomial of degree `m` and a constant
continuous family, for any parameter space. -/
theorem isContinuousSymbolFamily_principalSymbol {Q : Type*} [TopologicalSpace Q]
    (hD : IsDifferentialOperator m D) (h : IsPrincipalSymbol m D σ) :
    IsContinuousSymbolFamily (F := F) (F' := F') m fun _ : Q => σ := by
  refine isContinuousSymbolFamily_iff.2 ⟨fun _ x => ?_, fun f s => ?_⟩
  · classical
    obtain ⟨P, hx, hP⟩ := EllipticPatch.exists_patch (n := n) x (Filter.inter_mem
      ((trivializationAt F V x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x))
      ((trivializationAt F' W x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F' W x)))
    have heV := hP.trans Set.inter_subset_left
    have heW := hP.trans Set.inter_subset_right
    obtain ⟨a, -, -, hσ⟩ := hD.exists_localForm P _ _ heV heW
    set S := (DifferentialOperator.multiIndices (Fin n) m).filter
      fun α => EllipticTorus.degree α = m
    set E := (trivializationAt F V x).linearEquivAt 𝕜 x (heV hx)
    set E' := (trivializationAt F' W x).linearEquivAt 𝕜 x (heW hx)
    let L : (Fin n → ℕ) → (V x →ₗ[𝕜] W x) := fun α =>
      E'.symm.toLinearMap ∘ₗ (a α (P.chart x)).toLinearMap ∘ₗ E.toLinearMap
    have hS : ∀ α : S, (EllipticTorus.indexList (α : Fin n → ℕ)).length = m := fun α =>
      (EllipticTorus.length_indexList _).trans (Finset.mem_filter.1 α.2).2
    let T : S → MultilinearMap ℝ (fun _ : Fin m => TangentSpace (𝓡 n) x →L[ℝ] ℝ)
        (V x →ₗ[𝕜] W x) := fun α =>
      ((MultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compLinearMap fun k =>
        { toFun := fun η : TangentSpace (𝓡 n) x →L[ℝ] ℝ => η (patchVec P
            ((EllipticTorus.indexList (α : Fin n → ℕ)).get (Fin.cast (hS α).symm k)) x)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }).smulRight (L α)
    refine ⟨∑ α, T α, fun ξ => LinearMap.ext fun v => E'.injective ?_⟩
    set ds : (Fin n → ℝ) →L[ℝ] TangentSpace (𝓡 n) x :=
      mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 n) P.chart.symm (P.chart x)
    have hsx : P.chart.symm (P.chart x) = x := P.chart.left_inv hx
    have hξ : (ξ.comp ds).comp (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) P.chart x) = ξ := by
      refine ContinuousLinearMap.ext fun w => congrArg ξ ?_
      have hs : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 n) P.chart.symm (P.chart x) :=
        (P.contMDiffOn_symm.contMDiffAt
          (P.chart.open_target.mem_nhds (P.chart.map_source hx))).mdifferentiableAt (by simp)
      have hc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Fin n → ℝ) P.chart x :=
        (P.contMDiffOn_chart.contMDiffAt
          (P.chart.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
      have h1 := mfderiv_comp_apply x hs hc w
      have hid : mfderiv (𝓡 n) (𝓡 n) (P.chart.symm ∘ P.chart) x =
          mfderiv (𝓡 n) (𝓡 n) id x := by
        refine Filter.EventuallyEq.mfderiv_eq ?_
        filter_upwards [P.chart.open_source.mem_nhds hx] with z hz using P.chart.left_inv hz
      rw [hid, mfderiv_id] at h1
      exact h1.symm
    have hy := hσ σ h (P.chart x) (P.chart.map_source hx)
    rw [hsx] at hy
    have hy' := hy (ξ.comp ds) (E v)
    rw [hξ] at hy'
    have hEv : (trivializationAt F V x).symm x (E v) = v :=
      (trivializationAt F V x).symm_apply_apply_mk (heV hx) v
    rw [hEv] at hy'
    refine Eq.trans hy' ?_
    rw [sum_apply, LinearMap.sum_apply, map_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hp : (∏ k : Fin m, ξ (patchVec P
        ((EllipticTorus.indexList (α : Fin n → ℕ)).get (Fin.cast (hS α).symm k)) x)) =
        EllipticTorus.realMonomial (α : Fin n → ℕ) fun i => ξ (patchVec P i x) := by
      rw [EllipticTorus.realMonomial, ← EllipticTorus.prod_map_indexList, ← List.prod_ofFn]
      exact congrArg List.prod (List.ext_getElem (by simp [hS α]) fun k h1 h2 => by simp)
    have hval : T α (fun _ => ξ) = (EllipticTorus.realMonomial (α : Fin n → ℕ)
        fun i => ξ (patchVec P i x)) • L α := by
      rw [← hp]; rfl
    rw [hval, LinearMap.smul_apply, ← algebraMap_smul 𝕜 _ (L α v), map_smul]
    simp [L, patchVec, ds]
    rfl
  · have hc := ((((fun A => commutatorFun A f)^[m] D)
      ((m.factorial : 𝕜)⁻¹ • s)).2).continuous.comp (continuous_snd (X := Q))
    refine hc.congr fun q => ?_
    refine congrArg (TotalSpace.mk' F' q.2) ?_
    rw [iterate_commutatorFun_apply h, Submodule.coe_smul, Pi.smul_apply, map_smul,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero)]

omit [FiniteDimensional 𝕜 F] [∀ x, IsScalarTower ℝ 𝕜 (V x)] [FiniteDimensional 𝕜 F']
  [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)] in
/-- A formal adjoint has the symbol `(-1)ᵐ σ*` and is elliptic with the operator. -/
theorem adjoint_symbol_and_ellipticity [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V] [IsSmoothHermitianBundle (𝓡 n) 𝕜 F' W]
    [∀ x, FiniteDimensional 𝕜 (V x)] [∀ x, FiniteDimensional 𝕜 (W x)]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    {D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V}
    (h : IsFormalAdjoint g D D') (hD : IsDifferentialOperator m D) (hσ : IsPrincipalSymbol m D σ) :
    IsPrincipalSymbol m D' (fun x ξ => (-1 : 𝕜) ^ m • LinearMap.adjoint (σ x ξ)) ∧
      (IsEllipticSymbol σ → IsEllipticOperator m D') :=
  ⟨h.isPrincipalSymbol_adjoint hD hσ, fun he => h.isEllipticOperator ⟨hD, σ, hσ, he⟩⟩

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ 𝕜 (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [FiniteDimensional 𝕜 F'] [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)]
  [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W (𝓡 n)] in
/-- Where a non-zero covector exists, an elliptic symbol forces equal ranks. -/
theorem finrank_eq_of_isEllipticSymbol (h : IsEllipticSymbol σ) {x : M}
    {ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) : Module.finrank 𝕜 (V x) = Module.finrank 𝕜 (W x) :=
  (LinearEquiv.ofBijective (σ x ξ) (h x ξ hξ)).finrank_eq

end Operator

end Manifold.SymbolSanity

end

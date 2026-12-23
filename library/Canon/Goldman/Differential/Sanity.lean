/-
Tests for differentials of functions of representations.
-/
import Canon.Goldman.Differential
import Canon.Lemmas.Goldman.Product.Infinitesimal
import Canon.Lemmas.Goldman.LieGroup.QuaternionSwitch
import Canon.Lemmas.Goldman.Representation.CurveLift
import Canon.Lemmas.Goldman.Representation.LineVelocity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for `Goldman.IsDifferentialAt`

For `ℤ` in `ℝˣ` the value at the generator has a differential at the trivial representation; on
the velocity of `t ↦ exp (s t)` it is `s`, so it is not `0`.  A constant function has differential
`0`, and where every cocycle is a velocity, so at every smooth point, there is one differential.

In the units of an algebra, where the adjoint action is not trivial, velocities are cocycles for
the twist by `Ad ∘ φ` and moving by conjugation gives coboundaries.  So the real part of a value in
`ℍˣ` has a differential, `u ↦ re (u γ φ γ)`, which is not `0`, and the coordinate `imI`, which
conjugation moves, has none.
-/

noncomputable section

namespace Goldman.DifferentialSanity

open scoped Manifold ContDiff
open groupCohomology Goldman.RealLine

/-- The value at the generator has a differential at the trivial representation. -/
theorem exists_differential_value :
    ∃ L : H1 trivialCoeff →ₗ[ℝ] ℝ, IsDifferentialAt 𝓘(ℝ, ℝ) 1 genValue L := by
  let L₀ : cocycles₁ trivialCoeff →ₗ[ℝ] ℝ :=
    { toFun := fun u => @id ℝ (u gen)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker (H1π trivialCoeff).hom ≤ LinearMap.ker L₀ := fun u hu => by
    obtain ⟨X, hX⟩ := (H1π_eq_zero_iff u).1 (LinearMap.mem_ker.1 hu)
    rw [LinearMap.mem_ker]
    show @id ℝ (u gen) = 0
    rw [← congrFun hX gen]
    show @id ℝ (LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ 1 X - X) = 0
    rw [map_one, Module.End.one_apply, sub_self]
    rfl
  obtain ⟨Q, hQ⟩ := LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective (H1π trivialCoeff)).1 inferInstance))
  refine ⟨L₀.comp Q, fun c hc hc0 u hu => ?_⟩
  have h : L₀ (Q (H1π trivialCoeff u)) = L₀ u := by
    rw [← sub_eq_zero, ← map_sub]
    refine LinearMap.mem_ker.1 (hker ?_)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hQ _
  have h' := hasDerivAt_value hc gen
  rw [hc0, MonoidHom.one_apply, Units.val_one, mul_one, ← hu gen] at h'
  exact h.symm ▸ h'

/-- A differential of the value at the generator sends the velocity of `t ↦ exp (s t)` to `s`. -/
theorem differential_value_exp (s : ℝ) :
    ∃ u : cocycles₁ trivialCoeff, (∀ γ, u γ = velocity 𝓘(ℝ, ℝ) (fun t => ofGen (expUnit (s * t))) γ) ∧
      ∀ L : H1 trivialCoeff →ₗ[ℝ] ℝ, IsDifferentialAt 𝓘(ℝ, ℝ) 1 genValue L → L (H1π trivialCoeff u) = s := by
  let c : ℝ → (Multiplicative ℤ →* ℝˣ) := fun t => ofGen (expUnit (s * t))
  have hc : IsSmoothCurve 𝓘(ℝ, ℝ) c := IsSmoothCurve.of_contMDiff fun γ => by
    simp only [c, ofGen, zpowersHom_apply, ← expUnit_mul]
    exact contMDiff_expUnit.comp (contDiff_const.mul (contDiff_const.mul contDiff_id)).contMDiff
  have hone : expUnit 0 = 1 := Units.ext Real.exp_zero
  have hc0 : c 0 = 1 := by
    refine MonoidHom.ext fun γ => ?_
    simp [c, ofGen, zpowersHom_apply, hone]
  have hval : ∀ γ, HasDerivAt (fun t => ((c t γ : ℝˣ) : ℝ))
      ((γ.toAdd : ℝ) * s) 0 := fun γ => by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul s).const_mul (γ.toAdd : ℝ)).exp
    simp only [id_eq, mul_zero, Real.exp_zero, one_mul, mul_one] at h
    refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [c, ofGen, zpowersHom_apply, ← expUnit_mul]
    rfl
  have hvel : ∀ γ, @id ℝ (velocity 𝓘(ℝ, ℝ) c γ) = (γ.toAdd : ℝ) * s := fun γ => by
    have h := hasDerivAt_value hc γ
    rw [hc0, MonoidHom.one_apply, Units.val_one, mul_one] at h
    exact h.unique (hval γ)
  have hmem : (fun γ => velocity 𝓘(ℝ, ℝ) c γ) ∈ cocycles₁ trivialCoeff :=
    (mem_cocycles₁_iff (A := trivialCoeff) _).2 fun a b => by
      show @id ℝ (velocity 𝓘(ℝ, ℝ) c (a * b)) =
        @id ℝ (LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ 1 (velocity 𝓘(ℝ, ℝ) c b)) +
          @id ℝ (velocity 𝓘(ℝ, ℝ) c a)
      rw [map_one, Module.End.one_apply, hvel, hvel, hvel, toAdd_mul, Int.cast_add]
      ring
  refine ⟨⟨_, hmem⟩, fun γ => ?_, fun L hL => ?_⟩
  · rfl
  · have h : HasDerivAt (fun t => ((c t gen : ℝˣ) : ℝ)) _ 0 :=
      hL c hc hc0 ⟨_, hmem⟩ fun γ => by rfl
    refine (h.unique (hval gen)).trans ?_
    simp [gen]

/-- So the differential of the value at the generator is not `0`. -/
theorem not_isDifferentialAt_value_zero : ¬ IsDifferentialAt 𝓘(ℝ, ℝ) 1 genValue
    (0 : H1 trivialCoeff →ₗ[ℝ] ℝ) := fun h => by
  obtain ⟨u, -, hu⟩ := differential_value_exp 1
  exact zero_ne_one ((hu 0 h : (0 : ℝ) = 1))

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type u} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type u} [Group π] {φ : π →* G}

/-- A constant function has differential `0`. -/
theorem isDifferentialAt_const (b : 𝕜) :
    IsDifferentialAt I φ (fun _ => b) 0 := fun _ _ _ _ _ => hasDerivAt_const 0 b

/-- Where every cocycle is the velocity of a curve, there is one differential. -/
theorem differential_unique {F : (π →* G) → 𝕜}
    {L L' : H1 (Rep.of ((LieGroup.adRepresentation I G).comp φ)) →ₗ[𝕜] 𝕜}
    (hu : ∀ u : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ)),
      ∃ c, IsSmoothCurve I c ∧ c 0 = φ ∧ ∀ γ, u γ = velocity I c γ)
    (hL : IsDifferentialAt I φ F L) (hL' : IsDifferentialAt I φ F L') : L = L' := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨u, rfl⟩ := (ModuleCat.epi_iff_surjective
    (H1π (Rep.of ((LieGroup.adRepresentation I G).comp φ)))).1 inferInstance y
  obtain ⟨c, hc, hc0, hv⟩ := hu u
  exact (hL c hc hc0 u hv).unique (hL' c hc hc0 u hv)

/-- At a smooth point there is one differential. -/
theorem differential_unique_of_isSmoothPoint (hφ : IsSmoothPoint I φ) {F : (π →* G) → 𝕜}
    {L L' : H1 (Rep.of ((LieGroup.adRepresentation I G).comp φ)) →ₗ[𝕜] 𝕜}
    (hL : IsDifferentialAt I φ F L) (hL' : IsDifferentialAt I φ F L') : L = L' :=
  differential_unique (fun u => by
    obtain ⟨c, hc, hc0, hv⟩ := hφ.exists_isSmoothCurve (@isOpen_univ _ (homTopology π G))
      (Set.mem_univ φ) (u := fun γ => u γ) fun g k =>
        ((mem_cocycles₁_iff (A := Rep.of ((LieGroup.adRepresentation I G).comp φ)) u).1
          u.2 g k).trans (add_comm _ _)
    exact ⟨fun t => (c t).1, hc, hc0, hv⟩) hL hL'

section Units

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {π : Type} [Group π]

/-- The coefficients at `φ`: the algebra, with `γ` acting by conjugation by `φ γ`. -/
abbrev unitsCoeff (φ : π →* Rˣ) : Rep ℝ π :=
  Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, R) Rˣ).comp φ)

/-- The velocity of a smooth curve through `φ` is a cocycle for the action twisted by `Ad ∘ φ`. -/
theorem exists_cocycle_velocity {c : ℝ → (π →* Rˣ)} {φ : π →* Rˣ}
    (hc : IsSmoothCurve 𝓘(ℝ, R) c) (hc0 : c 0 = φ) :
    ∃ u : cocycles₁ (unitsCoeff φ), ∀ γ, u γ = velocity 𝓘(ℝ, R) c γ := by
  subst hc0
  refine ⟨⟨fun γ => velocity 𝓘(ℝ, R) c γ, (mem_cocycles₁_iff (A := unitsCoeff (c 0)) _).2
    fun g k => ?_⟩, fun γ => rfl⟩
  set w : π → R := fun γ => @id R (velocity 𝓘(ℝ, R) c γ)
  have hd : ∀ γ, HasDerivAt (fun t => (c t γ : R)) (w γ * (c 0 γ : R)) 0 := fun γ =>
    hasDerivAt_units_curve γ (hc.contMDiffAt γ)
  have h1 : HasDerivAt (fun t => (c t (g * k) : R))
      (w g * (c 0 g : R) * (c 0 k : R) + (c 0 g : R) * (w k * (c 0 k : R))) 0 :=
    ((hd g).mul (hd k)).congr_of_eventuallyEq (.of_forall fun t => by simp)
  show w (g * k) =
    @id R (LieGroup.adRepresentation 𝓘(ℝ, R) Rˣ (c 0 g) (velocity 𝓘(ℝ, R) c k)) + w g
  refine Eq.trans ?_ (congrArg (· + w g)
    (adRepresentation_units_apply (𝕜 := ℝ) (c 0 g) (w k))).symm
  refine (Units.mul_left_inj (c 0 (g * k))).1 (((hd (g * k)).unique h1).trans ?_)
  show _ = ((c 0 g : R) * w k * (↑(c 0 g)⁻¹ : R) + w g) * _
  rw [map_mul, Units.val_mul, add_mul, ← mul_assoc (w g), ← mul_assoc _ (c 0 g : R),
    Units.inv_mul_cancel_right, mul_assoc _ (w k), add_comm]

/-- Moving `φ` by conjugation with a curve `g` through `1` gives as velocity the coboundary
`X - Ad (φ γ) X` of the derivative `X` of `g`. -/
theorem velocity_conj (φ : π →* Rˣ) {g : ℝ → Rˣ} {X : R}
    (hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, R) ∞ g) (hg0 : g 0 = 1)
    (hX : HasDerivAt (fun t => (g t : R)) X 0) :
    IsSmoothCurve 𝓘(ℝ, R) (fun t => (MulAut.conj (g t)).toMonoidHom.comp φ) ∧
      ∀ γ, @id R (velocity 𝓘(ℝ, R) (fun t => (MulAut.conj (g t)).toMonoidHom.comp φ) γ) =
        X - (φ γ : R) * X * (↑(φ γ)⁻¹ : R) := by
  let c : ℝ → (π →* Rˣ) := fun t => (MulAut.conj (g t)).toMonoidHom.comp φ
  have hc : IsSmoothCurve 𝓘(ℝ, R) c := IsSmoothCurve.of_contMDiff fun γ =>
    (hg.mul contMDiff_const).mul hg.inv
  have hc0 : c 0 = φ := MonoidHom.ext fun γ => by simp [c, hg0]
  refine ⟨hc, fun γ => ?_⟩
  have h1 := (hasDerivAt_units_curve γ (hc.contMDiffAt γ)).mul hX
  have h2 : HasDerivAt (fun t => (c t γ : R) * (g t : R)) (X * (φ γ : R)) 0 :=
    (hX.mul_const (φ γ : R)).congr_of_eventuallyEq (.of_forall fun t => by simp [c])
  have h3 := h1.unique h2
  rw [hc0] at h3
  simp only [hg0, Units.val_one, mul_one] at h3
  show @id R (velocity 𝓘(ℝ, R) c γ) = _
  rw [← Units.mul_left_inj (φ γ), sub_mul, Units.inv_mul_cancel_right]
  exact eq_sub_of_add_eq h3

end Units

section Quaternion

open scoped Quaternion
open Goldman.QuaternionSwitch (genJ turn turn_ne_zero)

/-- The representation of `ℤ` with the non-central value `1 + k` at the generator. -/
abbrev turnRep : Multiplicative ℤ →* ℍ[ℝ]ˣ := ofGen (Units.mk0 turn turn_ne_zero)

/-- The real part of a quaternion. -/
def realPart : ℍ[ℝ] →ₗ[ℝ] ℝ where
  toFun q := q.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient of `i` of a quaternion. -/
def iPart : ℍ[ℝ] →ₗ[ℝ] ℝ where
  toFun q := q.imI
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The real part of a value has at every representation a differential: the class of `u` goes to
`re (u γ φ γ)`, the same for all representatives as the real part is invariant. -/
theorem exists_differential_re {π : Type} [Group π] (φ : π →* ℍ[ℝ]ˣ) (γ : π) :
    ∃ L : H1 (unitsCoeff φ) →ₗ[ℝ] ℝ,
      IsDifferentialAt 𝓘(ℝ, ℍ[ℝ]) φ (fun ψ => realPart (ψ γ : ℍ[ℝ]ˣ)) L ∧
        ∀ u : cocycles₁ (unitsCoeff φ),
          L (H1π (unitsCoeff φ) u) = realPart (@id ℍ[ℝ] (u γ) * (φ γ : ℍ[ℝ])) := by
  let L₀ : cocycles₁ (unitsCoeff φ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => realPart (@id ℍ[ℝ] (u γ) * (φ γ : ℍ[ℝ]))
      map_add' := fun u v => by
        show realPart ((@id ℍ[ℝ] (u γ) + @id ℍ[ℝ] (v γ)) * _) = _
        rw [add_mul, map_add]
      map_smul' := fun a u => by
        show realPart ((a • @id ℍ[ℝ] (u γ)) * _) = _
        rw [smul_mul_assoc, map_smul]
        rfl }
  have hker : LinearMap.ker (H1π (unitsCoeff φ)).hom ≤ LinearMap.ker L₀ := fun u hu => by
    obtain ⟨X, hX⟩ := (H1π_eq_zero_iff u).1 (LinearMap.mem_ker.1 hu)
    rw [LinearMap.mem_ker]
    show realPart (@id ℍ[ℝ] (u γ) * (φ γ : ℍ[ℝ])) = 0
    rw [← congrFun hX γ]
    show realPart ((@id ℍ[ℝ] (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (φ γ) X) - @id ℍ[ℝ] X) *
      (φ γ : ℍ[ℝ])) = 0
    rw [show @id ℍ[ℝ] (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (φ γ) X) =
      (φ γ : ℍ[ℝ]) * @id ℍ[ℝ] X * (↑(φ γ)⁻¹ : ℍ[ℝ]) from
        adRepresentation_units_apply (𝕜 := ℝ) (φ γ) (@id ℍ[ℝ] X), sub_mul,
      Units.inv_mul_cancel_right, map_sub]
    show ((φ γ : ℍ[ℝ]) * @id ℍ[ℝ] X).re - (@id ℍ[ℝ] X * (φ γ : ℍ[ℝ])).re = 0
    simp
    ring
  obtain ⟨Q, hQ⟩ := LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective (H1π (unitsCoeff φ))).1 inferInstance))
  have hval : ∀ u, L₀ (Q (H1π (unitsCoeff φ) u)) = L₀ u := fun u => by
    rw [← sub_eq_zero, ← map_sub]
    refine LinearMap.mem_ker.1 (hker ?_)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hQ _
  refine ⟨L₀.comp Q, fun c hc hc0 u hu => ?_, hval⟩
  subst hc0
  have h := realPart.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_units_curve γ (hc.contMDiffAt γ))
  rw [← hu γ] at h
  exact (hval u).symm ▸ h

/-- So that differential is not `0`: along `t ↦ exp t (1 + k)` the real part grows with speed
`1`. -/
theorem not_isDifferentialAt_re_zero :
    ¬ IsDifferentialAt 𝓘(ℝ, ℍ[ℝ]) turnRep (fun ψ => realPart (ψ gen : ℍ[ℝ]ˣ))
      (0 : H1 (unitsCoeff turnRep) →ₗ[ℝ] ℝ) := by
  intro h
  let g : ℝ → ℍ[ℝ]ˣ := fun t =>
    Units.mk0 (Real.exp t • turn) (smul_ne_zero (Real.exp_ne_zero t) turn_ne_zero)
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ g := ContMDiff.of_comp_isOpenEmbedding
    Units.isOpenEmbedding_val (Real.contDiff_exp.smul contDiff_const).contMDiff
  have hc : IsSmoothCurve 𝓘(ℝ, ℍ[ℝ]) fun t => ofGen (g t) := IsSmoothCurve.of_contMDiff fun γ => by
    simp only [ofGen, zpowersHom_apply]
    cases γ.toAdd with
    | ofNat m =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast]
      exact (contMDiff_pow m).comp hg
    | negSucc m =>
      simp only [zpow_negSucc]
      exact ((contMDiff_pow (m + 1)).comp hg).inv
  have hc0 : ofGen (g 0) = turnRep := congrArg ofGen (Units.ext (by simp [g]))
  obtain ⟨u, hu⟩ := exists_cocycle_velocity hc hc0
  have h1 : HasDerivAt (fun t => realPart (ofGen (g t) gen : ℍ[ℝ]ˣ)) 1 0 := by
    have e := (Real.hasDerivAt_exp 0).mul_const turn.re
    rw [Real.exp_zero, one_mul, show turn.re = 1 from rfl] at e
    refine e.congr_of_eventuallyEq (.of_forall fun t => ?_)
    show (ofGen (g t) gen : ℍ[ℝ]).re = Real.exp t * 1
    rw [ofGen_gen]
    show (Real.exp t • turn).re = _
    rw [Quaternion.re_smul, show turn.re = 1 from rfl, smul_eq_mul]
  exact zero_ne_one ((h _ hc hc0 u hu).unique h1)

/-- The coefficient of `i` at the generator has no differential at `1 + k`: conjugation moves it,
though the velocity has class `0`. -/
theorem not_exists_differential_imI :
    ¬ ∃ L : H1 (unitsCoeff turnRep) →ₗ[ℝ] ℝ,
      IsDifferentialAt 𝓘(ℝ, ℍ[ℝ]) turnRep (fun ψ => iPart (ψ gen : ℍ[ℝ]ˣ)) L := by
  rintro ⟨L, hL⟩
  have hj : genJ.re = 0 ∧ genJ.imI = 0 ∧ genJ.imJ = 1 ∧ genJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hr : turn.re = 1 ∧ turn.imI = 0 ∧ turn.imJ = 0 ∧ turn.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩
  let g : ℝ → ℍ[ℝ]ˣ := fun t => Units.mk0 (1 + t • genJ) fun h => by
    simpa [hj] using congrArg QuaternionAlgebra.re h
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ g := ContMDiff.of_comp_isOpenEmbedding
    Units.isOpenEmbedding_val (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have hg0 : g 0 = 1 := Units.ext (by simp [g])
  have hgd : HasDerivAt (fun t => (g t : ℍ[ℝ])) genJ 0 :=
    one_smul ℝ genJ ▸ ((hasDerivAt_id (0 : ℝ)).smul_const genJ).const_add (1 : ℍ[ℝ])
  obtain ⟨hc, hv⟩ := velocity_conj turnRep hg hg0 hgd
  set c := fun t => (MulAut.conj (g t)).toMonoidHom.comp turnRep
  have hc0 : c 0 = turnRep := MonoidHom.ext fun γ => by simp [c, hg0]
  obtain ⟨u, hu⟩ := exists_cocycle_velocity hc hc0
  have hu0 : H1π (unitsCoeff turnRep) u = 0 := by
    refine (H1π_eq_zero_iff (A := unitsCoeff turnRep) u).2 ⟨-genJ, funext fun γ => ?_⟩
    refine Eq.trans ?_ ((congrArg (@id ℍ[ℝ]) (hu γ)).trans (hv γ)).symm
    show @id ℍ[ℝ] (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (turnRep γ) (-genJ)) - -genJ = _
    refine (congrArg (· - -genJ)
      (adRepresentation_units_apply (𝕜 := ℝ) (turnRep γ) (-genJ))).trans ?_
    simp only [mul_neg, neg_mul]
    abel
  have h := hL c hc hc0 u hu
  rw [hu0, map_zero] at h
  have hd := iPart.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_units_curve gen (hc.contMDiffAt gen))
  have h2 := h.unique hd
  rw [hv gen, hc0, ofGen_gen, sub_mul] at h2
  change (0 : ℝ) = (genJ * turn - turn * genJ * turn⁻¹ * turn).imI at h2
  rw [inv_mul_cancel_right₀ turn_ne_zero] at h2
  simp [hj, hr] at h2
  norm_num at h2

end Quaternion

end Goldman.DifferentialSanity

end

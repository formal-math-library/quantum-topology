/-
The stabiliser of a tuple in SU(n) acts on the harmonic velocities with connected orbits.
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.Chart

/-!
# The orbits of the stabiliser of a tuple

The stabiliser of a tuple in `SU(n)` need not be connected, but every element is the product of a
central one and the exponential of an element of the infinitesimal stabiliser.  So the orbits of its
action on the harmonic velocities are connected.

## Main results

* `HitchinSingular.exists_commuting_log`: every unitary matrix is the exponential of a matrix that
  commutes with all that commutes with it.
* `HitchinSingular.exists_harmonicAd_stabiliserExp`: the action of an element of the stabiliser is
  that of an exponential.
* `HitchinSingular.continuous_harmonicAd_stabiliserExp`: the action of the exponentials is
  continuous.
-/

open Matrix NormedSpace FlatConnection FurtherTheory.Faithful LaszloCone
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace HitchinSingular

variable {g n : ℕ} {a : Tuple g n}

/-- A unitary matrix is the exponential of `i` times a self-adjoint matrix that commutes with all
that commutes with it. -/
theorem exists_commuting_log {u : Matrix (Fin n) (Fin n) ℂ} (hu : u ∈ unitaryGroup (Fin n) ℂ) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, star H = H ∧ exp (Complex.I • H) = u ∧
      ∀ b, Commute u b → Commute (star u) b → Commute H b := by
  have h0 : IsStarNormal u := ⟨by
    rw [Commute, SemiconjBy, Unitary.star_mul_self_of_mem hu, Unitary.mul_star_self_of_mem hu]⟩
  have h1 : ContinuousOn Complex.arg (spectrum ℂ u) := (Matrix.finite_spectrum u).continuousOn _
  refine ⟨cfc (fun z => (Complex.arg z : ℂ)) u, IsSelfAdjoint.cfc_arg u, ?_, fun b hb hb' =>
    hb.cfc hb' _⟩
  rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ u]
  refine cfc_congr fun y hy => ?_
  have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary hu hy
  have : Complex.I * y.arg = Complex.log y :=
    Complex.ext (by simp [Complex.log_re, hy₁]) (by simp [Complex.log_im])
  simpa [← Complex.exp_eq_exp_ℂ, this] using Complex.exp_log (by aesop)

/-- **The action of an element of the stabiliser** is that of an exponential. -/
theorem exists_harmonicAd_stabiliserExp [NeZero n] (k : stabiliser a) :
    ∃ X : LinearMap.ker (orbitMap a), ∀ w, harmonicAd (stabiliserExp X 1) w = harmonicAd k w := by
  obtain ⟨H, hH, hk, hc⟩ := exists_commuting_log (mem_specialUnitaryGroup_iff.1 k.1.2).1
  have hHa : ∀ x, Commute H (a x).1 := fun x => hc _
    (congrArg Subtype.val (commute_of_mem_stabiliser k.2 x))
      (congrArg Subtype.val (commute_of_mem_stabiliser (k⁻¹).2 x))
  let μ : ℂ := -(Complex.I * Matrix.trace H / n)
  have hμ : star μ = -μ := by
    have h1 : star (Matrix.trace H) = Matrix.trace H := by
      rw [← trace_conjTranspose, ← star_eq_conjTranspose, hH]
    simp only [μ, star_neg, star_div₀, star_mul, h1, star_natCast]
    simp
    ring
  let Y : Matrix (Fin n) (Fin n) ℂ := Complex.I • H + μ • 1
  have hY : Y ∈ suAlgebra n := by
    refine mem_suAlgebra.2 ⟨?_, ?_⟩
    · simp only [Y, star_add, star_smul, hH, hμ, star_one, neg_smul, neg_add]
      simp
    · simp only [Y, trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, μ]
      field_simp [NeZero.ne (n : ℂ)]
      ring
  have hYa : ∀ x, Commute Y (a x).1 := fun x =>
    ((hHa x).smul_left _).add_left ((Commute.one_left _).smul_left _)
  have hX : orbitMap a ⟨Y, hY⟩ = 0 := funext fun x => by
    refine sub_eq_zero.2 (Subtype.ext ?_)
    rw [coe_suAd]
    show Y = _
    rw [← (hYa x).eq, mul_assoc, su_mul_star, mul_one]
  refine ⟨⟨⟨Y, hY⟩, hX⟩, fun w => Subtype.ext (funext fun x => Subtype.ext ?_)⟩
  refine (suUnit_stabiliserExp _ 1 (w.1 x).1).trans ?_
  have h1 : Commute (Complex.I • H) (μ • 1) := (Commute.one_right _).smul_right _
  have h2 : exp (μ • 1) * (w.1 x).1 * exp (-(μ • 1)) = (w.1 x).1 := by
    have h3 : Commute (μ • 1) (w.1 x).1 := (Commute.one_left _).smul_left _
    rw [h3.exp_left.eq, mul_assoc, LaszloCone.exp_mul_exp_neg, mul_one]
  have h4 : star k.1.1 = exp (-(Complex.I • H)) := by
    rw [← hk, star_exp, star_smul, hH, Complex.star_def, Complex.conj_I, neg_smul]
  have h5 : exp (-Y) = exp (-(μ • 1)) * exp (-(Complex.I • H)) := by
    rw [← Matrix.exp_add_of_commute _ _ h1.symm.neg_left.neg_right]
    congr 1
    simp only [Y]
    abel
  show exp ((1 : ℝ) • Y) * (w.1 x).1 * exp (-((1 : ℝ) • Y)) = k.1.1 * (w.1 x).1 * star k.1.1
  rw [one_smul, h5, h4, Matrix.exp_add_of_commute _ _ h1, hk]
  conv_rhs => rw [← h2]
  simp only [mul_assoc]

/-- The action of the exponentials of an element of the infinitesimal stabiliser is continuous. -/
theorem continuous_harmonicAd_stabiliserExp (X : LinearMap.ker (orbitMap a)) (w : Harmonic a) :
    Continuous fun t => harmonicAd (stabiliserExp X t) w := by
  have h0 : Topology.IsInducing fun w : Harmonic a => w.1 := Topology.IsInducing.subtypeVal
  refine h0.continuous_iff.2 (continuous_pi fun x => ?_)
  refine (Topology.IsInducing.subtypeVal (Y := Matrix (Fin n) (Fin n) ℂ)).continuous_iff.2 ?_
  have h : Continuous fun t : ℝ => exp (t • X.1.1) * (w.1 x).1 * exp (-(t • X.1.1)) := by
    let := NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) ℂ)
    have h1 := (exp_continuous (𝔸 := Matrix (Fin n) (Fin n) ℂ)).comp
      (continuous_id.smul (continuous_const (y := X.1.1)) : Continuous fun t : ℝ => t • X.1.1)
    have h2 := (exp_continuous (𝔸 := Matrix (Fin n) (Fin n) ℂ)).comp
      (continuous_id.smul (continuous_const (y := X.1.1)) : Continuous fun t : ℝ => t • X.1.1).neg
    exact (h1.mul continuous_const).mul h2
  exact h.congr fun t => (suUnit_stabiliserExp X t _).symm

/-- **The orbits of the stabiliser** in the space of harmonic velocities are connected. -/
theorem isPreconnected_range_harmonicAd [NeZero n] (w : Harmonic a) :
    IsPreconnected (Set.range fun k : stabiliser a => harmonicAd k w) := by
  have h1 : ∀ X, harmonicAd (stabiliserExp X 0) w = w := fun X => Subtype.ext (funext fun x => by
    show suAd n (suExp ((0 : ℝ) • X.1)) (w.1 x) = w.1 x
    rw [zero_smul, suExp_zero, map_one, Module.End.one_apply])
  refine isPreconnected_of_forall w ?_
  rintro _ ⟨k, rfl⟩
  obtain ⟨X, hX⟩ := exists_harmonicAd_stabiliserExp k
  refine ⟨Set.range fun t => harmonicAd (stabiliserExp X t) w, ?_, ⟨0, h1 X⟩, ⟨1, hX w⟩,
    isPreconnected_range (continuous_harmonicAd_stabiliserExp X w)⟩
  rintro _ ⟨t, rfl⟩
  exact ⟨_, rfl⟩

end HitchinSingular

end

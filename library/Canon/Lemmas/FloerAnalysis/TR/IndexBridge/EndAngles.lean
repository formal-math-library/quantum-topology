/-
The end angles of two tori at a common point, in a complex frame.
-/
import Canon.FloerAnalysis.TotallyReal
import Canon.Lemmas.FloerAnalysis.IND.Maslov
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.TorusTangent

/-!
# End angles and corner angles

At a common point of the tori of two crossing families a complex linear frame turns the tangent
spaces into two totally real subspaces.  In the basis made of the velocities of the second family
they are `ℝ^d` and its rotation by the angles from the second family to the first.  These lie in
`(0, π)` and add up to `d π` less the corner angle.

## Main results

* `FloerAnalysis.IndexBridge.lineAngle_add_lineAngle_swap`: the two angles between two lines.
* `FloerAnalysis.IndexBridge.exists_endAngles`: the end angles and their sum.
-/

open Set Filter HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
open scoped Manifold Topology Real ComplexConjugate

noncomputable section

namespace FloerAnalysis.IndexBridge

/-- The complex linear map with the values of `L` at the standard basis. -/
def toComplex {d : ℕ} (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of fun i k => L (Pi.single k 1) i))

/-- A map that commutes with multiplication by `i` is the complex linear map with its values. -/
theorem toComplex_apply {d : ℕ} {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hL : ∀ v, L (Complex.I • v) = Complex.I • L v) (v : Fin d → ℂ) : toComplex L v = L v := by
  have hc : ∀ (z : ℂ) (v : Fin d → ℂ), L (z • v) = z • L v := fun z v => by
    have h : z • v = z.re • v + z.im • (Complex.I • v) := by
      funext k
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
      conv_lhs => rw [← Complex.re_add_im z]
      ring
    rw [h, map_add, map_smul, map_smul, hL]
    funext k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im z]
    ring
  conv_rhs => rw [pi_eq_sum_univ v, map_sum]
  rw [toComplex, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, hc, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  have hek : (Pi.single k 1 : Fin d → ℂ) = fun j => if k = j then 1 else 0 :=
    funext fun j => by simp [Pi.single_apply, eq_comm]
  rw [hek]


/-- The angle from one line to another and the angle back make a half turn. -/
theorem lineAngle_add_lineAngle_swap {a b : ℂ} (h : (b / a).im ≠ 0) :
    lineAngle a b + lineAngle b a = π := by
  have key : ∀ {w : ℂ}, 0 < w.im → Complex.arg w + Complex.arg (-w⁻¹) = π := fun {w} hw => by
    have hi : (w⁻¹).im < 0 := by
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.2 fun e => by simp [e] at hw)
    have hπ : Complex.arg w ≠ π := fun e => by
      have := (Complex.arg_eq_pi_iff.1 e).2
      linarith
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hi, Complex.arg_inv, if_neg hπ]
    ring
  have hab : a / b = (b / a)⁻¹ := (inv_div b a).symm
  rcases h.lt_or_gt with hn | hp
  · have h1 : ¬ 0 < (b / a).im := not_lt.2 hn.le
    have h2 : 0 < (a / b).im := by
      rw [hab, Complex.inv_im]
      exact div_pos (by linarith) (Complex.normSq_pos.2 fun e => h (by simp [e]))
    rw [lineAngle, if_neg h1, lineAngle, if_pos h2, hab]
    have := key (w := -(b / a)) (by simpa using hn)
    rwa [inv_neg, neg_neg] at this
  · have h2 : ¬ 0 < (a / b).im := by
      rw [hab, Complex.inv_im, not_lt]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
    rw [lineAngle, if_pos hp, lineAngle, if_neg h2, hab]
    exact key hp

/-- Rotation by the angle between two lines carries a vector of the first to a real multiple of
one of the second. -/
theorem exists_exp_lineAngle_mul {a b : ℂ} (h : (b / a).im ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ Complex.exp (lineAngle a b * Complex.I) * a = r * b := by
  have ha : a ≠ 0 := fun e => h (by simp [e])
  obtain ⟨ε, hε, hw⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ lineAngle a b = Complex.arg ((ε : ℂ) * (b / a)) := by
    rw [lineAngle]
    split_ifs
    · exact ⟨1, one_ne_zero, by simp⟩
    · exact ⟨-1, by norm_num, by simp⟩
  set w := (ε : ℂ) * (b / a) with hwdef
  have hw0 : w ≠ 0 := mul_ne_zero (by exact_mod_cast hε) fun e => h (by simp [e])
  refine ⟨ε / ‖w‖, div_ne_zero hε (norm_ne_zero_iff.2 hw0), ?_⟩
  have he : (‖w‖ : ℂ) * Complex.exp (lineAngle a b * Complex.I) = w := by
    rw [hw]
    exact Complex.norm_mul_exp_arg_mul_I w
  have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw0
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hn,
    show Complex.exp (lineAngle a b * Complex.I) * a * (‖w‖ : ℂ) =
      (‖w‖ : ℂ) * Complex.exp (lineAngle a b * Complex.I) * a by ring, he, hwdef, mul_assoc,
    div_mul_cancel₀ b ha]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {q : (Fin d → S) → X}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hq hfib hbij in
/-- **The end angles.** At a common point of the tori, paths of subspaces that near the end are
the preimages of the two tangent spaces under a frame commuting with `i` have end angles, whose
sum is `d π` less the corner angle. -/
theorem exists_endAngles {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {x : X} {σa σb : Fin d → Circle} (hσa : q (fun j => a j (σa j)) = x)
    (hσb : q (fun j => b j (σb j)) = x) {K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hK : Function.Injective K) (hKI : ∀ v, K (Complex.I • v) = Complex.I • K v)
    {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)} {l : Filter ℝ}
    (h₀ : ∀ᶠ t in l, ∀ v, v ∈ F₀ t ↔
      ∃ δ : Fin d → ℝ, torusVector q b σb (fun k => (δ k : ℂ)) = K v)
    (h₁ : ∀ᶠ t in l, ∀ v, v ∈ F₁ t ↔
      ∃ δ : Fin d → ℝ, torusVector q a σa (fun k => (δ k : ℂ)) = K v) :
    ∃ (θ : Fin d → ℝ) (Θ : ℝ), HasEndAngles F₀ F₁ l θ ∧
      IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θ ∧
      ∑ k, θ k = d * π - Θ := by
  classical
  set P : Fin d → S := fun j => a j (σa j) with hP
  obtain ⟨π', hπ⟩ := (hfib P fun j => b j (σb j)).1 (hσa.trans hσb.symm)
  set va : Fin d → ℂ := fun k => velocity (a k) (σa k) with hva
  set vb : Fin d → ℂ := fun k => velocity (b (π'.symm k)) (σb (π'.symm k)) with hvb
  have hb' : ∀ k, b (π'.symm k) (σb (π'.symm k)) = P k := fun k => by
    simpa using congrFun hπ (π'.symm k)
  have him : ∀ k, (va k / vb k).im ≠ 0 ∧ (vb k / va k).im ≠ 0 := fun k =>
    Index.im_div_ne_zero (hab k _ _ _ (hb' k).symm)
  have hinj : Function.Injective P := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (ha.disjoint hne) ⟨σa i, rfl⟩ ⟨σa j, hij.symm⟩
  set L := quotientDeriv q P with hL
  have hLb : ∀ δ : Fin d → ℂ,
      torusVector q b σb δ = L fun k => δ (π'.symm k) * vb k := fun δ => by
    rw [torusVector, hπ, hL,
      ← quotientDeriv_comp_perm (hq.mdifferentiable one_ne_zero) hfib P π'
        (fun k => δ (π'.symm k) * vb k)]
    congr 1
    funext k
    simp [hvb]
  -- the basis made of the velocities of `b`
  let KC : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) := LinearEquiv.ofBijective
    (toComplex K).toLinearMap (by
      have he : ⇑(toComplex K).toLinearMap = ⇑K := funext (toComplex_apply hKI)
      rw [he]
      exact ⟨hK, LinearMap.surjective_of_injective (f := K.toLinearMap) hK⟩)
  have hKC : ∀ v, KC v = K v := fun v => toComplex_apply hKI v
  let M : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun δ => L fun k => δ k * vb k
      map_add' := fun δ δ' => by rw [← map_add]; congr 1; funext k; simp [add_mul]
      map_smul' := fun z δ => by
        rw [RingHom.id_apply, ← map_smul]; congr 1; funext k; simp [mul_assoc] }
  have hMinj : Function.Injective M := fun δ δ' h => funext fun k =>
    mul_right_cancel₀ (hb.velocity_ne_zero _ _) (congrFun ((hbij P hinj).1 h) k)
  let Me : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
    LinearEquiv.ofBijective M ⟨hMinj, LinearMap.surjective_of_injective hMinj⟩
  let e : Module.Basis (Fin d) ℂ (Fin d → ℂ) := (Pi.basisFun ℂ (Fin d)).map (Me.trans KC.symm)
  have hKe : ∀ (c : Fin d → ℂ), K (∑ k, c k • e k) = L fun k => c k * vb k := fun c => by
    have : ∑ k, c k • e k = KC.symm (M c) := by
      rw [← (Me.trans KC.symm).apply_symm_apply (∑ k, c k • e k)]
      change KC.symm (M _) = _
      congr 2
      rw [map_sum]
      conv_rhs => rw [pi_eq_sum_univ c]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, show (Me.trans KC.symm).symm (e k) = Pi.basisFun ℂ (Fin d) k from
        (Me.trans KC.symm).symm_apply_apply _, Pi.basisFun_apply]
      congr 1
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [this, ← hKC, KC.apply_symm_apply]
    rfl
  set θ : Fin d → ℝ := fun k => lineAngle (vb k) (va k) with hθ
  choose r hr0 hr using fun k => exists_exp_lineAngle_mul (him k).1
  refine ⟨θ, ∑ k, lineAngle (va k) (vb k), hasEndAngles_iff.2 ⟨fun k => Index.lineAngle_mem_Ioo (him k).1, e, ?_⟩,
    ?_, ?_⟩
  · filter_upwards [h₀, h₁] with t ht₀ ht₁
    constructor
    · ext v
      rw [ht₀, Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨δ, hδ⟩
        refine ⟨fun k => δ (π'.symm k), hK ?_⟩
        rw [← hδ, hLb]
        rw [show (∑ k, δ (π'.symm k) • e k) = ∑ k, (δ (π'.symm k) : ℂ) • e k from
          Finset.sum_congr rfl fun k _ => RCLike.real_smul_eq_coe_smul (K := ℂ) _ _, hKe]
      · rintro ⟨c, rfl⟩
        refine ⟨fun k => c (π' k), ?_⟩
        rw [hLb, show (∑ k, c k • e k) = ∑ k, (c k : ℂ) • e k from
          Finset.sum_congr rfl fun k _ => RCLike.real_smul_eq_coe_smul (K := ℂ) _ _, hKe]
        simp
    · ext v
      rw [ht₁, Submodule.mem_span_range_iff_exists_fun]
      have hsum : ∀ c : Fin d → ℝ,
          K (∑ k, c k • (Complex.exp (θ k * Complex.I) • e k)) =
            L fun k => ((c k * r k : ℝ) : ℂ) * va k := fun c => by
        rw [show (∑ k, c k • (Complex.exp (θ k * Complex.I) • e k)) =
            ∑ k, ((c k : ℂ) * Complex.exp (θ k * Complex.I)) • e k from
          Finset.sum_congr rfl fun k _ => by
            rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]; rfl, hKe]
        congr 1
        funext k
        rw [mul_assoc, hθ, hr k]
        push_cast
        ring
      constructor
      · rintro ⟨δ, hδ⟩
        refine ⟨fun k => δ k / r k, hK ?_⟩
        rw [hsum, ← hδ, torusVector]
        congr 1
        funext k
        rw [div_mul_cancel₀ _ (hr0 k)]
      · rintro ⟨c, rfl⟩
        exact ⟨fun k => c k * r k, by rw [hsum]; rfl⟩
  · refine ⟨P, va, vb, hσa, fun k => ⟨⟨σa k, rfl⟩, ?_, ha.velocity_ne_zero _ _, ?_,
      hb.velocity_ne_zero _ _⟩, rfl⟩
    · simpa [hva] using isTangentVector_range_real_mul (ha.contMDiff k) (σa k) 1
    · rw [← hb' k]
      refine MaslovUnique.isTangentVector_of_subset
        (Set.subset_iUnion (fun j => range (b j)) (π'.symm k)) ?_
      simpa [hvb] using isTangentVector_range_real_mul (hb.contMDiff (π'.symm k))
        (σb (π'.symm k)) 1
  · rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    simp only [hθ, lineAngle_add_lineAngle_swap (him _).1]
    simp

end FloerAnalysis.IndexBridge

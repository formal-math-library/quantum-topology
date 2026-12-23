/-
The fermion on a straight loop of the three torus.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Deletion
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Dimension
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Colour
import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Cancellation.Model
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.TorusFactor
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Trace

/-!
# The fermion on a straight loop of a torus times a circle

In a product of a torus with the circle, the fermion on a circle of the torus framed along the
circle factor is a trace on the state space of the torus: the fermion takes the colour `j` of the
longitude to `(-1) ^ j` times itself, so with `r - 1` colours, an odd number, the trace is one.

## Main results

* `Canon.GenusOneSpace.eval_fermionColour_meridianEigenvalue`
* `Canon.SpinModular.sub_one_mul_apply_threadEach_fermion`
-/

noncomputable section

open Set Function Real Polynomial Canon.Skein.Torus
open scoped Manifold ContDiff

namespace Canon

namespace GenusOneSpace

open SpinModular

variable {r : ℕ} {a : ℂˣ}

/-- The fermion at the eigenvalue of the meridian on the colour `j` is `(-1) ^ j`. -/
theorem eval_fermionColour_meridianEigenvalue (ha : IsSpinRoot r a) (j : ℕ) :
    (fermionColour r).eval (meridianEigenvalue a j) = (-1) ^ j := by
  have hneg : ∀ x : ℂ, (Chebyshev.C ℂ (r : ℤ)).eval (-x) = (Chebyshev.C ℂ (r : ℤ)).eval x :=
    fun x => by
      have := congrArg (Polynomial.eval x) (chebyshevC_comp_neg_X (R := ℂ) r)
      simpa [ha.even.neg_one_pow] using this
  set y : ℂ := ((a ^ (2 * (j : ℤ) + 2) : ℂˣ) : ℂ) with hy
  have hy' : y = (a : ℂ) ^ (2 * j + 2) := by
    rw [hy, show (2 * (j : ℤ) + 2) = ((2 * j + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val]
  have hr : y ^ r = (-1) ^ (j + 1) := by
    rw [hy', ← pow_mul, show (2 * j + 2) * r = 2 * r * (j + 1) by ring, pow_mul, ha.pow_two_mul]
  rw [fermionColour, eval_smul, meridianEigenvalue, zpow_neg, Units.val_inv_eq_inv_val, ← hy,
    show -y - y⁻¹ = -(y + y⁻¹) by ring, hneg, SkewCommModel.eval_C_add_inv (Units.ne_zero _), hr,
    smul_eq_mul, pow_succ]
  rcases neg_one_pow_eq_or ℂ j with h | h <;> rw [h] <;> norm_num

/-- The fermion along the meridian has trace one on the state space of the torus. -/
theorem trace_aeval_meridian_fermionColour (ha : IsSpinRoot r a) :
    LinearMap.trace ℂ (bhmvStateSpace ℂ a [1])
      (torusOperator a (aeval (threaded a 0 1) (fermionColour r))) = 1 := by
  have hr : 2 ≤ r := by have := Nat.le_of_dvd ha.pos ha.four_dvd; omega
  let b : Module.Basis (Fin (r - 1)) ℂ (bhmvStateSpace ℂ a [1]) :=
    Module.Basis.mk (linearIndependent_colour_of_four_mul hr ha.primitive)
      (span_colour_eq_top_of_four_mul hr ha.primitive).ge
  have hb : ∀ i, b i = colour a (i : ℕ) := fun i => by simp [b]
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ i, (LinearMap.toMatrix b b
      (torusOperator a (aeval (threaded a 0 1) (fermionColour r)))).diag i = (-1) ^ (i : ℕ) :=
    fun i => by
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb,
        aeval_meridian_colour (sub_ne_zero_of_four_mul hr ha.primitive), map_smul, ← hb,
        b.repr_self, eval_fermionColour_meridianEigenvalue ha]
      simp
  rw [Finset.sum_congr rfl fun i _ => hdiag i, Fin.sum_univ_eq_sum_range (fun i => (-1 : ℂ) ^ i),
    neg_one_geom_sum, if_neg]
  rw [Nat.not_even_iff_odd]
  exact Nat.Even.sub_odd (by omega) ha.even odd_one

end GenusOneSpace

namespace SpinModular

open TraceClosure

variable {T : ClosedOrientedManifold 2}

/-- A point of a torus times the circle, framed tangent to the torus, along the circle is the band
of a framed link. -/
theorem isFramedLinkBand_straight (x : T.carrier) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    IsFramedLinkBand fun (_ : Fin 1) (t : ℝ) =>
      (⟨(x, Circle.exp (2 * π * t)), (v, (0 : EuclideanSpace ℝ (Fin 1)))⟩ :
        TangentBundle ((𝓡 2).prod (𝓡 1)) (T.carrier × Circle)) := by
  have hc : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (2 * π * t) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨fun _ => ?_, fun _ t => ?_, fun i j s t h => ?_, fun _ t => ?_⟩
  · exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 2) (I' := 𝓡 1) (M := T.carrier)
      (M' := Circle)).comp ((contMDiff_const (c := (⟨x, v⟩ : TangentBundle (𝓡 2) T.carrier))).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1) : Circle → Type _)).comp hc))
  · show (⟨(x, Circle.exp (2 * π * (t + 1))), (v, (0 : EuclideanSpace ℝ (Fin 1)))⟩ :
        TangentBundle ((𝓡 2).prod (𝓡 1)) (T.carrier × Circle)) = _
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h :
      Circle.exp (2 * π * s) = Circle.exp (2 * π * t))
    refine ⟨Subsingleton.elim _ _, -k, ?_⟩
    have : s - (t + k) = 0 := by
      have h2 : (2 * π) * (s - (t + k)) = 0 := by linear_combination hk
      exact (mul_eq_zero.1 h2).resolve_left (by positivity)
    push_cast
    linarith
  · have hv' : curveVelocity ((𝓡 2).prod (𝓡 1)) (fun u => (x, Circle.exp (2 * π * u))) t =
        ((0, mfderiv 𝓘(ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * π * u)) t (1 : ℝ)) :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
      show mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 1)) (fun u => (x, Circle.exp (2 * π * u))) t (1 : ℝ) = _
      rw [mfderiv_prodMk mdifferentiableAt_const (hc.mdifferentiableAt (by simp)), mfderiv_const]
      rfl
    have hne : mfderiv 𝓘(ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * π * u)) t (1 : ℝ) ≠ 0 := fun h0 => by
      have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ => 2 * π * u) t
          ((2 * π) • ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id t).const_mul (2 * π)).hasMFDerivAt
      have h1 : differential 𝓘(ℝ) (𝓡 1) Circle.exp (2 * π * t) (2 * π * 1) = 0 := by
        rw [show (fun u : ℝ => Circle.exp (2 * π * u)) = Circle.exp ∘ fun u => 2 * π * u from rfl,
          mfderiv_comp t ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
            hd.mdifferentiableAt, hd.mfderiv] at h0
        exact h0
      rw [mul_one, TQFT.differential_circleExp] at h1
      exact (by positivity : (2 * π : ℝ) ≠ 0)
        ((TQFT.circleVelocityEquiv _).injective (h1.trans (map_zero _).symm))
    rw [hv']
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      ![((0, mfderiv 𝓘(ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * π * u)) t (1 : ℝ)) :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)), (v, 0)]
    rw [LinearIndependent.pair_iff]
    intro s u h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, zero_add] at h1
    simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, Prod.snd_zero] at h2
    exact ⟨(smul_eq_zero.1 h2).resolve_right hne, (smul_eq_zero.1 h1).resolve_right hv⟩

/-- **The fermion on a straight loop.**  In a torus times the circle the value of the fermion on
a circle of the torus, framed along the circle factor, times `r - 1` is the value of the empty
link. -/
theorem sub_one_mul_apply_threadEach_fermion {r : ℕ} {a : ℂˣ} (ha : IsSpinRoot r a)
    (ψ : T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle))
    (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    (d : (T.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) a K v →
      v = Φ (SkeinModule.mk N.orientation ℂ a K))
    (τ : Circle) {v₁ : EuclideanSpace ℝ (Fin 1)} (hv₁ : v₁ ≠ 0)
    (L : FramedLink (𝓡 3) N.carrier) (h : L.numComponents = 1)
    (hL : ∀ t, L.band (Fin.cast h.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
      ⟨(ψ.symm (Circle.exp (2 * π * t), 1), τ), ((0 : EuclideanSpace ℝ (Fin 2)), v₁)⟩) :
    ((r - 1 : ℕ) : ℂ) * Φ (SkeinModule.threadEach N.orientation a L fun _ => fermionColour r) =
      Φ (SkeinModule.mk N.orientation ℂ a (FramedLink.emptyLink _ _)) := by
  have hr : 2 ≤ r := by have := Nat.le_of_dvd ha.pos ha.four_dvd; omega
  have : ConnectedSpace FlatTorus.orientedTorus.carrier :=
    inferInstanceAs (ConnectedSpace (Fin 2 → UnitAddCircle))
  set x : T.carrier := ψ.symm (1, Circle.exp π) with hx_def
  have hx : (ψ x).2 ≠ 1 := by
    rw [hx_def, ψ.apply_symm_apply]
    intro e0
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 e0
    have h2 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      exact mul_right_cancel₀ pi_ne_zero (by linarith)
    exact absurd (Int.cast_inj.1 h2) (by omega)
  have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by simp
  -- a straight circle beside the loop
  let S₀ : FramedLink ((𝓡 2).prod (𝓡 1)) (T.carrier × Circle) :=
    ⟨1, _, isFramedLinkBand_straight x hv⟩
  let S : FramedLink (𝓡 3) N.carrier := S₀.map d.contMDiff d.injective fun y =>
    ((d.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv (by simp)).injective
  have hdisj : Disjoint L.image S.image := disjoint_left.2 fun y hy hy' => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hy
    obtain ⟨j, u, hu⟩ := FramedLink.mem_image.1 hy'
    obtain rfl : i = Fin.cast h.symm 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_cast]; omega)
    rw [hL] at hu
    have e : (x, Circle.exp (2 * π * u)) = (ψ.symm (Circle.exp (2 * π * t), 1), τ) :=
      d.injective hu
    refine hx ?_
    rw [show x = ψ.symm (Circle.exp (2 * π * t), 1) from congrArg Prod.fst e, ψ.apply_symm_apply]
  set C := L.union S hdisj with hC_def
  have hC : C.numComponents = 2 := congrArg (· + 1) h
  obtain ⟨e, he, hfac⟩ := SectorTrace.exists_torusFactor ψ d x hx τ hv hv₁
  have key := finrank_mul_apply_closure (S := FlatTorus.orientedTorus) e he
    (p := 2 * r) (by omega) (a := a) (by rw [← mul_assoc]; exact ha.primitive)
    GenusOneCollar.isBoundaryCollar_collar Φ hΦ
    (SkeinAlgebra.inducedMap ℂ a FlatTorus.torusDiffeomorph.symm.contMDiff
      FlatTorus.torusDiffeomorph.symm.injective
      FlatTorus.isOrientationPreserving_torusDiffeomorph_symm
      (aeval (threaded a 1 0) (1 : ℂ[X]) * aeval (threaded a 0 1) (fermionColour r) :
        SkeinAlgebra Skein.Torus.orientation ℂ a))
  have htr : LinearMap.trace ℂ (bhmvStateSpace ℂ a [1]) (GenusOneSpace.torusOperator a
      (aeval (threaded a 1 0) (1 : ℂ[X]) * aeval (threaded a 0 1) (fermionColour r))) = 1 := by
    rw [map_one, one_mul]
    exact GenusOneSpace.trace_aeval_meridian_fermionColour ha
  rw [GenusOneSpace.torusOperator, AlgHom.comp_apply] at htr
  rw [htr, one_mul, GenusOneSpace.finrank_eq_sub_one hr ha.primitive] at key
  rw [← key]
  refine congrArg (((r - 1 : ℕ) : ℂ) * ·) (congrArg Φ ?_)
  have h₀ : ∀ t, C.band (Fin.cast hC.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
      ⟨(ψ.symm (Circle.exp (2 * π * t), 1), τ), ((0 : EuclideanSpace ℝ (Fin 2)), v₁)⟩ := fun t => by
    rw [← hL t, show Fin.cast hC.symm 0 = Fin.castAdd S.numComponents (Fin.cast h.symm 0) from
      Fin.ext rfl]
    exact congrFun (Fin.append_left L.band S.band _) t
  have h₁ : ∀ t, C.band (Fin.cast hC.symm 1) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
      ⟨(x, Circle.exp (2 * π * t)),
        ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)),
          (0 : EuclideanSpace ℝ (Fin 1)))⟩ := fun t => by
    rw [show Fin.cast hC.symm 1 = Fin.natAdd L.numComponents (0 : Fin 1) from
      Fin.ext (by show 1 = L.numComponents + 0; omega)]
    exact congrFun (Fin.append_right L.band S.band _) t
  let ι : Fin L.numComponents ↪ Fin C.numComponents := Fin.castAddEmb S.numComponents
  refine Eq.trans ?_ (hfac (contMDiff_closureMap (S := FlatTorus.orientedTorus) e)
    (injective_closureMap (S := FlatTorus.orientedTorus) e)
    (isOrientationPreserving_closureMap (S := FlatTorus.orientedTorus) e he) (fun _ _ => rfl)
    C hC h₀ h₁ 1 (fermionColour r))
  refine ((SkeinModule.threadEach_eq_of_band_selection C L ι
    (fun c t => (congrFun (Fin.append_left L.band S.band c) t).symm) _ fun c hc => ?_).trans ?_).symm
  · refine if_neg fun hc0 => hc ⟨⟨0, by omega⟩, Fin.ext ?_⟩
    exact hc0.symm
  · refine congrArg (SkeinModule.threadEach N.orientation a L) (funext fun c => if_pos ?_)
    show (c : ℕ) = 0
    omega

end SpinModular

end Canon

end

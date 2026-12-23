/-
Gauge transformations near the identity that fix a connection.
-/
import Canon.Lemmas.ChernSimons.GaugeEquivariant
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.LieGroup.Exponential

/-!
# Small elements of a stabiliser

A gauge transformation `q ↦ q · g q` fixes a connection exactly when `g` has derivative zero along
horizontal vectors.  For a compact group the gauge transformations with values near the identity
have a logarithm, so those that fix a connection are joined to the identity by a smooth path of
gauge transformations that fix it.

## Main results

* `ChernSimons.SurfaceBundle.isPullback_iff_mfderiv_eq_zero`
* `ChernSimons.SurfaceBundle.exists_isOpen_isStabiliserHomotopic`
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G}

/-- A gauge transformation `q ↦ q · g q` fixes a connection if and only if the derivative of `g`
vanishes on the horizontal vectors. -/
theorem isPullback_iff_mfderiv_eq_zero {φ : P.Gauge} {g : P.bundle.E → G}
    (hg : ContMDiff P.IQ I ∞ g) (hφ : ∀ q, φ.toDiffeomorph q = op (g q) • q) (A : P.Connection) :
    P.IsPullback φ A A ↔ ∀ q (w : TangentSpace P.IQ q), A.1 q w = 0 →
      (mfderiv P.IQ I g q w : E) = 0 := by
  have hφ' : (φ.toDiffeomorph : P.bundle.E → P.bundle.E) = fun q => op (g q) • q := funext hφ
  have key : ∀ q (w : TangentSpace P.IQ q), @id E (φ.pullback I A.1 q w) =
      @id E (LieGroup.adjoint I G (g q)⁻¹ (A.1 q w)) +
        @id E (mfderiv I I (fun z : G => (g q)⁻¹ * z) (g q) (mfderiv P.IQ I g q w)) :=
    fun q w => by
      have h := A.2.apply_mfderiv_smul (r := id) (y := q) mdifferentiableAt_id
        (hg.mdifferentiableAt (by simp)) w
      rw [mfderiv_id] at h
      rw [PrincipalBundle.GaugeTransformation.pullback, hφ']
      exact h
  constructor
  · intro hfix q w hw
    have h1 := key q w
    rw [← congrFun hfix q, hw] at h1
    let L : E →L[ℝ] E := mfderiv I I (fun z : G => (g q)⁻¹ * z) (g q)
    let v : E := mfderiv P.IQ I g q w
    have h2 : L v = 0 := by
      have h3 : (0 : E) = @id E (LieGroup.adjoint I G (g q)⁻¹ 0) + L v := h1
      rw [map_zero] at h3
      exact ((zero_add (L v)).symm.trans h3.symm)
    have h4 := mfderiv_comp_apply_of_eq (g := fun z : G => g q * z)
      (f := fun z : G => (g q)⁻¹ * z) (g q)
      ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)) rfl v
    rw [show (fun z : G => g q * z) ∘ (fun z : G => (g q)⁻¹ * z) = id from
      funext fun z => mul_inv_cancel_left _ _, mfderiv_id] at h4
    refine Eq.trans h4 ?_
    exact (congrArg (fun x : E => (mfderiv I I (fun z : G => g q * z) ((g q)⁻¹ * g q) x : E))
      h2).trans (map_zero _)
  · intro h
    refine funext fun q => ContinuousLinearMap.ext fun (w : P.EQ) => ?_
    let X : E := A.1 q w
    let ν : P.EQ := mfderiv I P.IQ (fun a : G => op a • q) 1 X
    let T : P.EQ →L[ℝ] E := φ.pullback I A.1 q
    let S : P.EQ →L[ℝ] E := A.1 q
    have hν : S ν = X := A.2.vertical q X
    have hTν : T ν = X := by
      have h1 := mfderiv_comp_apply_of_eq (g := φ.toDiffeomorph) (f := fun a : G => op a • q) 1
        (φ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
        ((P.isSmooth.contMDiff_smul.comp
          (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
        (one_smul (Gᵐᵒᵖ) q) X
      rw [show φ.toDiffeomorph ∘ (fun a : G => op a • q) = fun a => op a • φ.toDiffeomorph q from
        funext fun a => φ.map_smul a q] at h1
      let B : P.EQ →L[ℝ] E := A.1 (φ.toDiffeomorph q)
      exact (congrArg B h1).symm.trans (A.2.vertical (φ.toDiffeomorph q) X)
    have hw : T (w - ν) = 0 := by
      have h0 : S (w - ν) = 0 := (map_sub S w ν).trans (sub_eq_zero.2 hν.symm)
      let L : E →L[ℝ] E := mfderiv I I (fun z : G => (g q)⁻¹ * z) (g q)
      let R : E →L[ℝ] E := LieGroup.adjoint I G (g q)⁻¹
      have h1 : T (w - ν) = R (S (w - ν)) + L (mfderiv P.IQ I g q (w - ν : P.EQ) : E) :=
        key q (w - ν : P.EQ)
      have h2 : (mfderiv P.IQ I g q (w - ν : P.EQ) : E) = (0 : E) := h q (w - ν : P.EQ) h0
      rw [h1, h0, h2, map_zero, map_zero, add_zero]
    show X = T w
    rw [← sub_add_cancel w ν, map_add, hw, hTν, zero_add]

/-- **Small elements of a stabiliser.**  For a compact group there is a neighbourhood `U` of the
identity such that every gauge transformation `q ↦ q · u q` that fixes the connection `A` and has
its values `u q` in `U` is joined to the identity by a smooth path of gauge transformations that
fix `A`. -/
theorem exists_isOpen_isStabiliserHomotopic [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]
    (A : P.Connection) :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ φ : P.Gauge, P.IsPullback φ A A →
      (∀ q, ∃ u ∈ U, φ.toDiffeomorph q = op u • q) → P.IsStabiliserHomotopic A φ := by
  obtain ⟨e, U, log, hes, he0, heh, hUo, hU1, hlog, hU⟩ :=
    LieGroup.exists_equivariant_logarithm I G
  refine ⟨U, hUo, hU1, fun φ hφ hφU => ?_⟩
  obtain ⟨u, ⟨hu, huh, hφu⟩, -⟩ := existsUnique_equivariantMap φ
  have huU : ∀ q, u q ∈ U := fun q => by
    obtain ⟨v, hv, h⟩ := hφU q
    rwa [P.bundle.smul_left_injective q ((hφu q).symm.trans h)]
  let ξ : P.bundle.E → E := fun q => log (u q)
  have hξ : ContMDiff P.IQ 𝓘(ℝ, E) ∞ ξ := fun q =>
    (hlog.contMDiffAt (hUo.mem_nhds (huU q))).comp q (hu q)
  choose Φ hΦ using fun t => exists_gauge_of_equivariantMap (P := P) (g := fun q => e (t, ξ q))
    (hes.comp (contMDiff_const.prodMk_space hξ)) fun h q => by
      have h1 := (hU _ (huU q)).2 h⁻¹
      rw [inv_inv, ← huh] at h1
      have h2 := heh h⁻¹ t (ξ q)
      rw [inv_inv] at h2
      exact (congrArg (fun X : E => e (t, X)) h1).trans h2.symm
  have hΦs : ∀ t, ContMDiff P.IQ I ∞ fun q => e (t, ξ q) := fun t =>
    hes.comp (contMDiff_const.prodMk_space hξ)
  refine ⟨Φ, ?_, fun t => ?_, fun q => ?_, fun q => ?_⟩
  · exact (P.isSmooth.contMDiff_smul.comp (contMDiff_snd.prodMk
      (hes.comp (contMDiff_fst.prodMk_space (hξ.comp contMDiff_snd))))).congr fun z => hΦ z.1 z.2
  · refine (isPullback_iff_mfderiv_eq_zero (hΦs t) (hΦ t) A).2 fun q w hw => ?_
    have h1 := (isPullback_iff_mfderiv_eq_zero hu hφu A).1 hφ q w hw
    have h2 : ContMDiffAt I I ∞ (fun g => e (t, log g)) (u q) :=
      (hes.comp (contDiff_const.prodMk contDiff_id).contMDiff).contMDiffAt.comp (u q)
        (hlog.contMDiffAt (hUo.mem_nhds (huU q)))
    have h3 := mfderiv_comp_apply_of_eq (g := fun g => e (t, log g)) (f := u) q
      (h2.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp)) rfl w
    exact h3.trans ((congrArg (fun X : E => (mfderiv I I (fun g => e (t, log g)) (u q) X : E))
      h1).trans (map_zero _))
  · rw [hΦ, he0, op_one, one_smul]
  · rw [hΦ, hφu, (hU _ (huU q)).1]

end ChernSimons.SurfaceBundle

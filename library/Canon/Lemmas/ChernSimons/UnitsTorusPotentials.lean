/-
The connections and gauge transformations of the product of the torus with a group of units.
-/
import Canon.Lemmas.ChernSimons.UnitsTorus
import Canon.Lemmas.Gauge.LieGaugeTransform
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Connections on the product of the torus with a group of units

A connection on `T² × Rˣ` is the form of exactly one potential, a smooth one-form of the torus
with values in `R`, and a gauge transformation is left multiplication by exactly one smooth map
`h : T² → Rˣ`.  Its pullback sends the potential `A` to `h⁻¹ A h + h⁻¹ dh`.

## Main results

* `ChernSimons.UnitsTorus.existsUnique_form`
* `ChernSimons.UnitsTorus.existsUnique_leftFactor`
* `ChernSimons.UnitsTorus.form_comp_mfderiv_leftMul`
* `ChernSimons.UnitsTorus.exists_vertical_not_isConnection`
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff RightActions
open Manifold (FlatTorus)

noncomputable section

namespace ChernSimons.UnitsTorus

attribute [local instance] PrincipalBundle.rightMulAction

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Potentials are determined by their forms. -/
theorem form_injective {A B : FlatTorus 2 → Plane →L[ℝ] R} (h : form A = form B) : A = B := by
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  have e := congrArg
    (fun L => @id R (L ((v, 0) : Plane × R))) (congrFun h ((x, 1) : (product R).E))
  have e' := (form_apply A ((x, 1) : (product R).E) (v, 0)).symm.trans
    (e.trans (form_apply B ((x, 1) : (product R).E) (v, 0)))
  simpa using e'

/-- Every connection on `T² × Rˣ` is the form of exactly one smooth potential. -/
theorem existsUnique_form
    {Θ : ∀ q : (product R).E,
      TangentSpace ((𝓡 2).prod 𝓘(ℝ, R)) q →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ}
    (hΘ : (product R).IsConnection 𝓘(ℝ, R) ((𝓡 2).prod 𝓘(ℝ, R)) (isSmooth_product R) Θ) :
    ∃! A : FlatTorus 2 → Plane →L[ℝ] R,
      ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ A ∧ Θ = form A := by
  let T : FlatTorus 2 × Rˣ → Plane × R →L[ℝ] R := fun q => Θ q
  let A : FlatTorus 2 → Plane →L[ℝ] R := fun x =>
    (T (x, 1)).comp (ContinuousLinearMap.inl ℝ Plane R)
  have e1 : ∀ (g : Rˣ) (q : FlatTorus 2 × Rˣ) (v : Plane × R),
      T (q.1, q.2 * g) (v.1, v.2 * (g : R)) = ((g⁻¹ : Rˣ) : R) * T q v * (g : R) := by
    intro g q v
    have h := (congrArg (T (q.1, q.2 * g)) (mfderiv_smul_product g q v)).symm.trans
      ((congrArg (@id R) (hΘ.equivariant g q v)).trans (LieGroup.adjoint_units_apply g⁻¹ (T q v)))
    rwa [inv_inv] at h
  have e2 : ∀ (q : FlatTorus 2 × Rˣ) (ξ : R), T q (0, (q.2 : R) * ξ) = ξ := fun q ξ =>
    (congrArg (T q) (mfderiv_orbit_product q ξ)).symm.trans (hΘ.vertical q ξ)
  have key : Θ = form A := funext fun q => ContinuousLinearMap.ext fun v => by
    obtain ⟨x, g⟩ := q
    let z : Plane × R := v
    have h3 := e1 g (x, 1) (z.1, 0)
    have h4 := e2 (x, g) (((g⁻¹ : Rˣ) : R) * z.2)
    simp only [one_mul, zero_mul, Units.mul_inv_cancel_left] at h3 h4
    show T (x, g) z = ((g⁻¹ : Rˣ) : R) * z.2 + ((g⁻¹ : Rˣ) : R) * (T (x, 1) (z.1, 0) * (g : R))
    conv_lhs => rw [show z = (z.1, 0) + (0, z.2) by simp, map_add, h3, h4, add_comm, mul_assoc]
  have hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ A := by
    refine contMDiff_of_comp_proj (contDiff_clm_apply_iff.2 fun e => ?_)
    let s : Plane → FlatTorus 2 × Rˣ := fun z => (FlatTorus.proj z, 1)
    have hs : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, R)) ∞ s :=
      (FlatTorus.contMDiff_proj ∞).prodMk contMDiff_const
    have hsec : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
        fun z : Plane => (⟨z, e⟩ : TangentBundle (𝓡 2) Plane) :=
      contMDiffOn_univ.1 (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
        ⟨contMDiffOn_id, contMDiffOn_const⟩)
    have h := (hΘ.contMDiff.comp ((hs.contMDiff_tangentMap (m := ∞) le_rfl).comp hsec)).contDiff
    convert h using 1
    funext z
    show T (s z) ((e, 0) : Plane × R) = T (s z) (mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, R)) s z e)
    congr 1
    symm
    rw [mfderiv_prodMk ((FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero)
      mdifferentiableAt_const, FlatTorus.mfderiv_proj, mfderiv_const]
    rfl
  exact ⟨A, ⟨hA, key⟩, fun B hB => form_injective (hB.2.symm.trans key)⟩

/-- A gauge transformation of `T² × Rˣ` is left multiplication by exactly one smooth map to the
units. -/
theorem existsUnique_leftFactor
    (φ : (product R).GaugeTransformation ((𝓡 2).prod 𝓘(ℝ, R))) :
    ∃! h : FlatTorus 2 → Rˣ, ContMDiff (𝓡 2) 𝓘(ℝ, R) ∞ h ∧
      ∀ q : (product R).E, φ.toDiffeomorph q = (q.1, h q.1 * q.2) := by
  refine ⟨fun x => (φ.toDiffeomorph ((x, 1) : (product R).E)).2,
    ⟨contMDiff_snd.comp (φ.toDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)),
      fun q => ?_⟩, fun k hk => funext fun x => ?_⟩
  · have h := φ.map_smul q.2 ((q.1, 1) : (product R).E)
    rw [show op q.2 • ((q.1, 1) : (product R).E) = q from Prod.ext rfl (one_mul q.2)] at h
    refine Prod.ext (φ.proj_apply q) ?_
    rw [h]
    rfl
  · show k x = (φ.toDiffeomorph ((x, 1) : (product R).E)).2
    rw [hk.2]
    exact (mul_one _).symm

/-- Left multiplication by `h` pulls the form of `A` back to the form of `h⁻¹ A h + h⁻¹ dh`. -/
theorem form_comp_mfderiv_leftMul {h : FlatTorus 2 → Rˣ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, R) ∞ h)
    {A B : FlatTorus 2 → Plane →L[ℝ] R}
    (hB : ∀ x v, B x v = (((h x)⁻¹ : Rˣ) : R) * A x v * (h x : R) +
      (((h x)⁻¹ : Rˣ) : R) * @id R (mfderiv (𝓡 2) 𝓘(ℝ, R) (fun y => (h y : R)) x v))
    (q : (product R).E) :
    form A ((q.1, h q.1 * q.2) : (product R).E) ∘L
        mfderiv ((𝓡 2).prod 𝓘(ℝ, R)) ((𝓡 2).prod 𝓘(ℝ, R))
          (fun p : (product R).E => ((p.1, h p.1 * p.2) : (product R).E)) q = form B q := by
  let L : Plane →L[ℝ] R := mfderiv (𝓡 2) 𝓘(ℝ, R) (fun y => (h y : R)) q.1
  have hd : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, R)) 𝓘(ℝ, R)
      (fun p : (product R).E => (h p.1 : R) * (p.2 : R)) q
      ((h q.1 : R) • ContinuousLinearMap.snd ℝ Plane R +
        (L.comp (ContinuousLinearMap.fst ℝ Plane R)) <• (q.2 : R)) :=
    ((((Units.contMDiff_val.comp hh).mdifferentiableAt (by simp)).hasMFDerivAt).comp q
      (hasMFDerivAt_fst q)).mul' ((Units.hasMFDerivAt_val (𝕜 := ℝ) q.2).comp q
        (hasMFDerivAt_snd q))
  have hm : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, R)) 𝓘(ℝ, R)
      (fun p : (product R).E => h p.1 * p.2) q :=
    ((hh.comp contMDiff_fst).mul contMDiff_snd).mdifferentiableAt (by simp)
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  erw [((hasMFDerivAt_fst q).prodMk hm.hasMFDerivAt).mfderiv]
  let z : Plane × R := v
  show @id R (form A ((q.1, h q.1 * q.2) : (product R).E)
    ((z.1, @id R (mfderiv ((𝓡 2).prod 𝓘(ℝ, R)) 𝓘(ℝ, R)
      (fun p : (product R).E => h p.1 * p.2) q v)) : Plane × R)) = @id R (form B q z)
  refine (form_apply _ _ _).trans (Eq.trans ?_ (form_apply _ _ _).symm)
  have e : @id R (mfderiv ((𝓡 2).prod 𝓘(ℝ, R)) 𝓘(ℝ, R)
      (fun p : (product R).E => h p.1 * p.2) q v) = (h q.1 : R) * z.2 + L z.1 * (q.2 : R) :=
    (Units.mfderiv_val_comp_apply hm v).trans (congrArg (fun M : Plane × R →L[ℝ] R => M z) hd.mfderiv)
  rw [e, hB]
  simp only [mul_inv_rev, Units.val_mul, mul_add, add_mul, mul_assoc, Units.inv_mul_cancel_left]
  show _ = _ + (_ + ((q.2⁻¹ : Rˣ) : R) * ((((h q.1)⁻¹ : Rˣ) : R) * (L z.1 * (q.2 : R))))
  abel

/-- On `T² × ℝˣ` the form `g⁻¹ dg + g dx` is smooth and the identity on vertical vectors, and
is not equivariant. -/
theorem exists_vertical_not_isConnection :
    ∃ Θ : ∀ q : (product ℝ).E,
        TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ,
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)).tangent 𝓘(ℝ, ℝ) ∞
          (fun v : TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (product ℝ).E => @id ℝ (Θ v.1 v.2)) ∧
        (∀ q ξ, Θ q (mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (fun a : ℝˣ => op a • q) 1 ξ) = ξ) ∧
        ¬ (product ℝ).IsConnection 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (isSmooth_product ℝ) Θ := by
  let dx : Plane →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let F : FlatTorus 2 × ℝˣ → Plane × ℝ →L[ℝ] ℝ := form fun _ => dx
  let F₀ : FlatTorus 2 × ℝˣ → Plane × ℝ →L[ℝ] ℝ := form fun _ => 0
  let T : FlatTorus 2 × ℝˣ → Plane × ℝ →L[ℝ] ℝ := fun q => F₀ q + (q.2 : ℝ) • (F q - F₀ q)
  have h1 : (product ℝ).IsConnection 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (isSmooth_product ℝ)
      (form fun _ => dx) := isConnection_form contMDiff_const
  have h0 : (product ℝ).IsConnection 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (isSmooth_product ℝ)
      (form fun _ => 0) := isConnection_form contMDiff_const
  refine ⟨T, ?_, fun q ξ => ?_, fun hT => ?_⟩
  · exact h0.contMDiff.add (((Units.contMDiff_val.comp contMDiff_snd).comp
      (Bundle.contMDiff_proj (TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ))))).smul
        (h1.contMDiff.sub h0.contMDiff))
  · let w : Plane × ℝ := mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun a : ℝˣ => op a • q) 1 ξ
    show F₀ q w + (q.2 : ℝ) * (F q w - F₀ q w) = @id ℝ ξ
    rw [show F q w = @id ℝ ξ from h1.vertical q ξ, show F₀ q w = @id ℝ ξ from h0.vertical q ξ]
    ring
  · obtain ⟨A, ⟨-, hA⟩, -⟩ := existsUnique_form hT
    let v : Plane × ℝ := (EuclideanSpace.single 0 1, 0)
    let u : ℝˣ := Units.mk0 2 two_ne_zero
    have key : ∀ g : ℝˣ, (g : ℝ) = A (FlatTorus.proj 0) v.1 := fun g => by
      have e := congrArg (fun L => @id ℝ (L v))
        (congrFun hA ((FlatTorus.proj 0, g) : (product ℝ).E))
      have e' : F₀ (FlatTorus.proj 0, g) v + (g : ℝ) * (F (FlatTorus.proj 0, g) v -
          F₀ (FlatTorus.proj 0, g) v) = ((g⁻¹ : ℝˣ) : ℝ) * v.2 +
            ((g⁻¹ : ℝˣ) : ℝ) * (A (FlatTorus.proj 0) v.1 * (g : ℝ)) :=
        e.trans (form_apply A _ v)
      have hF : ∀ L : Plane →L[ℝ] ℝ, @id ℝ (form (fun _ => L)
          ((FlatTorus.proj 0, g) : (product ℝ).E) v) = L v.1 := fun L => by
        rw [form_apply]
        simp [v]
        field_simp
      rw [show F₀ (FlatTorus.proj 0, g) v = (0 : Plane →L[ℝ] ℝ) v.1 from hF 0,
        show F (FlatTorus.proj 0, g) v = dx v.1 from hF dx] at e'
      simp [v, dx] at e'
      field_simp at e'
      linarith
    have := (key 1).trans (key u).symm
    norm_num [u] at this

end ChernSimons.UnitsTorus

/-
A one-form on the connections of the circle bundle on the torus whose derivative is the form of
Atiyah and Bott.
-/
import Canon.Lemmas.ChernSimons.PhaseTransport
import Canon.Lemmas.ChernSimons.TorusHolonomy
import Canon.Lemmas.Geometry.Manifold.ChainIntegralFamily

/-!
# A potential for the form of Atiyah and Bott on the torus

For a connection `A` of the circle bundle on the torus let `A₀` be its value at the first
coordinate vector along the section at one.  The one-form `θ_A(a) = 2 ∫ A₀ a₁` on the connections
has derivative `2 ∫ ⟨a ∧ b⟩`, so its phases have curvature `-2 ∫ ⟨a ∧ b⟩`.

## Main definitions

* `ChernSimons.CircleTorus.potential`: the one-form.

## Main results

* `ChernSimons.CircleTorus.isSmoothOneForm_potential`
* `ChernSimons.CircleTorus.isNegDerivative_potential`
-/

open Bundle Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.CircleTorus

attribute [local instance] torusAction

/-- The coordinate tangent vector of the bundle over a point of the plane, along the section at
one. -/
def sectionVector (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    TangentBundle torusBundle.IQ torusBundle.bundle.E :=
  ⟨((FlatTorus.proj z, 1) : torusBundle.bundle.E),
    ((EuclideanSpace.single i 1, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))⟩

/-- The coordinate tangent vectors are smooth in the point. -/
theorem contMDiff_sectionVector (i : Fin 2) :
    ContMDiff (𝓡 2) torusBundle.IQ.tangent ∞ (sectionVector i) := by
  let s : EuclideanSpace ℝ (Fin 2) → torusBundle.bundle.E := fun z => (FlatTorus.proj z, 1)
  have hs : ContMDiff (𝓡 2) torusBundle.IQ ∞ s :=
    (FlatTorus.contMDiff_proj ∞).prodMk contMDiff_const
  have hsec : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      fun z : EuclideanSpace ℝ (Fin 2) => (⟨z, EuclideanSpace.single i 1⟩ :
        TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
      ⟨contMDiffOn_id, contMDiffOn_const⟩)
  refine ((hs.contMDiff_tangentMap (m := ∞) le_rfl).comp hsec).congr fun z => ?_
  symm
  show (⟨s z, mfderiv (𝓡 2) torusBundle.IQ s z (EuclideanSpace.single i 1)⟩ :
    TangentBundle torusBundle.IQ torusBundle.bundle.E) = sectionVector i z
  have hd : (mfderiv (𝓡 2) torusBundle.IQ s z (EuclideanSpace.single i 1) :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = (EuclideanSpace.single i 1, 0) := by
    rw [mfderiv_prodMk ((FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero)
      mdifferentiableAt_const, FlatTorus.mfderiv_proj, mfderiv_const]
    rfl
  exact congrArg (fun u => (⟨s z, u⟩ : TangentBundle torusBundle.IQ torusBundle.bundle.E)) hd

/-- The value of a connection at a coordinate vector along the section at one. -/
def coefficient (A : torusBundle.Connection) (i : Fin 2) (x : FlatTorus 2) : ℝ :=
  (@id (EuclideanSpace ℝ (Fin 1)) (A.1 ((x, 1) : torusBundle.bundle.E)
    ((EuclideanSpace.single i 1, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))) 0

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coefficient of a smooth family is smooth in the parameter and the point together. -/
theorem contDiff_coefficient {Γ : V → torusBundle.Connection}
    (hΓ : torusBundle.IsSmoothFamily Γ) (i : Fin 2) :
    ContDiff ℝ ∞ fun p : V × EuclideanSpace ℝ (Fin 2) =>
      coefficient (Γ p.1) i (FlatTorus.proj p.2) :=
  ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contMDiff.comp
    (ContMDiff.comp hΓ (contDiff_fst.contMDiff.prodMk
      ((contMDiff_sectionVector i).comp contDiff_snd.contMDiff)))).contDiff

/-- The scalar form of a smooth family of variations is smooth in the parameter and the point
together. -/
theorem contDiff_scalarForm_family {a : V → torusBundle.Variation}
    (ha : torusBundle.IsSmoothVariationFamily a) (i : Fin 2) :
    ContDiff ℝ ∞ fun p : V × EuclideanSpace ℝ (Fin 2) =>
      scalarForm (a p.1) (FlatTorus.proj p.2) (EuclideanSpace.single i 1) :=
  ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contMDiff.comp
    (ContMDiff.comp ha (contDiff_fst.contMDiff.prodMk
      ((contMDiff_sectionVector i).comp contDiff_snd.contMDiff)))).contDiff

/-- The derivative of a coefficient is the scalar form of the variation. -/
theorem hasDerivAt_coefficient {Γ : V → torusBundle.Connection} {v u : V}
    {a : torusBundle.Variation} (ha : torusBundle.HasVariation Γ v u a) (i : Fin 2)
    (x : FlatTorus 2) :
    HasDerivAt (fun t : ℝ => coefficient (Γ (v + t • u)) i x)
      (scalarForm a x (EuclideanSpace.single i 1)) 0 :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) (ha ((x, 1) : torusBundle.bundle.E)
      ((EuclideanSpace.single i 1, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))

/-- A coefficient times the area form. -/
def coefficientForm (f : FlatTorus 2 → ℝ) (x : FlatTorus 2) :
    TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ :=
  show EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ from f x • area

/-- A jointly smooth coefficient gives a smooth family of forms. -/
theorem isSmoothFormFamily_coefficientForm {f : V → FlatTorus 2 → ℝ}
    (hf : ContDiff ℝ ∞ fun p : V × EuclideanSpace ℝ (Fin 2) => f p.1 (FlatTorus.proj p.2)) :
    IsSmoothFormFamily (𝓡 2) fun v => coefficientForm (f v) := fun x₀ =>
  (hf.smul (contDiff_const (c := area))).contDiffOn.congr fun p hp => by
    rw [FlatTorus.formInChart_eq_pullback x₀ _ hp.2]
    rfl

/-- The coefficient of the potential is smooth at a single connection and variation. -/
theorem isSmoothForm_potential (A : torusBundle.Connection) (a : torusBundle.Variation) :
    IsSmoothForm (𝓡 2) (coefficientForm fun x =>
      coefficient A 0 x * scalarForm a x (EuclideanSpace.single 1 1)) :=
  (isSmoothFormFamily_coefficientForm (V := ℝ) (f := fun _ x =>
    coefficient A 0 x * scalarForm a x (EuclideanSpace.single 1 1))
    ((contDiff_coefficient (Γ := fun _ : ℝ => A) (A.2.contMDiff.comp contMDiff_snd) 0).mul
      ((contDiff_scalarForm a _).comp contDiff_snd))).isSmoothForm 0

/-- The one-form `θ_A(a) = 2 ∫ A₀ a₁`. -/
def potential (A : torusBundle.Connection) : torusBundle.Variation →ₗ[ℝ] ℝ where
  toFun a := 2 * chainIntegral (𝓡 2) (coefficientForm fun x =>
    coefficient A 0 x * scalarForm a x (EuclideanSpace.single 1 1)) squareCycle.chain
  map_add' a b := by
    rw [← mul_add, ← chainIntegral_add (isSmoothForm_potential A a) (isSmoothForm_potential A b)]
    congr 3
    funext x
    simp only [coefficientForm, scalarForm_add, mul_add, add_smul]
    rfl
  map_smul' c a := by
    have h : (coefficientForm fun x =>
        coefficient A 0 x * scalarForm (c • a) x (EuclideanSpace.single 1 1)) =
        c • coefficientForm fun x =>
          coefficient A 0 x * scalarForm a x (EuclideanSpace.single 1 1) := by
      funext x
      simp only [coefficientForm, scalarForm_smul, Pi.smul_apply, mul_left_comm (coefficient A 0 x),
        mul_smul]
      rfl
    rw [RingHom.id_apply, smul_eq_mul, h, chainIntegral_const_smul]
    ring

/-- The potential is smooth. -/
theorem isSmoothOneForm_potential : torusBundle.IsSmoothOneForm potential :=
  fun V _ _ _ Γ d hΓ hd u => by
    obtain ⟨L, hL, hsm⟩ := SurfaceBundle.exists_hasVariation hΓ
    have e : ∀ v, d v u = L v u := fun v => (hd v u).unique (hL v u)
    simp only [e]
    exact contDiff_const.mul ((isSmoothFormFamily_coefficientForm
      (f := fun v x => coefficient (Γ v) 0 x * scalarForm (L v u) x (EuclideanSpace.single 1 1))
      ((contDiff_coefficient hΓ 0).mul
        (contDiff_scalarForm_family (hsm u) 1))).contDiff_chainIntegral
        squareCycle.chain)

variable [FiniteDimensional ℝ V] {Γ : V → torusBundle.Connection}
  {L : V → V →ₗ[ℝ] torusBundle.Variation}

/-- The coefficient of the potential along a direction of a family, at a parameter. -/
def potentialCoefficient (Γ : V → torusBundle.Connection)
    (L : V → V →ₗ[ℝ] torusBundle.Variation) (u v : V) (x : FlatTorus 2) : ℝ :=
  coefficient (Γ v) 0 x * scalarForm (L v u) x (EuclideanSpace.single 1 1)

omit [FiniteDimensional ℝ V] in
/-- The coefficients of the potential along a direction form a smooth family. -/
theorem isSmoothFormFamily_potential (hΓ : torusBundle.IsSmoothFamily Γ)
    (hsm : ∀ u, torusBundle.IsSmoothVariationFamily fun v => L v u) (u : V) :
    IsSmoothFormFamily (𝓡 2) fun v => coefficientForm (potentialCoefficient Γ L u v) :=
  isSmoothFormFamily_coefficientForm (f := potentialCoefficient Γ L u)
    ((contDiff_coefficient hΓ 0).mul (contDiff_scalarForm_family (hsm u) 1))

/-- The derivative of the potential along a family is the integral of the derivative of its
coefficient. -/
theorem fderiv_potential (hΓ : torusBundle.IsSmoothFamily Γ)
    (hsm : ∀ u, torusBundle.IsSmoothVariationFamily fun v => L v u) (v u w : V) :
    fderiv ℝ (fun v' => potential (Γ v') (L v' u)) v w =
      2 * chainIntegral (𝓡 2)
        (formDerivAlong (fun v' => coefficientForm (potentialCoefficient Γ L u v')) v w)
        squareCycle.chain := by
  have hβ := isSmoothFormFamily_potential hΓ hsm u
  show fderiv ℝ (fun v' => 2 * chainIntegral (𝓡 2) (coefficientForm (potentialCoefficient Γ L u v'))
    squareCycle.chain) v w = _
  rw [fderiv_const_mul ((hβ.contDiff_chainIntegral _).differentiable (by simp) v),
    smul_apply, hβ.fderiv_chainIntegral, smul_eq_mul]

omit [FiniteDimensional ℝ V] in
/-- Antisymmetrising the derivative of `f dg` gives `df ∧ dg`. -/
theorem fderiv_mul_fderiv_antisymm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : V → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (C : W) (v x y : V) :
    fderiv ℝ (fun v' => (f v' * fderiv ℝ g v' y) • C) v x -
        fderiv ℝ (fun v' => (f v' * fderiv ℝ g v' x) • C) v y =
      (fderiv ℝ f v x * fderiv ℝ g v y - fderiv ℝ f v y * fderiv ℝ g v x) • C := by
  have hg2 := ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) v)
  have hval : ∀ u w, fderiv ℝ (fun v' => (f v' * fderiv ℝ g v' u) • C) v w =
      (fderiv ℝ f v w * fderiv ℝ g v u + f v * fderiv ℝ (fderiv ℝ g) v w u) • C := fun u w => by
    have h := (((hf.differentiable (by simp) v).hasFDerivAt.mul
      (hg2.hasFDerivAt.clm_apply (hasFDerivAt_const u v))).smul_const C).fderiv
    refine (congrArg (fun T : V →L[ℝ] W => T w) h).trans ?_
    simp [mul_comm, add_comm]
  have hsym := (hg.contDiffAt (x := v)).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) x y
  rw [hval, hval, hsym, ← sub_smul]
  ring_nf

omit [FiniteDimensional ℝ V] in
/-- Antisymmetrising the derivative of the coefficient of the potential gives the bracket. -/
theorem formDerivAlong_potential (hΓ : torusBundle.IsSmoothFamily Γ)
    (hL : ∀ v u, torusBundle.HasVariation Γ v u (L v u)) (v x y : V) (q : FlatTorus 2) :
    (show EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ from
        formDerivAlong (fun v' => coefficientForm (potentialCoefficient Γ L y v')) v x q) -
      (show EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ from
        formDerivAlong (fun v' => coefficientForm (potentialCoefficient Γ L x v')) v y q) =
      bracketCoeff (L v x) (L v y) q • area := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  have hfx : ∀ i, ContDiff ℝ ∞ fun v => coefficient (Γ v) i (FlatTorus.proj z) := fun i =>
    (contDiff_coefficient hΓ i).comp (contDiff_id.prodMk contDiff_const)
  have hder : ∀ i v' u, scalarForm (L v' u) (FlatTorus.proj z) (EuclideanSpace.single i 1) =
      fderiv ℝ (fun v => coefficient (Γ v) i (FlatTorus.proj z)) v' u := fun i v' u => by
    rw [← ((hfx i).differentiable (by simp) v').lineDeriv_eq_fderiv]
    exact (hasDerivAt_coefficient (hL v' u) i _).deriv.symm
  have he : ∀ u, (fun v' : V => potentialCoefficient Γ L u v' (FlatTorus.proj z) • area) =
      fun v' => (coefficient (Γ v') 0 (FlatTorus.proj z) *
        fderiv ℝ (fun v => coefficient (Γ v) 1 (FlatTorus.proj z)) v' u) • area := fun u =>
    funext fun v' => by rw [potentialCoefficient, hder]
  show fderiv ℝ (fun v' : V => potentialCoefficient Γ L y v' (FlatTorus.proj z) • area) v x -
    fderiv ℝ (fun v' : V => potentialCoefficient Γ L x v' (FlatTorus.proj z) • area) v y = _
  rw [he, he]
  refine (fderiv_mul_fderiv_antisymm (hfx 0) (hfx 1) area v x y).trans ?_
  simp only [bracketCoeff, hder]
  congr 1
  ring

/-- The derivative of the potential along a family with the given variations. -/
theorem neg_torusForm_eq_fderiv_potential (hΓ : torusBundle.IsSmoothFamily Γ)
    (hL : ∀ v u, torusBundle.HasVariation Γ v u (L v u))
    (hsm : ∀ u, torusBundle.IsSmoothVariationFamily fun v => L v u) (v x y : V) :
    -torusForm (L v x) (L v y) = fderiv ℝ (fun v' => potential (Γ v') (L v' x)) v y -
      fderiv ℝ (fun v' => potential (Γ v') (L v' y)) v x := by
  have h : formDerivAlong (fun v' => coefficientForm (potentialCoefficient Γ L y v')) v x =
      bracketForm (L v x) (L v y) +
        formDerivAlong (fun v' => coefficientForm (potentialCoefficient Γ L x v')) v y :=
    funext fun q => eq_add_of_sub_eq (G := EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ)
      (formDerivAlong_potential hΓ hL v x y q)
  refine Eq.trans ?_ (congrArg₂ (· - ·) (fderiv_potential hΓ hsm v x y)
    (fderiv_potential hΓ hsm v y x)).symm
  have hadd := chainIntegral_add (isSmoothForm_bracketForm (L v x) (L v y))
    (((isSmoothFormFamily_potential hΓ hsm x).formDerivAlong y).isSmoothForm v) squareCycle.chain
  have hint := torusForm_eq_integral (L v x) (L v y) squareCycle
  have hi := (congrArg (fun F => chainIntegral (𝓡 2) F squareCycle.chain) h).trans hadd
  show -torusForm (L v x) (L v y) = _ - _
  linarith

/-- **The derivative of the potential is the form of Atiyah and Bott.** -/
theorem isNegDerivative_potential :
    SurfaceBundle.IsNegDerivative potential fun _ => -torusForm := by
  refine ⟨fun A a => ?_, fun V _ _ _ Γ d hΓ hd v x y => ?_⟩
  · have h : bracketForm a a = fun x =>
        show TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ from (0 : ℝ) • area := funext fun z => by
      rw [bracketForm, bracketCoeff, mul_comm, sub_self]
    show -torusForm a a = 0
    rw [torusForm_eq_integral a a squareCycle, h, chainIntegral_square, mul_zero, neg_zero]
  have ex := SurfaceBundle.exists_hasVariation hΓ
  refine ex.elim fun L hL => ?_
  have e : d = fun v u => L v u := funext fun v => funext fun u => (hd v u).unique (hL.1 v u)
  rw [e]
  exact neg_torusForm_eq_fderiv_potential hΓ hL.1 hL.2 v x y

end ChernSimons.CircleTorus

end

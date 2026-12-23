/-
The invariant form of a closed four-form that is basic and exact on a group action.
-/
import Canon.Lemmas.ChernSimons.Universal.GroupAverage

/-!
# The invariant quadratic form of a transgressed four-form

`M₀ → M₁ → M₂` are equivariant maps of manifolds with right actions of a compact Lie group that
pull closed two-forms back to exact ones, respectively functions without differential back to
constants, and `τ` is an invariant exact four-form on `M₂` that vanishes on the velocities of
orbits.  Pulled back to `M₀` it has an invariant primitive `β` with `ι_X β = d ν_X` for an
equivariant linear family `ν` whose symmetrised values on velocities are the constants
`2 ⟨X, Y⟩` of an invariant quadratic form.

## Main results

* `ChernSimons.Universal.extDeriv_interiorProduct_of_equivariant`: Cartan's formula for an
  equivariant linear family.
* `ChernSimons.Universal.exists_invariantForm_primitives`: the form and the primitives.
-/

open MulOpposite Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The differential of inversion at the identity is minus the identity. -/
theorem mfderiv_inv_one (X : GroupLieAlgebra I G) :
    (mfderiv I I (fun g : G => g⁻¹) 1 X : E) = -(X : E) := by
  have hm : ContMDiff (I.prod I) I ∞ fun p : G × G => p.1 * p.2 :=
    contMDiff_fst.mul contMDiff_snd
  have hi : MDifferentiableAt I I (fun g : G => g⁻¹) 1 :=
    (contMDiff_id.inv : ContMDiff I I ∞ fun g : G => g⁻¹).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (g := fun p : G × G => p.1 * p.2)
    (f := fun g : G => (id g, g⁻¹)) (y := ((1 : G), (1 : G))) 1
    (hm.mdifferentiableAt (by simp)) (mdifferentiableAt_id.prodMk hi) (by simp) X
  have hp : (mfderiv I (I.prod I) (fun g : G => (id g, g⁻¹)) 1 X : E × E) =
      ((X : E), (mfderiv I I (fun g : G => g⁻¹) 1 X : E)) := by
    rw [mfderiv_prodMk mdifferentiableAt_id hi, mfderiv_id]
    rfl
  have hadd : ∀ a b : E,
      (mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) ((1 : G), (1 : G)) ((a, b) : E × E) : E) =
        a + b := fun a b => by
    refine (mfderiv_prod_eq_add_apply (hm.mdifferentiableAt (by simp))).trans ?_
    refine congrArg₂ (fun x y : E => x + y) ?_ ?_
    · show mfderiv I I (fun g : G => g * 1) 1 a = a
      rw [show (fun g : G => g * 1) = id from funext mul_one, mfderiv_id]
      rfl
    · show mfderiv I I (fun g : G => 1 * g) 1 b = b
      rw [show (fun g : G => 1 * g) = id from funext one_mul, mfderiv_id]
      rfl
  rw [show ((fun p : G × G => p.1 * p.2) ∘ fun g : G => (id g, g⁻¹)) = fun _ : G => (1 : G) from
      funext fun g => mul_inv_cancel g, mfderiv_const] at h
  have h' : (0 : E) = @id E X + @id E (mfderiv I I (fun g : G => g⁻¹) 1 X) :=
    h.trans ((congrArg (fun w : E × E =>
      (mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) ((1 : G), (1 : G)) w : E)) hp).trans
        (hadd _ _))
  exact eq_neg_of_add_eq_zero_right h'.symm

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction Gᵐᵒᵖ M] {k : ℕ}

/-- **Cartan's formula for an equivariant family**: `d ι_Y ν_X = ν_[Y,X] - ι_Y d ν_X`. -/
theorem extDeriv_interiorProduct_of_equivariant [FiniteDimensional ℝ E]
    (hact : ContMDiff (IM.prod I) IM ∞ fun x : M × G => op x.2 • x.1)
    (ν : GroupLieAlgebra I G →ₗ[ℝ] ((p : M) → TangentSpace IM p [⋀^Fin (k + 1)]→L[ℝ] ℝ))
    (hν : ∀ X, IsSmoothForm IM (ν X))
    (heq : ∀ (g : G) (X : GroupLieAlgebra I G),
      pullback IM IM (fun p : M => op g • p) (ν X) = ν (LieGroup.adjoint I G g X))
    (X Y : GroupLieAlgebra I G) :
    extDeriv IM (interiorProduct I IM Y (ν X)) =
      ν ⁅Y, X⁆ - interiorProduct I IM Y (extDeriv IM (ν X)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have := LieGroup.boundarylessManifold I G
  obtain ⟨γ, hγ, hγ0, hγd⟩ := exists_contMDiff_curve (I := I) (1 : G) (@id E Y)
  funext x
  ext v
  refine ((interiorProduct_cartan hact (hν X) Y hγ hγ0 hγd).2 x v (ν ⁅Y, X⁆ x v) ?_).trans rfl
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun e => ν (show GroupLieAlgebra I G from e) x v
      map_add' := fun e e' =>
        congrFun (congrArg DFunLike.coe (congrFun (ν.map_add e e') x)) v
      map_smul' := fun r e =>
        congrFun (congrArg DFunLike.coe (congrFun (ν.map_smul r e) x)) v }
  let F : G → E := fun g => @id E (LieGroup.adjoint I G g⁻¹ X)
  have hFs : ContMDiff I 𝓘(ℝ, E) ∞ F :=
    (LieGroup.contMDiff_adjoint_apply I).comp (contMDiff_id.inv.prodMk contMDiff_const)
  have hinvd : MDifferentiableAt I I (fun g : G => g⁻¹) (γ 0) :=
    (contMDiff_id.inv : ContMDiff I I ∞ fun g : G => g⁻¹).mdifferentiableAt (by simp)
  have hγi : MDifferentiableAt 𝓘(ℝ) I (fun t => (γ t)⁻¹) 0 :=
    hγ.inv.mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply_of_eq (g := fun g : G => g⁻¹) (f := γ) (y := 1) (0 : ℝ)
    (hγ0 ▸ hinvd) (hγ.mdifferentiableAt (by simp)) hγ0 (1 : ℝ)
  have h2 := mfderiv_comp_apply_of_eq (g := F) (f := fun t => (γ t)⁻¹) (y := 1) (0 : ℝ)
    (hFs.mdifferentiableAt (by simp)) hγi (by simp [hγ0]) (1 : ℝ)
  have hval : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (F ∘ fun t => (γ t)⁻¹) 0 (1 : ℝ) : E) = @id E (⁅Y, X⁆ : GroupLieAlgebra I G) := by
    refine h2.trans ?_
    have e : (mfderiv 𝓘(ℝ) I (fun t => (γ t)⁻¹) 0 (1 : ℝ) : E) = -(@id E Y) :=
      h1.trans ((mfderiv_inv_one _).trans (congrArg Neg.neg hγd))
    refine (congrArg (fun w : E => (mfderiv I 𝓘(ℝ, E) F 1 w : E)) e).trans ?_
    refine (LieGroup.mfderiv_adjoint_inv_apply I (-Y : GroupLieAlgebra I G) X).trans ?_
    show @id E (-⁅-Y, X⁆ : GroupLieAlgebra I G) = _
    rw [neg_lie, neg_neg]
  have hd : HasDerivAt (F ∘ fun t => (γ t)⁻¹) (@id E (⁅Y, X⁆ : GroupLieAlgebra I G)) 0 := by
    have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ (F ∘ fun t => (γ t)⁻¹) := hFs.comp hγ.inv
    have := (hc.contDiff.differentiable (by simp) (0 : ℝ)).hasDerivAt
    rw [show deriv (F ∘ fun t => (γ t)⁻¹) 0 = @id E (⁅Y, X⁆ : GroupLieAlgebra I G) from by
      rw [← fderiv_apply_one_eq_deriv, ← hval, mfderiv_eq_fderiv]
      rfl] at this
    exact this
  refine ((LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    ).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show pullback IM IM (fun p : M => op (γ t) • p) (ν X) x v = L (F ((γ t)⁻¹))
  rw [heq]
  show _ = ν (LieGroup.adjoint I G (γ t)⁻¹⁻¹ X) x v
  rw [inv_inv]

omit [IM.Boundaryless] [IsManifold IM ∞ M] [LieGroup I ∞ G] in
/-- Two contractions anticommute. -/
theorem interiorProduct_interiorProduct (X Y : GroupLieAlgebra I G)
    (η : (p : M) → TangentSpace IM p [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ) :
    interiorProduct I IM X (interiorProduct I IM Y η) =
      -interiorProduct I IM Y (interiorProduct I IM X η) := by
  funext p
  ext v
  show η p (Matrix.vecCons (orbitVector I IM p Y) (Matrix.vecCons (orbitVector I IM p X) v)) =
    -η p (Matrix.vecCons (orbitVector I IM p X) (Matrix.vecCons (orbitVector I IM p Y) v))
  have h := (η p).toAlternatingMap.map_swap
    (Matrix.vecCons (orbitVector I IM p X) (Matrix.vecCons (orbitVector I IM p Y) v))
    (i := (0 : Fin (k + 1 + 1))) (j := 1) (by simp)
  refine Eq.trans ?_ h
  refine congrArg (η p) (funext fun i => ?_)
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
  · simp [Equiv.swap_apply_left]
    rfl
  · simp [Equiv.swap_apply_right]
    rfl
  · have e : Equiv.swap (0 : Fin (k + 1 + 1)) 1 l.succ.succ = l.succ.succ :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        fun h => Fin.succ_ne_zero l (Fin.succ_injective _ h)
    simp [e]
    rfl

/-- **The invariant form and the primitives.**  Equivariant maps `M₀ → M₁ → M₂` killing closed
two-forms in cohomology and functions without differential up to constants, and an invariant
exact four-form on `M₂` without components along orbits, give on `M₀` an invariant primitive `β`
of the pulled back form, equivariant primitives `ν_X` of `ι_X β` and an invariant quadratic form
with `ι_Y ν_X + ι_X ν_Y = 2 ⟨X, Y⟩`. -/
theorem exists_invariantForm_primitives [FiniteDimensional ℝ E] [CompactSpace G]
    {E₀ E₁ E₂ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₀ H₁ H₂ : Type*} [TopologicalSpace H₀] [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₀ : ModelWithCorners ℝ E₀ H₀} {I₁ : ModelWithCorners ℝ E₁ H₁}
    {I₂ : ModelWithCorners ℝ E₂ H₂} [I₀.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless]
    {M₀ M₁ M₂ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    [MulAction Gᵐᵒᵖ M₀] [MulAction Gᵐᵒᵖ M₁] [MulAction Gᵐᵒᵖ M₂]
    (hact₀ : ContMDiff (I₀.prod I) I₀ ∞ fun x : M₀ × G => op x.2 • x.1)
    (hact₁ : ContMDiff (I₁.prod I) I₁ ∞ fun x : M₁ × G => op x.2 • x.1)
    (hact₂ : ContMDiff (I₂.prod I) I₂ ∞ fun x : M₂ × G => op x.2 • x.1)
    {f : M₀ → M₁} (hf : ContMDiff I₀ I₁ ∞ f) (hfg : ∀ (g : G) x, f (op g • x) = op g • f x)
    {f' : M₁ → M₂} (hf' : ContMDiff I₁ I₂ ∞ f') (hf'g : ∀ (g : G) x, f' (op g • x) = op g • f' x)
    (hex : ∀ ψ : (p : M₂) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm I₂ ψ →
      extDeriv I₂ ψ = 0 → ∃ ζ : (p : M₁) → TangentSpace I₁ p [⋀^Fin 1]→L[ℝ] ℝ,
        IsSmoothForm I₁ ζ ∧ extDeriv I₁ ζ = pullback I₁ I₂ f' ψ)
    (hconst : ∀ φ : M₁ → ℝ, ContMDiff I₁ 𝓘(ℝ, ℝ) ∞ φ →
      (∀ w, mfderiv I₁ 𝓘(ℝ, ℝ) φ w = 0) → ∀ p q, φ (f p) = φ (f q))
    {τ : (p : M₂) → TangentSpace I₂ p [⋀^Fin 4]→L[ℝ] ℝ} (hτ : IsSmoothForm I₂ τ)
    (hinv : IsInvariantForm G I₂ τ) (hhor : ∀ X : GroupLieAlgebra I G, interiorProduct I I₂ X τ = 0)
    {β₂ : (p : M₂) → TangentSpace I₂ p [⋀^Fin 3]→L[ℝ] ℝ} (hβ₂ : IsSmoothForm I₂ β₂)
    (hdβ₂ : extDeriv I₂ β₂ = τ) :
    ∃ (pol : LieGroup.InvariantQuadraticForm I G)
      (β : (p : M₀) → TangentSpace I₀ p [⋀^Fin 3]→L[ℝ] ℝ)
      (ν : GroupLieAlgebra I G →ₗ[ℝ] ((p : M₀) → TangentSpace I₀ p [⋀^Fin 1]→L[ℝ] ℝ)),
      IsSmoothForm I₀ β ∧ IsInvariantForm G I₀ β ∧
      extDeriv I₀ β = pullback I₀ I₂ (f' ∘ f) τ ∧
      (∀ X, IsSmoothForm I₀ (ν X)) ∧
      (∀ (g : G) (X : GroupLieAlgebra I G),
        pullback I₀ I₀ (fun p : M₀ => op g • p) (ν X) = ν (LieGroup.adjoint I G g X)) ∧
      (∀ X, extDeriv I₀ (ν X) = interiorProduct I I₀ X β) ∧
      ∀ (X Y : GroupLieAlgebra I G) (p : M₀),
        interiorProduct I I₀ Y (ν X) p Fin.elim0 + interiorProduct I I₀ X (ν Y) p Fin.elim0 =
          2 * pol.tr X Y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  -- an invariant primitive on `M₂`; its contractions are closed
  obtain ⟨β₂', hβ₂', hβinv, hdβ₂'⟩ := exists_invariant_primitive hact₂ hτ hinv hβ₂ hdβ₂
  have hclosed : ∀ X, extDeriv I₂ (interiorProduct I I₂ X β₂') = 0 := fun X => by
    rw [extDeriv_interiorProduct hact₂ hβ₂' hβinv, hdβ₂', hhor, neg_zero]
  -- the family of primitives on `M₁`
  set β₁ := pullback I₁ I₂ f' β₂' with hβ₁def
  have hβ₁ : IsSmoothForm I₁ β₁ := hβ₂'.pullback hf'
  have hβ₁inv : IsInvariantForm G I₁ β₁ := hβinv.pullback hact₂ hf' hf'g hact₁
  let α : GroupLieAlgebra I G →ₗ[ℝ] ((p : M₁) → TangentSpace I₁ p [⋀^Fin 2]→L[ℝ] ℝ) :=
    { toFun := fun X => interiorProduct I I₁ X β₁
      map_add' := fun X Y => interiorProduct_add_left X Y β₁
      map_smul' := fun r X => interiorProduct_smul_left r X β₁ }
  obtain ⟨ν₁, hν₁, hν₁eq, hdν₁⟩ := exists_equivariant_primitive hact₁ α
    (fun X => isSmoothForm_interiorProduct hact₁ hβ₁ X)
    (fun g X => pullback_interiorProduct hact₁ hβ₁inv g X) fun X => by
      obtain ⟨ζ, hζ, hd⟩ :=
        hex _ (isSmoothForm_interiorProduct hact₂ hβ₂' X) (hclosed X)
      exact ⟨ζ, hζ, hd.trans (interiorProduct_pullback hf' hf'g hact₁ X β₂').symm⟩
  -- the symmetrised values on velocities are closed
  set s : GroupLieAlgebra I G → GroupLieAlgebra I G →
      ((p : M₁) → TangentSpace I₁ p [⋀^Fin 0]→L[ℝ] ℝ) := fun X Y =>
    interiorProduct I I₁ Y (ν₁ X) + interiorProduct I I₁ X (ν₁ Y)
  have hs : ∀ X Y, IsSmoothForm I₁ (s X Y) := fun X Y =>
    (isSmoothForm_interiorProduct hact₁ (hν₁ X) Y).add
      (isSmoothForm_interiorProduct hact₁ (hν₁ Y) X)
  have hds : ∀ X Y, extDeriv I₁ (s X Y) = 0 := fun X Y => by
    rw [extDeriv_add (isSmoothForm_interiorProduct hact₁ (hν₁ X) Y)
        (isSmoothForm_interiorProduct hact₁ (hν₁ Y) X),
      extDeriv_interiorProduct_of_equivariant hact₁ ν₁ hν₁ hν₁eq X Y,
      extDeriv_interiorProduct_of_equivariant hact₁ ν₁ hν₁ hν₁eq Y X, hdν₁, hdν₁]
    show ν₁ ⁅Y, X⁆ - interiorProduct I I₁ Y (interiorProduct I I₁ X β₁) +
      (ν₁ ⁅X, Y⁆ - interiorProduct I I₁ X (interiorProduct I I₁ Y β₁)) = 0
    rw [interiorProduct_interiorProduct X Y, ← lie_skew, map_neg]
    abel
  -- without points on `M₀` there is nothing more to show
  rcases isEmpty_or_nonempty M₀ with hM | hM
  · exact ⟨0, pullback I₀ I₁ f β₁,
      { toFun := fun X => pullback I₀ I₁ f (ν₁ X)
        map_add' := fun X Y => funext fun p => isEmptyElim p
        map_smul' := fun r X => funext fun p => isEmptyElim p },
      hβ₁.pullback hf, hβ₁inv.pullback hact₁ hf hfg hact₀, funext fun p => isEmptyElim p,
      fun X => (hν₁ X).pullback hf, fun g X => funext fun p => isEmptyElim p,
      fun X => funext fun p => isEmptyElim p, fun X Y p => isEmptyElim p⟩
  obtain ⟨p₀⟩ := hM
  -- the common value
  set c : M₁ := f p₀
  let V : GroupLieAlgebra I G → GroupLieAlgebra I G → ℝ := fun X Y => s X Y c Fin.elim0 / 2
  have hVsymm : ∀ X Y, V X Y = V Y X := fun X Y => by
    show s X Y c Fin.elim0 / 2 = s Y X c Fin.elim0 / 2
    rw [show s X Y = s Y X from add_comm _ _]
  have hVconst : ∀ X Y p, s X Y (f p) Fin.elim0 = 2 * V X Y := fun X Y p => by
    show _ = 2 * (s X Y c Fin.elim0 / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    have he : s X Y = fun w => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I₁ w)
        (Fin 0) (s X Y w Fin.elim0) := by
      funext w
      ext v
      exact congrArg _ (Subsingleton.elim v Fin.elim0)
    have hφ : ContMDiff I₁ 𝓘(ℝ, ℝ) ∞ fun w => s X Y w Fin.elim0 :=
      (isSmoothForm_constOfIsEmpty_iff _).1 (he ▸ hs X Y)
    refine hconst _ hφ (fun w => ContinuousLinearMap.ext fun v => ?_) p p₀
    have h := extDeriv_constOfIsEmpty_apply _ w (hφ.mdifferentiableAt (by simp)) v
    rw [← he, hds] at h
    exact h.symm
  let a : GroupLieAlgebra I G → GroupLieAlgebra I G → ℝ := fun X Y =>
    interiorProduct I I₁ Y (ν₁ X) c Fin.elim0
  have haddl : ∀ X X' Y, a (X + X') Y = a X Y + a X' Y := fun X X' Y => by
    simp only [a, map_add]
    rfl
  have haddr : ∀ X Y Y', a X (Y + Y') = a X Y + a X Y' := fun X Y Y' => by
    simp only [a, interiorProduct_add_left]
    rfl
  have hsmull : ∀ (r : ℝ) X Y, a (r • X) Y = r * a X Y := fun r X Y => by
    simp only [a, map_smul]
    rfl
  have hsmulr : ∀ (r : ℝ) X Y, a X (r • Y) = r * a X Y := fun r X Y => by
    simp only [a, interiorProduct_smul_left]
    rfl
  have hVa : ∀ X Y, V X Y = (a X Y + a Y X) / 2 := fun X Y => rfl
  have hVadd : ∀ X X' Y, V (X + X') Y = V X Y + V X' Y := fun X X' Y => by
    rw [hVa, hVa, hVa, haddl, haddr]
    ring
  have hVsmul : ∀ (r : ℝ) X Y, V (r • X) Y = r * V X Y := fun r X Y => by
    rw [hVa, hVa, hsmull, hsmulr]
    ring
  let T : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra I G) ℝ :=
    { toFun := fun x => V (x 0) (x 1)
      map_update_add' := by
        intro _ x i a b
        fin_cases i
        · simp [hVadd]
        · simp [hVsymm (x 0), hVadd]
      map_update_smul' := by
        intro _ x i r a
        fin_cases i
        · simp [hVsmul]
        · simp [hVsymm (x 0), hVsmul] }
  -- on `M₀`
  let ν : GroupLieAlgebra I G →ₗ[ℝ] ((p : M₀) → TangentSpace I₀ p [⋀^Fin 1]→L[ℝ] ℝ) :=
    { toFun := fun X => pullback I₀ I₁ f (ν₁ X)
      map_add' := fun X Y => by rw [map_add, pullback_add]
      map_smul' := fun r X => by rw [map_smul, pullback_smul]; rfl }
  have hνeq : ∀ (g : G) (X : GroupLieAlgebra I G),
      pullback I₀ I₀ (fun p : M₀ => op g • p) (ν X) = ν (LieGroup.adjoint I G g X) := fun g X => by
    show pullback I₀ I₀ _ (pullback I₀ I₁ f (ν₁ X)) = pullback I₀ I₁ f (ν₁ _)
    rw [← pullback_comp (hf.mdifferentiable (by simp))
        ((contMDiff_translate hact₀ g).mdifferentiable (by simp)),
      show f ∘ (fun x : M₀ => op g • x) = (fun p : M₁ => op g • p) ∘ f from funext fun x => hfg g x,
      pullback_comp ((contMDiff_translate hact₁ g).mdifferentiable (by simp))
        (hf.mdifferentiable (by simp)), hν₁eq]
  have hval : ∀ (X Y : GroupLieAlgebra I G) (p : M₀),
      interiorProduct I I₀ Y (ν X) p Fin.elim0 + interiorProduct I I₀ X (ν Y) p Fin.elim0 =
        2 * V X Y := fun X Y p => by
    refine Eq.trans ?_ (hVconst X Y p)
    show interiorProduct I I₀ Y (pullback I₀ I₁ f (ν₁ X)) p Fin.elim0 +
      interiorProduct I I₀ X (pullback I₀ I₁ f (ν₁ Y)) p Fin.elim0 = _
    rw [interiorProduct_pullback hf hfg hact₀, interiorProduct_pullback hf hfg hact₀,
      pullback_apply, pullback_apply]
    refine congrArg₂ (· + ·) ?_ ?_ <;> exact congrArg _ (Subsingleton.elim _ _)
  have hinvT : ∀ (g : G) (p : M₀) X Y,
      V (LieGroup.adjoint I G g X) (LieGroup.adjoint I G g Y) = V X Y := fun g p X Y => by
    have h1 := hval X Y (op g • p)
    have h2 := hval (LieGroup.adjoint I G g X) (LieGroup.adjoint I G g Y) p
    rw [← hνeq, ← hνeq, ← pullback_interiorProduct_of_eq hact₀ g rfl,
      ← pullback_interiorProduct_of_eq hact₀ g rfl, pullback_apply, pullback_apply] at h2
    have e : ∀ (a : (q : M₀) → TangentSpace I₀ q [⋀^Fin 0]→L[ℝ] ℝ) (v : Fin 0 → E₀),
        (show E₀ [⋀^Fin 0]→L[ℝ] ℝ from a (op g • p)) v =
          (show E₀ [⋀^Fin 0]→L[ℝ] ℝ from a (op g • p)) Fin.elim0 :=
      fun a v => congrArg _ (Subsingleton.elim _ _)
    have h3 := h2.symm.trans ((congrArg₂ (· + ·) (e _ _) (e _ _)).trans h1)
    linarith
  refine ⟨⟨T, ?_⟩, pullback I₀ I₁ f β₁, ν,
    hβ₁.pullback hf, hβ₁inv.pullback hact₁ hf hfg hact₀, ?_, fun X => (hν₁ X).pullback hf, hνeq,
    fun X => ?_, fun X Y p => ?_⟩
  · refine ⟨fun σ x => ?_, fun g x => hinvT g p₀ (x 0) (x 1)⟩
    show V (x (σ 0)) (x (σ 1)) = V (x 0) (x 1)
    by_cases hσ : σ 0 = 0
    · have : σ 1 = 1 := by
        rcases Fin.exists_fin_two.1 ⟨σ 1, rfl⟩ with h | h
        · exact absurd (σ.injective (hσ.trans h.symm)) (by simp)
        · exact h
      rw [hσ, this]
    · have h0 : σ 0 = 1 := by omega
      have h1 : σ 1 = 0 := by
        have := σ.injective.ne (show (1 : Fin 2) ≠ 0 by simp)
        omega
      rw [h0, h1, hVsymm]
  · rw [extDeriv_pullback hβ₁ hf, extDeriv_pullback hβ₂' hf', hdβ₂',
      pullback_comp (hf'.mdifferentiable (by simp)) (hf.mdifferentiable (by simp))]
  · show extDeriv I₀ (pullback I₀ I₁ f (ν₁ X)) = _
    rw [extDeriv_pullback (hν₁ X) hf, hdν₁, interiorProduct_pullback hf hfg hact₀]
    rfl
  · rw [hval]
    rfl

end ChernSimons.Universal

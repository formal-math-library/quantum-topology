import Canon.AlgebraicTopology.KTheory.Global.Clifford
import Canon.Models.FockSpaceReal.HilbertCompletion
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Tactic.Module

open scoped TensorProduct ZeroAtInfty

noncomputable section

namespace CliffordSanity

open ComplexCliffordAlgebra InnerProductSpace

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `[v]² = |v|²·1` in `Cl(V)` (not `-|v|²`, not `0`). -/
theorem ι_mul_self (v : V) : ι V v * ι V v = algebraMap ℝ (ComplexCliffordAlgebra V) (‖v‖ ^ 2) := by
  simp only [ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← map_mul, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes]
  congr 1
  exact real_inner_self_eq_norm_sq v

/-- Test (Remark 6.4.15): `Cl(0) ≅ ℂ`. -/
theorem clZero : Nonempty (ComplexCliffordAlgebra (EuclideanSpace ℝ (Fin 0)) ≃ₐ[ℂ] ℂ) := by
  have hm : ∀ m : EuclideanSpace ℝ (Fin 0), m = 0 := fun m => by ext i; exact i.elim0
  let Q := euclideanForm (EuclideanSpace ℝ (Fin 0))
  let e : CliffordAlgebra Q ≃ₐ[ℝ] ℝ := AlgEquiv.ofAlgHom
    (CliffordAlgebra.lift Q ⟨0, fun m => by rw [hm m]; simp⟩) (Algebra.ofId ℝ _)
    (AlgHom.ext fun x => by simp)
    (CliffordAlgebra.hom_ext (LinearMap.ext fun m => by rw [hm m]; simp))
  exact ⟨(Algebra.TensorProduct.congr AlgEquiv.refl e).trans (Algebra.TensorProduct.rid ℝ ℂ ℂ)⟩

/-- Degenerate case `V = 0`: `ψ : ℂ ⊗ Cl(0, 0) → Cl(0)` is bijective (`ℂ ≅ ℂ`). -/
theorem ofComplexification_bijective_zero :
    Function.Bijective (ofComplexification (EuclideanSpace ℝ (Fin 0))) := by
  have hm : ∀ m : EuclideanSpace ℝ (Fin 0), m = 0 := fun m => by ext i; exact i.elim0
  have key : ∀ Q : QuadraticForm ℝ (EuclideanSpace ℝ (Fin 0)),
      Function.Bijective (Algebra.ofId ℂ (ℂ ⊗[ℝ] CliffordAlgebra Q)) := fun Q => by
    let e : CliffordAlgebra Q ≃ₐ[ℝ] ℝ := AlgEquiv.ofAlgHom
      (CliffordAlgebra.lift Q ⟨0, fun m => by rw [hm m]; simp⟩) (Algebra.ofId ℝ _)
      (AlgHom.ext fun x => by simp)
      (CliffordAlgebra.hom_ext (LinearMap.ext fun m => by rw [hm m]; simp))
    let E : ℂ ⊗[ℝ] CliffordAlgebra Q ≃ₐ[ℂ] ℂ :=
      (Algebra.TensorProduct.congr AlgEquiv.refl e).trans (Algebra.TensorProduct.rid ℝ ℂ ℂ)
    have h : ⇑(Algebra.ofId ℂ (ℂ ⊗[ℝ] CliffordAlgebra Q)) = E.symm := funext fun z => by
      rw [Algebra.ofId_apply, ← AlgEquiv.commutes E.symm z]; rfl
    rw [h]; exact E.symm.bijective
  have hc : (ofComplexification (EuclideanSpace ℝ (Fin 0))).comp (Algebra.ofId ℂ _) =
      Algebra.ofId ℂ _ := Subsingleton.elim _ _
  refine (Function.Bijective.of_comp_iff _ (key _)).1 ?_
  rw [← AlgHom.coe_comp, hc]
  exact key _

/-- The source's involution: `[v]^* = [v]` (not Mathlib's `-[v]`). -/
theorem star_ι (v : V) : star (ι V v) = ι V v := by
  show involution V _ = _
  simp only [ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.includeRight_apply, involution, TensorProduct.map_tmul,
    AlgEquiv.toLinearMap_apply, map_one, CliffordAlgebra.reverse_ι]

/-- The grading: `[v]` is odd. -/
theorem grading_ι (v : V) : grading V (ι V v) = -ι V v := by
  simp only [grading, ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one,
    CliffordAlgebra.involute_ι, TensorProduct.tmul_neg]

/-- Functoriality: `Cl(f)[v] = [f v]`. -/
theorem map_ι {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] (f : V →ₗᵢ[ℝ] V')
    (v : V) : map f (ι V v) = ι V' (f v) := by
  simp [map, ι, CliffordAlgebra.map_apply_ι]
  rfl

/-- `ψ(1 ⊗ v) = i·[v]`. -/
theorem ofComplexification_one_tmul (v : V) :
    ofComplexification V (1 ⊗ₜ CliffordAlgebra.ι _ v) = Complex.I • ι V v := by
  refine (Algebra.TensorProduct.lift_tmul ..).trans ?_
  rw [map_one, one_mul, CliffordAlgebra.lift_ι_apply, LinearMap.smul_apply]

/-- `ψ(i ⊗ v) = -[v]`: the sign twist. -/
theorem ofComplexification_I_tmul (v : V) :
    ofComplexification V (Complex.I ⊗ₜ CliffordAlgebra.ι _ v) = -ι V v := by
  refine (Algebra.TensorProduct.lift_tmul ..).trans ?_
  rw [Algebra.ofId_apply, CliffordAlgebra.lift_ι_apply, LinearMap.smul_apply, ← Algebra.smul_def,
    smul_smul,
    Complex.I_mul_I, neg_one_smul]

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- `(g·f)(g v) = g·f(v)`: the conjugation action translates the argument by `g⁻¹`. -/
theorem conjC0_apply {G : Type} [Group G] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (g : G)
    (f : C₀(V, ComplexCliffordAlgebra V)) (v : V) :
    conjC0 ρ g f (ρ g v) = map (ρ g).toLinearIsometry (f v) := by
  show map _ (f ((ρ g).symm (ρ g v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- `g = 1` acts trivially on `C₀(V, Cl(V))`. -/
theorem conjC0_one {G : Type} [Group G] (ρ : G →* (V ≃ₗᵢ[ℝ] V))
    (f : C₀(V, ComplexCliffordAlgebra V)) : conjC0 ρ 1 f = f := by
  have hm : ∀ x, map (ρ 1).toLinearIsometry x = x := fun x => by
    have h : map (ρ 1).toLinearIsometry = AlgHom.id ℂ (ComplexCliffordAlgebra V) := by
      apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
      refine CliffordAlgebra.hom_ext (LinearMap.ext fun v => ?_)
      have := map_ι V (ρ 1).toLinearIsometry v
      have h1 : (ρ 1).toLinearIsometry v = v := by simp
      rw [h1] at this
      simpa [ι] using this
    rw [h, AlgHom.id_apply]
  refine ZeroAtInftyContinuousMap.ext fun v => ?_
  show map (ρ 1).toLinearIsometry (f ((ρ 1).symm v)) = f v
  rw [hm, map_one]
  rfl

/-- `g` acts by multiplicative maps: `g·(f f') = (g·f)(g·f')`. -/
theorem conjC0_mul {G : Type} [Group G] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (g : G)
    (f f' : C₀(V, ComplexCliffordAlgebra V)) :
    conjC0 ρ g (f * f') = conjC0 ρ g f * conjC0 ρ g f' := by
  refine ZeroAtInftyContinuousMap.ext fun v => ?_
  show map _ ((f * f') _) = map _ (f _) * map _ (f' _)
  rw [ZeroAtInftyContinuousMap.mul_apply, map_mul]

/-- On odd `f`, `fc(v)(f) = (f(|v|)/|v|)·[v]`. -/
theorem functionalCalculus_odd (v : V) (f : C₀(ℝ, ℂ)) (hf : ∀ t, f (-t) = -f t) :
    functionalCalculus V v f = (f ‖v‖ / ‖v‖) • ι V v := by
  show ((f ‖v‖ + f (-‖v‖)) / 2) • 1 + ((f ‖v‖ - f (-‖v‖)) / 2) • ι V (‖v‖⁻¹ • v) = _
  rw [hf, add_neg_cancel, zero_div, zero_smul, zero_add, map_smul, ← algebraMap_smul ℂ ‖v‖⁻¹,
    smul_smul]
  congr 1
  simp only [Complex.coe_algebraMap, Complex.ofReal_inv]
  ring

/-- On even `f`, `fc(v)(f) = f(|v|)·1`. -/
theorem functionalCalculus_even (v : V) (f : C₀(ℝ, ℂ)) (hf : ∀ t, f (-t) = f t) :
    functionalCalculus V v f = f ‖v‖ • 1 := by
  show ((f ‖v‖ + f (-‖v‖)) / 2) • 1 + ((f ‖v‖ - f (-‖v‖)) / 2) • ι V (‖v‖⁻¹ • v) = _
  rw [hf, sub_self, zero_div, zero_smul, add_zero]
  congr 1; ring

/-- `fc(v)` is multiplicative. -/
theorem functionalCalculus_mul (v : V) (f g : C₀(ℝ, ℂ)) :
    functionalCalculus V v (f * g) = functionalCalculus V v f * functionalCalculus V v g :=
  map_mul _ f g

/-- `fc(v)` is graded: it intertwines `f ↦ f(-·)` on `s` with the grading of `Cl(V)`. -/
theorem functionalCalculus_grading (v : V) (f : C₀(ℝ, ℂ)) :
    grading V (functionalCalculus V v f) =
      functionalCalculus V v (ZeroAtInftyContinuousMap.negGrading f) := by
  show grading V (((f ‖v‖ + f (-‖v‖)) / 2) • 1 + ((f ‖v‖ - f (-‖v‖)) / 2) • ι V (‖v‖⁻¹ • v)) =
    ((f (-‖v‖) + f (- -‖v‖)) / 2) • 1 + ((f (-‖v‖) - f (- -‖v‖)) / 2) • ι V (‖v‖⁻¹ • v)
  rw [neg_neg, map_add, map_smul, map_smul, map_one, grading_ι]
  match_scalars <;> ring

/-- `β_V(f)(0) = f(0)·1`. -/
theorem bottMap_zero (f : C₀(ℝ, ℂ)) : bottMap V f 0 = f 0 • 1 := by
  show ((f ‖(0 : V)‖ + f (-‖(0 : V)‖)) / 2) • 1 +
    ((f ‖(0 : V)‖ - f (-‖(0 : V)‖)) / 2) • ι V (‖(0 : V)‖⁻¹ • (0 : V)) = _
  rw [norm_zero, neg_zero, smul_zero, LinearMap.map_zero (ι V), smul_zero, add_zero]
  congr 1; ring

/-- On odd `f`, `β_V(f)(v) = (f(|v|)/|v|)·[v]`. -/
theorem bottMap_odd (f : C₀(ℝ, ℂ)) (hf : ∀ t, f (-t) = -f t) (v : V) :
    bottMap V f v = (f ‖v‖ / ‖v‖) • ι V v :=
  functionalCalculus_odd V v f hf

/-- `β_V` takes values in the `O(V)`-fixed points: `g·β_V(f)(v) = β_V(f)(g v)`. -/
theorem bottMap_equivariant (g : V ≃ₗᵢ[ℝ] V) (f : C₀(ℝ, ℂ)) (v : V) :
    map g.toLinearIsometry (bottMap V f v) = bottMap V f (g v) := by
  show map g.toLinearIsometry (((f ‖v‖ + f (-‖v‖)) / 2) • 1 +
    ((f ‖v‖ - f (-‖v‖)) / 2) • ι V (‖v‖⁻¹ • v)) =
    ((f ‖g v‖ + f (-‖g v‖)) / 2) • 1 + ((f ‖g v‖ - f (-‖g v‖)) / 2) • ι V (‖g v‖⁻¹ • g v)
  rw [map_add, map_smul, map_smul, map_one, map_ι, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.map_smul, LinearIsometryEquiv.norm_map]

end FiniteDimensional

variable (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- `δ_w(1) = w` (so `δ_w = d_w - d_w^*`, not `d_w^* - d_w`). -/
theorem oddOperator_one (w : W) : ExteriorAlgebra.oddOperator w 1 = ExteriorAlgebra.ι ℂ w := by
  simp [ExteriorAlgebra.oddOperator, ExteriorAlgebra.wedgeLeft, ExteriorAlgebra.wedgeLeftAdjoint,
    CliffordAlgebra.contractLeft_one]

/-- `d_w^*(w') = ⟨w, w'⟩`. -/
theorem wedgeLeftAdjoint_ι (w w' : W) :
    ExteriorAlgebra.wedgeLeftAdjoint w (ExteriorAlgebra.ι ℂ w') =
      algebraMap ℂ _ (inner ℂ w w') := by
  simp [ExteriorAlgebra.wedgeLeftAdjoint, CliffordAlgebra.contractLeft_ι]

/-- `δ_W(1 ⊗ w) = δ_w`. -/
theorem cliffordAction_ι (w : W) :
    ExteriorAlgebra.cliffordAction W (1 ⊗ₜ CliffordAlgebra.ι _ w) =
      ExteriorAlgebra.oddOperator w := by
  refine (Algebra.TensorProduct.lift_tmul ..).trans ?_
  rw [map_one, one_mul, CliffordAlgebra.lift_ι_apply]
  rfl

/-- Degenerate case: scalars act as scalars, `δ_W(z ⊗ 1) = z`. -/
theorem cliffordAction_tmul_one (z : ℂ) :
    ExteriorAlgebra.cliffordAction W (z ⊗ₜ 1) = algebraMap ℂ _ z := by
  refine (Algebra.TensorProduct.lift_tmul ..).trans ?_
  rw [map_one, mul_one]
  rfl

/-- `δ_W(1 ⊗ w) = δ_w` is odd: it maps `Λ^ev(W)` into `Λ^odd(W)`. -/
theorem cliffordAction_ι_mem_evenOdd (w : W) (x : ExteriorAlgebra ℂ W)
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0) :
    ExteriorAlgebra.cliffordAction W (1 ⊗ₜ CliffordAlgebra.ι _ w) x ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1 := by
  have hm : ∀ {i j k : ZMod 2}, i + j = k → ∀ {a b : ExteriorAlgebra ℂ W},
      a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i →
      b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) j →
      a * b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) k :=
    fun hk _ _ ha hb => hk ▸ SetLike.mul_mem_graded ha hb
  have hι := CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm ℂ W)
  have hd : ∀ y (hy : y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0),
      CliffordAlgebra.contractLeft (Q := 0) (innerₛₗ ℂ w) y ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1 := by
    intro y hy
    induction y, hy using CliffordAlgebra.evenOdd_induction with
    | range_ι_pow v h =>
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (by simpa using h)
      rw [CliffordAlgebra.contractLeft_algebraMap]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | ι_mul_ι_mul m₁ m₂ x hx ih =>
      rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (hm (by decide) (hι m₂) hx)) ?_
      refine hm (by decide) (hι m₁) (Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) ?_)
      exact hm (by decide) (hι m₂) ih
  rw [cliffordAction_ι]
  exact Submodule.sub_mem _ (hm (by decide) (hι w) hx) (hd x hx)

/-- The trivial `Spin^c`-structure. -/
def trivialSpinc (G : Type) [Group G] [TopologicalSpace G] : SpincRepresentation W G where
  orth := 1
  continuous_orth := continuous_snd
  lift := 1
  lift_mem _ := ⟨1, by simp, 1, one_mem _, by simp [Algebra.TensorProduct.one_def]⟩
  lift_conj _ _ := by simp
  continuous_lift := by
    let _ : TopologicalSpace (ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm W)) := moduleTopology ℝ _
    exact continuous_const

/-- Every group has a `Spin^c`-representation on every `W` (the trivial one). -/
theorem spinc_nonempty (G : Type) [Group G] [TopologicalSpace G] :
    Nonempty (SpincRepresentation W G) := ⟨trivialSpinc W G⟩

/-- The circle has a `Spin^c`-representation on `ℂ` whose lift is the scalar `g ⊗ 1` (a genuine
`U(1)` factor, not in `1 ⊗ Spin(uℂ)`; fails for a lift into `Spin(uℂ)` alone). -/
theorem spinc_scalar : ∃ R : SpincRepresentation ℂ Circle, ∀ g : Circle,
    (R.lift g : ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm ℂ)) = (g : ℂ) ⊗ₜ 1 :=
  ⟨{ orth := 1
     continuous_orth := continuous_snd
     lift := (Units.map (Algebra.TensorProduct.includeLeft :
       ℂ →ₐ[ℝ] ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm ℂ)).toMonoidHom).comp Circle.toUnits
     lift_mem := fun g => ⟨g, Circle.norm_coe g, 1, one_mem _, rfl⟩
     lift_conj := fun g w => by
       show ((g : ℂ) ⊗ₜ[ℝ] (1 : CliffordAlgebra (-realNormSqForm ℂ))) *
         (1 ⊗ₜ[ℝ] CliffordAlgebra.ι (-realNormSqForm ℂ) w) *
         ((((Circle.toUnits g)⁻¹ : ℂˣ) : ℂ) ⊗ₜ[ℝ] (1 : CliffordAlgebra (-realNormSqForm ℂ))) =
         1 ⊗ₜ[ℝ] CliffordAlgebra.ι (-realNormSqForm ℂ) w
       rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
         mul_one, mul_one]
       congr 1
       exact (Circle.toUnits g).mul_inv
     continuous_lift := by
       let _ : TopologicalSpace (ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm ℂ)) :=
         moduleTopology ℝ _
       have _ : IsModuleTopology ℝ (ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm ℂ)) := ⟨rfl⟩
       have _ : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional
       have _ : ContinuousAdd (ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm ℂ)) :=
         IsModuleTopology.toContinuousAdd ℝ _
       exact (IsModuleTopology.continuous_of_linearMap (R := ℝ)
         (Algebra.TensorProduct.includeLeft :
           ℂ →ₐ[ℝ] ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm ℂ)).toLinearMap).comp
         continuous_subtype_val }, fun _ => rfl⟩

namespace RotationSpinc

/-- The real Clifford algebra `Cl(uℂ, -|w|²)`. -/
abbrev Cl : Type := CliffordAlgebra (-realNormSqForm ℂ)

/-- Its complexification `ℂ ⊗_ℝ Cl(uℂ)`. -/
abbrev ClC : Type := ℂ ⊗[ℝ] Cl

/-- `e₁ = [1]`. -/
def e₁ : Cl := CliffordAlgebra.ι _ (1 : ℂ)

/-- `e₂ = [i]`. -/
def e₂ : Cl := CliffordAlgebra.ι _ Complex.I

theorem realNormSqForm_apply (w : ℂ) : realNormSqForm ℂ w = w.re ^ 2 + w.im ^ 2 := by
  simp only [realNormSqForm, LinearMap.BilinMap.toQuadraticMap_apply]
  simp [sq]
  rw [← sq, Complex.sq_norm, Complex.normSq_apply]

theorem ι_sq (w : ℂ) : CliffordAlgebra.ι (-realNormSqForm ℂ) w * CliffordAlgebra.ι _ w =
    algebraMap ℝ Cl (-(w.re ^ 2 + w.im ^ 2)) := by
  rw [CliffordAlgebra.ι_sq_scalar, ← realNormSqForm_apply]; rfl

theorem e₁_sq : e₁ * e₁ = -1 := by rw [e₁, ι_sq]; simp

theorem e₂_sq : e₂ * e₂ = -1 := by rw [e₂, ι_sq]; simp

theorem e₁_e₂ : e₂ * e₁ = -(e₁ * e₂) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := -realNormSqForm ℂ) 1 Complex.I
  have hp : QuadraticMap.polar (⇑(-realNormSqForm ℂ)) 1 Complex.I = 0 := by
    simp [QuadraticMap.polar, realNormSqForm_apply]
  rw [hp, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem ι_eq (w : ℂ) : CliffordAlgebra.ι (-realNormSqForm ℂ) w = w.re • e₁ + w.im • e₂ := by
  conv_lhs => rw [← Complex.re_add_im w]
  have : (w.re : ℂ) + w.im * Complex.I = w.re • (1 : ℂ) + w.im • Complex.I := by
    simp [Complex.real_smul]
  rw [this, map_add, map_smul, map_smul, e₁, e₂]

theorem ι_mul_self_of_norm {m : ℂ} (hm : m.re ^ 2 + m.im ^ 2 = 1) :
    CliffordAlgebra.ι (-realNormSqForm ℂ) m * CliffordAlgebra.ι _ m = -1 := by
  rw [ι_sq, hm]; simp

/-- `[m]` is invertible for `|m| = 1`, with inverse `-[m]`. -/
def unitι (m : ℂ) (hm : m.re ^ 2 + m.im ^ 2 = 1) : Clˣ where
  val := CliffordAlgebra.ι _ m
  inv := -CliffordAlgebra.ι _ m
  val_inv := by rw [mul_neg, ι_mul_self_of_norm hm, neg_neg]
  inv_val := by rw [neg_mul, ι_mul_self_of_norm hm, neg_neg]

/-- A product `[m₁][m₂]` of unit vectors lies in `Spin(uℂ)`. -/
theorem ι_mul_ι_mem_spinGroup {m₁ m₂ : ℂ} (h₁ : m₁.re ^ 2 + m₁.im ^ 2 = 1)
    (h₂ : m₂.re ^ 2 + m₂.im ^ 2 = 1) :
    CliffordAlgebra.ι (-realNormSqForm ℂ) m₁ * CliffordAlgebra.ι _ m₂ ∈
      spinGroup (-realNormSqForm ℂ) := by
  have s₁ := ι_mul_self_of_norm h₁
  have s₂ := ι_mul_self_of_norm h₂
  refine spinGroup.mem_iff.2 ⟨pinGroup.mem_iff.2 ⟨⟨unitι m₁ h₁ * unitι m₂ h₂,
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨m₁, rfl⟩) (Subgroup.subset_closure ⟨m₂, rfl⟩),
    rfl⟩, ?_⟩, ?_⟩
  · refine Unitary.mem_iff.2 ⟨?_, ?_⟩
    · rw [star_mul, CliffordAlgebra.star_ι, CliffordAlgebra.star_ι, neg_mul_neg, mul_assoc,
        ← mul_assoc (CliffordAlgebra.ι _ m₁), s₁, neg_one_mul, mul_neg, s₂, neg_neg]
    · rw [star_mul, CliffordAlgebra.star_ι, CliffordAlgebra.star_ι, neg_mul_neg, mul_assoc,
        ← mul_assoc (CliffordAlgebra.ι _ m₂), s₂, neg_one_mul, mul_neg, s₁, neg_neg]
  · show _ ∈ Subalgebra.toSubmodule (CliffordAlgebra.even (-realNormSqForm ℂ))
    rw [CliffordAlgebra.even_toSubmodule]
    exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _

/-- `includeRight : Cl → ℂ ⊗ Cl`. -/
abbrev inc : Cl →ₐ[ℝ] ClC := Algebra.TensorProduct.includeRight

/-- `E₁ = 1 ⊗ e₁`. -/
def E₁ : ClC := inc e₁

/-- `E₂ = 1 ⊗ e₂`. -/
def E₂ : ClC := inc e₂

/-- `K = i ⊗ e₁e₂`, an involution. -/
def K : ClC := Complex.I • (E₁ * E₂)

theorem E₁_sq : E₁ * E₁ = (-1 : ℂ) • (1 : ClC) := by
  rw [E₁, ← map_mul, e₁_sq, map_neg, map_one]; exact (neg_one_smul ℂ _).symm

theorem E₂_sq : E₂ * E₂ = (-1 : ℂ) • (1 : ClC) := by
  rw [E₂, ← map_mul, e₂_sq, map_neg, map_one]; exact (neg_one_smul ℂ _).symm

theorem E₂_E₁ : E₂ * E₁ = (-1 : ℂ) • (E₁ * E₂) := by
  rw [E₁, E₂, ← map_mul, e₁_e₂, map_neg, map_mul]; exact (neg_one_smul ℂ _).symm

theorem E₁_E₁' (x : ClC) : E₁ * (E₁ * x) = (-1 : ℂ) • x := by
  rw [← mul_assoc, E₁_sq, smul_mul_assoc, one_mul]

theorem E₂_E₂' (x : ClC) : E₂ * (E₂ * x) = (-1 : ℂ) • x := by
  rw [← mul_assoc, E₂_sq, smul_mul_assoc, one_mul]

theorem E₂_E₁' (x : ClC) : E₂ * (E₁ * x) = (-1 : ℂ) • (E₁ * (E₂ * x)) := by
  rw [← mul_assoc, E₂_E₁, smul_mul_assoc, mul_assoc]

theorem inc_ι (w : ℂ) : inc (CliffordAlgebra.ι _ w) = (w.re : ℂ) • E₁ + (w.im : ℂ) • E₂ := by
  rw [ι_eq, map_add, map_smul, map_smul, E₁, E₂, Complex.coe_smul, Complex.coe_smul]
  rfl

/-- `L(z) = (1+z)/2 + (1-z)/2·K = P₊ + z P₋`. -/
def L (z : ℂ) : ClC := ((1 + z) / 2) • 1 + ((1 - z) / 2) • K

theorem tmul_eq (s : ℂ) (x : Cl) : s ⊗ₜ[ℝ] x = s • inc x := by
  rw [inc, Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one]

theorem K_mul_K : K * K = 1 := by
  simp only [K, smul_mul_assoc, mul_assoc, E₂_E₁', E₂_sq, E₁_sq, mul_smul_comm, smul_smul,
    mul_one]
  norm_num

theorem L_mul (z w : ℂ) : L z * L w = L (z * w) := by
  simp only [L, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, K_mul_K]
  match_scalars <;> ring

theorem L_one : L 1 = 1 := by simp [L]

/-- The lift `𝕋 → ℂ ⊗ Cl(uℂ)`, `z ↦ L(z)`. -/
def liftHom : Circle →* ClC where
  toFun z := L z
  map_one' := by rw [Circle.coe_one, L_one]
  map_mul' z w := by rw [Circle.coe_mul, L_mul]

end RotationSpinc

open RotationSpinc in
/-- Test (Construction 6.3.46): the tautological `U(1)`-representation, the circle rotating `ℂ`,
is a `Spin^c`-representation, with lift `z ↦ P₊ + z·P₋ = s ⊗ (Re s + Im s·e₁e₂)` (`s² = z`); its
lift does not factor through `1 ⊗ Spin(uℂ)` (at `z = -1` it is `i ⊗ e₁e₂`). -/
theorem spinc_rotation : ∃ R : SpincRepresentation ℂ Circle,
    (∀ g w, R.orth g w = (g : ℂ) * w) ∧
    ¬ ∀ g, ∃ x ∈ spinGroup (-realNormSqForm ℂ),
      (R.lift g : ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm ℂ)) = 1 ⊗ₜ x := by
  refine ⟨{ orth := rotation
            continuous_orth := by
              simp only [rotation_apply]
              exact (continuous_subtype_val.comp continuous_fst).mul continuous_snd
            lift := liftHom.toHomUnits
            lift_mem := fun g => by
              obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (g : ℂ) two_pos
              have hn : s.re ^ 2 + s.im ^ 2 = 1 := by
                have h := congrArg Complex.normSq hs
                rw [map_pow, Circle.normSq_coe, Complex.normSq_apply] at h
                nlinarith [Complex.normSq_nonneg s, Complex.normSq_apply s,
                  sq_nonneg (s.re * s.re + s.im * s.im - 1),
                  sq_nonneg (s.re * s.re + s.im * s.im + 1)]
              refine ⟨s, ?_, e₁ * CliffordAlgebra.ι _ ((-s.re : ℂ) + s.im * Complex.I),
                ι_mul_ι_mem_spinGroup (by simp) (by simpa using hn), ?_⟩
              · have h2 : ‖s‖ ^ 2 = 1 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
                exact (pow_eq_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).1 h2
              · have hm : e₁ * CliffordAlgebra.ι (-realNormSqForm ℂ)
                    ((-s.re : ℂ) + s.im * Complex.I) = s.re • (1 : Cl) + s.im • (e₁ * e₂) := by
                  rw [ι_eq, mul_add, mul_smul_comm, mul_smul_comm, e₁_sq]; simp
                show L g = _
                rw [hm, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
                  tmul_eq, tmul_eq, map_one, map_mul, ← E₁, ← E₂, L, K]
                match_scalars <;> rw [← hs] <;> apply Complex.ext <;> simp [pow_two] <;>
                  nlinarith
            lift_conj := fun g w => by
              rw [← map_inv, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits]
              change L g * inc (CliffordAlgebra.ι _ w) * L ((g⁻¹ : Circle) : ℂ) =
                inc (CliffordAlgebra.ι _ (rotation g w))
              rw [rotation_apply, Circle.coe_inv_eq_conj, inc_ι, inc_ι]
              simp only [L, K, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
                mul_assoc, E₂_E₁', E₁_E₁', E₂_sq, E₂_E₁, smul_smul, smul_add]
              match_scalars
              all_goals
                apply Complex.ext <;> simp <;> ring_nf
            continuous_lift := by
              let _ : TopologicalSpace ClC := moduleTopology ℝ ClC
              have : IsModuleTopology ℝ ClC := ⟨rfl⟩
              have := IsModuleTopology.toContinuousAdd ℝ ClC
              have := IsModuleTopology.toContinuousSMul ℝ ClC
              have h : (fun g : Circle => (liftHom.toHomUnits g : ClC)) = fun g : Circle =>
                  ((1 : ℝ) / 2) • ((1 : ClC) + K) + (g : ℂ).re • (((1 : ℝ) / 2) • ((1 : ClC) - K)) +
                    (g : ℂ).im • (((1 : ℝ) / 2) • (Complex.I • ((1 : ClC) - K))) := by
                funext g
                show L g = _
                simp only [L]
                match_scalars <;> apply Complex.ext <;> simp <;> ring
              rw [h]
              have hre : Continuous fun g : Circle => (g : ℂ).re :=
                Complex.continuous_re.comp continuous_subtype_val
              have him : Continuous fun g : Circle => (g : ℂ).im :=
                Complex.continuous_im.comp continuous_subtype_val
              exact (continuous_const.add (hre.smul continuous_const)).add
                (him.smul continuous_const) },
    fun g w => rotation_apply g w, fun h => ?_⟩
  obtain ⟨x, hx, hKx⟩ := h (Circle.exp Real.pi)
  have hpi : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
    rw [Circle.coe_exp]; exact Complex.exp_pi_mul_I
  have hK : L (-1) = Complex.I ⊗ₜ (e₁ * e₂) := by
    rw [L, K, E₁, E₂, ← map_mul, tmul_eq]; norm_num
  change L _ = _ at hKx
  rw [hpi, hK] at hKx
  let φ : ClC →ₗ[ℝ] Cl :=
    (TensorProduct.lid ℝ Cl).toLinearMap ∘ₗ TensorProduct.map Complex.reCLM.toLinearMap LinearMap.id
  have h0 := congrArg φ hKx
  simp only [φ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, ContinuousLinearMap.coe_coe, Complex.reCLM_apply, Complex.I_re,
    Complex.one_re, LinearMap.id_apply, zero_smul, one_smul] at h0
  have h1 := spinGroup.star_mul_self_of_mem hx
  rw [← h0, star_zero, zero_mul] at h1
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  exact zero_ne_one h1

/-- `ℂ ⊗ ℂ = ℂ` is a spatial tensor product. -/
theorem isSpatialTensorProduct_complex :
    CStarAlgebra.IsSpatialTensorProduct ℂ ℂ ℂ (LinearMap.mul ℂ ℂ) := by
  have hl : TensorProduct.lift (LinearMap.mul ℂ ℂ) = (TensorProduct.lid ℂ ℂ).toLinearMap :=
    TensorProduct.ext' fun a b => by simp
  refine ⟨fun a a' b b' => by simp only [LinearMap.mul_apply']; ring,
    fun a b => by simp only [LinearMap.mul_apply', star_mul'],
    by rw [hl]; exact (TensorProduct.lid ℂ ℂ).injective,
    ?_, ?_⟩
  · rw [show Submodule.span ℂ (Set.range fun p : ℂ × ℂ => LinearMap.mul ℂ ℂ p.1 p.2) = ⊤ from
      eq_top_iff.2 fun z _ => Submodule.subset_span ⟨(z, 1), mul_one z⟩, Submodule.top_coe]
    exact dense_univ
  · intro D' _ ι' hmul hstar hinj x
    set p := ι' 1 1
    have hι : ∀ a b, ι' a b = (a * b) • p := fun a b => by
      rw [show ι' a b = ι' (a • 1) (b • 1) by simp, LinearMap.map_smul₂, map_smul, smul_smul]
    have hx : TensorProduct.lift ι' x = TensorProduct.lift (LinearMap.mul ℂ ℂ) x • p := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hι]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul]
    have hp : p ≠ 0 := fun h0 => by
      have : TensorProduct.lift ι' ((1 : ℂ) ⊗ₜ (1 : ℂ)) = 0 := by simp [p] at h0 ⊢; exact h0
      have h1 := hinj (this.trans (map_zero _).symm)
      have h2 := congrArg (TensorProduct.lid ℂ ℂ) h1
      simp at h2
    have hpp : star p * p = p := by rw [← hstar, ← hmul, star_one, mul_one]
    have hn : ‖p‖ = 1 := by
      have h := CStarRing.norm_star_mul_self (x := p)
      rw [hpp] at h
      have hp0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
      field_simp at h
      linarith [h]
    rw [hx, norm_smul, hn, mul_one]

/-- A rescaled multiplication `2·ab` is not a spatial tensor product (it is not multiplicative). -/
theorem not_isSpatialTensorProduct_two_mul :
    ¬ CStarAlgebra.IsSpatialTensorProduct ℂ ℂ ℂ (2 • LinearMap.mul ℂ ℂ) := by
  intro h
  have := h.map_mul 1 1 1 1
  norm_num at this

open ZeroAtInftyContinuousMap in
/-- Consequence of the comultiplication laws: `Δ(u₊²) = u₊² ⊗ u₊²`. -/
theorem comultiplication_uPlus_sq {D : Type} [NonUnitalCStarAlgebra D]
    {δ : CStarAlgebra.Grading D} {ι : C₀(ℝ, ℂ) ⊗[ℂ] C₀(ℝ, ℂ) →ₗ[ℂ] D}
    (Δ : SchwartzComultiplication D δ ι) (u : C₀(ℝ, ℂ)) (hu : ∀ t, u t = Real.exp (-t ^ 2)) :
    Δ.toStarHom (u * u) = ι ((u * u) ⊗ₜ (u * u)) := by
  have he : u ∈ negGrading.even := by
    show negGrading u = u
    ext t
    show u (-t) = u t
    rw [hu, hu, neg_sq]
  rw [map_mul, Δ.map_uPlus u hu, Δ.isGradedTensorProduct.mul_tmul_of_even _ _ _ _ (Or.inl he)]

open ZeroAtInftyContinuousMap in
/-- Consequence of the comultiplication laws: `Δ(u₋u₊) = u₋u₊ ⊗ u₊² + u₊² ⊗ u₋u₊`. -/
theorem comultiplication_uMinus_uPlus {D : Type} [NonUnitalCStarAlgebra D]
    {δ : CStarAlgebra.Grading D} {ι : C₀(ℝ, ℂ) ⊗[ℂ] C₀(ℝ, ℂ) →ₗ[ℂ] D}
    (Δ : SchwartzComultiplication D δ ι) (u u' : C₀(ℝ, ℂ))
    (hu : ∀ t, u t = Real.exp (-t ^ 2)) (hu' : ∀ t, u' t = t * Real.exp (-t ^ 2)) :
    Δ.toStarHom (u' * u) = ι ((u' * u) ⊗ₜ (u * u)) + ι ((u * u) ⊗ₜ (u' * u)) := by
  have he : u ∈ negGrading.even := by
    show negGrading u = u
    ext t
    show u (-t) = u t
    rw [hu, hu, neg_sq]
  rw [map_mul, Δ.map_uMinus u u' hu hu', Δ.map_uPlus u hu, add_mul,
    Δ.isGradedTensorProduct.mul_tmul_of_even _ _ _ _ (Or.inl he),
    Δ.isGradedTensorProduct.mul_tmul_of_even _ _ _ _ (Or.inl he)]

/-- Injectivity of `ι` makes `Δ` non-zero: `Δ(u₊) = ι(u₊ ⊗ u₊) ≠ 0` (excludes `ι = 0`, `Δ = 0`). -/
theorem comultiplication_ne_zero {D : Type} [NonUnitalCStarAlgebra D]
    {δ : CStarAlgebra.Grading D} {ι : C₀(ℝ, ℂ) ⊗[ℂ] C₀(ℝ, ℂ) →ₗ[ℂ] D}
    (Δ : ZeroAtInftyContinuousMap.SchwartzComultiplication D δ ι) (u : C₀(ℝ, ℂ))
    (hu : ∀ t, u t = Real.exp (-t ^ 2)) : Δ.toStarHom u ≠ 0 := by
  intro h
  rw [Δ.map_uPlus u hu] at h
  have h0 : u ⊗ₜ[ℂ] u = 0 := Δ.isGradedTensorProduct.injective (h.trans (map_zero ι).symm)
  let φ : C₀(ℝ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => f 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h1 := congrArg (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ φ φ)) h0
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', map_zero,
    φ, LinearMap.coe_mk, AddHom.coe_mk, hu, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Real.exp_zero, Complex.ofReal_one, mul_one] at h1
  exact one_ne_zero h1

/-- `K(H)` is norm closed. -/
theorem isClosed_compactStarSubalgebra (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    IsClosed (ContinuousLinearMap.compactStarSubalgebra H : Set (H →L[ℂ] H)) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _

/-- `K(H)` consists of compact operators: it lies in Mathlib's `compactOperator` submodule. -/
theorem compactStarSubalgebra_subset (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    (ContinuousLinearMap.compactStarSubalgebra H : Set (H →L[ℂ] H)) ⊆
      compactOperator (RingHom.id ℂ) H H := by
  let S : NonUnitalSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := {T | IsCompactOperator T}
      add_mem' := IsCompactOperator.add
      zero_mem' := isCompactOperator_zero
      mul_mem' := fun {a} {b} ha _ => ha.comp_clm b
      smul_mem' := fun c _ hT => hT.smul c }
  have hs : ∀ p : H × H, IsCompactOperator ((innerSL ℂ p.1).smulRight p.2) := fun p =>
    (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℂ p.2)).comp_clm (innerSL ℂ p.1)
  have hgen : ∀ x ∈ (Set.range fun p : H × H => (innerSL ℂ p.1).smulRight p.2) ∪
      star (Set.range fun p : H × H => (innerSL ℂ p.1).smulRight p.2), x ∈ S := by
    rintro x (⟨p, rfl⟩ | ⟨p, hp⟩)
    · exact hs p
    · have hx : x = (innerSL ℂ p.2).smulRight p.1 := by
        rw [← star_star x, ← hp]
        exact InnerProductSpace.adjoint_rankOne p.2 p.1
      rw [hx]; exact hs (p.2, p.1)
  have hle : (NonUnitalStarAlgebra.adjoin ℂ
      (Set.range fun p : H × H => (innerSL ℂ p.1).smulRight p.2) : Set (H →L[ℂ] H)) ⊆
      {T | IsCompactOperator T} := by
    rw [← NonUnitalStarSubalgebra.coe_toNonUnitalSubalgebra,
      NonUnitalStarAlgebra.adjoin_toNonUnitalSubalgebra]
    exact NonUnitalAlgebra.adjoin_le (S := S) hgen
  rw [ContinuousLinearMap.compactStarSubalgebra]
  exact closure_minimal hle isClosed_setOfPred_isCompactOperator

/-- Degenerate case: `id ∈ K(ℂ)` (it is the rank-one `|1⟩⟨1|`), so `K(H) ≠ 0`. -/
theorem id_mem_compactOperators_complex :
    ContinuousLinearMap.id ℂ ℂ ∈ ContinuousLinearMap.compactStarSubalgebra ℂ := by
  have h : ContinuousLinearMap.id ℂ ℂ = (innerSL ℂ (1 : ℂ)).smulRight (1 : ℂ) := by
    ext; simp
  have key : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (a b : H), (innerSL ℂ a).smulRight b ∈ ContinuousLinearMap.compactStarSubalgebra H :=
    fun H _ _ _ a b => NonUnitalStarSubalgebra.le_topologicalClosure _
      (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨(a, b), rfl⟩)
  rw [h]
  exact key ℂ 1 1

/-- Conjugation moves rank-one operators: `u |b⟩⟨a| u⁻¹ = |u b⟩⟨u a|`. -/
theorem conjStarAlgEquiv_rankOne {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : H ≃ₗᵢ[ℂ] H) (a b : H) :
    u.conjStarAlgEquiv ((innerSL ℂ a).smulRight b) = (innerSL ℂ (u a)).smulRight (u b) := by
  ext x
  simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.inner_map_eq_flip]

/-- The vacuum `1 ∈ Sym(V_ℂ)` is a unit vector of `H V`. -/
theorem hilbertCompletion_vacuum (H : SymmetricAlgebra.HilbertCompletion V) :
    inner ℂ (H.emb 1) (H.emb 1) = 1 := by
  simpa using H.inner_pow 0 0 0 0

/-- `H V` restricts to the inner product of `V` on `V ⊂ Sym¹(V_ℂ)`. -/
theorem hilbertCompletion_inner_one (H : SymmetricAlgebra.HilbertCompletion V) (v w : V) :
    inner ℂ (H.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ v)))
      (H.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ w))) = (inner ℝ v w : ℂ) := by
  simpa using H.inner_pow v w 1 1

/-- Different symmetric degrees are orthogonal in `H V`. -/
theorem hilbertCompletion_orthogonal (H : SymmetricAlgebra.HilbertCompletion V) (v : V) :
    inner ℂ (H.emb 1) (H.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ v))) = 0 := by
  simpa using H.inner_pow 0 v 0 1

/-- A completion exists for the line. -/
theorem nonempty_hilbertCompletion_line : Nonempty (SymmetricAlgebra.HilbertCompletion ℝ) :=
  ⟨FockSpaceReal.fockReal⟩

/-- A completion exists for the plane. -/
theorem nonempty_hilbertCompletion_plane :
    Nonempty (SymmetricAlgebra.HilbertCompletion (EuclideanSpace ℝ (Fin 2))) :=
  ⟨FockSpaceReal.fockR2⟩

/-- The model on the line is the sequence space `ℓ²(ℕ)`, and the `n`-th power of `v ∈ ℝ` is
`vⁿ √(n!)` times the `n`-th basis vector. -/
theorem fockReal_emb_pow (v : ℝ) (n : ℕ) :
    FockSpaceReal.fockReal.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ v) ^ n) =
      lp.single (E := fun _ : ℕ => ℂ) 2 n ((v : ℂ) ^ n * (Real.sqrt n.factorial : ℝ)) :=
  FockSpaceReal.fockEmb_pow v n

/-- For `V ≠ 0` the Hilbert space `H V` is infinite-dimensional. -/
theorem hilbertCompletion_not_finiteDimensional (H : SymmetricAlgebra.HilbertCompletion V) {v : V}
    (hv : v ≠ 0) : ¬ FiniteDimensional ℂ H.carrier :=
  H.not_finiteDimensional hv

/-- For `V = 0` the Hilbert space `H V` is the line of the vacuum. -/
theorem hilbertCompletion_finrank_of_subsingleton [Subsingleton V]
    (H : SymmetricAlgebra.HilbertCompletion V) : Module.finrank ℂ H.carrier = 1 :=
  H.finrank_eq_one

/-- The inner product on `Sym²`: `⟪v₁ v₂, w₁ w₂⟫ = ⟪v₁, w₁⟫⟪v₂, w₂⟫ + ⟪v₁, w₂⟫⟪v₂, w₁⟫`, the
permanent of the Gram matrix. -/
theorem hilbertCompletion_inner_mul (H : SymmetricAlgebra.HilbertCompletion V) (v₁ v₂ w₁ w₂ : V) :
    inner ℂ
      (H.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ v₁) * SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ v₂)))
      (H.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ w₁) * SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ w₂))) =
      (inner ℝ v₁ w₁ : ℂ) * (inner ℝ v₂ w₂ : ℂ) + (inner ℝ v₁ w₂ : ℂ) * (inner ℝ v₂ w₁ : ℂ) :=
  H.inner_emb_mul v₁ v₂ w₁ w₂

/-- For `V ≠ 0` the symmetric algebra is not complete: it does not fill `H V`. -/
theorem hilbertCompletion_emb_not_surjective (H : SymmetricAlgebra.HilbertCompletion V) {v : V}
    (hv : v ≠ 0) : ¬ Function.Surjective H.emb :=
  H.emb_not_surjective hv

/-- On the line the symmetric algebra embeds into each of its completions. -/
theorem hilbertCompletion_emb_injective_line (H : SymmetricAlgebra.HilbertCompletion ℝ) :
    Function.Injective H.emb :=
  H.emb_injective_of_real

/-- Two completions of `V` are related by exactly one isometric isomorphism that commutes with the
embeddings of `Sym(V_ℂ)`. -/
theorem hilbertCompletion_unique (H H' : SymmetricAlgebra.HilbertCompletion V) :
    ∃! U : H.carrier ≃ₗᵢ[ℂ] H'.carrier, ∀ x, U (H.emb x) = H'.emb x :=
  ⟨H.iso H', H.iso_emb H', fun U hU => H.iso_unique H' U hU⟩

/-- The isometric isomorphism of two completions commutes with the actions of the isometries of
`V`: the action is determined by its values on the powers of real vectors. -/
theorem hilbertCompletion_unique_act (H H' : SymmetricAlgebra.HilbertCompletion V)
    (U : H.carrier ≃ₗᵢ[ℂ] H'.carrier) (hU : ∀ x, U (H.emb x) = H'.emb x) (g : V ≃ₗᵢ[ℝ] V)
    (y : H.carrier) : U (H.act g y) = H'.act g (U y) := by
  rw [H.iso_unique H' U hU]
  exact H.iso_act H' g y

/-- Every isometry of `V` fixes the vacuum. -/
theorem hilbertCompletion_act_vacuum (H : SymmetricAlgebra.HilbertCompletion V) (g : V ≃ₗᵢ[ℝ] V) :
    H.act g (H.emb 1) = H.emb 1 :=
  H.act_emb_one g

/-- The isometry `-1` of `V` acts by `(-1)ⁿ` on the powers of degree `n`. -/
theorem hilbertCompletion_act_neg (H : SymmetricAlgebra.HilbertCompletion V) (v : V) (n : ℕ) :
    H.act (LinearIsometryEquiv.neg ℝ) (H.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ v) ^ n)) =
      (-1 : ℂ) ^ n • H.emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ v) ^ n) :=
  H.act_neg_emb_pow v n

/-- A complete Hilbert universe is infinite-dimensional. -/
theorem completeHilbertUniverse_infinite {G : Type} [Group G] [TopologicalSpace G]
    (U : CompleteHilbertUniverse G) : ¬ FiniteDimensional ℂ U.carrier := by
  intro hfin
  obtain ⟨j, -, hj⟩ := U.exists_embedding ℂ 1 continuous_snd ⊤ inferInstance
  have h1 : j 1 = 0 := by simpa [Submodule.top_orthogonal_eq_bot] using hj 1
  have h2 : ‖j 1‖ = 1 := by simp
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

/-- The trivial representation embeds: a complete universe has a `G`-fixed unit vector. -/
theorem completeHilbertUniverse_exists_fixed {G : Type} [Group G] [TopologicalSpace G]
    (U : CompleteHilbertUniverse G) : ∃ x : U.carrier, ‖x‖ = 1 ∧ ∀ g, U.act g x = x := by
  obtain ⟨j, hj, -⟩ := U.exists_embedding ℂ 1 continuous_snd ⊥ inferInstance
  exact ⟨j 1, by simp, fun g => by simpa using (hj g 1).symm⟩

/-- `e₁e₂ = [1][i]` in the real Clifford algebra of `(uℂ, -|w|²)`. -/
def e₁₂ : CliffordAlgebra (-realNormSqForm ℂ) :=
  CliffordAlgebra.ι _ (1 : ℂ) * CliffordAlgebra.ι _ Complex.I

/-- Test (Construction 6.4.28): `δ_ℂ((1 + i ⊗ e₁e₂)/2)` is the projection onto `Λ⁰ℂ`: the
identity on `1`, zero on `[1]`. -/
theorem inverseBott_test :
    ExteriorAlgebra.cliffordAction ℂ ((2⁻¹ : ℂ) • (1 + Complex.I ⊗ₜ e₁₂)) 1 = 1 ∧
      ExteriorAlgebra.cliffordAction ℂ ((2⁻¹ : ℂ) • (1 + Complex.I ⊗ₜ e₁₂))
        (ExteriorAlgebra.ι ℂ (1 : ℂ)) = 0 := by
  have hI : ExteriorAlgebra.ι ℂ Complex.I = Complex.I • ExteriorAlgebra.ι ℂ (1 : ℂ) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  have hsq : ExteriorAlgebra.ι ℂ (1 : ℂ) * ExteriorAlgebra.ι ℂ (1 : ℂ) = 0 :=
    ExteriorAlgebra.ι_sq_zero _
  have ht : Complex.I ⊗ₜ e₁₂ = Complex.I • (((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι
      (-realNormSqForm ℂ) (1 : ℂ)) * ((1 : ℂ) ⊗ₜ CliffordAlgebra.ι _ Complex.I)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
    rfl
  simp only [ht, map_smul, map_add, map_one, map_mul, cliffordAction_ι, LinearMap.smul_apply,
    LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply,
    ExteriorAlgebra.oddOperator, ExteriorAlgebra.wedgeLeft, ExteriorAlgebra.wedgeLeftAdjoint,
    LinearMap.sub_apply, LinearMap.mul_apply', mul_one, map_sub, map_smul,
    CliffordAlgebra.contractLeft_one, CliffordAlgebra.contractLeft_ι,
    CliffordAlgebra.contractLeft_algebraMap, innerₛₗ_apply_apply, hI, mul_smul_comm,
    smul_mul_assoc, hsq, smul_zero, sub_zero, zero_sub, RCLike.inner_apply, map_one,
    Complex.conj_I, one_mul, mul_one, Algebra.algebraMap_eq_smul_one, map_neg, neg_neg,
    mul_smul_comm]
  constructor <;> match_scalars <;> simp [Complex.ext_iff, pow_two] <;> norm_num

/-- Test, second half: the same element maps to `q` under `ψ`. -/
theorem inverseBott_test_psi :
    ofComplexification ℂ ((2⁻¹ : ℂ) • (1 + Complex.I ⊗ₜ
      (CliffordAlgebra.ι (-euclideanForm ℂ) (1 : ℂ) * CliffordAlgebra.ι _ Complex.I))) =
      inverseBottProjection := by
  have e : Complex.I ⊗ₜ[ℝ] (CliffordAlgebra.ι (-euclideanForm ℂ) (1 : ℂ) *
      CliffordAlgebra.ι _ Complex.I) = algebraMap ℂ _ Complex.I *
      (((1 : ℂ) ⊗ₜ CliffordAlgebra.ι (-euclideanForm ℂ) (1 : ℂ)) *
        ((1 : ℂ) ⊗ₜ CliffordAlgebra.ι (-euclideanForm ℂ) Complex.I)) := by
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [map_smul, map_add, map_one, e, map_mul, map_mul, AlgHom.commutes,
    ofComplexification_one_tmul, ofComplexification_one_tmul, inverseBottProjection,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_smul_comm]
  match_scalars <;> simp [Complex.ext_iff] <;> norm_num

/-- `q = (1 - i·ef)/2` is idempotent. -/
theorem inverseBottProjection_mul_self :
    inverseBottProjection * inverseBottProjection = inverseBottProjection := by
  have he : ι ℂ 1 * ι ℂ 1 = 1 := by rw [ι_mul_self]; simp [Algebra.TensorProduct.one_def]
  have hf : ι ℂ Complex.I * ι ℂ Complex.I = 1 := by
    rw [ι_mul_self]; simp [Algebra.TensorProduct.one_def]
  have hpol : QuadraticMap.polar (euclideanForm ℂ) 1 Complex.I = 0 := by
    simp [euclideanForm, LinearMap.BilinMap.polar_toQuadraticMap, Complex.inner]
  have h : ι ℂ 1 * ι ℂ Complex.I + ι ℂ Complex.I * ι ℂ 1 = 0 := by
    have h' := congrArg (Algebra.TensorProduct.includeRight :
      CliffordAlgebra (euclideanForm ℂ) →ₐ[ℝ] ComplexCliffordAlgebra ℂ)
      (CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanForm ℂ) 1 Complex.I)
    rw [hpol, map_zero, map_zero, map_add, map_mul, map_mul] at h'
    exact h'
  have hx' : ι ℂ 1 * ι ℂ Complex.I * (ι ℂ 1 * ι ℂ Complex.I) + 1 = 0 := by
    calc ι ℂ 1 * ι ℂ Complex.I * (ι ℂ 1 * ι ℂ Complex.I) + 1
        = ι ℂ 1 * ι ℂ Complex.I * (ι ℂ 1 * ι ℂ Complex.I) +
          ι ℂ 1 * ι ℂ 1 * (ι ℂ Complex.I * ι ℂ Complex.I) := by rw [he, hf, one_mul]
      _ = ι ℂ 1 * (ι ℂ Complex.I * ι ℂ 1 + ι ℂ 1 * ι ℂ Complex.I) * ι ℂ Complex.I := by
          noncomm_ring
      _ = 0 := by rw [add_comm, h, mul_zero, zero_mul]
  have hx : ι ℂ 1 * ι ℂ Complex.I * (ι ℂ 1 * ι ℂ Complex.I) = -1 := eq_neg_of_add_eq_zero_left hx'
  simp only [inverseBottProjection, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hx]
  match_scalars <;> simp [Complex.I_mul_I] <;> ring

/-- `q = (1 - i·ef)/2` is self-adjoint for the source's involution (`[v]^* = [v]`). -/
theorem star_inverseBottProjection : star inverseBottProjection = inverseBottProjection := by
  have hpol : QuadraticMap.polar (euclideanForm ℂ) 1 Complex.I = 0 := by
    simp [euclideanForm, LinearMap.BilinMap.polar_toQuadraticMap, Complex.inner]
  have h : ι ℂ 1 * ι ℂ Complex.I + ι ℂ Complex.I * ι ℂ 1 = 0 := by
    have h' := congrArg (Algebra.TensorProduct.includeRight :
      CliffordAlgebra (euclideanForm ℂ) →ₐ[ℝ] ComplexCliffordAlgebra ℂ)
      (CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanForm ℂ) 1 Complex.I)
    rw [hpol, map_zero, map_zero, map_add, map_mul, map_mul] at h'
    exact h'
  have hfe : ι ℂ Complex.I * ι ℂ 1 = (-1 : ℂ) • (ι ℂ 1 * ι ℂ Complex.I) := by
    rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right h
  simp only [inverseBottProjection, star_smul, star_sub, star_one, star_mul, star_ι, hfe,
    smul_smul]
  match_scalars <;> simp [Complex.ext_iff]

/-- The representative is graded: odd functions go to `0`. -/
theorem inverseBottRepresentative_odd (H : SymmetricAlgebra.HilbertCompletion ℂ) (f : C₀(ℝ, ℂ))
    (hf : ∀ t, f (-t) = -f t) : inverseBottRepresentative H f = 0 := by
  have h0 : f 0 = 0 := by
    have := hf 0
    rw [neg_zero] at this
    linear_combination this / 2
  simp [inverseBottRepresentative, h0]

end CliffordSanity


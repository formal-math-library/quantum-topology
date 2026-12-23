/-
Loops of a group with coefficients in an algebra acting on modules over affine Kac-Moody algebras.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.ComodulePoints
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.InducedSpace
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.LoopAction
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.ArcAdjoint

/-!
# The action of loops twisted by a loop of the group

Let `G = Spec H` be an affine group of finite type with Lie algebra `g`, `κ` an invariant symmetric
form on `g` and `M` a smooth module over the affine algebra `ĝ_κ`.  A loop `γ` of `G` with
coefficients in an algebra `R` twists the action of `ĝ_κ` on `R ⊗ M`: a loop `u` of `g` acts as
`γ u γ⁻¹ + Res κ(γ⁻¹dγ, u)`.

## Main definitions

All names are in `ComplementaryLemmas.WeylModule`.

* `residue`: the central term `Res κ(γ⁻¹dγ, u)` with coefficients in `R`.
* `twisted`: the twisted action.
* `twistedHom`: the twisted action of the enveloping algebra.

## Main results

* `residue_arc`: the central term vanishes for an arc and a loop without a pole.
* `exists_twisted_eq_zero`: the action twisted by an arc is smooth.
-/

universe u v w w'

noncomputable section

open WithConv Coalgebra HopfAlgebra LieAlgebra
open scoped TensorProduct PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.WeylModule

open AdjointPoints ArcPair ComodulePoints FormalAffineKacMoody KacMoodyModules LoopAction
open LieModule.Cohomology AlgebraicGeometry

section Series

variable (k : Type u) [Field k] (R : Type w') [CommRing R] [Algebra k R]

/-- The inclusion `R[[t]] → R((t))`. -/
def arcSeries : R⟦X⟧ →ₐ[k] LaurentSeries R where
  toRingHom := HahnSeries.ofPowerSeries ℤ R
  commutes' c := by
    rw [PowerSeries.algebraMap_apply, HahnSeries.algebraMap_apply]
    exact HahnSeries.ofPowerSeries_C (algebraMap k R c)

variable {R}

/-- The coefficients of a power series as a Laurent series. -/
theorem coeff_arcSeries (p : R⟦X⟧) (n : ℤ) :
    (arcSeries k R p).coeff n = if n < 0 then 0 else PowerSeries.coeff n.natAbs p :=
  PowerSeries.coeff_coe p n

variable (R)

/-- Over the ground field this is the inclusion `arcMap`. -/
theorem arcSeries_self : arcSeries k k = arcMap k :=
  AlgHom.ext fun p => by
    ext n
    rw [coeff_arcSeries, IsScalarTower.coe_toAlgHom', LaurentSeries.coe_algebraMap,
      PowerSeries.coeff_coe]

/-- The inclusion of power series is natural. -/
theorem seriesMap_arcSeries {R' : Type*} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R') :
    (seriesMap φ).comp (arcSeries k R) = (arcSeries k R').comp (PowerSeries.mapAlgHom φ) := by
  refine AlgHom.ext fun p => ?_
  ext n
  rw [AlgHom.comp_apply, AlgHom.comp_apply, coeff_seriesMap, coeff_arcSeries, coeff_arcSeries]
  split_ifs
  · exact map_zero φ
  · rfl

/-- The derivative `t d/dt` of a power series is divisible by `t`. -/
theorem euler_arcSeries (p : R⟦X⟧) :
    euler R (arcSeries k R p) = arcSeries k R (PowerSeries.X * PowerSeries.derivative R p) := by
  ext n
  change (n : R) * (arcSeries k R p).coeff n = _
  rw [coeff_arcSeries, coeff_arcSeries]
  split_ifs with h
  · rw [mul_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h)
    rcases m with _ | m
    · simp
    · rw [Int.natAbs_natCast, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring

end Series

section Residue

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (κ : LinearMap.BilinForm k (PointDerivation k H)) {R : Type u} [CommRing R] [Algebra k R]

variable (k R) in
/-- The derivation `t d/dt` of `R((t))` over the ground field. -/
abbrev eulerOver : Derivation k (LaurentSeries R) (LaurentSeries R) :=
  (euler R).restrictScalars k

/-- The central term `u ↦ Res κ(γ⁻¹dγ, u)` of a loop `γ` with coefficients in `R`. -/
def residue (γ : Points k H (LaurentSeries R)) :
    LaurentSeries R ⊗[k] PointDerivation k H →ₗ[R] R :=
  HahnSeries.coeff.linearMap 0 ∘ₗ
    (κ.baseChange (LaurentSeries R) (maurerCartan (eulerOver k R) γ)).restrictScalars R

/-- The value of the central term. -/
theorem residue_apply (γ : Points k H (LaurentSeries R))
    (u : LaurentSeries R ⊗[k] PointDerivation k H) : residue κ γ u =
      (κ.baseChange (LaurentSeries R) (maurerCartan (eulerOver k R) γ) u).coeff 0 :=
  rfl

/-- The central term of the unit is zero. -/
theorem residue_one : residue κ (1 : Points k H (LaurentSeries R)) = 0 := by
  have h := maurerCartan_mul (eulerOver k R) (1 : Points k H (LaurentSeries R)) 1
  rw [inv_one, map_one, Module.End.one_apply, mul_one, left_eq_add] at h
  refine LinearMap.ext fun u => ?_
  rw [residue_apply, h, map_zero, LinearMap.zero_apply, HahnSeries.coeff_zero,
    LinearMap.zero_apply]

/-- The central term of a product of loops. -/
theorem residue_mul {κ : LinearMap.BilinForm k (PointDerivation k H)} (hG : IsInvariantForm k H κ)
    (γ δ : Points k H (LaurentSeries R)) (u : LaurentSeries R ⊗[k] PointDerivation k H) :
    residue κ (γ * δ) u =
      residue κ γ (adjointPoints k H (LaurentSeries R) δ u) + residue κ δ u := by
  rw [residue_apply, hG.maurerCartan_mul]
  rfl

/-- The cocycle is invariant under the adjoint action of a loop up to the central term. -/
theorem baseCocycle_adjointPoints {κ : LinearMap.BilinForm k (PointDerivation k H)}
    (hG : IsInvariantForm k H κ) (γ : Points k H (LaurentSeries R))
    (u v : LaurentSeries R ⊗[k] PointDerivation k H) :
    baseCocycle κ R (adjointPoints k H (LaurentSeries R) γ u)
      (adjointPoints k H (LaurentSeries R) γ v) = baseCocycle κ R u v + residue κ γ ⁅u, v⁆ :=
  congrArg (fun f : LaurentSeries R => f.coeff 0) (hG.rTensor_adjointPoints (eulerOver k R) γ u v)

end Residue

section Base

variable {k : Type u} [Field k] {g : Type v} [LieRing g] [LieAlgebra k g] (R : Type w') [CommRing R]
  [Algebra k R]

/-- A loop over the ground field as a loop with coefficients in `R`. -/
def baseLoop : formalLoopAlgebra k g →ₗ[k] LaurentSeries R ⊗[k] g :=
  (seriesMap (Algebra.ofId k R)).toLinearMap.rTensor g

/-- The value on a pure loop. -/
theorem baseLoop_tmul (f : LaurentSeries k) (x : g) :
    baseLoop R (f ⊗ₜ[k] x) = seriesMap (Algebra.ofId k R) f ⊗ₜ[k] x :=
  rfl

/-- The extension of coefficients respects brackets. -/
theorem baseLoop_lie (u v : formalLoopAlgebra k g) :
    baseLoop R ⁅u, v⁆ = ⁅baseLoop R u, baseLoop R v⁆ := by
  induction u using TensorProduct.induction_on with
  | zero =>
    rw [loop_zero_lie, map_zero]
    exact (zero_lie (baseLoop R v)).symm
  | add u u' hu hu' =>
    rw [loop_add_lie, map_add, hu, hu', map_add]
    exact (add_lie (baseLoop R u) (baseLoop R u') (baseLoop R v)).symm
  | tmul f x =>
    induction v using TensorProduct.induction_on with
    | zero =>
      rw [loop_lie_zero, map_zero]
      exact (lie_zero (baseLoop R (f ⊗ₜ[k] x))).symm
    | add v v' hv hv' =>
      rw [loop_lie_add, map_add, hv, hv', map_add]
      exact (lie_add (baseLoop R (f ⊗ₜ[k] x)) (baseLoop R v) (baseLoop R v')).symm
    | tmul h y =>
      rw [ExtendScalars.bracket_tmul, baseLoop_tmul, baseLoop_tmul, baseLoop_tmul,
        ExtendScalars.bracket_tmul, map_mul]

/-- The extension of coefficients respects the cocycle. -/
theorem baseCocycle_baseLoop [CharZero k] (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g)
    (hs : κ.IsSymm) (u v : formalLoopAlgebra k g) :
    baseCocycle κ R (baseLoop R u) (baseLoop R v) =
      algebraMap k R (TrivialLieModule.equiv k _ k (cocycleMap k g κ hκ hs u v)) := by
  have hE (f : LaurentSeries k) : euler R (seriesMap (Algebra.ofId k R) f) =
      seriesMap (Algebra.ofId k R) (LaurentSeries.eulerDerivation k f) := by
    ext n
    change (n : R) * algebraMap k R (f.coeff n) = algebraMap k R ((n : k) * f.coeff n)
    rw [map_mul, map_intCast]
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | tmul f x =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add v v' hv hv' => simp only [map_add, hv, hv']
    | tmul h y =>
      rw [baseLoop_tmul, baseLoop_tmul, baseCocycle_tmul, hE, ← map_mul, coeff_seriesMap,
        equiv_cocycleMap_tmul, map_mul, Algebra.smul_def, mul_comm]
      rfl

end Base

section Twisted

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {κ : LinearMap.BilinForm k (PointDerivation k H)}
  {hκ : κ.lieInvariant (PointDerivation k H)} {hs : κ.IsSymm} {M : Type w} [AddCommGroup M]
  [Module k M] [Module (Enveloping k (PointDerivation k H) κ hκ hs) M]
  [IsScalarTower k (Enveloping k (PointDerivation k H) κ hκ hs) M]
  {R : Type u} [CommRing R] [Algebra k R]
  (hM : IsSmooth k (PointDerivation k H) κ hκ hs M)

/-- The action of loops on `R ⊗ M`, twisted by a loop `γ` of the group:
`u` acts as `γ u γ⁻¹ + Res κ(γ⁻¹dγ, u)`. -/
def twisted (γ : Points k H (LaurentSeries R)) :
    LaurentSeries R ⊗[k] PointDerivation k H →ₗ[R] Module.End R (R ⊗[k] M) :=
  loopAction R hM ∘ₗ (adjointPoints k H (LaurentSeries R) γ).restrictScalars R +
    (residue κ γ).smulRight 1

/-- The value of the twisted action. -/
theorem twisted_apply (γ : Points k H (LaurentSeries R))
    (u : LaurentSeries R ⊗[k] PointDerivation k H) (w : R ⊗[k] M) :
    twisted hM γ u w = loopAction R hM (adjointPoints k H (LaurentSeries R) γ u) w +
      residue κ γ u • w :=
  rfl

/-- The commutator of two loops for the twisted action. -/
theorem twisted_commutator (hG : IsInvariantForm k H κ) (γ : Points k H (LaurentSeries R))
    (u v : LaurentSeries R ⊗[k] PointDerivation k H) (w : R ⊗[k] M) :
    twisted hM γ u (twisted hM γ v w) - twisted hM γ v (twisted hM γ u w) =
      twisted hM γ ⁅u, v⁆ w + baseCocycle κ R u v • w := by
  have h := loopAction_commutator R hM (adjointPoints k H (LaurentSeries R) γ u)
    (adjointPoints k H (LaurentSeries R) γ v) w
  rw [baseCocycle_adjointPoints hG, ← adjointPoints_lie, add_smul] at h
  simp only [twisted_apply, map_add, map_smul, smul_add]
  rw [smul_comm (residue κ γ u)]
  linear_combination (norm := module) h

/-- The action of the affine algebra on `R ⊗ M`, twisted by a loop `γ` of the group. -/
def twistedLie (hG : IsInvariantForm k H κ) (γ : Points k H (LaurentSeries R)) :
    FormalAffineKacMoody k (PointDerivation k H) κ hκ hs →ₗ⁅k⁆ Module.End R (R ⊗[k] M) where
  toFun x := twisted hM γ (baseLoop R ((ofProd _).symm x).1) +
    TrivialLieModule.equiv k _ k ((ofProd _).symm x).2 • 1
  map_add' x y := by
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, add_smul]
    abel
  map_smul' c x := by
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add,
      smul_assoc]
    rw [← algebraMap_smul R c (baseLoop R _), map_smul, algebraMap_smul]
  map_lie' {x y} := by
    obtain ⟨⟨u, a⟩, rfl⟩ := (ofProd _).surjective x
    obtain ⟨⟨v, b⟩, rfl⟩ := (ofProd _).surjective y
    refine LinearMap.ext fun w => ?_
    have h := twisted_commutator hM hG γ (baseLoop R u) (baseLoop R v) w
    rw [baseCocycle_baseLoop R κ hκ hs, algebraMap_smul, ← baseLoop_lie] at h
    rw [bracket_ofTwoCocycle, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    dsimp only
    rw [trivial_lie_zero _ _ u b, trivial_lie_zero _ _ v a, add_zero, sub_zero]
    refine h.symm.trans ?_
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, map_add, LinearMap.map_smul_of_tower]
    module

/-- The action of the enveloping algebra on `R ⊗ M`, twisted by a loop `γ` of the group. -/
def twistedHom (hG : IsInvariantForm k H κ) (γ : Points k H (LaurentSeries R)) :
    Enveloping k (PointDerivation k H) κ hκ hs →ₐ[k] Module.End R (R ⊗[k] M) :=
  RingQuot.liftAlgHom k ⟨UniversalEnvelopingAlgebra.lift k (twistedLie hM hG γ), fun x y h => by
    obtain ⟨rfl, rfl⟩ := h
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, map_one]
    change twisted hM γ (baseLoop R 0) + (1 : k) • 1 = 1
    rw [map_zero, map_zero, zero_add, one_smul]⟩

/-- A loop acts by the twisted action. -/
theorem twistedHom_loop (hG : IsInvariantForm k H κ) (γ : Points k H (LaurentSeries R))
    (u : formalLoopAlgebra k (PointDerivation k H)) :
    twistedHom hM hG γ (loop k (PointDerivation k H) κ hκ hs u) =
      twisted hM γ (baseLoop R u) := by
  refine (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans
    ((UniversalEnvelopingAlgebra.lift_ι_apply ..).trans ?_)
  change twisted hM γ (baseLoop R u) + TrivialLieModule.equiv k _ k 0 • 1 = _
  rw [map_zero, zero_smul, add_zero]

end Twisted

section Arc

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R]

/-- An arc of the group as a loop. -/
abbrev arcLoopPoint (γ : ArcGroup k H R) : Points k H (LaurentSeries R) :=
  pointsMap k H (arcSeries k R) γ

variable (k R) in
/-- The inclusion of the loops without a pole. -/
def arcTensor (g : Type v) [AddCommGroup g] [Module k g] :
    R⟦X⟧ ⊗[k] g →ₗ[k] LaurentSeries R ⊗[k] g :=
  (arcSeries k R).toLinearMap.rTensor g

variable [Algebra.FiniteType k H]

/-- For an arc `γ` the values of `γ⁻¹ t(dγ/dt)` are power series divisible by `t`. -/
theorem tensorForm_maurerCartan_arcLoopPoint (γ : ArcGroup k H R) (f : H) :
    tensorForm k H _ (maurerCartan (eulerOver k R) (arcLoopPoint γ)) f ∈
      LinearMap.range
        ((arcSeries k R).toLinearMap ∘ₗ LinearMap.mulLeft k (PowerSeries.X : R⟦X⟧)) := by
  have h := toConv_tensorForm_maurerCartan (eulerOver k R) (arcLoopPoint γ)
  change (toConv (tensorForm k H _ _)) f ∈ _
  rw [h]
  refine convMul_mem (fun x y => ?_) f
  refine ⟨γ⁻¹.val.ofConv x * PowerSeries.derivative R (γ.val.ofConv y), ?_⟩
  change arcSeries k R (PowerSeries.X * _) =
    arcSeries k R (γ⁻¹.val.ofConv x) * euler R (arcSeries k R (γ.val.ofConv y))
  rw [mul_left_comm, map_mul, euler_arcSeries]

/-- The central term vanishes for an arc and a loop without a pole. -/
theorem residue_arc (κ : LinearMap.BilinForm k (PointDerivation k H)) (γ : ArcGroup k H R)
    (u : R⟦X⟧ ⊗[k] PointDerivation k H) :
    residue κ (arcLoopPoint γ) (arcTensor k R (PointDerivation k H) u) = 0 := by
  obtain ⟨ι, _, a, b, hab⟩ := AdjointPoints.exists_coordinates.{u, u} k H
  let θ := maurerCartan (eulerOver k R) (arcLoopPoint γ)
  have hθ : ∑ i, tensorForm k H _ θ (a i) ⊗ₜ b i = θ :=
    tensorForm_injective (hab _ _ (tensorForm_mem θ))
  rw [residue_apply]
  change (κ.baseChange (LaurentSeries R) θ _).coeff 0 = 0
  rw [← hθ]
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, HahnSeries.coeff_add, hu, hv, add_zero]
  | tmul p x =>
    rw [map_sum, LinearMap.sum_apply, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨q, hq⟩ := tensorForm_maurerCartan_arcLoopPoint γ (a i)
    have hq' : tensorForm k H _ θ (a i) = arcSeries k R (PowerSeries.X * q) := hq.symm
    have h0 : (arcSeries k R (PowerSeries.X * q * p)).coeff 0 = 0 := by
      rw [coeff_arcSeries, if_neg (lt_irrefl 0), mul_assoc]
      exact PowerSeries.coeff_zero_X_mul _
    rw [arcTensor, LinearMap.rTensor_tmul, LinearMap.BilinForm.baseChange_tmul,
      HahnSeries.coeff_smul, hq', AlgHom.toLinearMap_apply, ← map_mul, h0, smul_zero]

/-- An arc keeps the loops without a pole. -/
theorem adjointPoints_arcTensor (γ : ArcGroup k H R) (u : R⟦X⟧ ⊗[k] PointDerivation k H) :
    adjointPoints k H _ (arcLoopPoint γ) (arcTensor k R _ u) =
      arcTensor k R _ (adjointPoints k H R⟦X⟧ γ u) :=
  adjointPoints_pointsMap _ γ u

end Arc

section Small

variable {k : Type u} [Field k] {g : Type v} [AddCommGroup g] [Module k g] {R : Type u}
  [CommRing R] [Algebra k R]

/-- The inclusion of the loops without a pole is linear over `R`. -/
theorem arcTensor_smul (r : R) (w : R⟦X⟧ ⊗[k] g) :
    arcTensor k R g (r • w) = r • arcTensor k R g w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add w w' hw hw' => rw [smul_add, map_add, hw, hw', map_add, smul_add]
  | tmul p x =>
    rw [TensorProduct.smul_tmul', arcTensor, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      TensorProduct.smul_tmul']
    congr 1
    ext m
    rw [AlgHom.toLinearMap_apply, coeff_arcSeries, HahnSeries.coeff_smul, AlgHom.toLinearMap_apply,
      coeff_arcSeries]
    split_ifs
    · rw [smul_zero]
    · rfl

/-- The loops of order at least `N` are `t ^ N` times the loops without a pole. -/
theorem mem_smallLoops {N : ℕ} {u : LaurentSeries R ⊗[k] g} : u ∈ smallLoops k g R N ↔
    ∃ w : R⟦X⟧ ⊗[k] g, u = HahnSeries.single (N : ℤ) (1 : R) • arcTensor k R g w := by
  have hc (N : ℕ) (f : LaurentSeries R) (m : ℤ) :
      (HahnSeries.single (N : ℤ) (1 : R) * f).coeff m = f.coeff (m - N) := by
    have h := HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := f) (a := m - N) (b := (N : ℤ))
    rwa [sub_add_cancel, one_mul] at h
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨f, x, hf, rfl⟩ := hu
      refine ⟨PowerSeries.mk (fun n => f.coeff (n + N)) ⊗ₜ x, ?_⟩
      rw [arcTensor, LinearMap.rTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul]
      congr 1
      ext m
      rw [hc, AlgHom.toLinearMap_apply, coeff_arcSeries]
      split_ifs with h
      · exact hf m (by omega)
      · rw [PowerSeries.coeff_mk]
        congr 1
        omega
    | zero => exact ⟨0, by rw [map_zero, smul_zero]⟩
    | add u v _ _ hu hv =>
      obtain ⟨w, rfl⟩ := hu
      obtain ⟨w', rfl⟩ := hv
      exact ⟨w + w', by rw [map_add, smul_add]⟩
    | smul r u _ hu =>
      obtain ⟨w, rfl⟩ := hu
      refine ⟨r • w, ?_⟩
      rw [arcTensor_smul, smul_comm]
  · rintro ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, smul_zero]; exact zero_mem _
    | add w w' hw hw' => rw [map_add, smul_add]; exact add_mem hw hw'
    | tmul p x =>
      refine Submodule.subset_span ⟨_, x, fun m hm => ?_, TensorProduct.smul_tmul' _ _ _⟩
      rw [smul_eq_mul, hc, AlgHom.toLinearMap_apply, coeff_arcSeries, if_pos (by omega)]

/-- The loops of order at least `N` have no pole. -/
theorem exists_arcTensor_eq {N : ℕ} {u : LaurentSeries R ⊗[k] g} (hu : u ∈ smallLoops k g R N) :
    ∃ w : R⟦X⟧ ⊗[k] g, u = arcTensor k R g w := by
  obtain ⟨w, hw⟩ := mem_smallLoops.1 (smallLoops_anti (Nat.zero_le N) hu)
  exact ⟨w, hw.trans (one_smul (LaurentSeries R) _)⟩

end Small

section Arc

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {R : Type u} [CommRing R] [Algebra k R]

/-- An arc of the group keeps the loops of order at least `N`. -/
theorem adjointPoints_mem_smallLoops (γ : ArcGroup k H R) {N : ℕ}
    {u : LaurentSeries R ⊗[k] PointDerivation k H} (hu : u ∈ smallLoops k _ R N) :
    adjointPoints k H _ (arcLoopPoint γ) u ∈ smallLoops k _ R N := by
  obtain ⟨w, rfl⟩ := mem_smallLoops.1 hu
  rw [map_smul, adjointPoints_arcTensor]
  exact mem_smallLoops.2 ⟨_, rfl⟩

variable [CharZero k] {κ : LinearMap.BilinForm k (PointDerivation k H)}
  {hκ : κ.lieInvariant (PointDerivation k H)} {hs : κ.IsSymm} {M : Type w} [AddCommGroup M]
  [Module k M] [Module (Enveloping k (PointDerivation k H) κ hκ hs) M]
  [IsScalarTower k (Enveloping k (PointDerivation k H) κ hκ hs) M]
  (hM : IsSmooth k (PointDerivation k H) κ hκ hs M)

/-- Every vector is killed by the loops of large order for the action twisted by an arc. -/
theorem exists_twisted_eq_zero (γ : ArcGroup k H R) (w : R ⊗[k] M) :
    ∃ N : ℕ, ∀ u ∈ smallLoops k _ R N, twisted hM (arcLoopPoint γ) u w = 0 := by
  obtain ⟨N, hN⟩ := exists_loopAction_eq_zero R hM w
  refine ⟨N, fun u hu => ?_⟩
  obtain ⟨w', hw'⟩ := exists_arcTensor_eq hu
  rw [twisted_apply, hN _ (adjointPoints_mem_smallLoops γ hu), hw', residue_arc, zero_smul,
    add_zero]

end Arc

end ComplementaryLemmas.WeylModule

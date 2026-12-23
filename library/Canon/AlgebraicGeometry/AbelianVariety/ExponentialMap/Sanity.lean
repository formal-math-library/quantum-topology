import Canon.AlgebraicGeometry.Analytic.Analytification
import Canon.Lemmas.ComplementaryLemmas.ExponentialMap
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the exponential map of a complex group scheme

The exponential map is unique, continuous and holomorphic: regular functions are differentiable
along it at every vector.  For the multiplicative group it is the complex exponential, where the
number `v` stands for the tangent vector `1 + vε`.  The function `v ↦ exp (2v)` has the wrong
differential at `0`, and `v ↦ exp v̄` has no complex differential.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace ComplementaryLemmas.ExponentialMap
open LaurentPolynomial (T)
open scoped Topology

namespace ExponentialMapSanity

/-- At a complex point the value of a function is the one used for the analytification. -/
theorem pointValue_eq_evalOrZero {X : Scheme.{0}} {s : X ⟶ Spec (.of ℂ)} {U : X.Opens}
    (f : Γ(X, U)) (p : Scheme.ValuedPoints X s ℂ) :
    pointValue p.1 f = Scheme.ValuedPoints.evalOrZero f p :=
  rfl

section Uniqueness

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : Over (Spec (.of ℂ))} [GrpObj G]
  [IsCommMonObj G] {d : V → tangentSpace G} {e e' : V →+ Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ G)}

/-- **The exponential map is holomorphic**: a regular function is differentiable along it wherever
it is defined. -/
theorem differentiableAt (he : IsExponentialMap d e) {v : V} {U : G.left.Opens}
    (h : ⊤ ≤ (e v).toMul.left ⁻¹ᵁ U) (f : Γ(G.left, U)) :
    DifferentiableAt ℂ (fun w => pointValue (e w).toMul.left f) v :=
  ComplementaryLemmas.ExponentialMap.differentiableAt he h f

/-- **The exponential map is continuous** for the analytic topology. -/
theorem continuous (he : IsExponentialMap d e) :
    Continuous fun v => (show AnalyticPoints G from (e v).toMul) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, f, W, hW, rfl⟩
  refine isOpen_iff_mem_nhds.2 fun v ⟨h, hf⟩ => ?_
  have h1 : pointValue (e v).toMul.left f ∈ W := by
    rw [pointValue_of_le h]
    exact hf
  filter_upwards [eventually_le_preimage he h,
    (differentiableAt he h f).continuousAt.eventually_mem (hW.mem_nhds h1)] with w hw hw'
  rw [pointValue_of_le hw] at hw'
  exact ⟨hw, hw'⟩

/-- **The exponential map is unique**: two homomorphisms with the same differential at `0` agree. -/
theorem eq_of_isExponentialMap (he : IsExponentialMap d e) (he' : IsExponentialMap d e') :
    e = e' :=
  ComplementaryLemmas.ExponentialMap.eq_of_isExponentialMap he he'

end Uniqueness

section MultiplicativeGroup

/-- The multiplicative group over `ℂ`. -/
abbrev Gm : Over (Spec (.of ℂ)) := (Spec (.of (LaurentPolynomial ℂ))).asOver (Spec (.of ℂ))

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- The map `T ↦ u` for a unit `u`. -/
def evalUnit (u : Aˣ) : LaurentPolynomial ℂ →ₐ[ℂ] A :=
  AddMonoidAlgebra.lift ℂ A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ u))

theorem evalUnit_T (u : Aˣ) (n : ℤ) : evalUnit u (T n) = ((u ^ n : Aˣ) : A) := by
  rw [evalUnit, LaurentPolynomial.T, AddMonoidAlgebra.lift_single]
  simp

theorem algHom_ext {f g : LaurentPolynomial ℂ →ₐ[ℂ] A} (h : f (T 1) = g (T 1)) : f = g :=
  (AddMonoidAlgebra.lift ℂ A ℤ).symm.injective (MonoidHom.ext_mint h)

/-- The points of the multiplicative group are the units. -/
def unitPoint : Aˣ →* ((Spec (.of A)).asOver (Spec (.of ℂ)) ⟶ Gm) :=
  .mk' (fun u => Spec.mapMulEquiv (.toConv (evalUnit u))) fun u w => by
    rw [← map_mul]
    congr 2
    refine algHom_ext ?_
    rw [evalUnit_T, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      LaurentPolynomial.comul_T, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul, WithConv.ofConv_toConv, WithConv.ofConv_toConv,
      evalUnit_T, evalUnit_T, mul_zpow, Units.val_mul]

/-- Points of the multiplicative group and change of the ring. -/
theorem specMap_unitPoint (φ : A →ₐ[ℂ] B) (u : Aˣ) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (unitPoint u).left =
      (unitPoint (Units.map (φ : A →* B) u)).left := by
  have h : φ.comp (evalUnit u) = evalUnit (Units.map (φ : A →* B) u) := algHom_ext (by
    rw [AlgHom.comp_apply, evalUnit_T, evalUnit_T, zpow_one, zpow_one]
    rfl)
  exact (Spec.map_comp _ _).symm.trans
    (congrArg (fun ψ : LaurentPolynomial ℂ →ₐ[ℂ] B => Spec.map (CommRingCat.ofHom ψ.toRingHom)) h)

/-- Every point of the multiplicative group is a unit. -/
theorem unitPoint_surjective : Function.Surjective (unitPoint (A := A)) := fun P => by
  obtain ⟨f, rfl⟩ := Spec.mapMulEquiv.surjective P
  refine ⟨Units.map (f.ofConv : LaurentPolynomial ℂ →* A)
    ⟨T 1, T (-1), by rw [← LaurentPolynomial.T_add]; rfl,
      by rw [← LaurentPolynomial.T_add]; rfl⟩, ?_⟩
  refine congrArg Spec.mapMulEquiv (WithConv.ofConv_injective (algHom_ext ?_))
  exact (evalUnit_T _ 1).trans (by rw [zpow_one]; rfl)


/-- The point of the base. -/
def fromUnit (R : Type) [CommRing R] :
    𝟙_ (Over (Spec (.of R))) ⟶ (Spec (.of R)).asOver (Spec (.of R)) :=
  Over.homMk (𝟙 (Spec (.of R))) (by
    change 𝟙 (Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (.of R))
    rw [Category.id_comp, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id])

/-- The exponential function as a unit among the functions differentiable at `0`. -/
def expFunction : (functions ℂ)ˣ where
  val := ⟨Complex.exp, Complex.differentiable_exp 0⟩
  inv := ⟨fun z => Complex.exp (-z), (Complex.differentiable_exp.comp differentiable_neg) 0⟩
  val_inv := Subtype.ext (funext fun z => by
    change Complex.exp z * Complex.exp (-z) = 1
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero])
  inv_val := Subtype.ext (funext fun z => by
    change Complex.exp (-z) * Complex.exp z = 1
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero])

/-- The unit `exp v`. -/
def expUnit (v : ℂ) : ℂˣ := Units.map (value v : functions ℂ →* ℂ) expFunction

/-- The unit `1 + vε`. -/
def tangentUnit (v : ℂ) : (DualNumber ℂ)ˣ :=
  Units.map (jet v : functions ℂ →* DualNumber ℂ) expFunction

theorem expUnit_add (v w : ℂ) : expUnit (v + w) = expUnit v * expUnit w :=
  Units.ext (Complex.exp_add v w)

theorem coe_tangentUnit (v : ℂ) : (tangentUnit v : DualNumber ℂ) = (1, v) := by
  refine TrivSqZeroExt.ext Complex.exp_zero ?_
  change fderiv ℂ Complex.exp 0 v = v
  rw [(Complex.hasDerivAt_exp 0).hasFDerivAt.fderiv, Complex.exp_zero]
  simp

theorem tangentUnit_add (v w : ℂ) : tangentUnit (v + w) = tangentUnit v * tangentUnit w := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_tangentUnit, coe_tangentUnit, coe_tangentUnit]
  refine TrivSqZeroExt.ext (_root_.one_mul 1).symm ?_
  change v + w = 1 • w + 1 • v
  rw [one_smul, one_smul, add_comm]

/-- The complex points of the multiplicative group. -/
def complexPoint : ℂˣ →* (𝟙_ (Over (Spec (.of ℂ))) ⟶ Gm) :=
  .mk' (fun u => fromUnit ℂ ≫ unitPoint u) fun u w => by rw [map_mul, MonObj.comp_mul]

theorem complexPoint_left (u : ℂˣ) : @Eq (Spec (.of ℂ) ⟶ Spec (.of (LaurentPolynomial ℂ)))
    (complexPoint u).left (Spec.map (CommRingCat.ofHom (evalUnit u).toRingHom)) :=
  Category.id_comp (Spec.map (CommRingCat.ofHom (evalUnit u).toRingHom))

/-- The complex exponential as a map to the complex points of the multiplicative group. -/
def expGm : ℂ →+ Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ Gm) :=
  .mk' (fun v => .ofMul (complexPoint (expUnit v))) fun v w => by
    rw [expUnit_add, map_mul, ofMul_mul]

/-- A point over `ℂ[ε]` of the multiplicative group at `ε = 0`. -/
theorem closed_comp_unitPoint (u : (DualNumber ℂ)ˣ) :
    dualNumberPoint.closed ℂ ≫ (unitPoint u : dualNumberPoint ℂ ⟶ Gm) =
      complexPoint (Units.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ : DualNumber ℂ →* ℂ) u) :=
  Over.OverMorphism.ext ((show @Eq (Spec (.of ℂ) ⟶ Spec (.of (LaurentPolynomial ℂ))) _ _ from
    specMap_unitPoint (TrivSqZeroExt.fstHom ℂ ℂ ℂ) u).trans (complexPoint_left _).symm)

/-- The point `1 + vε` of the multiplicative group as a tangent vector. -/
def tangentHom : ℂ →+ Additive (tangentSpace Gm) :=
  .mk' (fun v => .ofMul ⟨unitPoint (tangentUnit v), by
    change dualNumberPoint.closed ℂ ≫ _ = 1
    have h : Units.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ : DualNumber ℂ →* ℂ) (tangentUnit v) = 1 :=
      Units.ext (congrArg TrivSqZeroExt.fst (coe_tangentUnit v))
    rw [closed_comp_unitPoint, h, map_one]⟩) fun v w =>
      congrArg Additive.ofMul (Subtype.ext (by
        change unitPoint (tangentUnit (v + w)) =
          unitPoint (tangentUnit v) * unitPoint (tangentUnit w)
        rw [tangentUnit_add, map_mul]))

theorem unitPoint_injective : Function.Injective (unitPoint (A := A)) := fun u w h => by
  have h1 := WithConv.toConv_injective (Spec.mapMulEquiv.injective h)
  have h2 := congrArg (fun f : LaurentPolynomial ℂ →ₐ[ℂ] A => f (T 1)) h1
  rw [evalUnit_T, evalUnit_T, zpow_one, zpow_one] at h2
  exact Units.ext h2

theorem complexPoint_injective : Function.Injective complexPoint := fun u w h => by
  refine unitPoint_injective (Over.OverMorphism.ext ?_)
  have h1 : @Eq (Spec (.of ℂ) ⟶ Spec (.of (LaurentPolynomial ℂ))) (complexPoint u).left
    (complexPoint w).left := congrArg (·.left) h
  rw [complexPoint_left, complexPoint_left] at h1
  exact h1

theorem tangentHom_bijective : Function.Bijective tangentHom := by
  refine ⟨fun v w h => ?_, fun t => ?_⟩
  · have h1 : tangentUnit v = tangentUnit w :=
      unitPoint_injective (congrArg (fun t : Additive (tangentSpace Gm) => t.toMul.1) h)
    have h2 := congrArg (fun u : (DualNumber ℂ)ˣ => (u : DualNumber ℂ).snd) h1
    rwa [coe_tangentUnit, coe_tangentUnit] at h2
  · obtain ⟨u, hu⟩ := unitPoint_surjective (A := DualNumber ℂ) t.toMul.1
    have h1 : (u : DualNumber ℂ).fst = 1 := by
      have h2 := t.toMul.2
      change dualNumberPoint.closed ℂ ≫ t.toMul.1 = 1 at h2
      rw [← hu, closed_comp_unitPoint, ← map_one complexPoint] at h2
      exact congrArg Units.val (complexPoint_injective h2)
    refine ⟨(u : DualNumber ℂ).snd, congrArg Additive.ofMul (Subtype.ext (Eq.trans ?_ hu))⟩
    refine congrArg unitPoint (Units.ext ?_)
    rw [coe_tangentUnit]
    exact TrivSqZeroExt.ext h1.symm rfl

/-- **The complex exponential is the exponential map of the multiplicative group.** -/
theorem isExponentialMap_expGm : IsExponentialMap (fun v => (tangentHom v).toMul) expGm := by
  intro U f h
  have hpt (v : ℂ) : @Eq (Spec (.of ℂ) ⟶ Gm.left) (point v ≫ (unitPoint expFunction).left)
      (expGm v).toMul.left :=
    (specMap_unitPoint (value v) expFunction).trans (complexPoint_left _).symm
  have hvec (v : ℂ) : vector v ≫ (unitPoint expFunction).left = (tangentHom v).toMul.1.left :=
    specMap_unitPoint (jet v) expFunction
  obtain ⟨D, hD, hD'⟩ := exists_hasFDerivAt (unitPoint expFunction).left f (by
    rw [hpt]
    exact (toMul_map_zero expGm).symm ▸ h)
  simp only [hpt, hvec] at hD hD'
  exact ⟨D, hD, hD'⟩

/-- The coordinate of the multiplicative group. -/
def coordinate : Γ(Gm.left, ⊤) := (Scheme.ΓSpecIso (.of (LaurentPolynomial ℂ))).inv (T 1)

omit [Algebra ℂ A] in
/-- The value of the coordinate at the point of a ring map. -/
theorem pointValue_coordinate (φ : LaurentPolynomial ℂ →+* A) :
    pointValue (X := Gm.left) (Spec.map (CommRingCat.ofHom φ)) coordinate = φ (T 1) :=
  (pointValue_of_le le_top _).trans ((evalHom_specMap φ le_top _).trans
    (congrArg φ (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso (.of (LaurentPolynomial ℂ))).inv_hom_id (T 1))))

/-- The point `expGm v` has the coordinate `exp v`. -/
theorem pointValue_expGm (v : ℂ) :
    pointValue (expGm v).toMul.left coordinate = Complex.exp v := by
  have h : (expGm v).toMul.left = _ := complexPoint_left (expUnit v)
  rw [h]
  refine (pointValue_coordinate (evalUnit (expUnit v)).toRingHom).trans ((evalUnit_T _ 1).trans ?_)
  rw [zpow_one]
  rfl

/-- Scalars act on the tangent vectors `1 + vε` by multiplication of `v`. -/
theorem toMul_tangentHom_smul (c v : ℂ) :
    (tangentHom (c • v)).toMul = c • (tangentHom v).toMul := by
  let σ : DualNumber ℂ →ₐ[ℂ] DualNumber ℂ := TrivSqZeroExt.map (c • LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  have h1 : Units.map (σ : DualNumber ℂ →* DualNumber ℂ) (tangentUnit v) = tangentUnit (c • v) :=
    Units.ext (by
      change σ (tangentUnit v : DualNumber ℂ) = tangentUnit (c • v)
      rw [coe_tangentUnit, coe_tangentUnit]
      exact TrivSqZeroExt.ext (TrivSqZeroExt.fst_map _ _) (TrivSqZeroExt.snd_map _ _))
  have h2 := specMap_unitPoint σ (tangentUnit v)
  rw [h1] at h2
  exact Subtype.ext (Over.OverMorphism.ext h2.symm)

/-- The map `v ↦ exp (2v)` is not the exponential map: it has the wrong speed. -/
theorem not_isExponentialMap_two :
    ¬ IsExponentialMap (fun v => (tangentHom v).toMul) (expGm.comp (AddMonoidHom.mulLeft 2)) := by
  intro h
  have h1 := DFunLike.congr_fun (eq_of_isExponentialMap h isExponentialMap_expGm) 1
  have h2 : Complex.exp (2 * 1) = Complex.exp 1 := by
    rw [← pointValue_expGm, ← pointValue_expGm, ← h1]
    rfl
  have h3 := congrArg norm h2
  rw [Complex.norm_exp, Complex.norm_exp] at h3
  have h4 := Real.exp_injective h3
  norm_num at h4

/-- The map `v ↦ exp v̄` is not an exponential map, whatever tangent vectors the numbers stand
for. -/
theorem not_isExponentialMap_conj (d : ℂ → tangentSpace Gm) :
    ¬ IsExponentialMap d (expGm.comp (starRingEnd ℂ : ℂ →+ ℂ)) := by
  intro h
  obtain ⟨D, -, hD⟩ := h coordinate le_top
  have h1 : HasFDerivAt (fun v : ℂ => Complex.exp (starRingEnd ℂ v)) D 0 :=
    hD.congr_of_eventuallyEq (.of_forall fun v => (pointValue_expGm (starRingEnd ℂ v)).symm)
  have h2 : HasFDerivAt Complex.exp (ContinuousLinearMap.toSpanSingleton ℂ (1 : ℂ))
      (Complex.conjCLE 0) := by
    rw [map_zero, ← Complex.exp_zero]
    exact (Complex.hasDerivAt_exp 0).hasFDerivAt
  have h3 := (h1.restrictScalars ℝ).unique
    ((h2.restrictScalars ℝ).comp 0 (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt)
  have h4 : D 1 = 1 := (DFunLike.congr_fun h3 1).trans (by simp)
  have h5 : D Complex.I = -Complex.I := (DFunLike.congr_fun h3 Complex.I).trans (by simp)
  have h6 : D Complex.I = Complex.I := by
    rw [← _root_.mul_one Complex.I, ← smul_eq_mul, map_smul, h4]
  exact Complex.I_ne_zero (self_eq_neg.1 (h6.symm.trans h5))

end MultiplicativeGroup

end ExponentialMapSanity

end

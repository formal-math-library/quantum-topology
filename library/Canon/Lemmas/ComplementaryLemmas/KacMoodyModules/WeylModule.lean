/-
Modules induced from representations of a group are objects of the Kazhdan-Lusztig category.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.ArcTangent

/-!
# Weyl modules as representations of the arc group

Let `G = Spec H` be an affine group of finite type over a field of characteristic zero, `g` its Lie
algebra, `κ` an invariant symmetric form on `g` and `V` a representation of `G`.  The module over
the affine algebra `ĝ_κ` induced from `V` carries an action of the arc group `G[[t]]` whose
derivative is the action of `g[[t]]`, so it is an object of the Kazhdan-Lusztig category.

## Main definitions

* `ComplementaryLemmas.WeylModule.IsWeyl`: the universal property of the induced module.
* `ComplementaryLemmas.WeylModule.IsWeyl.object`: the object of the Kazhdan-Lusztig category.

## Main results

* `ComplementaryLemmas.WeylModule.exists_isArcMap`: every arc acts.
* `ComplementaryLemmas.WeylModule.isWeyl_induced`: the induced module has the universal property.
* `ComplementaryLemmas.WeylModule.exists_kazhdanLusztig`: every representation of `G` lies in an object of
  the Kazhdan-Lusztig category.
-/

universe u v w w'

noncomputable section

open WithConv Coalgebra HopfAlgebra LieAlgebra
open scoped TensorProduct PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.WeylModule

open AdjointPoints ArcPair ComodulePoints FormalAffineKacMoody KacMoodyModules LoopAction
open LieModule.Cohomology AlgebraicGeometry Sugawara

/-- A loop without a pole over the ground field, with coefficients in `R`. -/
theorem baseLoop_arcMap {k : Type u} [Field k] {g : Type v} [LieRing g] [LieAlgebra k g]
    (R : Type u) [CommRing R] [Algebra k R] (u : k⟦X⟧ ⊗[k] g) :
    baseLoop R ((arcMap k).toLinearMap.rTensor g u) = arcTensor k R g
      ((PowerSeries.mapAlgHom (Algebra.ofId k R)).toLinearMap.rTensor g u) := by
  have h : (seriesMap (Algebra.ofId k R)).toLinearMap ∘ₗ (arcMap k).toLinearMap =
      (arcSeries k R).toLinearMap ∘ₗ (PowerSeries.mapAlgHom (Algebra.ofId k R)).toLinearMap := by
    rw [← arcSeries_self]
    exact congrArg AlgHom.toLinearMap (seriesMap_arcSeries k k (Algebra.ofId k R))
  rw [baseLoop, arcTensor, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, h]

section Existence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {κ : LinearMap.BilinForm k (PointDerivation k H)}
  {hκ : κ.lieInvariant (PointDerivation k H)} {hs : κ.IsSymm} {M : Type w} [AddCommGroup M]
  [Module k M] [Module (Enveloping k (PointDerivation k H) κ hκ hs) M]
  [IsScalarTower k (Enveloping k (PointDerivation k H) κ hκ hs) M]
  (hM : IsSmooth k (PointDerivation k H) κ hκ hs M)
  {V : Type v} [AddCommGroup V] [Module k V] {P : RightComodule k H V} {j : V →ₗ[k] M}
  (hj : ∀ u ∈ FormalLoopAlgebra.congruence k (PointDerivation k H) 0, ∀ v,
    loop k (PointDerivation k H) κ hκ hs u • j v =
      j (P.lieAction (FormalLoopAlgebra.evalZero k (PointDerivation k H) u) v))
  (hlift : ∀ (N : Type (max u w)) [AddCommGroup N]
    [Module (Enveloping k (PointDerivation k H) κ hκ hs) N] (f : V →+ N),
    (∀ u ∈ FormalLoopAlgebra.congruence k (PointDerivation k H) 0, ∀ v,
      loop k (PointDerivation k H) κ hκ hs u • f v =
        f (P.lieAction (FormalLoopAlgebra.evalZero k (PointDerivation k H) u) v)) →
    (∀ (c : k) v, algebraMap k (Enveloping k (PointDerivation k H) κ hκ hs) c • f v = f (c • v)) →
    ∃ F : M →ₗ[Enveloping k (PointDerivation k H) κ hκ hs] N, ∀ v, F (j v) = f v)
  {R : Type u} [CommRing R] [Algebra k R]

include hj hlift in
/-- Every arc acts on a module with the universal property of the induced module. -/
theorem exists_isArcMap (hG : IsInvariantForm k H κ) (γ : ArcGroup k H R) :
    ∃ T, IsArcMap κ hκ hs hM P j γ T := by
  let _ : Module (Enveloping k (PointDerivation k H) κ hκ hs) (R ⊗[k] M) :=
    Module.compHom _ (twistedHom hM hG (arcLoopPoint γ)).toRingHom
  have hsmul (a : Enveloping k (PointDerivation k H) κ hκ hs) (x : R ⊗[k] M) :
      a • x = twistedHom hM hG (arcLoopPoint γ) a x := rfl
  let f : V →ₗ[k] R ⊗[k] M := (j.baseChange R).restrictScalars k ∘ₗ
    (act P R (pointsMap k H (atZero k R) γ)).restrictScalars k ∘ₗ TensorProduct.mk k R V 1
  obtain ⟨F, hF⟩ := hlift (R ⊗[k] M) f.toAddMonoidHom (fun u hu v => by
      rw [← range_arcMap] at hu
      obtain ⟨w, rfl⟩ := hu
      rw [hsmul, twistedHom_loop, baseLoop_arcMap]
      refine (twisted_baseChange hM hj γ _ (1 ⊗ₜ v)).trans ?_
      rw [← LinearMap.rTensor_comp_apply]
      exact congrArg (fun x => j.baseChange R (act P R _ x)) (lieAct_constant P R w v))
    fun c v => by
      rw [hsmul, AlgHom.commutes]
      exact (map_smul f c v).symm
  have hc (c : k) (m : M) : F (c • m) = c • F m := by
    rw [← algebraMap_smul (Enveloping k (PointDerivation k H) κ hκ hs) c m, map_smul, hsmul,
      AlgHom.commutes]
    rfl
  refine ⟨⟨F.toAddHom, hc⟩, fun u m => ?_, hF⟩
  refine (map_smul F _ m).trans ?_
  rw [hsmul, twistedHom_loop]
  rfl

end Existence

section Group

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {κ : LinearMap.BilinForm k (PointDerivation k H)}

/-- Over the ground field the central term is that of the adjoint action on `ĝ_κ`. -/
theorem residue_eq_residueTerm (κ : LinearMap.BilinForm k (PointDerivation k H))
    (γ : Points k H (LaurentSeries k)) (u : formalLoopAlgebra k (PointDerivation k H)) :
    residue κ γ u = residueTerm κ γ u := by
  have h : eulerOver k k = LaurentSeries.eulerDerivation k := Derivation.ext fun f => rfl
  rw [residue_apply, h, residueTerm_apply]

variable {hG : IsInvariantForm k H κ} {hs : κ.IsSymm} {M : Type w} [AddCommGroup M] [Module k M]
  [Module (Enveloping k (PointDerivation k H) κ hG.lieInvariant hs) M]
  [IsScalarTower k (Enveloping k (PointDerivation k H) κ hG.lieInvariant hs) M]
  {hM : IsSmooth k (PointDerivation k H) κ hG.lieInvariant hs M}
  {V : Type v} [AddCommGroup V] [Module k V] {P : RightComodule k H V} {j : V →ₗ[k] M}

/-- The action of loops over the ground field. -/
theorem lid_loopAction (u : formalLoopAlgebra k (PointDerivation k H)) (x : k ⊗[k] M) :
    TensorProduct.lid k M (loopAction k hM u x) =
      loop k (PointDerivation k H) κ hG.lieInvariant hs u • TensorProduct.lid k M x := by
  have hu : (seriesMap (Algebra.ofId k k)).toLinearMap.rTensor (PointDerivation k H) u = u := by
    have e : (seriesMap (Algebra.ofId k k)).toLinearMap = LinearMap.id :=
      LinearMap.ext fun f => HahnSeries.ext (funext fun n => rfl)
    rw [e, LinearMap.rTensor_id, LinearMap.id_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul r m =>
    have h := loopAction_map k hM u r m
    rw [hu] at h
    rw [h, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
      ← algebraMap_smul (Enveloping k (PointDerivation k H) κ hG.lieInvariant hs) r,
      ← algebraMap_smul (Enveloping k (PointDerivation k H) κ hG.lieInvariant hs) r m, ← mul_smul,
      ← mul_smul, Algebra.commutes]

/-- The adjoint action of an arc on a loop. -/
theorem Ad_loop (γ : ArcGroup k H k) (u : formalLoopAlgebra k (PointDerivation k H)) :
    (arcPair hG hs).Ad γ (loop k (PointDerivation k H) κ hG.lieInvariant hs u) =
      loop k (PointDerivation k H) κ hG.lieInvariant hs
        (adjointPoints k H (LaurentSeries k) (pointsMap k H (arcMap k) γ) u) +
      algebraMap k _ (residueTerm κ (pointsMap k H (arcMap k) γ) u) := by
  refine (adEnveloping_ofLie hG hs _ _).trans ?_
  rw [adKacMoody_ofProd, ofLie_ofProd, zero_add, LinearEquiv.apply_symm_apply]

/-- The action of an arc over the ground field is equivariant for the adjoint action. -/
theorem IsArcMap.lid_smul {γ : ArcGroup k H k} {T : M →ₗ[k] k ⊗[k] M}
    (h : IsArcMap κ hG.lieInvariant hs hM P j γ T)
    (a : Enveloping k (PointDerivation k H) κ hG.lieInvariant hs) (m : M) :
    TensorProduct.lid k M (T (a • m)) =
      (arcPair hG hs).Ad γ a • TensorProduct.lid k M (T m) := by
  let A := (arcPair hG hs).Ad γ
  let S : Subalgebra k (Enveloping k (PointDerivation k H) κ hG.lieInvariant hs) :=
    { carrier := {a | ∀ m, TensorProduct.lid k M (T (a • m)) = A a • TensorProduct.lid k M (T m)}
      mul_mem' := fun {a b} ha hb m => by rw [mul_smul, ha, hb, map_mul, mul_smul]
      add_mem' := fun {a b} ha hb m => by
        rw [add_smul, map_add, map_add, ha, hb, map_add, add_smul]
      algebraMap_mem' := fun c m => by
        rw [algebraMap_smul, map_smul, map_smul, AlgEquiv.commutes, algebraMap_smul] }
  have hS : S = ⊤ := eq_top_of_loop_mem κ hG.lieInvariant hs S fun u m => by
    have hγ : arcLoopPoint γ = pointsMap k H (arcMap k) γ :=
      congrArg (fun ψ => pointsMap k H ψ γ) (arcSeries_self k)
    have hu : baseLoop k u = u := by
      have e : (seriesMap (Algebra.ofId k k)).toLinearMap = LinearMap.id :=
        LinearMap.ext fun f => HahnSeries.ext (funext fun n => rfl)
      rw [baseLoop, e, LinearMap.rTensor_id, LinearMap.id_apply]
    rw [h.map_loop, twisted_apply, map_add, map_smul, lid_loopAction (hG := hG), hu,
      Ad_loop (hG := hG), add_smul, hγ, residue_eq_residueTerm, algebraMap_smul]
  exact (hS ▸ Algebra.mem_top : a ∈ S) m

end Group

section Object

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {κ : LinearMap.BilinForm k (PointDerivation k H)}
  {hκ : κ.lieInvariant (PointDerivation k H)} {hs : κ.IsSymm} {M : Type w} [AddCommGroup M]
  [Module k M] [Module (Enveloping k (PointDerivation k H) κ hκ hs) M]
  [IsScalarTower k (Enveloping k (PointDerivation k H) κ hκ hs) M]
  {V : Type v} [AddCommGroup V] [Module k V]

variable (κ hκ hs M) in
/-- A module over the affine algebra that is induced from a representation `V` of the group, given
by its universal property. -/
structure IsWeyl (P : RightComodule k H V) (j : V →ₗ[k] M) : Prop where
  /-- The module is smooth. -/
  smooth : IsSmooth k (PointDerivation k H) κ hκ hs M
  /-- The loops without a pole act on `V` through their value at `t = 0`. -/
  loop_smul (u) (hu : u ∈ FormalLoopAlgebra.congruence k (PointDerivation k H) 0) (v : V) :
    loop k (PointDerivation k H) κ hκ hs u • j v =
      j (P.lieAction (FormalLoopAlgebra.evalZero k (PointDerivation k H) u) v)
  /-- The module is generated by `V`. -/
  span_range : Submodule.span (Enveloping k (PointDerivation k H) κ hκ hs) (Set.range j) = ⊤
  /-- The universal property. -/
  exists_lift (N : Type (max u w)) [AddCommGroup N]
    [Module (Enveloping k (PointDerivation k H) κ hκ hs) N] (f : V →+ N)
    (hf : ∀ u ∈ FormalLoopAlgebra.congruence k (PointDerivation k H) 0, ∀ v,
      loop k (PointDerivation k H) κ hκ hs u • f v =
        f (P.lieAction (FormalLoopAlgebra.evalZero k (PointDerivation k H) u) v))
    (hf' : ∀ (c : k) v,
      algebraMap k (Enveloping k (PointDerivation k H) κ hκ hs) c • f v = f (c • v)) :
    ∃ F : M →ₗ[Enveloping k (PointDerivation k H) κ hκ hs] N, ∀ v, F (j v) = f v

namespace IsWeyl

variable {P : RightComodule k H V} {j : V →ₗ[k] M} (h : IsWeyl κ hκ hs M P j)
  (hG : IsInvariantForm k H κ)

section Arc

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The action of an arc on the module. -/
def arcMap (γ : ArcGroup k H R) : M →ₗ[k] R ⊗[k] M :=
  Classical.choose (exists_isArcMap h.smooth h.loop_smul h.exists_lift hG γ)

/-- The defining property of the action of an arc. -/
theorem isArcMap (γ : ArcGroup k H R) : IsArcMap κ hκ hs h.smooth P j γ (h.arcMap hG γ) :=
  Classical.choose_spec (exists_isArcMap h.smooth h.loop_smul h.exists_lift hG γ)

/-- The action of an arc is determined by its defining property. -/
theorem eq_arcMap {γ : ArcGroup k H R} {T : M →ₗ[k] R ⊗[k] M}
    (hT : IsArcMap κ hκ hs h.smooth P j γ T) : T = h.arcMap hG γ :=
  eq_of_loop h.span_range (fun u => twisted h.smooth (arcLoopPoint γ) (baseLoop R u)) hT.map_loop
    (h.isArcMap hG γ).map_loop fun m hm => by
      obtain ⟨v, rfl⟩ := hm
      exact (hT.map_coe v).trans ((h.isArcMap hG γ).map_coe v).symm

variable (R) in
/-- The action of the arcs with coefficients in `R` on `R ⊗ M`. -/
def arcAct : ArcGroup k H R →* Module.End R (R ⊗[k] M) where
  toFun γ := (h.arcMap hG γ).liftBaseChange R
  map_one' := by
    rw [← h.eq_arcMap hG (isArcMap_one h.smooth P j)]
    exact TensorProduct.AlgebraTensorModule.ext fun r m => by simp [TensorProduct.smul_tmul']
  map_mul' γ δ := by
    rw [← h.eq_arcMap hG ((h.isArcMap hG γ).comp hG (h.isArcMap hG δ))]
    exact TensorProduct.AlgebraTensorModule.ext fun r m => by simp

/-- The value on `1 ⊗ m`. -/
theorem arcAct_one_tmul (γ : ArcGroup k H R) (m : M) :
    h.arcAct hG R γ (1 ⊗ₜ m) = h.arcMap hG γ m :=
  (LinearMap.liftBaseChange_tmul ..).trans (one_smul R _)

/-- The action is natural in the coefficients. -/
theorem rTensor_arcAct {R' : Type u} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R')
    (γ : ArcGroup k H R) (x : R ⊗[k] M) : φ.toLinearMap.rTensor M (h.arcAct hG R γ x) =
      h.arcAct hG R' (pointsMap k H (PowerSeries.mapAlgHom φ) γ) (φ.toLinearMap.rTensor M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r m =>
    have e := LinearMap.congr_fun (h.eq_arcMap hG ((h.isArcMap hG γ).map φ)) m
    rw [LinearMap.rTensor_tmul]
    refine (congrArg _ (LinearMap.liftBaseChange_tmul ..)).trans ?_
    refine Eq.trans ?_ (LinearMap.liftBaseChange_tmul ..).symm
    rw [rTensor_smul, ← e]
    rfl

end Arc

/-- Two structures of an algebra over `k` on a ring are equal if they form a tower. -/
theorem algebra_eq_of_tower {R : Type*} [CommRing R] (a b : Algebra k R)
    (h : @IsScalarTower k k R _ b.toSMul a.toSMul) : a = b := by
  refine Algebra.algebra_ext a b fun c => ?_
  have e := h.smul_assoc c 1 1
  rw [smul_eq_mul, mul_one, @one_smul k R _ b.toModule.toMulAction] at e
  rw [@Algebra.algebraMap_eq_smul_one k R _ _ a, @Algebra.algebraMap_eq_smul_one k R _ _ b]
  exact e.symm

/-- The action of the arc group on the module. -/
def action : ArcGroup.Action k H k M where
  act R _ a b t := by
    have e : a = b := algebra_eq_of_tower a b t
    subst e
    exact h.arcAct hG R
  natural {R R'} _ a b t _ a' b' t' φ γ x := by
    have e : a = b := algebra_eq_of_tower a b t
    subst e
    have e' : a' = b' := algebra_eq_of_tower a' b' t'
    subst e'
    exact h.rTensor_arcAct hG φ γ x

/-- The action of the arcs with coefficients in a `k`-algebra. -/
theorem action_act (R : Type u) [CommRing R] [Algebra k R] :
    (h.action hG).act R = h.arcAct hG R :=
  rfl

end IsWeyl

end Object

section Induced

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (κ : LinearMap.BilinForm k (PointDerivation k H))
  (hκ : κ.lieInvariant (PointDerivation k H)) (hs : κ.IsSymm) {V : Type v} [AddCommGroup V]
  [Module k V] [Module (UniversalEnvelopingAlgebra k (PointDerivation k H)) V]
  [IsScalarTower k (UniversalEnvelopingAlgebra k (PointDerivation k H)) V]

/-- The induced module has the properties. -/
theorem isWeyl_induced (P : RightComodule k H V)
    (hP : ∀ ξ (v : V), UniversalEnvelopingAlgebra.ι k ξ • v = P.lieAction ξ v) :
    IsWeyl κ hκ hs (Induced k (PointDerivation k H) κ hκ hs V) P (toInducedLinear κ hκ hs V) where
  smooth := isSmooth_induced V
  loop_smul u hu v := (loop_smul_toInduced hu v).trans (congrArg _ (hP _ v))
  span_range := span_range_toInduced κ hκ hs V
  exists_lift N _ _ f hf hf' := by
    refine ⟨inducedLift f (fun u hu v => (hf u hu v).trans (congrArg f (hP _ v).symm))
      fun c v => (hf' c v).trans (congrArg f (algebraMap_smul _ c v).symm), fun v => ?_⟩
    change (1 : Enveloping k (PointDerivation k H) κ hκ hs) • f v = f v
    exact one_smul _ _

end Induced

section KazhdanLusztig

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {κ : LinearMap.BilinForm k (PointDerivation k H)}
  {hG : IsInvariantForm k H κ} {hs : κ.IsSymm} {M : Type w} [AddCommGroup M] [Module k M]
  [Module (Enveloping k (PointDerivation k H) κ hG.lieInvariant hs) M]
  [IsScalarTower k (Enveloping k (PointDerivation k H) κ hG.lieInvariant hs) M]
  {V : Type v} [AddCommGroup V] [Module k V] {P : RightComodule k H V} {j : V →ₗ[k] M}

/-- The module induced from a representation of the group is an object of the Kazhdan-Lusztig
category. -/
def IsWeyl.object (h : IsWeyl κ hG.lieInvariant hs M P j) :
    ArcGroup.KazhdanLusztig k H (PointDerivation k H) κ hG.lieInvariant hs (arcPair hG hs) where
  carrier := M
  smooth := h.smooth
  action := h.action hG
  lie_act γ m := by
    refine (h.arcAct_one_tmul hG γ.1 m).trans ?_
    rw [← h.eq_arcMap hG (isArcMap_tangent h.smooth h.loop_smul γ)]
    rfl
  Ad_act γ a m := by
    refine (congrArg _ (h.arcAct_one_tmul hG γ (a • m))).trans ?_
    refine ((h.isArcMap hG γ).lid_smul (hG := hG) a m).trans ?_
    exact congrArg (fun x => (arcPair hG hs).Ad γ a • TensorProduct.lid k M x)
      (h.arcAct_one_tmul hG γ m).symm

end KazhdanLusztig

section Representation

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {κ : LinearMap.BilinForm k (PointDerivation k H)}
  (hG : IsInvariantForm k H κ) (hs : κ.IsSymm) {V : Type v} [AddCommGroup V] [Module k V]
  (P : RightComodule k H V)

/-- A representation of the group as a module over the enveloping algebra of its Lie algebra. -/
abbrev derivativeModule : Module (UniversalEnvelopingAlgebra k (PointDerivation k H)) V :=
  Module.compHom V (UniversalEnvelopingAlgebra.lift k P.lieAction).toRingHom

/-- **Weyl modules.**  Every representation `V` of the group lies in an object of the
Kazhdan-Lusztig category on which the loops without a pole and the arcs act on `V` through their
values at `t = 0`. -/
theorem exists_kazhdanLusztig :
    ∃ (M : ArcGroup.KazhdanLusztig.{u, u, max u v} k H (PointDerivation k H) κ hG.lieInvariant hs
      (arcPair hG hs)) (j : V →ₗ[k] M.carrier), Function.Injective j ∧
    (∀ u ∈ FormalLoopAlgebra.congruence k (PointDerivation k H) 0, ∀ v,
      loop k (PointDerivation k H) κ hG.lieInvariant hs u • j v =
        j (P.lieAction (FormalLoopAlgebra.evalZero k (PointDerivation k H) u) v)) ∧
    ∀ (R : Type u) [CommRing R] [Algebra k R] (γ : ArcGroup k H R) v,
      M.action.act R γ (1 ⊗ₜ j v) =
        j.baseChange R (act P R (pointsMap k H (atZero k R) γ) (1 ⊗ₜ v)) := by
  let _ := derivativeModule P
  have _ : IsScalarTower k (UniversalEnvelopingAlgebra k (PointDerivation k H)) V := ⟨fun c a v =>
    LinearMap.congr_fun (map_smul (UniversalEnvelopingAlgebra.lift k P.lieAction) c a) v⟩
  have h := isWeyl_induced κ hG.lieInvariant hs P fun ξ v =>
    LinearMap.congr_fun (UniversalEnvelopingAlgebra.lift_ι_apply k P.lieAction ξ) v
  refine ⟨h.object, toInducedLinear κ hG.lieInvariant hs V,
    toInduced_injective κ hG.lieInvariant hs V, h.loop_smul, fun R _ _ γ v => ?_⟩
  exact (h.arcAct_one_tmul hG γ _).trans ((h.isArcMap hG γ).map_coe v)

end Representation

end ComplementaryLemmas.WeylModule

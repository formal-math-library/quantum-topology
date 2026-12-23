import Canon.Bridge.Proofs.DrinfeldCategory.GroupMatch
import Canon.Bridge.Proofs.DrinfeldCategory.Series
import Canon.DrinfeldCategory.Group
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Formal representations as weight representations over formal power series

A formal representation of a reductive group has a constant action, and the Lie algebra of a
maximal torus acts diagonally on its constant terms. Extended to formal power series, these
constant terms are a weight representation of the root datum at one, and the series of equivariant
maps are exactly the morphisms of these weight representations.

## Main definitions

* `Bridge.FormalRep.classicalAction`: the action on the constant terms.
* `Bridge.FormalRep.IsGroupMatch.toWeightFunctor`: the functor to weight representations.

## Main results

* `Bridge.FormalRep.IsGroupMatch.toWeightFunctor_faithful`
* `Bridge.FormalRep.IsGroupMatch.toWeightFunctor_full`
-/

noncomputable section

open CategoryTheory LinearAlgebraicGroup

open scoped TensorProduct Matrix.Norms.L2Operator

namespace Bridge.FormalRep

open Canon (tensorCoeff)
open Canon.SerreAlgebra (genE genF genH)
open Canon.WeightRepresentation (baseChangeOne)

attribute [local instance 100] LieRing.ofAssociativeRing

section WeightSpace

variable {I : Type} {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y] {R : Canon.RootDatum D Y}
  {k : Type} [Field k] (W : Canon.WeightRepresentation R (1 : kˣ))

/-- An element of an extended weight space is one whose coefficients have that weight. -/
theorem mem_baseChangeOne_weightSpace_iff {μ : Y} (x : PowerSeries k ⊗[k] W.space) :
    x ∈ W.baseChangeWeightSpace (PowerSeries k) μ ↔
      ∀ m, tensorCoeff k W.space m x ∈ W.weightSpace μ := by
  constructor
  · rintro ⟨y, rfl⟩ m
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul p v => simpa using Submodule.smul_mem _ (PowerSeries.coeff m p) v.2
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  · intro hx
    have e : (W.weightProj μ).baseChange (PowerSeries k) x = x :=
      Canon.tensorCoeff_ext fun m => by
        rw [tensorCoeff_baseChange, W.weightProj_self (hx m)]
    rw [← e]
    clear e hx
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul p v =>
      rw [LinearMap.baseChange_tmul]
      exact W.tmul_mem_baseChangeWeightSpace _ p (W.weightProj_mem μ v)
    | add a b ha hb => rw [map_add]; exact add_mem ha hb

end WeightSpace

section Coefficients

variable {k M N : Type*} [CommRing k] [AddCommGroup M] [Module k M] [Module.Free k M]
  [Module.Finite k M] [AddCommGroup N] [Module k N] [Module.Free k N] [Module.Finite k N]

omit [Module.Free k M] [Module.Finite k M] in
/-- A series that carries one submodule into another does so on coefficients. -/
theorem tensorCoeff_seriesHom_mem {p : Submodule k M} {q : Submodule k N}
    {f : ℕ → (M →ₗ[k] N)} (hf : ∀ m, ∀ v ∈ p, f m v ∈ q) {x : PowerSeries k ⊗[k] M}
    (hx : ∀ m, tensorCoeff k M m x ∈ p) (m : ℕ) : tensorCoeff k N m (seriesHom f x) ∈ q := by
  rw [tensorCoeff_seriesHom]
  exact Submodule.sum_mem _ fun i _ => hf _ _ (hx _)

/-- A series commutes with extended maps when each coefficient commutes with them. -/
theorem seriesHom_comp_baseChange_iff (f : ℕ → (M →ₗ[k] N)) (a : Module.End k M)
    (b : Module.End k N) :
    seriesHom f ∘ₗ a.baseChange (PowerSeries k) = b.baseChange (PowerSeries k) ∘ₗ seriesHom f ↔
      ∀ m, f m ∘ₗ a = b ∘ₗ f m := by
  rw [← seriesHom_const, ← seriesHom_const, ← seriesHom_comp, ← seriesHom_comp,
    seriesHom_bijective.1.eq_iff, FormalHom.comp_const, FormalHom.const_comp, funext_iff]

omit [Module.Free k M] [Module.Finite k M] in
/-- A series of scalars times a series is the multiple of the linear map. -/
theorem seriesHom_smul (s : PowerSeries k) (f : ℕ → (M →ₗ[k] N)) :
    seriesHom (FormalHom.comp
        (FormalHom.ofSeries (PowerSeries.map (algebraMap k (Module.End k N)) s)) f) =
      s • seriesHom f := by
  rw [seriesHom_comp, seriesHom_ofSeries, seriesEnd_algebraMap, LinearMap.smul_comp]
  rfl

omit [Module.Free k M] [Module.Finite k M] in
/-- A coefficient of a series at a vector, from the value at the extended vector. -/
theorem mem_of_apply_tmul {q : Submodule k N} {f : ℕ → (M →ₗ[k] N)}
    {F : PowerSeries k ⊗[k] M →ₗ[PowerSeries k] PowerSeries k ⊗[k] N} (hf : seriesHom f = F)
    {v : M} {m : ℕ} (h : tensorCoeff k N m (F ((1 : PowerSeries k) ⊗ₜ v)) ∈ q) : f m v ∈ q := by
  rw [← hf, tensorCoeff_seriesHom_tmul] at h
  exact h

end Coefficients

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- The action of the Lie algebra on the constant terms of a topologically free module. -/
def classicalAction (X : TopologicallyFreeLieModule ℂ (lieAlgebra G)) :
    lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ X.V where
  toFun A := PowerSeries.constantCoeff (X.ρ A)
  map_add' A A' := by rw [map_add, map_add]
  map_smul' c A := by
    rw [map_smul, RingHom.id_apply]
    rfl
  map_lie' {A A'} := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
      map_sub, map_mul, map_mul]

/-- The constant terms of a formal representation are finite dimensional. -/
instance finite_formalRep (X : (IsFormalRep G).FullSubcategory) : FiniteDimensional ℂ X.obj.V :=
  X.property.1

/-- A formal representation acts by constant series. -/
theorem ofSeries_ρ {X : TopologicallyFreeLieModule ℂ (lieAlgebra G)} (hX : IsFormalRep G X)
    (A : lieAlgebra G) : FormalHom.ofSeries (X.ρ A) = FormalHom.const (classicalAction X A) := by
  rw [hX.2.1 A]
  funext m
  rcases m with - | m
  · simp [FormalHom.ofSeries_apply, classicalAction]
  · simp [FormalHom.ofSeries_apply]

/-- Between formal representations a series is equivariant when each coefficient intertwines
the actions on the constant terms. -/
theorem isEquivariant_iff {X X' : TopologicallyFreeLieModule ℂ (lieAlgebra G)}
    (hX : IsFormalRep G X) (hX' : IsFormalRep G X') (f : ℕ → (X.V →ₗ[ℂ] X'.V)) :
    TopologicallyFreeLieModule.IsEquivariant X X' f ↔
      ∀ A m, f m ∘ₗ classicalAction X A = classicalAction X' A ∘ₗ f m := by
  simp only [TopologicallyFreeLieModule.IsEquivariant, ofSeries_ρ hX, ofSeries_ρ hX',
    FormalHom.const_comp, FormalHom.comp_const, funext_iff]

/-- The extension of a morphism commutes with the extended actions. -/
theorem seriesHom_intertwine {X X' : TopologicallyFreeLieModule ℂ (lieAlgebra G)}
    [Module.Finite ℂ X.V] [Module.Finite ℂ X'.V] (hX : IsFormalRep G X) (hX' : IsFormalRep G X')
    (f : X ⟶ X') (A : lieAlgebra G) :
    seriesHom f.1 ∘ₗ (classicalAction X A).baseChange (PowerSeries ℂ) =
      (classicalAction X' A).baseChange (PowerSeries ℂ) ∘ₗ seriesHom f.1 := by
  exact (seriesHom_comp_baseChange_iff f.1 _ _).2 ((isEquivariant_iff hX hX' f.1).1 f.2 A)

variable {I : Type} [DecidableEq I] {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y]
  {T : Subgroup (GL n ℂ)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {R : Canon.RootDatum D Y}
  {B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ} {φ : Y →+ Module.Dual ℂ (lieSubalgebra G T)}
  {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

namespace IsGroupMatch

section Intertwine

variable (h : IsGroupMatch G T κ R B φ Ψ) {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V}
  {σ' : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ W}

include h

/-- A map that keeps weights and commutes with the images of the generators intertwines the
actions of the Lie algebra. -/
theorem comp_eq_of_generators (hσ : IsWeightDiagonal φ σ) (f : V →ₗ[ℂ] W)
    (hw : ∀ μ, ∀ v ∈ weightEigen φ σ μ, f v ∈ weightEigen φ σ' μ)
    (hE : ∀ i, f ∘ₗ σ (Ψ (genE ℂ (Matrix.of D.a) i)) = σ' (Ψ (genE ℂ (Matrix.of D.a) i)) ∘ₗ f)
    (hF : ∀ i, f ∘ₗ σ (Ψ (genF ℂ (Matrix.of D.a) i)) = σ' (Ψ (genF ℂ (Matrix.of D.a) i)) ∘ₗ f)
    (A : lieAlgebra G) : f ∘ₗ σ A = σ' A ∘ₗ f := by
  let C : LieSubalgebra ℂ (lieAlgebra G) :=
    { carrier := {A | f ∘ₗ σ A = σ' A ∘ₗ f}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, LinearMap.comp_add, LinearMap.add_comp] at *
        rw [ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq, map_smul, LinearMap.comp_smul, LinearMap.smul_comp] at *
        rw [ha]
      lie_mem' := fun {a b} ha hb => LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, LieHom.map_lie, LieRing.of_associative_ring_bracket,
          LinearMap.sub_apply, Module.End.mul_apply, map_sub]
        have ha' : ∀ v, f (σ a v) = σ' a (f v) := LinearMap.congr_fun ha
        have hb' : ∀ v, f (σ b v) = σ' b (f v) := LinearMap.congr_fun hb
        rw [ha', hb', hb', ha'] }
  obtain ⟨a, x, rfl⟩ := h.exists_add A
  have hT : f ∘ₗ σ (x : lieAlgebra G) = σ' (x : lieAlgebra G) ∘ₗ f := by
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ ⨆ μ, weightEigen φ σ μ := (show ⨆ μ, weightEigen φ σ μ = ⊤ from hσ) ▸ trivial
    refine Submodule.iSup_induction _ (motive := fun v => (f ∘ₗ σ (x : lieAlgebra G)) v =
      (σ' (x : lieAlgebra G) ∘ₗ f) v) hv (fun μ w hw' => ?_) (by simp)
      fun u w hu hw' => by rw [map_add, map_add, hu, hw']
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mem_weightEigen.1 hw', map_smul,
      mem_weightEigen.1 (hw μ w hw')]
  have hΨ : Ψ a ∈ C := by
    exact Canon.SerreAlgebra.eq_top_of_genE_genF_mem (Matrix.of D.a) (C.comap Ψ) hE hF a
  rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hT]
  exact congrArg (· + _) hΨ

end Intertwine

variable (h : IsGroupMatch G T κ R B φ Ψ)
  (hw : ∀ X, IsFormalRep G X → IsWeightDiagonal φ (classicalAction X))

include h

/-- The functor from formal representations to weight representations over formal power series:
extend the constant terms, and read a series of maps as a linear map. -/
def toWeightFunctor : (IsFormalRep G).FullSubcategory ⥤
    Canon.WeightRepresentation R (1 : (PowerSeries ℂ)ˣ) where
  obj X := baseChangeOne (PowerSeries ℂ) (h.classicalRep (classicalAction X.obj) (hw _ X.property))
  map {X X'} f :=
    { toLinearMap := seriesHom f.hom.1
      map_mem := fun μ x hx => (mem_baseChangeOne_weightSpace_iff
        (h.classicalRep (classicalAction X'.obj) (hw _ X'.property)) _).2
          (tensorCoeff_seriesHom_mem (p := weightEigen φ (classicalAction X.obj) μ)
            (q := weightEigen φ (classicalAction X'.obj) μ) (fun m v hv => mem_weightEigen.2 fun y =>
              (LinearMap.congr_fun ((isEquivariant_iff X.property X'.property _).1 f.hom.2
                (y : lieAlgebra G) m) v).symm.trans
                  ((congrArg (f.hom.1 m) (mem_weightEigen.1 hv y)).trans
                    ((f.hom.1 m).map_smul _ _)))
            ((mem_baseChangeOne_weightSpace_iff
              (h.classicalRep (classicalAction X.obj) (hw _ X.property)) x).1 hx))
      comm_E := fun i x => LinearMap.congr_fun
        (seriesHom_intertwine X.property X'.property f.hom
          (Ψ (genE ℂ (Matrix.of D.a) i))) x
      comm_F := fun i x => LinearMap.congr_fun
        (seriesHom_intertwine X.property X'.property f.hom
          (Ψ (genF ℂ (Matrix.of D.a) i))) x }
  map_id _ := Canon.WeightRepresentation.hom_ext
    ((seriesHom_const LinearMap.id).trans LinearMap.baseChange_id)
  map_comp f f' := Canon.WeightRepresentation.hom_ext (seriesHom_comp f'.hom.1 f.hom.1)

/-- The functor is faithful. -/
theorem toWeightFunctor_faithful : (h.toWeightFunctor hw).Faithful where
  map_injective e := ObjectProperty.hom_ext _ (Subtype.ext
    (seriesHom_bijective.1 (congrArg Canon.WeightRepresentation.Hom.toLinearMap e)))

/-- The functor is full. -/
theorem toWeightFunctor_full : (h.toWeightFunctor hw).Full where
  map_surjective {X X'} g := by
    obtain ⟨f, hf⟩ : ∃ f : ℕ → (X.obj.V →ₗ[ℂ] X'.obj.V),
        seriesHom f = (g.toLinearMap :
          PowerSeries ℂ ⊗[ℂ] X.obj.V →ₗ[PowerSeries ℂ] PowerSeries ℂ ⊗[ℂ] X'.obj.V) :=
      seriesHom_bijective.2 _
    refine ⟨ObjectProperty.homMk ⟨f, (isEquivariant_iff X.property X'.property f).2 fun A m =>
      h.comp_eq_of_generators (hw _ X.property) _ (fun μ v hv => ?_)
        (fun i => (seriesHom_comp_baseChange_iff f _ _).1
          (hf ▸ LinearMap.ext (g.comm_E i)) m)
        (fun i => (seriesHom_comp_baseChange_iff f _ _).1
          (hf ▸ LinearMap.ext (g.comm_F i)) m) A⟩,
      Canon.WeightRepresentation.hom_ext hf⟩
    have hgm := g.map_mem μ ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] v)
      ((h.classicalRep _ (hw _ X.property)).tmul_mem_baseChangeWeightSpace (PowerSeries ℂ) 1 hv)
    have := (mem_baseChangeOne_weightSpace_iff
      (h.classicalRep (classicalAction X'.obj) (hw _ X'.property)) _).1 hgm m
    exact mem_of_apply_tmul hf this

/-- The functor is additive. -/
theorem toWeightFunctor_additive : (h.toWeightFunctor hw).Additive where
  map_add := Canon.WeightRepresentation.hom_ext (seriesHom_add _ _)

/-- The functor is linear over formal power series. -/
theorem toWeightFunctor_linear : (h.toWeightFunctor hw).Linear (PowerSeries ℂ) where
  map_smul f s := Canon.WeightRepresentation.hom_ext (seriesHom_smul s f.hom.1)

end IsGroupMatch

end Bridge.FormalRep

end

/-
Prefactorization algebras with values in modules.
-/
import Canon.Lemmas.FieldTheory.Prefactorization.DegreeZero

/-!
# Prefactorization algebras with values in modules are those of the source

The prefactorization algebras of complexes that have modules in degree zero are the structure maps
of Costello and Gwilliam on these modules.

## Main results

* `PrefactorizationAlgebra.bijOn_toAlgebra`: systems of structure maps are the same as
  prefactorization algebras of modules in degree zero.
-/

universe v u w

open CategoryTheory TopologicalSpace PiTensorProduct
open scoped TensorProduct

namespace PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]

namespace StructureMaps

variable {M N : Opens X → ModuleCat.{v} R}

/-- Structure maps on isomorphic modules. -/
noncomputable def ofEquiv (P : StructureMaps N) (e : ∀ U, N U ≃ₗ[R] M U) : StructureMaps M where
  map {ι} _ {U V} h := (e V).toLinearMap ∘ₗ P.map h ∘ₗ
    PiTensorProduct.map fun i => (e (U i)).symm.toLinearMap
  map_equiv {ι κ} _ _ e' {U V} h a := by
    simpa using P.map_equiv e' h fun i => (e (U i)).symm (a i)
  map_self {U} a := by
    simpa using congrArg (e U) (P.map_self ((e U).symm a))
  map_map {ι} _ {κ} _ {U V W} hU hV a := by
    simpa using P.map_map hU hV fun i k => (e (U i k)).symm (a i k)

theorem ofEquiv_map (P : StructureMaps N) (e : ∀ U, N U ≃ₗ[R] M U) {ι : Type} [Finite ι]
    {U : ι → Opens X} {V : Opens X} (h : IsDisjointIn U V) (a : ∀ i, M (U i)) :
    (P.ofEquiv e).map h (tprod R a) = e V (P.map h (⨂ₜ[R] i, (e (U i)).symm (a i))) := by
  simp [ofEquiv]

theorem ofEquiv_extend (P : StructureMaps N) (e : ∀ U, N U ≃ₗ[R] M U) {V W : Opens X} (h : V ≤ W)
    (a : M V) : (P.ofEquiv e).extend h a = e W (P.extend h ((e V).symm a)) := by
  rw [extend_apply, ofEquiv_map, extend_apply]

theorem ofEquiv_pair (P : StructureMaps N) (e : ∀ U, N U ≃ₗ[R] M U) {U V W : Opens X} (hU : U ≤ W)
    (hV : V ≤ W) (h : Disjoint U V) (a : M U) (b : M V) : (P.ofEquiv e).pair hU hV h a b =
      e W (P.pair hU hV h ((e U).symm a) ((e V).symm b)) := by
  refine (P.ofEquiv_map e _ _).trans (congrArg (fun z => e W (P.map _ (tprod R z))) ?_)
  funext i
  cases i <;> rfl

theorem ofEquiv_unit (P : StructureMaps N) (e : ∀ U, N U ≃ₗ[R] M U) :
    (P.ofEquiv e).unit = e ⊥ P.unit :=
  (P.ofEquiv_map e _ _).trans (congrArg (fun z => e ⊥ (P.map _ (tprod R z))) (funext Empty.rec))

/-- The module is the degree zero of its complex. -/
noncomputable def baseEquiv (N : ModuleCat.{v} R) : (inDegreeZero N).X 0 ≃ₗ[R] N where
  __ := toBase N 0
  invFun := ofBase N 0
  left_inv := ofBase_toBase
  right_inv := toBase_ofBase

end StructureMaps

variable {F : PrefactorizationAlgebra.{v} R X} {U V W : Opens X}

theorem degreeZeroMaps_extend (h : V ≤ W) (a : (F.obj V).X 0) :
    F.degreeZeroMaps.extend h a = (F.extend h).f 0 a := by
  refine (F.degreeZeroMaps.extend_apply h a).trans ((lift.tprod _).trans ?_)
  rw [degreeZeroMul_apply _ _ (List.nodup_singleton ()) fun i => by simp]
  exact listProd_single h _

theorem degreeZeroMaps_pair (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) (a : (F.obj U).X 0)
    (b : (F.obj V).X 0) : F.degreeZeroMaps.pair hU hV h a b = F.mul hU hV h (add_zero 0) a b := by
  refine (lift.tprod _).trans ?_
  rw [degreeZeroMul_apply _ _ (l := [false, true]) (by simp) fun i => by simp]
  exact listProd_pair hU hV h _ _

theorem degreeZeroMaps_unit : F.degreeZeroMaps.unit = F.one := by
  refine (lift.tprod _).trans ?_
  rw [degreeZeroMul_apply _ _ List.nodup_nil fun i => i.elim]
  show F.listProd isFamily_nil = F.one
  rw [listProd, F.extend_refl]
  rfl

open StructureMaps in
/-- **Prefactorization algebras with values in modules are those of the source**: the
prefactorization algebras whose complexes are modules `M U` in degree zero are the systems of
structure maps `⨂ i, M (U i) → M V` as Costello and Gwilliam define them. Their products are these
maps (`PrefactorizationAlgebra.StructureMaps.prod_toAlgebra`). -/
theorem bijOn_toAlgebra (M : Opens X → ModuleCat.{v} R) :
    Set.BijOn (toAlgebra : StructureMaps M → PrefactorizationAlgebra.{v} R X) Set.univ
      {F : PrefactorizationAlgebra.{v} R X | F.obj = fun U => inDegreeZero (M U)} := by
  refine ⟨fun P _ => rfl, StructureMaps.toAlgebra_injective.injOn, fun F hF => ?_⟩
  obtain ⟨obj, extend, er, et, mul, one, dm, em, me, mc, ma, om⟩ := F
  obtain rfl : obj = _ := hF
  let F : PrefactorizationAlgebra.{v} R X := ⟨_, extend, er, et, mul, one, dm, em, me, mc, ma, om⟩
  refine ⟨F.degreeZeroMaps.ofEquiv fun U => baseEquiv (M U), trivial,
    (PrefactorizationAlgebra.mk.injEq ..).mpr ⟨rfl, heq_of_eq ?_, heq_of_eq ?_, heq_of_eq ?_⟩⟩
  · funext U V h
    ext a
    refine (congrArg _ (ofBase_toBase a).symm).trans ((single_map_ofBase _ _).trans ?_)
    refine (congrArg (ofBase (M V) 0) (F.degreeZeroMaps.ofEquiv_extend _ h _)).trans ?_
    refine (ofBase_toBase _).trans ((degreeZeroMaps_extend h _).trans ?_)
    exact congrArg ((F.extend h).f 0) (ofBase_toBase a)
  · funext U V W hU hV h p q r hr
    ext a b
    have h0 {N : ModuleCat.{v} R} {p : ℤ} (hp : p ≠ 0) (x : (inDegreeZero N).X p) : x = 0 := by
      rw [← ofBase_toBase x, toBase_of_ne hp, map_zero]
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · subst hp hq
        obtain rfl : r = 0 := by omega
        refine (congrArg (ofBase (M W) 0) (F.degreeZeroMaps.ofEquiv_pair (fun U => baseEquiv (M U))
          hU hV h (toBase _ 0 a) (toBase _ 0 b))).trans ?_
        refine (ofBase_toBase _).trans ((degreeZeroMaps_pair hU hV h _ _).trans ?_)
        exact congrArg₂ (fun x y => F.mul hU hV h hr x y) (ofBase_toBase a) (ofBase_toBase b)
      · rw [h0 hq b, map_zero, map_zero]
    · rw [h0 hp a, map_zero, map_zero, LinearMap.zero_apply]
  · refine (congrArg (ofBase (M ⊥) 0) (F.degreeZeroMaps.ofEquiv_unit _)).trans ?_
    exact (ofBase_toBase _).trans degreeZeroMaps_unit

end PrefactorizationAlgebra

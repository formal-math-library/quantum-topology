import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.DGModule.Heart
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.DGModule.ScalarEndomorphisms
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.DerivedGeometry.DGModule.UnitHomology
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive

/-!
# Endomorphisms of the module of a rational point

Let `φ : R → S` be a map of semifree algebras, `S` with homology `k` in degree zero alone.  A
module over `R` into which the maps are the maps of the base changes into `S` is the restriction
of scalars of `S`: it has homology in degree zero alone, its endomorphisms are the scalars, and
it receives only the zero map from its positive shifts.

## Main results

* `DerivedGeometry.hom_ext_of_forall_unitShift_comp`: maps of the heart are seen on the algebra.
* `DerivedGeometry.exists_eq_scalarEnd_of_bijective`: the endomorphisms.
* `DerivedGeometry.subsingleton_hom_of_isIteratedSuspension`: maps from the positive shifts.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityFoundations

noncomputable section

namespace DerivedGeometry

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A map from a module without homology in negative degrees to one without homology in positive
degrees is given by its composites with the maps out of the algebra. -/
theorem hom_ext_of_forall_unitShift_comp {x y : (moduleCategory R) _⦋0⦌}
    (hx : ∀ i : ℤ, i < 0 → (moduleOf R x).toDGModule.HomologyVanishes i)
    (hy : ∀ i : ℤ, 0 < i → (moduleOf R y).toDGModule.HomologyVanishes i)
    (θ θ' : hoObj x ⟶ hoObj y)
    (h : ∀ a : hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)) ⟶ hoObj x,
      a ≫ θ = a ≫ θ') : θ = θ' := by
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨Q, rfl⟩ := exists_eq_moduleObject y
  rw [moduleOf_moduleObject] at hx hy
  obtain ⟨c, rfl⟩ := hoClass_bijective.2 θ
  obtain ⟨c', rfl⟩ := hoClass_bijective.2 θ'
  refine congrArg hoClass
    ((SemifreeModule.homologyZeroMap_bijective (IsSemifree.deg_eq_bot R.2) hx hy).1 ?_)
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨f', rfl⟩ := QuotientAddGroup.mk_surjective c'
  refine LinearMap.ext fun v => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientAddGroup.mk_surjective v
  obtain ⟨g, hg⟩ := SemifreeModule.exists_hom_unitShift hz
  obtain rfl : g.toLinearMap
      (((SemifreeModule.unit R.1.obj).shift 0).gen PUnit.unit).val = z := hg PUnit.unit
  exact congrArg (unitEvaluation R 0 Q) (hoClass_bijective.1 ((hoClass_homComp _ _).trans
    ((h (hoClass (DGModule.homClass (DGModule.homCycleOfHom g)))).trans
      (hoClass_homComp _ _).symm)))

/-- A scalar after a map passes through base change to a scalar of the ground ring after it. -/
theorem map_comp_scalarEnd_comp (φ : R.1 ⟶ S.1) {W X : hoFunctor.obj (moduleCategory R)}
    (a : W ⟶ X) (d : k) {Z : hoFunctor.obj (moduleCategory S)}
    (ε : (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.obj X ⟶ Z) :
    (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map
        (a ≫ scalarEnd (algebraMap k R.1.zeroHomology d) X) ≫ ε =
      ((hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map a ≫ ε) ≫
        scalarEnd (algebraMap k S.1.zeroHomology d) Z := by
  rw [Functor.map_comp, Category.assoc, map_baseChange_scalarEnd, AlgHom.commutes,
    ← scalarEnd_naturality, Category.assoc]

/-- **The module of a rational point**: a module into which the maps are the maps of the base
changes into `S` has homology in degree zero alone and only the scalars as endomorphisms. -/
theorem exists_eq_scalarEnd_of_bijective (φ : R.1 ⟶ S.1)
    (hk : Function.Bijective (algebraMap k S.1.zeroHomology))
    (hS : ∀ i : ℤ, i ≠ 0 → (SemifreeModule.unit S.1.obj).toDGModule.HomologyVanishes i)
    {x : (moduleCategory R) _⦋0⦌}
    (ε : (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.obj (hoObj x) ⟶
      hoObj (unitObject S))
    (hε : ∀ W, Function.Bijective fun a : W ⟶ hoObj x =>
      (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map a ≫ ε) :
    (∀ i : ℤ, i ≠ 0 → (moduleOf R x).toDGModule.HomologyVanishes i) ∧
      ∀ θ : hoObj x ⟶ hoObj x, ∃ c : k,
        θ = scalarEnd (algebraMap k R.1.zeroHomology c) (hoObj x) := by
  let : Preadditive (hoFunctor.obj (moduleCategory R)) :=
    hoPreadditive (isStableCategory_moduleCategory R)
  let : Preadditive (hoFunctor.obj (moduleCategory S)) :=
    hoPreadditive (isStableCategory_moduleCategory S)
  let F := (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  have hv : ∀ i : ℤ, i ≠ 0 → (moduleOf R x).toDGModule.HomologyVanishes i := by
    obtain ⟨P, rfl⟩ := exists_eq_moduleObject x
    intro i hi
    rw [moduleOf_moduleObject, ← forall_hom_shift_unit_eq_zero_iff R i P]
    refine fun f => (hε _).1 ((cancel_epi (moduleBaseChangeUnitShiftIso φ i).hom).1 ?_)
    exact ((forall_hom_shift_unit_eq_zero_iff S i _).2 (hS i hi) _).trans
      ((forall_hom_shift_unit_eq_zero_iff S i _).2 (hS i hi) _).symm
  refine ⟨hv, fun θ => ?_⟩
  let j : F.obj (hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0))) ≅
      hoObj (unitObject S) :=
    (moduleBaseChangeUnitShiftIso φ 0).symm ≪≫ unitShiftZeroIso.symm
  obtain ⟨a₀, ha₀⟩ := (hε _).2 j.hom
  have key : ∀ a : hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)) ⟶ hoObj x,
      ∃ d : k, a = a₀ ≫ scalarEnd (algebraMap k R.1.zeroHomology d) _ := fun a => by
    obtain ⟨t, ht⟩ := (bijective_scalarEnd_unitObject (R := S)).2 (j.inv ≫ F.map a ≫ ε)
    obtain ⟨d, rfl⟩ := hk.2 t
    refine ⟨d, (hε _).1 ?_⟩
    change F.map a ≫ ε = F.map (a₀ ≫ scalarEnd _ _) ≫ ε
    rw [map_comp_scalarEnd_comp, show F.map a₀ ≫ ε = j.hom from ha₀]
    exact (j.inv_comp_eq.1 ht.symm)
  obtain ⟨c, hc⟩ := key (a₀ ≫ θ)
  refine ⟨c, hom_ext_of_forall_unitShift_comp (fun i hi => hv i hi.ne) (fun i hi => hv i hi.ne')
    _ _ fun a => ?_⟩
  obtain ⟨d, rfl⟩ := key a
  rw [scalarEnd_naturality, Category.assoc, hc, Category.assoc]

/-- An iterated suspension raises the degrees of homology. -/
theorem homologyVanishes_of_isIteratedSuspension (m : ℕ) {x y : (moduleCategory R) _⦋0⦌}
    (h : IsIteratedSuspension (moduleCategory R) m x y) (i : ℤ)
    (hx : (moduleOf R x).toDGModule.HomologyVanishes (i - m)) :
    (moduleOf R y).toDGModule.HomologyVanishes i := by
  induction m generalizing x with
  | zero =>
    obtain ⟨e⟩ := h
    exact homologyVanishes_moduleOf_of_iso e (by simpa using hx)
  | succ m ih =>
    obtain ⟨z, hz, hzy⟩ := h
    refine ih hzy ((homologyVanishes_iff_of_isSuspension hz _).2 ?_)
    rwa [show i - (m : ℤ) - 1 = i - ((m + 1 : ℕ) : ℤ) by push_cast; ring]

/-- A module with homology in degree zero alone receives only the zero map from its positive
shifts. -/
theorem subsingleton_hom_of_isIteratedSuspension {m : ℕ} (hm : m ≠ 0)
    {x y : (moduleCategory R) _⦋0⦌} (h : IsIteratedSuspension (moduleCategory R) m x y)
    (hx : ∀ i : ℤ, i ≠ 0 → (moduleOf R x).toDGModule.HomologyVanishes i) :
    Subsingleton (hoObj y ⟶ hoObj x) := by
  let : Preadditive (hoFunctor.obj (moduleCategory R)) :=
    hoPreadditive (isStableCategory_moduleCategory R)
  have hy : ∀ i : ℤ, i ≤ 0 → (moduleOf R y).toDGModule.HomologyVanishes i := fun i hi =>
    homologyVanishes_of_isIteratedSuspension m h i (hx _ (by omega))
  refine ⟨fun f g => hom_ext_of_forall_unitShift_comp (fun i hi => hy i hi.le)
    (fun i hi => hx i hi.ne') f g fun a => ?_⟩
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject y
  have h₀ := hy 0 le_rfl
  rw [moduleOf_moduleObject] at h₀
  have ha : a = 0 := (forall_hom_shift_unit_eq_zero_iff R 0 P).2 h₀ a
  rw [ha, Limits.zero_comp, Limits.zero_comp]

end DerivedGeometry

end

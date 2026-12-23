import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.DGHom.Derivation
import Canon.Lemmas.DerivedGeometry.SingularSupport.CellOperators

/-!
# Subcomplexes of a base change to a cell extension

When the cells are attached along cycles of `B`, the monomials in a set of the new generators
span a subcomplex of the extension, and the combinations with such coefficients a subcomplex of
the base change of a semifree module.

* `DerivedGeometry.CellExtension.moduleIn`: the subcomplex.
* `DerivedGeometry.CellExtension.exists_primitive_moduleIn_empty`: the one without generators.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

open FreeExtension (monomialsIn)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (E : CellExtension B)
  (F : SemifreeModule B.obj)

/-- The combinations with coefficients in the monomials of a set of generators. -/
noncomputable def moduleIn (s : Set E.Index) :
    AddSubgroup (F.baseChange E.incl.hom).toDGModule.carrier where
  carrier := {x | ∀ i,
    (show F.basis →₀ FreeExtension B E.degree from x) i ∈ monomialsIn B E.degree s}
  zero_mem' _ := zero_mem _
  add_mem' hx hy i := add_mem (hx i) (hy i)
  neg_mem' hx i := neg_mem (hx i)

variable {E F} {s : Set E.Index}

theorem mem_moduleIn_univ (x : (F.baseChange E.incl.hom).toDGModule.carrier) :
    x ∈ E.moduleIn F Set.univ := fun _ => FreeExtension.mem_monomialsIn_univ _

theorem incl_mem_monomialsIn (a : B.obj.carrier) :
    E.incl.hom.toAlgHom a ∈ monomialsIn B E.degree s :=
  FreeExtension.monomial_mem_monomialsIn (by simp) a

theorem smul_mem_moduleIn {a : E.total.obj.carrier} (ha : a ∈ monomialsIn B E.degree s)
    {x : (F.baseChange E.incl.hom).toDGModule.carrier} (hx : x ∈ E.moduleIn F s) :
    a • x ∈ E.moduleIn F s :=
  fun i => FreeExtension.mul_mem_monomialsIn ha (hx i)

theorem toBaseChange_mem_moduleIn (x : F.basis →₀ B.obj.carrier) :
    F.toBaseChange E.incl.hom x ∈ E.moduleIn F s :=
  fun i => incl_mem_monomialsIn (x i)

theorem twist_mem_monomialsIn {p : E.total.obj.carrier}
    (hp : p ∈ monomialsIn B E.degree s) :
    Twist.twist E.total.obj p ∈ monomialsIn B E.degree s := by
  refine FreeExtension.monomialsIn_induction
    (C := fun p => Twist.twist E.total.obj p ∈ monomialsIn B E.degree s) hp
    (by rw [show Twist.twist E.total.obj (0 : FreeExtension B E.degree) = 0 from map_zero _]
        exact zero_mem _)
    (fun p q h h' => by
      rw [show Twist.twist E.total.obj (p + q) =
        (Twist.twist E.total.obj p + Twist.twist E.total.obj q :
          FreeExtension B E.degree) from map_add _ p q]
      exact add_mem h h') fun e i a ha he => ?_
  have h := Twist.twist_apply (A := E.total.obj)
    (show (FreeExtension.monomial B E.degree e a : E.total.obj.carrier) ∈ E.total.obj.deg _ from
      FreeExtension.monomial_mem_deg ha rfl)
  rw [h]
  exact zsmul_mem (FreeExtension.monomial_mem_monomialsIn he a) _

variable (hval : ∀ i, E.val i ∈ monomialsIn B E.degree ∅)
include hval

theorem d_mem_monomialsIn {p : E.total.obj.carrier} (hp : p ∈ monomialsIn B E.degree s) :
    E.total.obj.d p ∈ monomialsIn B E.degree s := by
  refine FreeExtension.monomialsIn_induction_mul
    (C := fun p => FreeExtension.deriv E.val_mem p ∈ monomialsIn B E.degree s) hp
    (fun p q h h' => by rw [map_add]; exact add_mem h h')
    (fun c p h => by rw [map_zsmul]; exact zsmul_mem h c)
    (fun i a _ => by
      rw [FreeExtension.deriv_coeff]
      exact FreeExtension.monomial_mem_monomialsIn (by simp) _) fun l hl q hq h => ?_
  rw [FreeExtension.deriv_mul E.val_mem q (FreeExtension.gen_mem l), FreeExtension.deriv_gen]
  refine add_mem (FreeExtension.mul_mem_monomialsIn
    (FreeExtension.monomialsIn_mono (Set.empty_subset s) (hval l)) hq) (zsmul_mem ?_ _)
  refine FreeExtension.mul_mem_monomialsIn
    (FreeExtension.monomial_mem_monomialsIn (fun x hx => ?_) 1) h
  rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finset.mem_coe.1 hx))]

theorem d_mem_moduleIn {x : (F.baseChange E.incl.hom).toDGModule.carrier}
    (hx : x ∈ E.moduleIn F s) : (F.baseChange E.incl.hom).toDGModule.d x ∈ E.moduleIn F s := by
  let x' : F.basis →₀ E.total.obj.carrier := x
  let d : (F.basis →₀ E.total.obj.carrier) →+ (F.basis →₀ E.total.obj.carrier) :=
    SemifreeModule.extendD E.total.obj (F.baseChange E.incl.hom).differential
  change ∀ i, (d x') i ∈ monomialsIn B E.degree s
  intro i
  rw [← x'.sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Submodule.sum_mem (monomialsIn B E.degree s) fun j _ => ?_
  classical
  have h := SemifreeModule.extendD_single (F.baseChange E.incl.hom).differential j (x' j)
  rw [show d (Finsupp.single j (x' j)) = _ from h]
  change Finsupp.single (α := F.basis) j (E.total.obj.d (x' j)) i +
    Twist.twist E.total.obj (x' j) * E.incl.hom.toAlgHom (F.differential j i) ∈ _
  rw [Finsupp.single_apply]
  refine add_mem (s := monomialsIn B E.degree s) ?_ ?_
  · split_ifs
    · exact d_mem_monomialsIn hval (hx j)
    · exact zero_mem _
  · exact FreeExtension.mul_mem_monomialsIn (twist_mem_monomialsIn (hx j)) (incl_mem_monomialsIn _)

omit hval

/-- A homogeneous cycle without new generators is one of `F`, and bounds there if that does. -/
theorem exists_primitive_moduleIn_empty {m : ℤ} (hF : F.toDGModule.HomologyVanishes m)
    {x : (F.baseChange E.incl.hom).toDGModule.carrier} (hx : x ∈ E.moduleIn F ∅)
    (hxm : x ∈ (F.baseChange E.incl.hom).toDGModule.deg m)
    (hdx : (F.baseChange E.incl.hom).toDGModule.d x = 0) :
    ∃ w ∈ E.moduleIn F (∅ : Set E.Index), w ∈ (F.baseChange E.incl.hom).toDGModule.deg (m + 1) ∧
      (F.baseChange E.incl.hom).toDGModule.d w = x := by
  let c₀ : E.total.obj.carrier →ₗ[k] B.obj.carrier :=
    FreeExtension.coeff (B := B) (n := E.degree) ⟨0, FreeExtension.isAllowed_zero⟩
  let x' : F.basis →₀ E.total.obj.carrier := x
  let y : F.basis →₀ B.obj.carrier := x'.mapRange c₀ (map_zero c₀)
  have hy : F.toBaseChange E.incl.hom y = x' := Finsupp.ext fun i => by
    obtain ⟨a, ha⟩ := FreeExtension.exists_eq_monomial_zero (hx i)
    change FreeExtension.monomial B E.degree 0 (FreeExtension.coeff _ _) = _
    rw [← show (FreeExtension.monomial B E.degree 0 a) = x' i from ha,
      FreeExtension.coeff_monomial_self ⟨0, FreeExtension.isAllowed_zero⟩]
  have hinj : Function.Injective (F.toBaseChange E.incl.hom) :=
    Finsupp.mapRange_injective _ (map_zero _) fun a b h => by
      exact (FreeExtension.coeff_monomial_self ⟨0, FreeExtension.isAllowed_zero⟩ a).symm.trans
        ((congrArg c₀ h).trans
          (FreeExtension.coeff_monomial_self ⟨0, FreeExtension.isAllowed_zero⟩ b))
  have hym : y ∈ F.toDGModule.deg m := fun i => by
    have h : c₀ (x' i) ∈ B.obj.deg _ := (FreeExtension.mem_deg.1 (hxm i)) _
    rwa [FreeExtension.weight_zero, Nat.cast_zero, sub_zero] at h
  have hdy : F.toDGModule.d y = 0 := hinj (by
    refine ((F.toBaseChange_d E.incl.hom y).trans ?_).trans (map_zero _).symm
    exact (congrArg _ hy).trans hdx)
  obtain ⟨w, hw, hdw⟩ := hF (AddSubgroup.mem_inf.2 ⟨hym, hdy⟩)
  exact ⟨F.toBaseChange E.incl.hom w, toBaseChange_mem_moduleIn w,
    F.toBaseChange_mem E.incl.hom hw,
    ((F.toBaseChange_d E.incl.hom w).symm.trans (congrArg _ hdw)).trans hy⟩

end DerivedGeometry.CellExtension

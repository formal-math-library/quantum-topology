import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# The action of a cycle on homology

A homogeneous cycle of a dg algebra acts on the homology of every dg module, naturally, and a
quasi-isomorphism is an isomorphism for this action.

## Main definitions and results

* `ComplementaryLemmas.homologyMul`: the action of a cycle on homology;
* `ComplementaryLemmas.homologyMulFunctor`: the action, as a functor of the module;
* `ComplementaryLemmas.isIso_homologyMulFunctor_map`: its value at a quasi-isomorphism.
-/

universe u v

open CategoryTheory DerivedGeometry

namespace ComplementaryLemmas

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N P : DGModule A}

/-- The map on homology of a map that preserves cycles and boundaries. -/
def homologyLift (M N : DGModule A) {m n : ℤ} (f : M.carrier →+ N.carrier)
    (hc : ∀ x ∈ M.cycles m, f x ∈ N.cycles n) (hb : ∀ x ∈ M.boundaries m, f x ∈ N.boundaries n) :
    M.homology m →+ N.homology n :=
  QuotientAddGroup.map _ _ ((f.comp (M.cycles m).subtype).codRestrict (N.cycles n)
    fun x => hc x.1 x.2) fun x hx => hb x.1 hx

/-- The map on homology of a map of dg modules. -/
def homologyHom (f : M ⟶ N) (n : ℤ) : M.homology n →+ N.homology n :=
  homologyLift M N f.toLinearMap.toAddMonoidHom (fun _ => DGModule.map_mem_cycles f)
    fun _ => DGModule.map_mem_boundaries f

/-- The class of a cycle is zero when the cycle is a boundary. -/
theorem homology_mk_eq_zero {n : ℤ} (x : M.cycles n) :
    (QuotientAddGroup.mk x : M.homology n) = 0 ↔ x.1 ∈ M.boundaries n :=
  QuotientAddGroup.eq_zero_iff x

/-- A quasi-isomorphism is bijective on homology. -/
theorem bijective_homologyHom {f : M ⟶ N} (hf : DGModule.quasiIsomorphisms A f) (n : ℤ) :
    Function.Bijective (homologyHom f n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact (homology_mk_eq_zero x).2
      ((hf n).2 x.1 x.2 ((homology_mk_eq_zero ⟨_, DGModule.map_mem_cycles f x.2⟩).1 hc))
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨x, hx, h⟩ := (hf n).1 y.1 y.2
    refine ⟨QuotientAddGroup.mk ⟨x, hx⟩, sub_eq_zero.1 ?_⟩
    exact (homology_mk_eq_zero (⟨_, DGModule.map_mem_cycles f hx⟩ - y)).2 h

variable {m : ℤ} {a : A.carrier} (ha : a ∈ A.deg m) (hda : A.d a = 0)

include ha hda in
theorem d_smul_of_cycle (M : DGModule A) (x : M.carrier) :
    M.d (a • x) = (m.negOnePow : ℤ) • (a • M.d x) := by
  rw [M.d_smul x ha, hda, zero_smul, zero_add]

/-- The action of a cycle on the homology of a dg module. -/
def homologyMul (M : DGModule A) (n : ℤ) : M.homology n →+ M.homology (m + n) :=
  homologyLift M M (DistribSMul.toAddMonoidHom M.carrier a)
    (fun x hx => ⟨M.smul_mem ha hx.1, (d_smul_of_cycle ha hda M x).trans (by
      rw [show M.d x = 0 from hx.2, smul_zero, smul_zero])⟩)
    fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨(m.negOnePow : ℤ) • (a • y), ?_, ?_⟩
      · rw [add_assoc]
        exact zsmul_mem (M.smul_mem ha hy) _
      · rw [map_zsmul, d_smul_of_cycle ha hda, smul_smul, ← Units.val_mul, Int.units_mul_self,
          Units.val_one, one_smul]
        rfl

/-- A cycle acts as zero on a class when the product is a boundary. -/
theorem homologyMul_mk_eq_zero {n : ℤ} (x : M.cycles n) :
    homologyMul ha hda M n (QuotientAddGroup.mk x) = 0 ↔ a • x.1 ∈ M.boundaries (m + n) :=
  homology_mk_eq_zero _

/-- The action of a cycle on homology, as a functor of the dg module. -/
def homologyMulFunctor (n : ℤ) : DGModule A ⥤ Arrow AddCommGrpCat.{u} where
  obj M := Arrow.mk (AddCommGrpCat.ofHom (homologyMul ha hda M n))
  map f := Arrow.homMk (AddCommGrpCat.ofHom (homologyHom f n))
    (AddCommGrpCat.ofHom (homologyHom f (m + n))) (by
      ext c
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
      exact congrArg QuotientAddGroup.mk (Subtype.ext (f.toLinearMap.map_smul a x.1).symm))
  map_id M := by
    ext c <;> obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c <;> rfl
  map_comp f g := by
    ext c <;> obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c <;> rfl

/-- A quasi-isomorphism is an isomorphism for the action of a cycle on homology. -/
theorem isIso_homologyMulFunctor_map {f : M ⟶ N} (hf : DGModule.quasiIsomorphisms A f) (n : ℤ) :
    IsIso ((homologyMulFunctor ha hda n).map f) := by
  have h (j : ℤ) : IsIso (AddCommGrpCat.ofHom (homologyHom f j)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_homologyHom hf j)
  have h₁ : IsIso ((homologyMulFunctor ha hda n).map f).left := h n
  have h₂ : IsIso ((homologyMulFunctor ha hda n).map f).right := h (m + n)
  exact Arrow.isIso_of_isIso_left_of_isIso_right _

end ComplementaryLemmas

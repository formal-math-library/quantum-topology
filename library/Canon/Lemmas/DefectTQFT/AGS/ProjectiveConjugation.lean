import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Equiv

/-!
# Projective automorphisms of a vector space and conjugations of its endomorphisms

Over a field the central automorphisms of a vector space are the scalars.  Hence automorphisms
have the same class modulo the centre exactly when they conjugate endomorphisms alike, and then
differ by a scalar.

## Main definitions

* `DefectTQFT.projectiveConj`: conjugation as a map on the classes.
* `DefectTQFT.projectiveCongr`: the classes along an isomorphism of vector spaces.

## Main results

* `DefectTQFT.exists_smul_of_conj_eq`, `DefectTQFT.mk_eq_mk_iff_conj`.
-/

namespace DefectTQFT

variable {k V V' : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- A central automorphism is a scalar. -/
theorem exists_eq_smul_of_mem_center {z : V ≃ₗ[k] V} (hz : z ∈ Subgroup.center (V ≃ₗ[k] V)) :
    ∃ a : k, z.toLinearMap = a • (1 : Module.End k V) := by
  refine LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent fun v hv => ?_
  rw [LinearIndependent.pair_iff' (fun h => by simpa [h] using hv.ne_zero 0)] at hv
  obtain ⟨d, hd, hd'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show z v ∉ Submodule.span k {v} from fun h => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
      exact hv a ha) inferInstance
  have hdv : d v = 0 := by
    have h := Submodule.mem_map_of_mem (f := d) (Submodule.mem_span_singleton_self v)
    rwa [hd', Submodule.mem_bot] at h
  have key : LinearMap.transvection d v (z v) = z (LinearMap.transvection d v v) :=
    LinearEquiv.congr_fun (Subgroup.mem_center_iff.1 hz (LinearEquiv.transvection hdv)) v
  simp [LinearMap.transvection.apply, hdv] at key
  rcases key with key | rfl
  · exact hd key
  · exact hv 0 (by simp)

/-- **Equal conjugations differ by a scalar.** -/
theorem exists_smul_of_conj_eq {h h' : V ≃ₗ[k] V} (e : h.conj = h'.conj) :
    ∃ a : k, a ≠ 0 ∧ h'.toLinearMap = a • h.toLinearMap := by
  have hz : h.symm.trans h' ∈ Subgroup.center (V ≃ₗ[k] V) := Subgroup.mem_center_iff.2 fun g =>
    LinearEquiv.ext fun v => by
      have := LinearMap.congr_fun (LinearEquiv.congr_fun e (h.symm.conj g.toLinearMap))
        (h' (h.symm v))
      simpa [LinearEquiv.conj_apply] using this
  obtain ⟨a, ha⟩ := exists_eq_smul_of_mem_center hz
  have hv : ∀ v, h' v = a • h v := fun v => by simpa using LinearMap.congr_fun ha (h v)
  rcases eq_or_ne a 0 with rfl | ha0
  · refine ⟨1, one_ne_zero, LinearMap.ext fun v => ?_⟩
    have : v = 0 := h'.injective (by simp [hv])
    simp [this]
  · exact ⟨a, ha0, LinearMap.ext hv⟩

/-- Automorphisms that differ by a scalar have the same class. -/
theorem mk_eq_mk_of_smul {h h' : V ≃ₗ[k] V} {a : k} (e : ∀ v, h' v = a • h v) :
    (QuotientGroup.mk h : (V ≃ₗ[k] V) ⧸ Subgroup.center (V ≃ₗ[k] V)) = QuotientGroup.mk h' := by
  refine QuotientGroup.eq.2 (Subgroup.mem_center_iff.2 fun g => LinearEquiv.ext fun v => ?_)
  show g (h.symm (h' v)) = h.symm (h' (g v))
  simp [e]

/-- **The classes modulo the centre are the conjugations.** -/
theorem mk_eq_mk_iff_conj {h h' : V ≃ₗ[k] V} :
    (QuotientGroup.mk h : (V ≃ₗ[k] V) ⧸ Subgroup.center (V ≃ₗ[k] V)) = QuotientGroup.mk h' ↔
      h.conj = h'.conj := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have hz := QuotientGroup.eq.1 e
    obtain ⟨a, ha⟩ := exists_eq_smul_of_mem_center hz
    have hv : ∀ v, h' v = a • h v := fun v => by
      simpa [LinearEquiv.mul_apply] using congrArg h (LinearMap.congr_fun ha v)
    refine LinearEquiv.ext fun x => LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := h'.surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply, h'.symm_apply_apply]
    conv_lhs => rw [hv w]
    simp [hv]
  · obtain ⟨a, -, ha⟩ := exists_smul_of_conj_eq e
    exact mk_eq_mk_of_smul (LinearMap.congr_fun ha)

variable (k V) in
/-- Conjugation of endomorphisms by a class of automorphisms. -/
noncomputable def projectiveConj :
    (V ≃ₗ[k] V) ⧸ Subgroup.center (V ≃ₗ[k] V) →* (Module.End k V ≃ₐ[k] Module.End k V) :=
  QuotientGroup.lift _
    { toFun := fun h => h.conjAlgEquiv k
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    fun h hh => AlgEquiv.ext fun x => by
      have e : (QuotientGroup.mk h : (V ≃ₗ[k] V) ⧸ Subgroup.center (V ≃ₗ[k] V)) =
          QuotientGroup.mk 1 :=
        (QuotientGroup.eq_one_iff h).2 hh
      exact LinearEquiv.congr_fun (mk_eq_mk_iff_conj.1 e) x

/-- The conjugation by a class. -/
theorem projectiveConj_mk (h : V ≃ₗ[k] V) (x : Module.End k V) :
    projectiveConj k V (QuotientGroup.mk h) x = h.conj x :=
  rfl

/-- The conjugations separate the classes. -/
theorem projectiveConj_injective : Function.Injective (projectiveConj k V) := fun p q h => by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
  exact mk_eq_mk_iff_conj.2 (LinearEquiv.ext fun x => AlgEquiv.congr_fun h x)

/-- An isomorphism of vector spaces carries the classes of automorphisms along. -/
noncomputable def projectiveCongr (L : V ≃ₗ[k] V') :
    (V ≃ₗ[k] V) ⧸ Subgroup.center (V ≃ₗ[k] V) ≃*
      (V' ≃ₗ[k] V') ⧸ Subgroup.center (V' ≃ₗ[k] V') :=
  QuotientGroup.congr _ _
    { toFun := fun h => L.symm ≪≫ₗ h ≪≫ₗ L
      invFun := fun h => L ≪≫ₗ h ≪≫ₗ L.symm
      left_inv := fun h => LinearEquiv.ext fun v => by simp
      right_inv := fun h => LinearEquiv.ext fun v => by simp
      map_mul' := fun h h' => LinearEquiv.ext fun v => by simp [LinearEquiv.mul_apply] }
    (by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact MulEquivClass.apply_mem_center _ hy
      · intro hz
        exact ⟨_, MulEquivClass.apply_mem_center _ hz, MulEquiv.apply_symm_apply _ z⟩)

/-- The class carried along. -/
theorem projectiveCongr_mk (L : V ≃ₗ[k] V') (h : V ≃ₗ[k] V) :
    projectiveCongr L (QuotientGroup.mk h) = QuotientGroup.mk (L.symm ≪≫ₗ h ≪≫ₗ L) :=
  rfl

end DefectTQFT

/-
Ring elements that kill the torsion of the homology of a free complex.
-/
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.CharP.Two

/-!
# Killing the torsion of a free complex

Let `d` be a differential on a free module of finite rank over a principal ideal domain.  An
element `r` kills the torsion of the cokernel, which is that of the homology, exactly when the
multiplication by `r` is homotopic to a multiple `r π` of a map `π` that vanishes on boundaries
and has its values in the cycles.  In characteristic two such homotopies of two complexes give
one for their tensor product.

## Main results

* `Checks.TorsionHomotopy.exists_homotopy`, `Checks.TorsionHomotopy.smul_mem_range`: the
  equivalence.
* `Checks.TorsionHomotopy.tensor_smul_mem_range`: the tensor product.
* `Checks.TorsionHomotopy.transpose_smul_mem_range`: the transposed matrix.
-/

open TensorProduct

namespace Checks.TorsionHomotopy

variable {R V W : Type*} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- An element kills the torsion of a quotient exactly when it carries into the submodule
whatever some nonzero element carries into it. -/
theorem forall_torsion_quotient_iff {N : Submodule R V} {r : R} :
    (∀ x ∈ Submodule.torsion R (V ⧸ N), r • x = 0) ↔
      ∀ (p : R) (z : V), p ≠ 0 → p • z ∈ N → r • z ∈ N := by
  refine ⟨fun h p z hp hz => ?_, fun h x hx => ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    refine h _ ((Submodule.mem_torsion_iff _).2 ⟨⟨p, mem_nonZeroDivisors_of_ne_zero hp⟩, ?_⟩)
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hz
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨p, hp⟩ := (Submodule.mem_torsion_iff _).1 hx
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hp
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact h _ z (nonZeroDivisors.ne_zero p.2) hp

/-- **A homotopy from an element that kills the torsion.** -/
theorem exists_homotopy [IsPrincipalIdealRing R] [Module.Finite R V] [Module.IsTorsionFree R V]
    (d : V →ₗ[R] V)
    (hdd : ∀ z, d (d z) = 0) {r : R}
    (hr : ∀ (p : R) (z : V), p ≠ 0 → p • z ∈ LinearMap.range d → r • z ∈ LinearMap.range d) :
    ∃ h π : V →ₗ[R] V, (∀ z, d (h z) + h (d z) + r • π z = r • z) ∧ (∀ z, d (π z) = 0) ∧
      ∀ z, π (d z) = 0 := by
  -- the projection `σ` on the saturation of the boundaries
  let T := Submodule.torsion R (V ⧸ LinearMap.range d)
  let q : V →ₗ[R] (V ⧸ LinearMap.range d) ⧸ T := T.mkQ ∘ₗ (LinearMap.range d).mkQ
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id
    (T.mkQ_surjective.comp (Submodule.mkQ_surjective _))
  let σ : V →ₗ[R] V := LinearMap.id - s ∘ₗ q
  have hσ : ∀ z, ∃ p : R, p ≠ 0 ∧ p • σ z ∈ LinearMap.range d := fun z => by
    have h : q (σ z) = 0 := by
      have := LinearMap.congr_fun hs (q z)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      simp only [σ, LinearMap.sub_apply, LinearMap.id_apply, map_sub, LinearMap.comp_apply, this,
        sub_self]
    obtain ⟨p, hp⟩ := (Submodule.mem_torsion_iff _).1 ((Submodule.Quotient.mk_eq_zero T).1 h)
    refine ⟨p, nonZeroDivisors.ne_zero p.2, (Submodule.Quotient.mk_eq_zero _).1 ?_⟩
    rw [Submodule.Quotient.mk_smul]
    exact hp
  have hdσ : ∀ z, d (σ z) = 0 := fun z => by
    obtain ⟨p, hp, u, hu⟩ := hσ z
    have h := congrArg d hu
    rw [hdd, map_smul] at h
    exact (smul_eq_zero.1 h.symm).resolve_left hp
  have hσd : ∀ z, σ (d z) = d z := fun z => by
    have h : (LinearMap.range d).mkQ (d z) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨z, rfl⟩
    simp only [σ, q, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, h, map_zero,
      sub_zero]
  -- a section `k` of the differential with `σ k = 0`
  obtain ⟨k, hk⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    d.surjective_rangeRestrict
  replace hk : ∀ w, d (k w) = w := fun w => congrArg Subtype.val (LinearMap.congr_fun hk w)
  let k' : LinearMap.range d →ₗ[R] V := k - σ ∘ₗ k
  have hk' : ∀ w, d (k' w) = w := fun w => by simp [k', hdσ, hk]
  let g : V →ₗ[R] LinearMap.range d := LinearMap.codRestrict _ (r • σ) fun z => by
    obtain ⟨p, hp, hz⟩ := hσ z
    exact hr p _ hp hz
  have hg : ∀ z, ((g z : LinearMap.range d) : V) = r • σ z := fun z => rfl
  have hgd : ∀ z, g (d z) = r • d.rangeRestrict z := fun z => Subtype.ext (by
    rw [hg, hσd]
    rfl)
  refine ⟨k' ∘ₗ g, LinearMap.id - σ - k' ∘ₗ d.rangeRestrict, fun z => ?_, fun z => ?_,
    fun z => ?_⟩
  · simp only [LinearMap.comp_apply, hk', hg, hgd, map_smul, LinearMap.sub_apply,
      LinearMap.id_apply, smul_sub]
    abel
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hdσ, LinearMap.comp_apply, hk']
    simp
  · have h : d.rangeRestrict (d z) = 0 := Subtype.ext (hdd z)
    simp only [LinearMap.sub_apply, LinearMap.id_apply, hσd, LinearMap.comp_apply, h, map_zero,
      sub_self]

/-- **Such a homotopy kills the torsion.** -/
theorem smul_mem_range [Module.IsTorsionFree R V] {d h π : V →ₗ[R] V}
    (hdd : ∀ z, d (d z) = 0) {r : R} (hh : ∀ z, d (h z) + h (d z) + r • π z = r • z)
    (hπ : ∀ z, π (d z) = 0) {p : R} {z : V} (hp : p ≠ 0) (hz : p • z ∈ LinearMap.range d) :
    r • z ∈ LinearMap.range d := by
  obtain ⟨u, hu⟩ := hz
  refine ⟨h z, ?_⟩
  have h1 := hh (p • z)
  rw [← hu, hdd, map_zero, add_zero, hπ, smul_zero, add_zero, hu, map_smul, map_smul,
    smul_comm] at h1
  exact smul_right_injective _ hp h1

/-- **The tensor product of two complexes in characteristic two.**  An element that kills the
torsion of both kills that of the tensor product. -/
theorem tensor_smul_mem_range [CharP R 2] [IsPrincipalIdealRing R] [Module.Finite R V]
    [Module.IsTorsionFree R V] [Module.Finite R W] [Module.IsTorsionFree R W] {d : V →ₗ[R] V}
    {e : W →ₗ[R] W} (hdd : ∀ z, d (d z) = 0) (hee : ∀ z, e (e z) = 0) {r : R}
    (hd : ∀ (p : R) (z : V), p ≠ 0 → p • z ∈ LinearMap.range d → r • z ∈ LinearMap.range d)
    (he : ∀ (p : R) (z : W), p ≠ 0 → p • z ∈ LinearMap.range e → r • z ∈ LinearMap.range e)
    {p : R} {t : V ⊗[R] W} (hp : p ≠ 0)
    (ht : p • t ∈ LinearMap.range (d.rTensor W + e.lTensor V)) :
    r • t ∈ LinearMap.range (d.rTensor W + e.lTensor V) := by
  obtain ⟨h, π, hh, hdπ, hπd⟩ := exists_homotopy d hdd hd
  obtain ⟨h', π', hh', -, hπe⟩ := exists_homotopy e hee he
  have h2 : ∀ a : V ⊗[R] W, a + a = 0 := fun a => by
    rw [← two_smul R, CharTwo.two_eq_zero, zero_smul]
  refine smul_mem_range (h := h.rTensor W + TensorProduct.map π h') (π := TensorProduct.map π π')
    (fun z => ?_) (fun z => ?_) (fun z => ?_) hp ht
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | tmul x y => simp [hdd, hee, h2]
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, smul_add] at ha hb ⊢
      rw [← ha, ← hb]
      abel
    | tmul x y =>
      have h3 := congrArg (· ⊗ₜ[R] y) (hh x)
      have h4 := congrArg (π x ⊗ₜ[R] ·) (hh' y)
      simp only [add_tmul, tmul_add, smul_tmul', tmul_smul] at h3 h4
      simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add,
        TensorProduct.map_tmul, hdπ, hπd, zero_tmul, zero_add, smul_tmul']
      rw [← h3, ← h4, ← sub_eq_zero]
      refine Eq.trans ?_ (h2 (h x ⊗ₜ[R] e y))
      abel
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | tmul x y => simp [hπd, hπe]

/-- **The transposed complex.**  An element that kills the torsion of a differential of a free
module kills that of every differential with the transposed matrix. -/
theorem transpose_smul_mem_range [IsPrincipalIdealRing R] {ι : Type*} [Finite ι] (σ : ι ≃ ι)
    {d d' : (ι →₀ R) →ₗ[R] ι →₀ R} (hdd : ∀ z, d (d z) = 0) (hdd' : ∀ z, d' (d' z) = 0)
    (ht : ∀ x y, d' (Finsupp.single (σ y) 1) (σ x) = d (Finsupp.single x 1) y) {r : R}
    (hr : ∀ (p : R) (z : ι →₀ R), p ≠ 0 → p • z ∈ LinearMap.range d → r • z ∈ LinearMap.range d)
    {p : R} {z : ι →₀ R} (hp : p ≠ 0) (hz : p • z ∈ LinearMap.range d') :
    r • z ∈ LinearMap.range d' := by
  obtain ⟨h, π, hh, hdπ, -⟩ := exists_homotopy d hdd hr
  let e : (ι →₀ R) ≃ₗ[R] Module.Dual R (ι →₀ R) :=
    (Finsupp.linearEquivFunOnFinite R R ι).trans
      ((LinearEquiv.funCongrLeft R R σ).trans (Finsupp.llift R R R ι))
  have he : ∀ z x, e z (Finsupp.single x 1) = z (σ x) := fun z x => by simp [e]
  have he' : ∀ y w, e (Finsupp.single (σ y) 1) w = w y := fun y w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply]
    | single x q =>
      classical
      rw [← Finsupp.smul_single_one x q, map_smul, he]
      simp [Finsupp.single_apply, eq_comm]
  have hed : ∀ z, e (d' z) = d.dualMap (e z) := LinearMap.congr_fun (f := e.toLinearMap ∘ₗ d')
    (g := d.dualMap ∘ₗ e.toLinearMap) <| Finsupp.lhom_ext' fun s => LinearMap.ext_ring <|
      Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
    obtain ⟨y, rfl⟩ := σ.surjective s
    exact (he _ x).trans ((ht x y).trans (he' y _).symm)
  refine smul_mem_range (h := e.symm.toLinearMap ∘ₗ h.dualMap ∘ₗ e.toLinearMap)
    (π := e.symm.toLinearMap ∘ₗ π.dualMap ∘ₗ e.toLinearMap) hdd' (fun z => e.injective ?_)
    (fun z => e.injective ?_) hp hz
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, map_smul, hed,
      LinearEquiv.apply_symm_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.dualMap_apply]
    rw [← map_smul (e z), ← map_smul (e z) r x, ← hh x]
    simp only [map_add]
    abel
  · refine LinearMap.ext fun x => ?_
    simp [hed, hdπ]

end Checks.TorsionHomotopy

import Mathlib.RingTheory.PicardGroup

/-!
# Homology determined by duality with a finite graded module

Let `V` be the homology of a finite object, free of rank one in degree `0`, invertible in degree
`d` and zero outside `[0, d]`, and let maps from the shifts of that object to `E` be in bijection
with the homology of `V`, the unit corresponding to `τ`.  Then `E` has homology in degree `d`
only, and `τ` identifies it with that of `V`.  For the dualising object on an affine open of a
smooth scheme, `V` is the Tor algebra of the diagonal (Verdier).

## Main results

* `ProperPushforward.bijective_of_bijective_smul`: an invertible module and the generator of its
  maps to a module.
* `ProperPushforward.homology_of_dual`: the conclusion.
-/

namespace ProperPushforward

open TensorProduct

variable {R : Type*} [CommRing R] {L M : Type*} [AddCommGroup L] [Module R L] [AddCommGroup M]
  [Module R M]

/-- An invertible module has a finite dual family. -/
theorem exists_dual_sum_eq_one [Module.Invertible R L] :
    ∃ S : Finset (Module.Dual R L × L), ∑ p ∈ S, p.1 p.2 = 1 := by
  obtain ⟨s, hs⟩ := (Module.Invertible.linearEquiv R L).surjective 1
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset (R := R) s
  refine ⟨S, ?_⟩
  rw [← hs, map_sum]
  rfl

/-- In an invertible module `φ x • y = φ y • x`. -/
theorem dual_smul_comm [Module.Invertible R L] (φ : Module.Dual R L) (x y : L) :
    φ x • y = φ y • x := by
  simpa using congrArg (fun z => TensorProduct.lid R L (φ.rTensor L z))
    (Module.Invertible.tmul_comm (R := R) (m₁ := x) (m₂ := y))

/-- If every map from an invertible module `L` to `M` is a unique multiple of `t`, then `t` is
bijective. -/
theorem bijective_of_bijective_smul [Module.Invertible R L] (t : L →ₗ[R] M)
    (h : Function.Bijective fun r : R => r • t) : Function.Bijective t := by
  obtain ⟨S, hS⟩ := exists_dual_sum_eq_one (R := R) (L := L)
  refine ⟨fun l l' hl => sub_eq_zero.1 ?_, fun y => ?_⟩
  · rw [← one_smul R (l - l'), ← hS, Finset.sum_smul]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [dual_smul_comm]
    suffices hp : p.1 (l - l') = 0 by rw [hp, zero_smul]
    refine h.1 (LinearMap.ext fun x => ?_)
    simp only [LinearMap.smul_apply, zero_smul, LinearMap.zero_apply]
    rw [← map_smul, dual_smul_comm, map_smul, map_sub, hl, sub_self, smul_zero]
  · choose r hr using fun p : Module.Dual R L × L => h.2 (p.1.smulRight y)
    refine ⟨∑ p ∈ S, r p • p.2, ?_⟩
    rw [map_sum, ← one_smul R y, ← hS, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul]
    exact LinearMap.congr_fun (hr p) p.2

variable {V E : ℤ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] {d : ℤ}

/-- **Duality determines the homology.**  Let the homology `V` be zero outside `[0, d]`, free of
rank one in degree `0` and invertible in degree `d`, and let the families of maps `V i → E (i + m)`
be in linear bijection with `V m`, a family `τ` going to the generator of `V 0`.  Then `E` is zero
outside degree `d` and `τ` identifies `V d` with `E d`. -/
theorem homology_of_dual (hd : 0 ≤ d) (hV : ∀ i, i < 0 ∨ d < i → Subsingleton (V i))
    (e : R ≃ₗ[R] V 0) [Module.Invertible R (V d)]
    (Φ : ∀ m, (∀ (i : ℤ) (j : {j // i + m = j}), V i →ₗ[R] E j.1) ≃ₗ[R] V m)
    (τ : ∀ (i : ℤ) (j : {j // i + 0 = j}), V i →ₗ[R] E j.1) (hτ : Φ 0 τ = e 1) :
    (∀ m, m ≠ d → Subsingleton (E m)) ∧ Function.Bijective (τ d ⟨d, add_zero d⟩) := by
  classical
  have hzero : ∀ m, m < 0 ∨ d < m → ∀ (i j : ℤ), i + m = j → ∀ g : V i →ₗ[R] E j, g = 0 := by
    intro m hm i j h g
    subst h
    have := hV m hm
    let F : ∀ (i' : ℤ) (j' : {j' // i' + m = j'}), V i' →ₗ[R] E j'.1 := fun i' j' =>
      if h'' : i' = i then by subst h''; obtain ⟨_, rfl⟩ := j'; exact g else 0
    have hF : F = 0 := (Φ m).injective (Subsingleton.elim _ _)
    simpa [F] using congrFun (congrFun hF i) ⟨i + m, rfl⟩
  have hE : ∀ m, m < 0 ∨ d < m → Subsingleton (E m) := fun m hm => ⟨fun x y => by
    have hx := fun z => LinearMap.congr_fun
      (hzero m hm 0 m (zero_add m) ((LinearMap.toSpanSingleton R (E m) z) ∘ₗ e.symm.toLinearMap))
      (e 1)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, LinearMap.toSpanSingleton_apply, one_smul,
      LinearMap.zero_apply] at hx
    rw [hx x, hx y]⟩
  have hEd : ∀ m, m ≠ d → Subsingleton (E m) := fun m hm => by
    rcases lt_or_gt_of_ne hm with h | h
    · obtain ⟨S, hS⟩ := exists_dual_sum_eq_one (R := R) (L := V d)
      refine ⟨fun x y => ?_⟩
      suffices h0 : ∀ z : E m, z = 0 by rw [h0 x, h0 y]
      intro z
      rw [← one_smul R z, ← hS, Finset.sum_smul]
      refine Finset.sum_eq_zero fun p _ => ?_
      exact LinearMap.congr_fun
        (hzero (m - d) (Or.inl (by omega)) d m (by omega) (p.1.smulRight z)) p.2
    · exact hE m (Or.inr h)
  refine ⟨hEd, bijective_of_bijective_smul _ ⟨fun a b hab => ?_, fun g => ?_⟩⟩
  · have hext : a • τ = b • τ := funext fun i => funext fun ⟨j, h⟩ => by
      obtain rfl : j = i := by omega
      rcases eq_or_ne j d with rfl | hj
      · exact hab
      · have := hEd j hj
        exact Subsingleton.elim _ _
    have := congrArg (Φ 0) hext
    rw [map_smul, map_smul, hτ, ← map_smul, ← map_smul, e.injective.eq_iff] at this
    simpa using this
  · let F : ∀ (i : ℤ) (j : {j // i + 0 = j}), V i →ₗ[R] E j.1 := fun i j =>
      if h' : i = d then by
        subst h'
        exact (show i = j.1 by have := j.2; omega) ▸ g
      else 0
    refine ⟨e.symm (Φ 0 F), ?_⟩
    have hF : F = e.symm (Φ 0 F) • τ := (Φ 0).injective (by
      rw [map_smul, hτ, ← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply])
    have := congrFun (congrFun hF d) ⟨d, add_zero d⟩
    simpa [F] using this.symm

end ProperPushforward

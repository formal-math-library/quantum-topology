import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.DegreeZeroCycles
import Canon.Lemmas.DerivedGeometry.AnimatedDG.OrderedMonomial

/-!
# The degree-zero part of a semifree algebra

The generators of degree zero of a semifree algebra generate its part of degree zero, freely.

## Main results

* `DerivedGeometry.isSemifree_ofAlgebra_zeroCycles`: this part, as an algebra in degree zero, is
  semifree.
-/

universe u

open CategoryTheory DirectSum

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- In a basis of homogeneous elements the coordinates of a homogeneous element vanish at the basis
elements of another degree. -/
theorem repr_eq_zero_of_mem_deg {κ : Type*} (b : Module.Basis κ k R.obj.carrier) {w : κ → ℤ}
    (hb : ∀ e, b e ∈ R.obj.deg (w e)) {m : ℤ} {a : R.obj.carrier} (ha : a ∈ R.obj.deg m) {e : κ}
    (he : w e ≠ m) : b.repr a e = 0 := by
  classical
  let p : R.obj.carrier →ₗ[k] R.obj.carrier :=
    (R.obj.deg m).subtype ∘ₗ DirectSum.component k ℤ (fun i => R.obj.deg i) m ∘ₗ
      (DirectSum.decomposeLinearEquiv R.obj.deg).toLinearMap
  have hp : ∀ x, p x = (decompose R.obj.deg x m : R.obj.carrier) := fun _ => rfl
  have key : (Finsupp.lapply e : (κ →₀ k) →ₗ[k] k) ∘ₗ b.repr.toLinearMap ∘ₗ p = 0 := by
    refine b.ext fun f => ?_
    change b.repr (p (b f)) e = 0
    rw [hp]
    by_cases hf : w f = m
    · rw [decompose_of_mem_same R.obj.deg (hf ▸ hb f), b.repr_self, Finsupp.single_apply,
        if_neg (by rintro rfl; exact he hf)]
    · rw [decompose_of_mem_ne R.obj.deg (hb f) hf, map_zero, Finsupp.zero_apply]
  have h := LinearMap.congr_fun key a
  change b.repr (p a) e = 0 at h
  rwa [hp, decompose_of_mem_same R.obj.deg ha] at h

/-- The part of degree zero of a semifree algebra is the algebra of polynomials in its generators of
degree zero, so in degree zero it is a semifree algebra. -/
theorem isSemifree_ofAlgebra_zeroCycles (hR : IsSemifree R) :
    IsSemifree (CommDGAlgCat.ofAlgebra k (CommDGAlgCat.zeroCycles R)) := by
  classical
  obtain ⟨ι, _, x, n, hx, -, b, hb⟩ := hR
  have hw : ∀ e, b e ∈ R.obj.deg ((e.1.sum fun j r => r * n j : ℕ) : ℤ) := fun e =>
    (hb e).symm ▸ orderedMonomial_mem_deg hx e.1
  have hneg : ∀ a ∈ R.obj.deg (0 - 1), a = 0 := fun a ha =>
    b.repr.map_eq_zero_iff.1 (Finsupp.ext fun e => repr_eq_zero_of_mem_deg b hw ha (by omega))
  let y : {i // n i = 0} → CommDGAlgCat.zeroCycles R := fun i =>
    ⟨x i, by simpa [i.2] using hx i, hneg _ (R.obj.d_mem (by simpa [i.2] using hx i))⟩
  let φ : {e : {i // n i = 0} →₀ ℕ // ∀ i, Odd 0 → e i ≤ 1} →
      {e : ι →₀ ℕ // ∀ i, Odd (n i) → e i ≤ 1} := fun e =>
    ⟨e.1.embDomain (Function.Embedding.subtype _), fun i hi => by
      rw [Finsupp.embDomain_of_notMem_range _ _ _ (by
        rintro ⟨j, rfl⟩
        exact absurd hi (by simp [j.2]))]
      exact zero_le_one⟩
  have hφ : Function.Injective φ := fun e f h =>
    Subtype.ext (Finsupp.embDomain_injective _ (congrArg Subtype.val h))
  have hy : ∀ e, (orderedMonomial y e.1 : CommDGAlgCat.zeroCycles R).1 = b (φ e) := fun e => by
    let l := e.1.support.sort (· ≤ ·)
    have h : (orderedMonomial y e.1 : CommDGAlgCat.zeroCycles R).1 =
        listMonomial x (l.map Subtype.val) (φ e).1 := by
      refine (map_list_prod (CommDGAlgCat.zeroCycles R).val _).trans ?_
      rw [List.map_map, listMonomial, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      exact congrArg (x i.1 ^ ·)
        (Finsupp.embDomain_apply_self (Function.Embedding.subtype _) e.1 i).symm
    rw [h, hb]
    refine listMonomial_eq_orderedMonomial x (List.pairwise_map.2 ?_) _ fun j hj => ?_
    · exact (Finset.sortedLT_sort _).pairwise
    · rw [Finsupp.support_embDomain, Finset.mem_map] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      exact List.mem_map.2 ⟨i, (Finset.mem_sort _).2 hi, rfl⟩
  have hv : ⇑(CommDGAlgCat.zeroCycles R).val.toLinearMap ∘
      (fun e : {e : {i // n i = 0} →₀ ℕ // ∀ i, Odd 0 → e i ≤ 1} => orderedMonomial y e.1) =
        b ∘ φ := funext hy
  have hli := LinearIndependent.of_comp _ (hv ▸ b.linearIndependent.comp φ hφ)
  refine ⟨{i // n i = 0}, inferInstance, y, fun _ => 0,
    fun _ => CommDGAlgCat.mem_degreeZeroDeg_zero _, fun _ h => (Nat.not_odd_zero h).elim,
    Module.Basis.mk hli fun a _ => ?_, fun e => Module.Basis.mk_apply hli _ e⟩
  have ha : a.1 ∈ Submodule.span k (b '' Set.range φ) := b.mem_span_image.2 fun e he => by
    have h0 : (e.1.sum fun j r => r * n j) = 0 := by
      by_contra h
      exact Finsupp.mem_support_iff.1 he
        (repr_eq_zero_of_mem_deg b hw a.2.1 (by exact_mod_cast h))
    have h1 : ∀ i, e.1 i ≠ 0 → n i = 0 := fun i hi =>
      (mul_eq_zero.1 (Finset.sum_eq_zero_iff.1 h0 i (Finsupp.mem_support_iff.2 hi))).resolve_left
        hi
    refine ⟨⟨e.1.comapDomain Subtype.val Subtype.val_injective.injOn, fun _ h => by simp at h⟩,
      Subtype.ext ?_⟩
    exact Finsupp.embDomain_comapDomain fun i hi => ⟨⟨i, h1 i (Finsupp.mem_support_iff.1 hi)⟩, rfl⟩
  rw [← Set.range_comp, ← hv, Set.range_comp, Submodule.span_image] at ha
  obtain ⟨c, hc, h⟩ := ha
  exact Subtype.ext h ▸ hc

end DerivedGeometry

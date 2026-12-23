/-
The enveloping algebra is free over the enveloping algebra of a Lie subalgebra.
-/
import Canon.Lemmas.ComplementaryLemmas.Enveloping.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The enveloping algebra over that of a subalgebra

Let `H` be a Lie subalgebra of `L` over a commutative ring that contains the rational numbers, such
that `H` and `L / H` are free modules.  Then the enveloping algebra of `L` is a free right module
over the enveloping algebra of `H`.

## Main results

* `ComplementaryLemmas.exists_rightCoordinates`: the coordinates of the enveloping algebra of `L` in that
  of `H`.
* `ComplementaryLemmas.mem_map_of_mul_mem_map`: a central element that is no zero divisor modulo a left
  ideal of the enveloping algebra of `H` is none modulo the left ideal generated in that of `L`.
-/

namespace ComplementaryLemmas

open Module Submodule UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L] [Algebra ℚ R]

/-- The map of enveloping algebras of the inclusion of a Lie subalgebra. -/
noncomputable def envelopingIncl (H : LieSubalgebra R L) :
    UniversalEnvelopingAlgebra R H →ₐ[R] UniversalEnvelopingAlgebra R L :=
  lift R ((ι R).comp H.incl)

omit [Algebra ℚ R] in
/-- The map of enveloping algebras on the elements of the subalgebra. -/
theorem envelopingIncl_ι (H : LieSubalgebra R L) (x : H) : envelopingIncl H (ι R x) = ι R (x : L) :=
  lift_ι_apply R _ x

/-- The enveloping algebra of `L` is a free right module over that of `H`: it has coordinates in the
latter that are compatible with the multiplication on the right. -/
theorem exists_rightCoordinates (H : LieSubalgebra R L) [Module.Free R H]
    [Module.Free R (L ⧸ H.toSubmodule)] :
    ∃ (σ : Type v) (e : UniversalEnvelopingAlgebra R L ≃ₗ[R] σ →₀ UniversalEnvelopingAlgebra R H),
      ∀ u v a, e (u * envelopingIncl H v) a = e u a * v := by
  classical
  let β := Module.Free.ChooseBasisIndex R H
  let α := Module.Free.ChooseBasisIndex R (L ⧸ H.toSubmodule)
  let c : Basis β R H.toSubmodule := Module.Free.chooseBasis R H
  let q : Basis α R (L ⧸ H.toSubmodule) := Module.Free.chooseBasis R (L ⧸ H.toSubmodule)
  let b : Basis (β ⊕ α) R L := Basis.sumQuot c q
  obtain ⟨C, hC⟩ := exists_basis_prod (R := R) (L := H) c (fun s => (Finsupp.toMultiset s).toList)
    fun s => Multiset.coe_toList _
  obtain ⟨B, hB⟩ := exists_basis_prod b (fun s =>
    (Finsupp.toMultiset (Finsupp.sumFinsuppEquivProdFinsupp s).2).toList.map Sum.inr ++
      (Finsupp.toMultiset (Finsupp.sumFinsuppEquivProdFinsupp s).1).toList.map Sum.inl)
    fun s => by
      rw [← Multiset.coe_add, ← Multiset.map_coe, ← Multiset.map_coe, Multiset.coe_toList,
        Multiset.coe_toList, Finsupp.toMultiset_map, Finsupp.toMultiset_map, ← map_add]
      congr 1
      ext (j | a)
      · rw [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
          Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]
        rfl
      · rw [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective,
          Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
        rfl
  let i : (Σ _ : α →₀ ℕ, β →₀ ℕ) ≃ (β ⊕ α →₀ ℕ) :=
    (Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans
      Finsupp.sumFinsuppEquivProdFinsupp.symm)
  let e := (Finsupp.basis fun _ : α →₀ ℕ => C).equiv B i
  have hi (a : α →₀ ℕ) (s : β →₀ ℕ) : e (Finsupp.single a (C s)) =
      ((Finsupp.toMultiset a).toList.map fun j => ι R (b (Sum.inr j))).prod *
        envelopingIncl H (C s) := by
    have h : Finsupp.single a (C s) = Finsupp.basis (fun _ : α →₀ ℕ => C) ⟨a, s⟩ := by
      rw [Finsupp.coe_basis]
    have h1 : Finsupp.sumFinsuppEquivProdFinsupp (i ⟨a, s⟩) = (s, a) :=
      Equiv.apply_symm_apply _ _
    rw [h, Basis.equiv_apply, hB, hC, h1, List.map_append, List.prod_append, List.map_map,
      List.map_map, map_list_prod, List.map_map]
    congr 3
    funext j
    exact (congrArg (ι R) (Basis.sumQuot_inl c q j)).trans (envelopingIncl_ι H (c j)).symm
  have he (a : α →₀ ℕ) (v : UniversalEnvelopingAlgebra R H) : e (Finsupp.single a v) =
      ((Finsupp.toMultiset a).toList.map fun j => ι R (b (Sum.inr j))).prod *
        envelopingIncl H v := by
    have h : e.toLinearMap ∘ₗ Finsupp.lsingle a = LinearMap.mulLeft R
        ((Finsupp.toMultiset a).toList.map fun j => ι R (b (Sum.inr j))).prod ∘ₗ
          (envelopingIncl H).toLinearMap := C.ext fun s => hi a s
    exact LinearMap.congr_fun h v
  refine ⟨α →₀ ℕ, e.symm, fun u v a => ?_⟩
  obtain ⟨f, rfl⟩ := e.surjective u
  have h : LinearMap.mulRight R (envelopingIncl H v) ∘ₗ e.toLinearMap =
      e.toLinearMap ∘ₗ Finsupp.mapRange.linearMap (LinearMap.mulRight R v) :=
    Finsupp.lhom_ext fun a w => by
      simp [he, mul_assoc]
  have h' : e f * envelopingIncl H v = e (Finsupp.mapRange.linearMap (LinearMap.mulRight R v) f) :=
    LinearMap.congr_fun h f
  rw [h', e.symm_apply_apply, e.symm_apply_apply]
  rfl

/-- Let `I` be a left ideal of the enveloping algebra of `H` and `z` an element of that algebra that
is central in the enveloping algebra of `L`.  If `z` is no zero divisor modulo `I`, then it is none
modulo the left ideal that `I` generates in the enveloping algebra of `L`. -/
theorem mem_map_of_mul_mem_map (H : LieSubalgebra R L) [Module.Free R H]
    [Module.Free R (L ⧸ H.toSubmodule)] {I : Ideal (UniversalEnvelopingAlgebra R H)}
    {z : UniversalEnvelopingAlgebra R H} (hz : ∀ u, Commute (envelopingIncl H z) u)
    (hI : ∀ v, v * z ∈ I → v ∈ I) {u : UniversalEnvelopingAlgebra R L}
    (hu : envelopingIncl H z * u ∈ I.map (envelopingIncl H)) : u ∈ I.map (envelopingIncl H) := by
  obtain ⟨σ, e, he⟩ := exists_rightCoordinates H
  have h (u) (hu : u ∈ I.map (envelopingIncl H)) (r) (a) : e (r * u) a ∈ I := by
    induction hu using Submodule.span_induction generalizing r with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      rw [he]
      exact I.mul_mem_left _ hv
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, map_add]
      exact add_mem (hx r) (hy r)
    | smul s x _ hx =>
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  have h' (a) (v) (hv : v ∈ I) : e.symm (Finsupp.single a v) ∈ I.map (envelopingIncl H) := by
    have : e.symm (Finsupp.single a v) = e.symm (Finsupp.single a 1) * envelopingIncl H v := by
      apply e.injective
      ext a'
      rw [he, e.apply_symm_apply, e.apply_symm_apply]
      rcases eq_or_ne a a' with rfl | ha
      · simp
      · simp [ha]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hv)
  rw [← e.symm_apply_apply u, ← Finsupp.sum_single (e u), Finsupp.sum, map_sum]
  refine sum_mem fun a _ => h' a _ (hI _ ?_)
  rw [← he, ← (hz u).eq]
  simpa using h _ hu 1 a

end ComplementaryLemmas

/-
The extension of a bilinear form to completed tensor powers.
-/
import Canon.Lemmas.ComplementaryLemmas.HAdic.FormalCoordinates
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.QuantumKillingForm

/-!
# The extension of a bilinear form to completed tensor powers

Let `B` be a subalgebra of an algebra `A` over `k⟦X⟧` and `L` a bilinear form on pairs of an element
of the closure of `B` and an element of `B`.  Its extension to the completed tensor powers
(`ComplementaryLemmas.IsTensorPowerForm`) is unique.  For a clasp form over a field it exists when `A` has
a topological basis.

## Main results

* `ComplementaryLemmas.IsTensorPowerForm.unique`: there is at most one extension.
* `ComplementaryLemmas.exists_isTensorPowerForm`: existence for clasp forms over a field.
-/

open PowerSeries Hadic

namespace ComplementaryLemmas

variable {k : Type*} [CommRing k]

/-- The elements of a submodule lie in its closure. -/
theorem mem_closure_of_mem {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {W : Submodule k⟦X⟧ V}
    {w : V} (hw : w ∈ W) : w ∈ Hadic.closure k W :=
  fun _ => ⟨w, hw, 0, by simp⟩

/-- Every element of the closure of a submodule is the sum of a sequence of elements of the
submodule. -/
theorem exists_hasSum_nat_of_mem_closure {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    {W : Submodule k⟦X⟧ V} {z : V} (hz : z ∈ Hadic.closure k W) :
    ∃ w : ℕ → V, (∀ i, w i ∈ W) ∧ Hadic.HasSum k w z := by
  choose u hu y hy using hz
  have h0 : ∀ i : ℕ, ∃ v ∈ W, (i = 0 → v = 0) ∧ ∃ y : V, z - v = (X ^ i : k⟦X⟧) • y := by
    rintro (_ | i)
    · exact ⟨0, W.zero_mem, fun _ => rfl, z, by simp⟩
    · exact ⟨u (i + 1), hu _, fun h => by omega, _, hy _⟩
  choose v hv hv0 t ht using h0
  refine ⟨fun i => v (i + 1) - v i, fun i => W.sub_mem (hv _) (hv _), fun n => ?_⟩
  refine ⟨Finset.range n, fun G hG => ?_⟩
  obtain ⟨s, hs⟩ := exists_sum_eq_smul k (n := n) (x := fun i => v (i + 1) - v i)
    (G \ Finset.range n) fun i hi => by
      have hi' : n ≤ i := by simpa using (Finset.mem_sdiff.1 hi).2
      obtain ⟨a, ha⟩ := exists_eq_smul_of_le k hi' ⟨_, ht i⟩
      obtain ⟨b, hb⟩ := exists_eq_smul_of_le k (hi'.trans i.le_succ) ⟨_, ht (i + 1)⟩
      exact ⟨a - b, by rw [smul_sub, ← ha, ← hb]; abel⟩
  refine ⟨t n - s, ?_⟩
  rw [← Finset.sum_sdiff hG, hs, Finset.sum_range_sub, hv0 0 rfl, smul_sub, ← ht]
  abel

universe u v

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A] {B : Subalgebra k⟦X⟧ A}
  {L : Hadic.closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧} {n : ℕ}

/-- A bilinear form has at most one extension to tensor powers. -/
theorem IsTensorPowerForm.unique
    {T T' : powerClosure k B n →ₗ[k⟦X⟧] Hadic.completedPower k B n →ₗ[k⟦X⟧] k⟦X⟧}
    (hT : IsTensorPowerForm L T) (hT' : IsTensorPowerForm L T') : T = T' := by
  -- the two forms agree on the span of the tensors
  have hspan : ∀ (w : Hadic.completedPower k A n) (hw : w ∈ Submodule.span k⟦X⟧
      (Set.range fun x : Fin n → B =>
        Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => (x i : A)))),
      T ⟨w, mem_closure_of_mem hw⟩ = T' ⟨w, mem_closure_of_mem hw⟩ := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, rfl⟩ := hw
      refine completedPower_linearMap_ext_tprod fun y => ?_
      rw [hT.apply_tprod (fun i => ⟨x i, mem_closure_of_mem (x i).2⟩) y _ rfl,
        hT'.apply_tprod (fun i => ⟨x i, mem_closure_of_mem (x i).2⟩) y _ rfl]
    | zero => exact (map_zero T).trans (map_zero T').symm
    | add w w' hw hw' h h' =>
      exact ((map_add T ⟨w, mem_closure_of_mem hw⟩ ⟨w', mem_closure_of_mem hw'⟩).trans
        (congrArg₂ _ h h')).trans
        (map_add T' ⟨w, mem_closure_of_mem hw⟩ ⟨w', mem_closure_of_mem hw'⟩).symm
    | smul c w hw h =>
      exact ((map_smul T c ⟨w, mem_closure_of_mem hw⟩).trans (congrArg _ h)).trans
        (map_smul T' c ⟨w, mem_closure_of_mem hw⟩).symm
  refine LinearMap.ext fun z => LinearMap.ext fun y => ?_
  obtain ⟨w, hw, hs⟩ := exists_hasSum_nat_of_mem_closure z.2
  have h1 := hT.hasSum_apply (fun i => ⟨w i, mem_closure_of_mem (hw i)⟩) z y hs
  have h2 := hT'.hasSum_apply (fun i => ⟨w i, mem_closure_of_mem (hw i)⟩) z y hs
  simp only [hspan _ (hw _)] at h1
  exact h1.unique k h2

section Existence

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A] {B : Subalgebra k⟦X⟧ A}
  {L : Hadic.closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}

/-- **Existence of the extension to tensor powers.**  Let `k` be a field and `A` an algebra over
`k⟦X⟧` with a topological basis.  The clasp form of a subalgebra of `A`, for a presentation of the
clasp element, has an extension to every tensor power. -/
theorem exists_isTensorPowerForm {μ ι : Type*} {e : μ → A} (he : IsTopologicalBasis k e)
    {S : A →ₗ[k⟦X⟧] A} {R : Hadic.completedTensor k A A} {c' c'' : ι → B}
    (hc : IsClaspPresentation k S R B c' c'') (hL : IsClaspForm k B c' c'' L) (n : ℕ) :
    ∃ T : powerClosure k B n →ₗ[k⟦X⟧] Hadic.completedPower k B n →ₗ[k⟦X⟧] k⟦X⟧,
      IsTensorPowerForm L T := by
  classical
  -- the tensors of the members of the second family
  let t : MultilinearMap k⟦X⟧ (fun _ : Fin n => A) (Hadic.completedPower k A n) :=
    (Hadic.toCompletion k _).toLinearMap.compMultilinearMap (PiTensorProduct.tprod k⟦X⟧)
  let ε : (Fin n → ι) → Hadic.completedPower k A n := fun p => t fun i => (c'' (p i) : A)
  have hε : IsZeroConvergent k ε :=
    isZeroConvergent_multilinearMap k t fun _ => hc.isZeroConvergent_right
  have huc : ∀ a : ι → k⟦X⟧, Hadic.HasSum k (fun i => a i • (c'' i : A)) 0 → a = 0 := fun a ha => by
    have h0 : Hadic.HasSum k (fun i => (0 : ι → k⟦X⟧) i • (c'' i : A)) 0 := by
      simpa only [Pi.zero_apply, zero_smul, Pi.zero_def] using hasSum_zero k
    exact (hL.existsUnique_hasSum 0).unique ha h0
  have hεu : ∀ a : (Fin n → ι) → k⟦X⟧, Hadic.HasSum k (fun p => a p • ε p) 0 → a = 0 := fun a ha =>
    eq_zero_of_hasSum_tprod_zero he hc.isZeroConvergent_right huc ha
  -- the coefficients of a tensor are the products of the coefficients of its factors
  have hten : ∀ {a : Fin n → ι → k⟦X⟧} {x : Fin n → A},
      (∀ i, Hadic.HasSum k (fun j => a i j • (c'' j : A)) (x i)) →
        Hadic.HasSum k (fun p => (∏ i, a i (p i)) • ε p) (t x) := fun {a x} hx => by
    have h := hasSum_multilinearMap k t hx
    simp only [MultilinearMap.map_smul_univ] at h
    exact h
  have hex : ∀ z : powerClosure k B n, ∃ a : (Fin n → ι) → k⟦X⟧,
      Hadic.HasSum k (fun p => a p • ε p) (z : Hadic.completedPower k A n) := fun z => by
    refine exists_hasSum_smul_of_mem_closure hε _ (fun w hw => ?_) z.2
    refine (Submodule.span_le (p := formalSpan k ε)).2 ?_ hw
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hten fun i => by
      have h := (hc.isTopologicalBasis_right.hasSum_coord (x i)).map k B.val.toLinearMap
      simp only [map_smul] at h
      exact h⟩
  choose α hα using hex
  have hαu : ∀ (z : powerClosure k B n) (a : (Fin n → ι) → k⟦X⟧),
      Hadic.HasSum k (fun p => a p • ε p) (z : Hadic.completedPower k A n) → α z = a :=
    fun z a ha => by
      have h := (hα z).sub k ha
      rw [sub_self] at h
      exact sub_eq_zero.1 (hεu _ (by simpa only [Pi.sub_apply, sub_smul, Pi.sub_def] using h))
  have hadd : ∀ z w, α (z + w) = α z + α w := fun z w => hαu _ _ (by
    simpa only [Pi.add_def, add_smul, Submodule.coe_add] using (hα z).add k (hα w))
  have hsmul : ∀ (c : k⟦X⟧) z, α (c • z) = c • α z := fun c z => hαu _ _ (by
    simpa only [Pi.smul_def, smul_smul, smul_eq_mul, Submodule.coe_smul] using (hα z).smul k c)
  -- the form pairs the coefficients with the coordinates in the tensors of the first family
  have hb := hc.isTopologicalBasis_left.tprod n
  choose P hP using hb.exists_pairing
  obtain ⟨T, hT⟩ : ∃ T : powerClosure k B n →ₗ[k⟦X⟧] Hadic.completedPower k B n →ₗ[k⟦X⟧] k⟦X⟧,
      ∀ z y, Hadic.HasSum k (fun p => α z p * hb.coord y p) (T z y) :=
    ⟨{ toFun := fun z => P (α z)
       map_add' := fun z w => LinearMap.ext fun y => (hP _ y).unique k (by
        simpa only [hadd, Pi.add_def, add_mul, LinearMap.add_apply] using
          (hP (α z) y).add k (hP (α w) y))
       map_smul' := fun c z => LinearMap.ext fun y => (hP _ y).unique k (by
        simpa only [hsmul, Pi.smul_def, mul_assoc, smul_eq_mul, LinearMap.smul_apply,
          RingHom.id_apply] using (hP (α z) y).smul k c) }, fun z y => hP (α z) y⟩
  refine ⟨T, ⟨fun x y z hz => ?_, fun x s y hs =>
    hasSum_apply_of_continuous k (T.flip y) (fun N => ?_) hs⟩⟩
  · -- the value on tensors
    choose a ha using fun i => hL.exists_hasSum (x i)
    have h1 : α z = fun p => ∏ i, a i (p i) := hαu z _ (by rw [hz]; exact hten ha)
    refine (hT z _).unique k ?_
    have h2 := hasSum_multilinearMap k (MultilinearMap.mkPiAlgebra k⟦X⟧ (Fin n) k⟦X⟧) fun i =>
      hL.hasSum_apply (x i) (a i) (y i) _ (ha i)
        (hc.isTopologicalBasis_left.isZeroConvergent_coord (y i))
        (hc.isTopologicalBasis_left.hasSum_coord (y i))
    simp only [MultilinearMap.mkPiAlgebra_apply] at h2
    simpa only [h1, hc.isTopologicalBasis_left.coord_tprod, powerCoord_tprod,
      ← Finset.prod_mul_distrib] using h2
  · -- continuity in the first argument
    obtain ⟨F, hF⟩ := (isZeroConvergent_iff k).1 (hb.isZeroConvergent_coord y) N
    choose M hM using fun p => exists_forall_hasSum_exists_eq_smul hε hεu p N
    refine ⟨F.sup M, fun u hu => exists_eq_smul_of_hasSum k (hT u y) fun p => ?_⟩
    by_cases hp : p ∈ F
    · obtain ⟨r, hr⟩ := hM p _ _ (hα u) (exists_eq_smul_of_le k (Finset.le_sup hp) hu)
      exact ⟨r * hb.coord y p, by rw [hr, smul_mul_assoc]⟩
    · obtain ⟨r, hr⟩ := hF p hp
      exact ⟨α u p * r, by rw [hr, mul_smul_comm]⟩

end Existence

end ComplementaryLemmas

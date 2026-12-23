import Canon.Lemmas.DerivedGeometry.QuasiSmooth.ClassZero
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.IndecomposableKernel
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearTarget

/-!
# The linear complex of a semifree algebra

For a semifree algebra `A` the free `H₀(A)`-module on the generators carries the linear part of the
differential: it is the base change to `H₀(A)` of the differentials of `A`. The linear part of an
element is a derivation along `A → H₀(A)`, commutes with the differentials, is onto in each
positive degree and vanishes there exactly on the elements that die among the indecomposables.

* `DerivedGeometry.FreeGenerators.linearPart`: the linear part;
* `DerivedGeometry.FreeGenerators.linearD`: the differential of the linear complex;
* `DerivedGeometry.FreeGenerators.mem_indecomposableKernel_iff`: the kernel.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.FreeGenerators

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- The generators with coefficients in `H₀`. -/
abbrev LinearModule : Type u := G.Index →₀ A.zeroHomology

/-- The values on generators reading off linear parts. -/
noncomputable def linearValue (i : G.Index) : LinearCarrier A.zeroHomology G.Index :=
  TrivSqZeroExt.inl (G.classZero (G.gen i)) + TrivSqZeroExt.inr (Finsupp.single i 1)

theorem linearValue_mem (i : G.Index) :
    G.linearValue i ∈ (linearTarget k A.zeroHomology G.degree).obj.deg (G.degree i : ℤ) := by
  refine ⟨fun h => ?_, fun j hj => ?_⟩
  · simp [linearValue, G.classZero_of_ne h (G.gen_mem i)]
  · have : j ≠ i := fun e => hj (by rw [e])
    simp [linearValue, Finsupp.single_eq_of_ne this]

/-- The linear part, as a map into the square-zero extension. -/
noncomputable def linearMap : A.obj.carrier →ₗ[k] LinearCarrier A.zeroHomology G.Index :=
  G.extend (S := linearTarget k A.zeroHomology G.degree) G.linearValue

/-- The *linear part* of an element. -/
noncomputable def linearPart : A.obj.carrier →ₗ[k] G.LinearModule :=
  (TrivSqZeroExt.sndHom A.zeroHomology G.LinearModule).restrictScalars k ∘ₗ G.linearMap

theorem linearPart_apply (r : A.obj.carrier) : G.linearPart r = (G.linearMap r).snd := rfl

variable [Algebra ℚ k]

theorem linearMap_fst (r : A.obj.carrier) : (G.linearMap r).fst = G.classZero r := by
  induction r using G.induction_on with
  | hone =>
    rw [show G.linearMap 1 = 1 from G.extend_one (S := linearTarget k _ G.degree) _,
      TrivSqZeroExt.fst_one, map_one]
  | hzero => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul c a ha => simp [ha]
  | hgen i a ha =>
    rw [show G.linearMap (G.gen i * a) = G.linearValue i * G.linearMap a from
        G.extend_gen_mul (S := linearTarget k _ G.degree) G.linearValue_mem i a,
      TrivSqZeroExt.fst_mul, ha, map_mul]
    simp [linearValue]

/-- The linear part is a derivation along the classes. -/
theorem linearPart_mul (a b : A.obj.carrier) :
    G.linearPart (a * b) = G.classZero a • G.linearPart b + G.classZero b • G.linearPart a := by
  rw [linearPart_apply, show G.linearMap (a * b) = G.linearMap a * G.linearMap b from
      G.extend_mul (S := linearTarget k _ G.degree) G.linearValue_mem a b,
    TrivSqZeroExt.snd_mul, G.linearMap_fst, G.linearMap_fst, op_smul_eq_smul]
  rfl

theorem linearPart_gen (i : G.Index) : G.linearPart (G.gen i) = Finsupp.single i 1 := by
  rw [linearPart_apply, show G.linearMap (G.gen i) = G.linearValue i from
    G.extend_gen (S := linearTarget k _ G.degree) G.linearValue_mem i]
  simp [linearValue]

omit [Algebra ℚ k] in
theorem linearPart_one : G.linearPart 1 = 0 := by
  rw [linearPart_apply, show G.linearMap 1 = 1 from
    G.extend_one (S := linearTarget k _ G.degree) _, TrivSqZeroExt.snd_one]

/-- The linear part of an element of degree `n` only involves generators of degree `n`. -/
theorem linearPart_apply_eq_zero {n : ℤ} {r : A.obj.carrier} (hr : r ∈ A.obj.deg n)
    {i : G.Index} (hi : (G.degree i : ℤ) ≠ n) : G.linearPart r i = 0 :=
  (G.extend_mem_deg (S := linearTarget k _ G.degree) G.linearValue_mem hr).2 i hi

/-- The differential of the linear complex. -/
noncomputable def linearD : G.LinearModule →ₗ[A.zeroHomology] G.LinearModule :=
  Finsupp.linearCombination A.zeroHomology fun i => G.linearPart (A.obj.d (G.gen i))

omit [Algebra ℚ k] in
theorem linearD_single (i : G.Index) (h : A.zeroHomology) :
    G.linearD (Finsupp.single i h) = h • G.linearPart (A.obj.d (G.gen i)) :=
  Finsupp.linearCombination_single _ _ _

/-- The linear part commutes with the differentials. -/
theorem linearPart_d (r : A.obj.carrier) :
    G.linearPart (A.obj.d r) = G.linearD (G.linearPart r) := by
  induction r using G.induction_on with
  | hone => rw [DGAlgCat.d_unit, G.linearPart_one, map_zero, map_zero]
  | hzero => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul c a ha =>
    rw [map_smul, map_smul, ha, map_smul,
      ← algebraMap_smul A.zeroHomology c (G.linearD (G.linearPart a)),
      ← algebraMap_smul A.zeroHomology c (G.linearPart a), map_smul]
  | hgen i a ha =>
    rw [A.obj.d_mul a (G.gen_mem i), map_add, map_zsmul, G.linearPart_mul, G.linearPart_mul,
      G.classZero_d, G.classZero_d, zero_smul, zero_smul, zero_add, add_zero, G.linearPart_mul,
      map_add, map_smul, map_smul, G.linearPart_gen, linearD_single, one_smul, ha]
    by_cases h : G.degree i = 0
    · simp [h, add_comm]
    · simp [G.classZero_of_ne (by exact_mod_cast h) (G.gen_mem i)]

theorem linearD_linearD (m : G.LinearModule) : G.linearD (G.linearD m) = 0 := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single i h =>
    rw [linearD_single, map_smul, ← G.linearPart_d, A.obj.d_d, map_zero, smul_zero]

omit [Algebra ℚ k] in
/-- In a positive degree every element is a combination of generators of that degree, up to
elements that die among the indecomposables. -/
theorem exists_sub_sum_mem_indecomposableKernel {n : ℕ} (hn : 1 ≤ n) {r : A.obj.carrier}
    (hr : r ∈ A.obj.deg (n : ℤ)) :
    ∃ c : G.Index →₀ A.obj.carrier, (∀ i, c i ∈ A.obj.deg 0) ∧
      (∀ i, G.degree i ≠ n → c i = 0) ∧
        r - (c.sum fun i p => p * G.gen i) ∈ indecomposableKernel A (n : ℤ) := by
  have h := G.deg_le_span (n : ℤ) hr
  clear hr
  induction h using Submodule.span_induction with
  | zero => exact ⟨0, fun _ => zero_mem _, fun _ _ => rfl, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc, hc', hca⟩ := ha
    obtain ⟨e, he, he', heb⟩ := hb
    refine ⟨c + e, fun i => add_mem (hc i) (he i),
      fun i hi => by simp [hc' i hi, he' i hi], ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), add_sub_add_comm]
    exact add_mem hca heb
  | smul s a _ ha =>
    obtain ⟨c, hc, hc', hca⟩ := ha
    refine ⟨s • c, fun i => Submodule.smul_mem _ s (hc i), fun i hi => by simp [hc' i hi], ?_⟩
    have : ((s • c).sum fun i p => p * G.gen i) = s • c.sum fun i p => p * G.gen i := by
      rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
      simp [Algebra.smul_mul_assoc]
    rw [this, ← smul_sub]
    exact Submodule.smul_mem _ s hca
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    have he : (G.weight e : ℤ) = n := he
    obtain ⟨i, hi, hdi⟩ : ∃ i ∈ e.support, G.degree i ≠ 0 := by
      by_contra! hne
      have : G.weight e = 0 := Finset.sum_eq_zero fun j hj => by simp [hne j hj]
      omega
    have hei : 1 ≤ e i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    have hsplit : e - Finsupp.single i 1 + Finsupp.single i 1 = e := by
      refine tsub_add_cancel_of_le fun j => ?_
      by_cases h : j = i
      · subst h; simpa using hei
      · simp [Ne.symm h]
    have hw : G.weight (e - Finsupp.single i 1) + G.degree i = G.weight e := by
      have h := Finsupp.sum_add_index' (f := e - Finsupp.single i 1) (g := Finsupp.single i 1)
        (h := fun j r => r * G.degree j) (fun _ => Nat.zero_mul _) (fun _ _ _ => Nat.add_mul _ _ _)
      rw [hsplit, Finsupp.sum_single_index (h := fun j r => r * G.degree j) (Nat.zero_mul _),
        Nat.one_mul] at h
      exact h.symm
    have hrest : orderedMonomial G.gen (e - Finsupp.single i 1) ∈
        A.obj.deg (G.weight (e - Finsupp.single i 1) : ℤ) :=
      orderedMonomial_mem_deg G.gen_mem _
    have hmul := mul_orderedMonomial G.gen_mem i (e - Finsupp.single i 1)
    rw [hsplit] at hmul
    generalize insertExponent G.degree i _ _ = a at hmul
    -- the monomial is a scalar multiple of `gen i` times the rest
    have hx : orderedMonomial G.gen e =
        (degSign a : k) • (G.gen i * orderedMonomial G.gen (e - Finsupp.single i 1)) := by
      rw [hmul, smul_smul, ← degSign_add, degSign, Even.neg_one_pow ⟨a, rfl⟩, one_smul]
    by_cases hdn : G.degree i = n
    · have hw0 : G.weight (e - Finsupp.single i 1) = 0 := by omega
      rw [hw0, Nat.cast_zero] at hrest
      refine ⟨Finsupp.single i ((degSign a : k) • orderedMonomial G.gen (e - Finsupp.single i 1)),
        fun j => ?_, fun j hj => Finsupp.single_eq_of_ne (by rintro rfl; exact hj hdn), ?_⟩
      · classical
        rw [Finsupp.single_apply]
        split_ifs
        exacts [Submodule.smul_mem _ _ hrest, zero_mem _]
      · rw [Finsupp.sum_single_index (by simp), hx, A.property (G.gen_mem i) hrest]
        simp
    · refine ⟨0, fun _ => zero_mem _, fun _ _ => rfl, ?_⟩
      rw [Finsupp.sum_zero_index, sub_zero, hx]
      refine Submodule.smul_mem _ _ ?_
      rw [show (n : ℤ) = (G.degree i : ℤ) + (G.weight (e - Finsupp.single i 1) : ℤ) by omega]
      exact mul_mem_indecomposableKernel (by omega) (by omega) (G.gen_mem i) hrest

/-- The linear part vanishes on the elements that die among the indecomposables. -/
theorem linearPart_eq_zero_of_mem {n : ℤ} (hn : 1 ≤ n) {r : A.obj.carrier}
    (hr : r ∈ indecomposableKernel A n) : G.linearPart r = 0 := by
  refine indecomposableKernel_le (M := LinearMap.ker G.linearPart) (fun c _ b hb => ?_)
    (fun i j a b hi hj _ ha hb => ?_) hr
  · rw [LinearMap.mem_ker, G.linearPart_mul, G.classZero_d, G.classZero_of_ne (by omega) hb,
      zero_smul, zero_smul, add_zero]
  · rw [LinearMap.mem_ker, G.linearPart_mul, G.classZero_of_ne (by omega) ha,
      G.classZero_of_ne (by omega) hb, zero_smul, zero_smul, add_zero]

/-- **The kernel of the linear part** in a positive degree. -/
theorem mem_indecomposableKernel_iff {n : ℕ} (hn : 1 ≤ n) {r : A.obj.carrier}
    (hr : r ∈ A.obj.deg (n : ℤ)) :
    r ∈ indecomposableKernel A (n : ℤ) ↔ G.linearPart r = 0 := by
  refine ⟨G.linearPart_eq_zero_of_mem (by omega), fun h => ?_⟩
  obtain ⟨c, hc, hc', hcr⟩ := G.exists_sub_sum_mem_indecomposableKernel hn hr
  have hsum : G.linearPart (c.sum fun i p => p * G.gen i) =
      c.mapRange G.classZero (map_zero _) := by
    ext j
    rw [map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · rw [G.linearPart_mul, G.linearPart_gen]
      by_cases hj : G.degree j = n
      · simp [G.classZero_of_ne (show (G.degree j : ℤ) ≠ 0 by omega) (G.gen_mem j)]
      · simp [hc' j hj]
    · intro i _ hij
      rw [G.linearPart_mul, G.linearPart_gen]
      by_cases hi : G.degree i = n
      · simp [G.classZero_of_ne (show (G.degree i : ℤ) ≠ 0 by omega) (G.gen_mem i),
          Finsupp.single_eq_of_ne' hij]
      · simp [hc' i hi]
    · intro hj
      simp [Finsupp.notMem_support_iff.1 hj]
  have hzero : c.mapRange G.classZero (map_zero _) = 0 := by
    have := G.linearPart_eq_zero_of_mem (by omega) hcr
    rwa [map_sub, h, zero_sub, neg_eq_zero, hsum] at this
  have key : (c.sum fun i p => p * G.gen i) ∈ indecomposableKernel A (n : ℤ) := by
    refine Submodule.sum_mem _ fun i _ => ?_
    have hi := DFunLike.congr_fun hzero i
    rw [Finsupp.mapRange_apply, Finsupp.zero_apply, G.classZero_eq_zero_iff (hc i)] at hi
    by_cases hin : G.degree i = n
    · obtain ⟨e, he, hed⟩ := hi
      show c i * G.gen i ∈ _
      rw [← hed]
      exact d_mul_mem_indecomposableKernel he (hin ▸ G.gen_mem i)
    · show c i * G.gen i ∈ _
      rw [hc' i hin, zero_mul]
      exact zero_mem _
  simpa using add_mem hcr key

/-- The linear part is onto in every positive degree. -/
theorem exists_linearPart_eq {n : ℕ} (hn : 1 ≤ n) (m : G.LinearModule)
    (hm : ∀ i, G.degree i ≠ n → m i = 0) : ∃ r ∈ A.obj.deg (n : ℤ), G.linearPart r = m := by
  choose p hp hpm using fun i => G.exists_classZero_eq (m i)
  refine ⟨m.sum fun i _ => p i * G.gen i, Submodule.sum_mem _ fun i hi => ?_, ?_⟩
  · have : G.degree i = n := by_contra fun h => Finsupp.mem_support_iff.1 hi (hm i h)
    simpa [this] using SetLike.mul_mem_graded (hp i) (G.gen_mem i)
  · conv_rhs => rw [← m.sum_single]
    rw [map_finsuppSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : G.degree i = n := by_contra fun h => Finsupp.mem_support_iff.1 hi (hm i h)
    show G.linearPart (p i * G.gen i) = _
    rw [G.linearPart_mul, G.linearPart_gen, hpm,
      G.classZero_of_ne (show (G.degree i : ℤ) ≠ 0 by omega) (G.gen_mem i), zero_smul, add_zero,
      Finsupp.smul_single, smul_eq_mul, mul_one]

end DerivedGeometry.FreeGenerators

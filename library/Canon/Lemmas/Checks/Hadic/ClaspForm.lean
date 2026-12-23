/-
The clasp form and the twist forms of a core subalgebra are invariant under the adjoint action.
-/
import Canon.Hadic.Core
import Canon.Lemmas.Checks.Hadic.RMatrix
import Canon.Lemmas.Checks.HadicAdjoint
import Canon.Lemmas.Hadic.RibbonLaws
import Canon.Lemmas.Hadic.TensorInjective
import Canon.Lemmas.Hopf.TwistForm

/-!
# Invariance of the clasp form under the adjoint action

Let `A` be a topological Hopf algebra over `k⟦X⟧`, topologically free, with antipode `S` and
universal R-matrix `R`, and let `B` be a core subalgebra of `A`.  Write `a ▷ x = ∑ a₁ x S(a₂)` for
the adjoint action and `c = ∑ c'(i) ⊗ c''(i)` for a presentation of the clasp element.  The clasp
element is invariant, and in `B ⊗̂ A` this reads
`∑ (S(a) ▷ c'(i)) ⊗ c''(i) = ∑ c'(i) ⊗ (a ▷ c''(i))`.  Applying `⟨x, ·⟩` to the first factor gives
the invariance of the clasp form, and that of the twist forms follows, as the ribbon element is
central.

## Main results

* `Checks.HadicClaspForm.map_adjoint_claspElement`: the clasp element is ad-invariant.
* `Checks.HadicClaspForm.adjoint_mem_closure`: the closure of a core subalgebra is stable under the
  adjoint action.
* `Checks.HadicClaspForm.claspForm_adjoint`: `⟨a ▷ x, y⟩ = ⟨x, S(a) ▷ y⟩`.
* `Checks.HadicClaspForm.twistForm_adjoint`: `T±(a ▷ y) = ε(a) T±(y)`.

These are Lemmas 2.16 and 2.19 of Habiro and Lê.
-/

open PowerSeries TensorProduct Hadic Checks.HadicAdjoint

namespace Checks.HadicClaspForm

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {g : A}

attribute [local instance] isAdicComplete_tensorProduct_truncatedSeries

/-- The adjoint action `y ↦ x ▷ y` of an element `x`, as a linear map. -/
noncomputable def adjointMap (h : IsAntipode k Δ ε S) (x : A) : A →ₗ[k⟦X⟧] A where
  toFun := adjoint k Δ S x
  map_add' y y' := Truncation.eq_of_forall_mk_eq k fun n => by
    rw [map_add, mk_adjoint h, mk_adjoint h, mk_adjoint h, map_add, map_add]
  map_smul' c y := Truncation.eq_of_forall_mk_eq k fun n => by
    rw [RingHom.id_apply, map_smul, mk_adjoint h, mk_adjoint h, map_smul]
    let := Truncation.hopfAlgebra k n h
    rw [← algebraMap_smul (TruncatedSeries k n) c (Truncation.mk k A n y), map_smul]
    exact algebraMap_smul (TruncatedSeries k n) c (_ : Truncation k A n)

/-- The clasp element is ad-invariant: `(id ⊗̂ (x ▷ ·))(c) = ((S(x) ▷ ·) ⊗̂ id)(c)`. -/
theorem map_adjoint_claspElement (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R)
    (x : A) :
    completionLinearMap k (TensorProduct.map LinearMap.id (adjointMap h x)) (claspElement k S R) =
      completionLinearMap k (TensorProduct.map (adjointMap h (S x)) LinearMap.id)
        (claspElement k S R) :=
  Truncation.eq_of_forall_tensorMk_eq k fun n => by
    let := Truncation.hopfAlgebra k n h
    have hid : Truncation.map k n (LinearMap.id : A →ₗ[k⟦X⟧] A) = LinearMap.id :=
      LinearMap.ext fun z => by
        obtain ⟨a, rfl⟩ := Truncation.mk_surjective k A n z
        rw [Truncation.map_mk, LinearMap.id_apply, LinearMap.id_apply]
    have had (y : A) : Truncation.map k n (adjointMap h y) =
        Hopf.adjoint (TruncatedSeries k n) (Truncation.mk k A n y) :=
      LinearMap.ext fun z => by
        obtain ⟨a, rfl⟩ := Truncation.mk_surjective k A n z
        rw [Truncation.map_mk]
        exact mk_adjoint h n y a
    have hc : Truncation.tensorMk k n A A (claspElement k S R) =
        Hopf.claspElement (TruncatedSeries k n) (Truncation.tensorMk k n A A R) := by
      rw [claspElement, HadicRMatrix.tensorMk_completionLinearMap, map_mul, hid, Hopf.claspElement]
      congr 2
      exact tensorHom_completedTensorComm k n _ _ R
    rw [HadicRMatrix.tensorMk_completionLinearMap, HadicRMatrix.tensorMk_completionLinearMap, hid,
      had, had, hc]
    exact (Truncation.isUniversalRMatrix_tensorMk k n h hR).lTensor_adjoint_claspElement
      (Truncation.mk k A n x)

variable {B : Subalgebra k⟦X⟧ A} {ι : Type*} {c' c'' : ι → B}
  {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}

/-- The closure of a core subalgebra is stable under the adjoint action. -/
theorem adjoint_mem_closure (h : IsAntipode k Δ ε S) (hB : IsCoreSubalgebra k Δ S R g B) (a : A)
    {x : A} (hx : x ∈ closure k (Subalgebra.toSubmodule B)) :
    adjoint k Δ S a x ∈ closure k (Subalgebra.toSubmodule B) :=
  map_mem_closure_of_mem_closure k (adjointMap h a)
    (fun y hy n => ⟨_, hB.adjoint_mem a y hy, 0, by rw [smul_zero]; exact sub_self _⟩) hx

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The value of a clasp form at `(∑ aᵢ c''(i), c'(j))` is `aⱼ`. -/
theorem apply_basis (hL : IsClaspForm k B c' c'' L) (x : closure k (Subalgebra.toSubmodule B))
    {a : ι → k⟦X⟧} (ha : HasSum k (fun i => a i • (c'' i : A)) (x : A)) (j : ι) :
    L x (c' j) = a j := by
  classical
  have h0 : ∀ i ∉ ({j} : Finset ι), (Pi.single j 1 : ι → k⟦X⟧) i = 0 := fun i hi =>
    Pi.single_eq_of_ne (Finset.notMem_singleton.1 hi) 1
  have h1 := hasSum_of_eq_zero k (x := fun i => (Pi.single j 1 : ι → k⟦X⟧) i • c' i) {j}
    fun i hi => by rw [h0 i hi, zero_smul]
  have h2 := hasSum_of_eq_zero k (x := fun i => a i * (Pi.single j 1 : ι → k⟦X⟧) i) {j}
    fun i hi => by rw [h0 i hi, mul_zero]
  rw [Finset.sum_singleton, Pi.single_eq_same] at h1 h2
  rw [one_smul] at h1
  rw [mul_one] at h2
  exact (hL.hasSum_apply x a (c' j) _ ha (isZeroConvergent_of_eq_zero k {j} h0) h1).unique k h2

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The image of a convergent sum `∑ bᵢ ⊗̂ cᵢ` under `f ⊗̂ f'` is `∑ f(bᵢ) ⊗̂ f'(cᵢ)`. -/
theorem hasSum_map_tmul (f f' : A →ₗ[k⟦X⟧] A) {b c : ι → A} {x : completedTensor k A A}
    (hx : HasSum k (fun i => tmul k (b i) (c i)) x) :
    HasSum k (fun i => tmul k (f (b i)) (f' (c i)))
      (completionLinearMap k (TensorProduct.map f f') x) := by
  let F : completedTensor k A A →ₗ[k⟦X⟧] completedTensor k A A :=
    completionLinearMap k (TensorProduct.map f f')
  have h1 := hx.map k F
  have e : (fun i => F (tmul k (b i) (c i))) = fun i => tmul k (f (b i)) (f' (c i)) :=
    funext fun i => completionLinearMap_map_tmul k f f' _ _
  rwa [e] at h1

/-- The adjoint action of an element on a core subalgebra, as a linear map. -/
noncomputable def adjointRestrict (h : IsAntipode k Δ ε S) (hB : IsCoreSubalgebra k Δ S R g B)
    (a : A) : B →ₗ[k⟦X⟧] B :=
  LinearMap.restrict (p := Subalgebra.toSubmodule B) (q := Subalgebra.toSubmodule B)
    (adjointMap h a) (hB.adjoint_mem a)

/-- A presentation `c = ∑ c'(i) ⊗ c''(i)` of the clasp element converges in `B ⊗̂ A`, and there the
two sums `∑ (S(a) ▷ c'(i)) ⊗ c''(i)` and `∑ c'(i) ⊗ (a ▷ c''(i))` agree. -/
theorem exists_hasSum_tmul (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R)
    (hA : IsTopologicallyFree k A) (hB : IsCoreSubalgebra k Δ S R g B)
    (hc : IsClaspPresentation k S R B c' c'') (a : A) :
    ∃ z : completedTensor k B A,
      HasSum k (fun i => tmul k (adjointRestrict h hB (S a) (c' i)) (c'' i : A)) z ∧
        HasSum k (fun i => tmul k (c' i) (adjoint k Δ S a (c'' i))) z := by
  obtain ⟨Φ, hΦ, hΦt⟩ : ∃ Φ : completedTensor k B A →ₗ[k⟦X⟧] completedTensor k A A,
      Function.Injective Φ ∧ ∀ (b : B) (c : A), Φ (tmul k b c) = tmul k (b : A) c :=
    ⟨_, completionLinearMap_map_injective k hB.isTopologicallyFree hA hA hA B.val.toLinearMap
      LinearMap.id Subtype.val_injective Function.injective_id,
      completionLinearMap_map_tmul k _ _⟩
  have h0 (f : B →ₗ[k⟦X⟧] B) (f' : A →ₗ[k⟦X⟧] A) :
      ∃ z : completedTensor k B A, HasSum k (fun i => tmul k (f (c' i)) (f' (c'' i))) z ∧
        HasSum k (fun i => tmul k (f (c' i) : A) (f' (c'' i))) (Φ z) := by
    have h1 : IsZeroConvergent k fun i => tmul k (f (c' i)) (f' (c'' i)) :=
      (isZeroConvergent_iff k).2 fun n => by
        obtain ⟨F, hF⟩ := (isZeroConvergent_iff k).1 hc.isZeroConvergent_right n
        refine ⟨F, fun i hi => ?_⟩
        obtain ⟨y, hy⟩ := hF i hi
        exact ⟨tmul k (f (c' i)) (f' y), by rw [hy, map_smul, tmul_smul]⟩
    obtain ⟨z, hz⟩ := h1.exists_hasSum k
    refine ⟨z, hz, ?_⟩
    simpa only [hΦt] using hz.map k Φ
  obtain ⟨z, hz, hz'⟩ := h0 (adjointRestrict h hB (S a)) LinearMap.id
  obtain ⟨w, hw, hw'⟩ := h0 LinearMap.id (adjointMap h a)
  have h1 := hasSum_map_tmul (adjointMap h (S a)) LinearMap.id hc.hasSum
  have h2 := hasSum_map_tmul LinearMap.id (adjointMap h a) hc.hasSum
  rw [map_adjoint_claspElement h hR] at h2
  obtain rfl : z = w := hΦ ((hz'.unique k h1).trans (hw'.unique k h2).symm)
  exact ⟨z, hz, hw⟩

/-- The clasp form of a core subalgebra is ad-invariant: `⟨a ▷ x, y⟩ = ⟨x, S(a) ▷ y⟩`. -/
theorem claspForm_adjoint (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R)
    (hA : IsTopologicallyFree k A) (hB : IsCoreSubalgebra k Δ S R g B)
    (hc : IsClaspPresentation k S R B c' c'') (hL : IsClaspForm k B c' c'' L) (a : A)
    (x : closure k (Subalgebra.toSubmodule B)) (y : B) :
    L ⟨adjoint k Δ S a x, adjoint_mem_closure h hB a x.2⟩ y =
      L x ⟨adjoint k Δ S (S a) y, hB.adjoint_mem (S a) y y.2⟩ := by
  have hx : HasSum k (fun i => L x (adjointRestrict h hB (S a) (c' i)) • (c'' i : A))
      (adjoint k Δ S a x) := by
    obtain ⟨b, hb⟩ := hL.exists_hasSum x
    obtain ⟨z, hz, hz'⟩ := exists_hasSum_tmul h hR hA hB hc a
    have e : ∀ (b : B) (c : A),
        completedTensorSliceRight (B := A) (L x) (tmul k b c) = L x b • c := fun b c =>
      completionLinearLift_lift_tmul k _ b c
    have h1 := hz.map k (completedTensorSliceRight (B := A) (L x))
    have h2 := hz'.map k (completedTensorSliceRight (B := A) (L x))
    have h3 := hb.map k (adjointMap h a)
    simp only [e] at h1 h2
    simp only [map_smul, ← apply_basis hL x hb] at h3
    have e' : completedTensorSliceRight (B := A) (L x) z = adjoint k Δ S a x := h2.unique k h3
    rwa [e'] at h1
  have key (j : ι) : L ⟨adjoint k Δ S a x, adjoint_mem_closure h hB a x.2⟩ (c' j) =
      L x (adjointRestrict h hB (S a) (c' j)) :=
    apply_basis (a := fun i => L x (adjointRestrict h hB (S a) (c' i))) hL _ hx j
  obtain ⟨b, ⟨-, hb⟩, -⟩ := hc.isTopologicalBasis_left.existsUnique_coord y
  have h1 := hb.map k (L ⟨adjoint k Δ S a x, adjoint_mem_closure h hB a x.2⟩)
  have h2 := hb.map k (L x ∘ₗ adjointRestrict h hB (S a))
  simp only [map_smul, key, LinearMap.comp_apply] at h1 h2
  exact h1.unique k h2

/-- The antipode of a topological Hopf algebra preserves the counit. -/
theorem counit_antipode (h : IsAntipode k Δ ε S) (a : A) : ε (S a) = ε a := by
  ext n
  let := Truncation.hopfAlgebra k (n + 1) h
  have e : algebraMap k⟦X⟧ (TruncatedSeries k (n + 1)) (ε (S a)) =
      algebraMap k⟦X⟧ (TruncatedSeries k (n + 1)) (ε a) := by
    rw [← Truncation.counit_mk, ← Truncation.counit_mk]
    exact HopfAlgebra.counit_antipode (R := TruncatedSeries k (n + 1)) (Truncation.mk k A (n + 1) a)
  have e' := PowerSeries.X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)) n
    n.lt_succ_self
  rwa [map_sub, sub_eq_zero] at e'

/-- The twist forms of a core subalgebra of a topological ribbon Hopf algebra are ad-invariant:
`T±(a ▷ y) = ε(a) T±(y)`. -/
theorem twistForm_adjoint (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R) {r : A}
    (hr : IsUnit r) (hrc : ∀ x : A, r * x = x * r)
    (hrr : r * r = drinfeldElement k S R * S (drinfeldElement k S R))
    (hg : g * r = drinfeldElement k S R) (hA : IsTopologicallyFree k A)
    (hB : IsCoreSubalgebra k Δ S R g B) {σ : ℤˣ} {T : B →ₗ[k⟦X⟧] k⟦X⟧}
    (hT : IsTwistForm k hB c' c'' σ T) (a : A) (y : B) :
    T ⟨adjoint k Δ S a y, hB.adjoint_mem a y y.2⟩ = ε a * T y := by
  obtain ⟨hc, -, L, hL, rfl⟩ := hT
  have hz : ∀ x : A, twistElement k S R g σ * x = x * twistElement k S R g σ := by
    intro x
    unfold twistElement
    split_ifs
    · have e : ribbonFormula k S R g = r :=
        hR.completionLinearLift_antipode_mul_mul_eq k h hr hrc hrr hg
      rw [e, hrc]
    · have e : r * ribbonInverse k R g = 1 :=
        hR.mul_completionLinearLift_mul_mul_eq_one k h hr hrc hg
      refine hr.mul_left_cancel ?_
      rw [← mul_assoc, e, one_mul, ← mul_assoc, hrc, mul_assoc, e, mul_one]
  obtain ⟨b, rfl⟩ := h.bijective.2 a
  have e := claspForm_adjoint h hR hA hB hc hL b ⟨_, hB.twistElement_mem_closure k σ⟩ y
  rw [← e, counit_antipode h]
  have e' : (⟨adjoint k Δ S b (twistElement k S R g σ), adjoint_mem_closure h hB b
      (hB.twistElement_mem_closure k σ)⟩ : closure k (Subalgebra.toSubmodule B)) =
      ε b • ⟨twistElement k S R g σ, hB.twistElement_mem_closure k σ⟩ :=
    Subtype.ext ((forall_adjoint_eq_iff h _).2 (fun x => (hz x).symm) b)
  rw [e', map_smul]
  rfl

end Checks.HadicClaspForm

/-
Linear maps of fields that are continuous and have proper supports.
-/
import Canon.Lemmas.FieldTheory.BV.Slot

/-!
# Proper maps of fields

A linear map of the smooth sections of a bundle of fields is proper here when it takes smooth
families to smooth families and its values over a compact set depend on the argument near a
compact set only, and conversely.  Differential operators, parametrices with properly supported
kernels and their composites are of this kind.  The value at a point is then a functional with
compact support, so that the calculus of functionals applies to these maps.

## Main definitions

* `BVTheory.IsProperFieldMap`: the proper maps.
* `BVTheory.IsHomogeneousFieldMap`: the maps of one degree.
* `BVTheory.evalFieldMap`: the value at a point, as a functional of degree one.

## Main results

* `BVTheory.IsFieldOperator.isProperFieldMap`: differential operators are proper.
* `BVTheory.IsProperFieldMap.comp`: composites are proper.
* `BVTheory.IsProperFieldMap.evalFieldMap_spec`: the values at points are functionals.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- The fields are smooth maps. -/
theorem contMDiff_projectField {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (E.projectField u) :=
  contMDiff_pi_space.2 fun a => by
    simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct]
    exact contMDiff_finsetSum fun b _ => (E.contMDiff_proj a b).mul (contMDiff_pi_space.1 hu b)

/-- The projection to the fields is idempotent. -/
theorem projectField_idem (u : M → Fin E.size → ℝ) :
    E.projectField (E.projectField u) = E.projectField u :=
  funext fun x => by
    simp only [FieldBundle.projectField, Matrix.mulVec_mulVec, E.proj_mul_proj]

/-- A linear map of fields which takes smooth families to smooth families, sees only the fields,
has values in them, and is proper: over a compact set its values depend only on the argument
near a compact set, and the values on arguments supported in a compact set vanish off one. -/
structure IsProperFieldMap (A : FieldOp E) : Prop where
  /-- It is additive. -/
  map_add : ∀ u v, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → A (u + v) = A u + A v
  /-- It commutes with scalars. -/
  map_smul : ∀ (c : ℝ) u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (c • u) = c • A u
  /-- It takes smooth families to smooth families. -/
  contMDiff_family : ∀ (m : ℕ) (Φ : EuclideanSpace ℝ (Fin m) → M → Fin E.size → ℝ),
    ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
        (fun q : EuclideanSpace ℝ (Fin m) × M => Φ q.1 q.2) →
      ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin m) × M => A (Φ q.1) q.2
  /-- It sees only the fields. -/
  apply_projectField : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
    A (E.projectField u) = A u
  /-- Its values are fields. -/
  projectField_apply : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
    E.projectField (A u) = A u
  /-- The values over a compact set depend on the argument near a compact set only. -/
  exists_input : ∀ C : Set M, IsCompact C → ∃ C', IsCompact C' ∧
    ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → (∀ y ∈ C', u =ᶠ[𝓝 y] 0) →
      ∀ x ∈ C, A u x = 0
  /-- The values on arguments with support in a compact set vanish off one. -/
  exists_output : ∀ C : Set M, IsCompact C → ∃ C', IsCompact C' ∧
    ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → tsupport u ⊆ C →
      ∀ x ∉ C', A u x = 0

/-- A map of fields has degree `d`: the component of degree `p + d` of a value depends on the
components of degree `p` of the argument alone. -/
def IsHomogeneousFieldMap (d : ℤ) (A : FieldOp E) : Prop :=
  ∀ u : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ a x,
    (∀ y c, E.degree c + d = E.degree a → u y c = 0) → A u x a = 0

/-- A differential operator on the fields has its degree. -/
theorem IsFieldOperator.isHomogeneousFieldMap {d : ℤ} {A : FieldOp E} (h : IsFieldOperator d A) :
    IsHomogeneousFieldMap d A :=
  h.apply_eq_zero

namespace IsProperFieldMap

variable {A B : FieldOp E}

/-- Smooth maps go to smooth maps. -/
theorem contMDiff_apply (hA : IsProperFieldMap A) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (A u) :=
  (hA.contMDiff_family 0 (fun _ => u) (hu.comp contMDiff_snd)).comp
    ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)

/-- The zero map goes to zero. -/
theorem map_zero (hA : IsProperFieldMap A) : A 0 = 0 := by
  simpa using hA.map_smul 0 0 contMDiff_const

/-- It commutes with differences. -/
theorem map_sub (hA : IsProperFieldMap A) {u v : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v) : A (u - v) = A u - A v :=
  eq_sub_of_add_eq (by rw [← hA.map_add (u - v) v (hu.sub hv) hv, sub_add_cancel])

/-- It commutes with finite sums. -/
theorem map_sum (hA : IsProperFieldMap A) {ι : Type*} (s : Finset ι)
    {f : ι → M → Fin E.size → ℝ} (hf : ∀ i ∈ s, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (f i)) :
    A (∑ i ∈ s, f i) = ∑ i ∈ s, A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hA.map_zero
  | @insert a s ha ih =>
    have h2 : ∀ i ∈ s, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (f i) := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hA.map_add _ _ (hf a (Finset.mem_insert_self a s)) ?_, ih h2]
    rw [show ∑ i ∈ s, f i = fun x => ∑ i ∈ s, f i x from funext fun x => Finset.sum_apply ..]
    exact contMDiff_finsetSum h2

/-- Two arguments equal near the compact set of inputs have equal values over the outputs. -/
theorem exists_congr (hA : IsProperFieldMap A) {C : Set M} (hC : IsCompact C) :
    ∃ C', IsCompact C' ∧ ∀ u v, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → (∀ y ∈ C', u =ᶠ[𝓝 y] v) →
        ∀ x ∈ C, A u x = A v x := by
  obtain ⟨C', hC', h⟩ := hA.exists_input C hC
  refine ⟨C', hC', fun u v hu hv he x hx => sub_eq_zero.1 ?_⟩
  have h0 := h (u - v) (hu.sub hv) (fun y hy => (he y hy).mono fun z hz => by simp [hz]) x hx
  rwa [hA.map_sub hu hv] at h0

end IsProperFieldMap

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- A differential operator on the fields is proper. -/
theorem IsFieldOperator.isProperFieldMap {d : ℤ} {A : FieldOp E} (h : IsFieldOperator d A) :
    IsProperFieldMap A := by
  obtain ⟨r, hr⟩ := h.isDiffOp
  have hloc : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x, u =ᶠ[𝓝 x] 0 → A u x = 0 :=
    fun u hu x he => by
      rw [hr.apply_congr_nhds hu (v := 0) contMDiff_const he, hr.map_zero, Pi.zero_apply]
  exact ⟨hr.map_add, hr.map_smul, fun m Φ hΦ => hr.contMDiff_apply_family hΦ,
    h.apply_projectField, h.projectField_apply,
    fun C hC => ⟨C, hC, fun u hu h0 x hx => hloc u hu x (h0 x hx)⟩,
    fun C hC => ⟨C, hC, fun u hu hsub x hx =>
      hloc u hu x (notMem_tsupport_iff_eventuallyEq.1 fun h' => hx (hsub h'))⟩⟩

omit [T2Space M] in
/-- Near each point of a product of a parameter space and a power of the manifold there are
coordinates in a Euclidean space with a smooth inverse defined everywhere. -/
theorem exists_parameter_chart {m k : ℕ} (p : EuclideanSpace ℝ (Fin m) × (Fin k → M)) :
    ∃ (N : ℕ) (c : EuclideanSpace ℝ (Fin m) × (Fin k → M) → EuclideanSpace ℝ (Fin N))
      (r : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m) × (Fin k → M)),
      ContMDiff (𝓡 N) ((𝓡 m).prod (powModel n k)) ∞ r ∧
        ContMDiffAt ((𝓡 m).prod (powModel n k)) (𝓡 N) ∞ c p ∧ ∀ᶠ q in 𝓝 p, r (c q) = q := by
  obtain ⟨t₀, x₀⟩ := p
  choose g hg hinv using fun i => exists_global_chart_symm (n := n) (x₀ i)
  let e : (EuclideanSpace ℝ (Fin m) × (Fin k → EuclideanSpace ℝ (Fin n))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ
        (EuclideanSpace ℝ (Fin m) × (Fin k → EuclideanSpace ℝ (Fin n))))) := toEuclidean
  refine ⟨_, fun q => e (q.1, fun i => extChartAt (𝓡 n) (x₀ i) (q.2 i)),
    fun τ => ((e.symm τ).1, fun i => g i ((e.symm τ).2 i)), ?_, ?_, ?_⟩
  · exact (contDiff_fst.comp e.symm.contDiff).contMDiff.prodMk (contMDiff_pow_iff.2 fun i =>
      (hg i).comp ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp
        (contDiff_snd.comp e.symm.contDiff)).contMDiff)
  · have hchart : ∀ i, ContMDiffAt ((𝓡 m).prod (powModel n k)) (𝓡 n) ∞
        (fun q : EuclideanSpace ℝ (Fin m) × (Fin k → M) => extChartAt (𝓡 n) (x₀ i) (q.2 i))
        (t₀, x₀) := fun i => by
      have h1 : ContMDiff ((𝓡 m).prod (powModel n k)) (𝓡 n) ∞
          fun q : EuclideanSpace ℝ (Fin m) × (Fin k → M) => q.2 i :=
        (contMDiff_pow_apply (n := n) i).comp contMDiff_snd
      exact ContMDiffAt.comp (x := (t₀, x₀)) (g := extChartAt (𝓡 n) (x₀ i))
        (contMDiffAt_extChartAt (x := x₀ i)) h1.contMDiffAt
    exact ContMDiffAt.comp (x := (t₀, x₀)) (g := e) e.contDiff.contMDiff.contMDiffAt
      (contMDiffAt_fst.prodMk_space (contMDiffAt_pi_space.2 hchart))
  · filter_upwards [Filter.eventually_all.2 fun i =>
      (((continuous_apply i).comp continuous_snd).continuousAt
        (x := (t₀, x₀))).eventually (hinv i)] with q hq
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact Prod.ext rfl (funext hq)

namespace IsProperFieldMap

variable {A B : FieldOp E}

omit [T2Space M] in
/-- The values on a smooth family with parameters in a Euclidean space and a power of the
manifold form a smooth family. -/
theorem contMDiff_pow_family (hA : IsProperFieldMap A) {m k : ℕ}
    {Φ : EuclideanSpace ℝ (Fin m) × (Fin k → M) → M → Fin E.size → ℝ}
    (hΦ : ContMDiff (((𝓡 m).prod (powModel n k)).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × (Fin k → M)) × M => Φ q.1 q.2) :
    ContMDiff (((𝓡 m).prod (powModel n k)).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × (Fin k → M)) × M => A (Φ q.1) q.2 := by
  rintro ⟨p, y⟩
  obtain ⟨N, c, r, hr, hc, hinv⟩ := exists_parameter_chart (n := n) p
  have hsm := hA.contMDiff_family N (fun τ => Φ (r τ))
    (hΦ.comp ((hr.comp contMDiff_fst).prodMk contMDiff_snd))
  refine (hsm.contMDiffAt.comp (p, y)
    ((hc.comp (p, y) contMDiffAt_fst).prodMk contMDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually hinv] with q hq
  simp only [Function.comp_apply, hq]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The composite of proper maps is proper. -/
theorem comp (hA : IsProperFieldMap A) (hB : IsProperFieldMap B) :
    IsProperFieldMap (A ∘ B : FieldOp E) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hB' := fun {u} hu => hB.contMDiff_apply (u := u) hu
  refine ⟨fun u v hu hv => ?_, fun c u hu => ?_, fun m Φ hΦ => ?_, fun u hu => ?_, fun u hu => ?_,
    fun C hC => ?_, fun C hC => ?_⟩
  · simp only [Function.comp_apply, hB.map_add u v hu hv, hA.map_add _ _ (hB' hu) (hB' hv)]
  · simp only [Function.comp_apply, hB.map_smul c u hu, hA.map_smul c _ (hB' hu)]
  · exact hA.contMDiff_family m (fun t => B (Φ t)) (hB.contMDiff_family m Φ hΦ)
  · simp only [Function.comp_apply, hB.apply_projectField u hu]
  · exact hA.projectField_apply _ (hB' hu)
  · obtain ⟨C₁, hC₁, h1⟩ := hA.exists_input C hC
    obtain ⟨C₂, hC₂, hsub⟩ := exists_compact_superset hC₁
    obtain ⟨C₃, hC₃, h3⟩ := hB.exists_input C₂ hC₂
    refine ⟨C₃, hC₃, fun u hu h0 x hx => h1 _ (hB' hu) (fun y hy => ?_) x hx⟩
    filter_upwards [mem_interior_iff_mem_nhds.1 (hsub hy)] with z hz
    exact h3 u hu h0 z hz
  · obtain ⟨C₁, hC₁, h1⟩ := hB.exists_output C hC
    obtain ⟨C₂, hC₂, h2⟩ := hA.exists_output C₁ hC₁
    exact ⟨C₂, hC₂, fun u hu hsub x hx => h2 _ (hB' hu) (closure_minimal
      (fun y hy => by_contra fun hn => hy (h1 u hu hsub y hn)) hC₁.isClosed) x hx⟩

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The sum of proper maps is proper. -/
theorem add (hA : IsProperFieldMap A) (hB : IsProperFieldMap B) :
    IsProperFieldMap (A + B) := by
  refine ⟨fun u v hu hv => ?_, fun c u hu => ?_, fun m Φ hΦ => ?_, fun u hu => ?_, fun u hu => ?_,
    fun C hC => ?_, fun C hC => ?_⟩
  · simp only [Pi.add_apply, hA.map_add u v hu hv, hB.map_add u v hu hv]
    abel
  · simp only [Pi.add_apply, hA.map_smul c u hu, hB.map_smul c u hu, smul_add]
  · exact (hA.contMDiff_family m Φ hΦ).add (hB.contMDiff_family m Φ hΦ)
  · simp only [Pi.add_apply, hA.apply_projectField u hu, hB.apply_projectField u hu]
  · funext x
    simp only [Pi.add_apply, FieldBundle.projectField, Matrix.mulVec_add]
    exact congrArg₂ (· + ·) (congrFun (hA.projectField_apply u hu) x)
      (congrFun (hB.projectField_apply u hu) x)
  · obtain ⟨C₁, hC₁, h1⟩ := hA.exists_input C hC
    obtain ⟨C₂, hC₂, h2⟩ := hB.exists_input C hC
    exact ⟨C₁ ∪ C₂, hC₁.union hC₂, fun u hu h0 x hx => by
      simp [h1 u hu (fun y hy => h0 y (.inl hy)) x hx, h2 u hu (fun y hy => h0 y (.inr hy)) x hx]⟩
  · obtain ⟨C₁, hC₁, h1⟩ := hA.exists_output C hC
    obtain ⟨C₂, hC₂, h2⟩ := hB.exists_output C hC
    exact ⟨C₁ ∪ C₂, hC₁.union hC₂, fun u hu hsub x hx => by
      simp [h1 u hu hsub x fun h => hx (.inl h), h2 u hu hsub x fun h => hx (.inr h)]⟩

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A multiple of a proper map by a constant is proper. -/
theorem const_smul (hA : IsProperFieldMap A) (c : ℝ) : IsProperFieldMap (c • A) := by
  refine ⟨fun u v hu hv => ?_, fun b u hu => ?_, fun m Φ hΦ => ?_, fun u hu => ?_, fun u hu => ?_,
    fun C hC => ?_, fun C hC => ?_⟩
  · simp only [Pi.smul_apply, hA.map_add u v hu hv, smul_add]
  · simp only [Pi.smul_apply, hA.map_smul b u hu, smul_comm c b]
  · exact (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul (hA.contMDiff_family m Φ hΦ)
  · simp only [Pi.smul_apply, hA.apply_projectField u hu]
  · funext x
    simp only [Pi.smul_apply, FieldBundle.projectField, Matrix.mulVec_smul]
    exact congrArg (c • ·) (congrFun (hA.projectField_apply u hu) x)
  · obtain ⟨C₁, hC₁, h1⟩ := hA.exists_input C hC
    exact ⟨C₁, hC₁, fun u hu h0 x hx => by simp [h1 u hu h0 x hx]⟩
  · obtain ⟨C₁, hC₁, h1⟩ := hA.exists_output C hC
    exact ⟨C₁, hC₁, fun u hu hsub x hx => by simp [h1 u hu hsub x hx]⟩

end IsProperFieldMap

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The product with a smooth function followed by the projection to the fields is proper. -/
theorem isProperFieldMap_mul_projectField {χ : M → ℝ} (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) :
    IsProperFieldMap (fun u => χ • E.projectField u : FieldOp E) := by
  refine ⟨fun u v _ _ => ?_, fun c u _ => ?_, fun m Φ hΦ => ?_, fun u _ => ?_, fun u _ => ?_,
    fun C hC => ⟨C, hC, fun u _ h0 x hx => ?_⟩, fun C hC => ⟨C, hC, fun u _ hsub x hx => ?_⟩⟩
  · funext x
    simp [FieldBundle.projectField, Matrix.mulVec_add]
  · funext x
    simp [FieldBundle.projectField, Matrix.mulVec_smul, smul_comm (χ x) c]
  · refine (hχ.comp contMDiff_snd).smul (contMDiff_pi_space.2 fun a => ?_)
    simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct]
    exact contMDiff_finsetSum fun b _ =>
      ((E.contMDiff_proj a b).comp contMDiff_snd).mul (contMDiff_pi_space.1 hΦ b)
  · rw [projectField_idem]
  · funext x
    simp only [FieldBundle.projectField, Pi.smul_apply', Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      E.proj_mul_proj]
  · have hu0 : u x = 0 := (h0 x hx).eq_of_nhds
    simp [FieldBundle.projectField, hu0]
  · simp [FieldBundle.projectField, image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Degrees add under composition. -/
theorem IsHomogeneousFieldMap.comp {d e : ℤ} {A B : FieldOp E} (hA : IsHomogeneousFieldMap d A)
    (hB : IsHomogeneousFieldMap e B) (hB' : IsProperFieldMap B) :
    IsHomogeneousFieldMap (d + e) (A ∘ B : FieldOp E) := fun u hu a x h =>
  hA _ (hB'.contMDiff_apply hu) a x fun y c hc =>
    hB u hu c y fun z b hb => h z b (by omega)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The sum of maps of one degree has that degree. -/
theorem IsHomogeneousFieldMap.add {d : ℤ} {A B : FieldOp E} (hA : IsHomogeneousFieldMap d A)
    (hB : IsHomogeneousFieldMap d B) : IsHomogeneousFieldMap d (A + B) := fun u hu a x h => by
  simp [hA u hu a x h, hB u hu a x h]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A multiple of a map of one degree has that degree. -/
theorem IsHomogeneousFieldMap.const_smul {d : ℤ} {A : FieldOp E} (hA : IsHomogeneousFieldMap d A)
    (c : ℝ) : IsHomogeneousFieldMap d (c • A) := fun u hu a x h => by
  simp [hA u hu a x h]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A map of degree `d` multiplies the sign `(-1)` to the degree by `(-1) ^ d`. -/
theorem IsHomogeneousFieldMap.apply_scale {d : ℤ} {A : FieldOp E}
    (hA : IsHomogeneousFieldMap d A) (hA' : IsProperFieldMap A) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (ε : Fin E.size → ℝ) (r : ℝ) (a : Fin E.size)
    (hε : ∀ c, E.degree c + d = E.degree a → ε c = r) (x : M) :
    A (fun y c => ε c * u y c) x a = r * A u x a := by
  have hεu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun y c => ε c * u y c :=
    contMDiff_pi_space.2 fun c => contMDiff_const.mul (contMDiff_pi_space.1 hu c)
  have hru : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (r • u) :=
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := r)).smul hu
  have h0 := hA ((fun y c => ε c * u y c) - r • u) (hεu.sub hru) a x fun y c hc => by
    simp [hε c hc]
  rw [hA'.map_sub hεu hru, hA'.map_smul r u hu] at h0
  simpa [sub_eq_zero] using h0

open scoped Classical in
/-- The component `a` at `x` of the values of a map of fields, as a functional of degree one. -/
def evalFieldMap (A : FieldOp E) (x : M) (a : Fin E.size) : Functional E 1 :=
  fun s => if IsSmoothKernel s then A (fun y c => s (fun _ => y) fun _ => c) x a else 0

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- An array of degree one gives a smooth map. -/
theorem IsSmoothKernel.contMDiff_toField {s : Kernel E 1} (hs : IsSmoothKernel s) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun y c => s (fun _ => y) fun _ => c :=
  contMDiff_pi_space.2 fun _ => (contMDiff_pi_space.1 hs _).comp
    (contMDiff_pow_iff.2 fun _ => contMDiff_id)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The value on a smooth array. -/
theorem evalFieldMap_apply (A : FieldOp E) (x : M) (a : Fin E.size) {s : Kernel E 1}
    (hs : IsSmoothKernel s) :
    evalFieldMap A x a s = A (fun y c => s (fun _ => y) fun _ => c) x a :=
  if_pos hs

/-- **The values at a point of a proper map are functionals with compact support**, over any set
of inputs of a set containing the point. -/
theorem IsProperFieldMap.evalFieldMap_spec {A : FieldOp E} (hA : IsProperFieldMap A) {x : M}
    (a : Fin E.size) :
    IsDistribution (evalFieldMap A x a) ∧ IsCompact (distSupport (evalFieldMap A x a)) := by
  obtain ⟨C', hC', hin⟩ := hA.exists_congr (isCompact_singleton (x := x))
  have hK : IsCompact (Set.univ.pi fun _ : Fin 1 => C') := isCompact_univ_pi fun _ => hC'
  suffices h : IsDistribution (evalFieldMap A x a) ∧
      distSupport (evalFieldMap A x a) ⊆ Set.univ.pi fun _ : Fin 1 => C' from
    ⟨h.1, hK.of_isClosed_subset (isClosed_distSupport _) h.2⟩
  refine isDistribution_of_localised hK (fun s t hs ht => ?_) (fun c s hs => ?_)
    (fun s hs => if_neg hs) (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · rw [evalFieldMap_apply A x a (hs.add ht), evalFieldMap_apply A x a hs,
      evalFieldMap_apply A x a ht, ← Pi.add_apply (A _ x) (A _ x), ← Pi.add_apply,
      ← hA.map_add _ _ hs.contMDiff_toField ht.contMDiff_toField]
    rfl
  · rw [evalFieldMap_apply A x a (hs.const_smul c), evalFieldMap_apply A x a hs]
    exact congrFun (congrFun (hA.map_smul c _ hs.contMDiff_toField) x) a
  · rw [evalFieldMap_apply A x a (hs.mul_fun hφ), evalFieldMap_apply A x a hs]
    refine congrFun (hin _ _ (hs.mul_fun hφ).contMDiff_toField hs.contMDiff_toField
      (fun y hy => ?_) x rfl) a
    have hnear := (continuous_pi fun _ : Fin 1 => continuous_id).continuousAt.eventually
      (h1 (fun _ => y) fun _ _ => hy)
    filter_upwards [hnear] with z hz
    funext c
    simp only [id_eq, Pi.one_apply] at hz
    simp [hz]
  · rw [evalFieldMap_apply A x a hs.projectKernel, evalFieldMap_apply A x a hs,
      ← hA.apply_projectField _ hs.contMDiff_toField]
    refine congrArg (fun u => A u x a) (funext fun y => funext fun c => ?_)
    simp only [FieldBundle.projectKernel, FieldBundle.projectField, Matrix.mulVec, dotProduct,
      Fin.prod_univ_one]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin E.size)) _ _ fun β => ?_
    simp only [Equiv.funUnique_apply]
    congr 2
    funext i
    rw [Subsingleton.elim i default]
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [evalFieldMap_apply A x a (hσ' _)]
    refine contMDiff_iff_contDiff.1 (contMDiff_pi_space.1 ((hA.contMDiff_family m
      (fun t y c => σ t (fun _ => y) fun _ => c) (contMDiff_pi_space.2 fun c =>
        (contMDiff_pi_space.1 hσ _).comp (contMDiff_fst.prodMk
          (contMDiff_pow_iff.2 fun _ => contMDiff_snd)))).comp
      (contMDiff_id.prodMk contMDiff_const)) a)

end BVTheory

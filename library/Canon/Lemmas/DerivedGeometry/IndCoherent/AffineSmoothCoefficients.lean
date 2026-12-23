import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells.Homology
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectCriterion
import Canon.Lemmas.RingTheory.SplitAtPrime

/-!
# Semifree modules by the degrees of their coefficients

In an element of degree `n` of a semifree module over a connective algebra `R` the coefficient at
a generator of degree `n - t` has degree `t`.  If those of degree less than `t` vanish, the part
of degree `t` of the differential is that of the complex `F ⊗ H₀(R)` tensored with `H_t(R)`.  So
where that complex splits, the lowest coefficients of a cycle can be removed by a differential,
and where the homology of `R` vanishes, an element can be corrected to a cycle upwards.

## Main definitions and results

* `Finsupp.scalarExtend`: the extension of an endomorphism of a free module to coefficients in a
  module.
* `DerivedGeometry.SemifreeModule.classMap`: the base change to `H₀(R)` on elements.
* `DerivedGeometry.SemifreeModule.IsSplitAt`: the base change splits in one degree at a prime.
* `DerivedGeometry.SemifreeModule.exists_smul_sub_d_apply_eq_zero`: lowering.
* `DerivedGeometry.SemifreeModule.exists_sub_mem_cycles`: correction to a cycle.
-/

universe u

open CategoryTheory DirectSum

namespace Finsupp

variable {A ι Q Q' : Type*} [CommRing A] [AddCommGroup Q] [Module A Q] [AddCommGroup Q']
  [Module A Q']

/-- An endomorphism of a free module, on combinations with coefficients in a module. -/
noncomputable def scalarExtend (f : (ι →₀ A) →ₗ[A] (ι →₀ A)) : (ι →₀ Q) →ₗ[A] (ι →₀ Q) :=
  Finsupp.lsum A fun i =>
    ∑ j ∈ (f (single i 1)).support, f (single i 1) j • Finsupp.lsingle j

theorem scalarExtend_single (f : (ι →₀ A) →ₗ[A] (ι →₀ A)) (i : ι) (q : Q) :
    scalarExtend f (single i q) =
      (f (single i 1)).mapRange (LinearMap.toSpanSingleton A Q q) (map_zero _) := by
  classical
  rw [scalarExtend, lsum_single, LinearMap.sum_apply]
  conv_rhs => rw [← (f (single i 1)).sum_single, Finsupp.sum]
  rw [← mapRange.linearMap_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mapRange.linearMap_apply, mapRange_single, LinearMap.smul_apply, lsingle_apply, smul_single,
    LinearMap.toSpanSingleton_apply]

/-- The extension is natural in the coefficients. -/
theorem scalarExtend_mapRange (f : (ι →₀ A) →ₗ[A] (ι →₀ A)) (φ : A →ₗ[A] Q) (v : ι →₀ A) :
    scalarExtend f (v.mapRange φ (map_zero φ)) = (f v).mapRange φ (map_zero φ) := by
  suffices h : scalarExtend f ∘ₗ mapRange.linearMap φ = mapRange.linearMap φ ∘ₗ f from
    LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
  change scalarExtend f (mapRange φ (map_zero φ) (single i 1)) = mapRange φ (map_zero φ) _
  rw [mapRange_single, scalarExtend_single]
  congr 1
  ext y
  rw [LinearMap.toSpanSingleton_apply, ← map_smul, smul_eq_mul, mul_one]

/-- An identity between endomorphisms on the combinations of a set of generators holds for the
extensions. -/
theorem scalarExtend_identity {d G K : (ι →₀ A) →ₗ[A] (ι →₀ A)} {c : A} {T : Set ι}
    (h : ∀ x ∈ supported A A T, c • x = d (G x) + K (d x)) {z : ι →₀ Q}
    (hz : z ∈ supported Q A T) :
    c • z = scalarExtend d (scalarExtend G z) + scalarExtend K (scalarExtend d z) := by
  rw [← z.sum_single, Finsupp.sum]
  simp only [Finset.smul_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : single i (z i) =
      (single i (1 : A)).mapRange (LinearMap.toSpanSingleton A Q (z i)) (map_zero _) := by
    rw [mapRange_single, LinearMap.toSpanSingleton_apply, one_smul]
  rw [e, scalarExtend_mapRange, scalarExtend_mapRange, scalarExtend_mapRange,
    scalarExtend_mapRange, ← mapRange.linearMap_apply, ← mapRange.linearMap_apply,
    ← mapRange.linearMap_apply, ← map_smul, ← map_add,
    h _ (single_mem_supported A _ ((mem_supported _ _).1 hz hi))]

/-- The square of the extension of a differential is zero. -/
theorem scalarExtend_scalarExtend_eq_zero {d : (ι →₀ A) →ₗ[A] (ι →₀ A)} (hd : ∀ x, d (d x) = 0)
    (z : ι →₀ Q) : scalarExtend d (scalarExtend d z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | single i q => rw [scalarExtend_single, scalarExtend_mapRange, hd, mapRange_zero]

/-- The extension respects supports. -/
theorem scalarExtend_mem_supported {f : (ι →₀ A) →ₗ[A] (ι →₀ A)} {T T' : Set ι}
    (h : ∀ x ∈ supported A A T, f x ∈ supported A A T') {z : ι →₀ Q}
    (hz : z ∈ supported Q A T) : scalarExtend f z ∈ supported Q A T' := by
  rw [← z.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [scalarExtend_single]
  exact (mem_supported _ _).2 fun j hj => (mem_supported _ _).1
    (h _ (single_mem_supported A _ ((mem_supported _ _).1 hz hi)))
    (support_mapRange (hf := map_zero _) (Finset.mem_coe.1 hj))

end Finsupp

namespace DerivedGeometry.SemifreeModule

open CommDGAlgCat

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
  (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0) (F : SemifreeModule R.obj)

omit hR in
theorem eq_zero_of_mem_deg {m m' : ℤ} (h : m ≠ m') {a : R.obj.carrier} (ha : a ∈ R.obj.deg m)
    (ha' : a ∈ R.obj.deg m') : a = 0 :=
  (decompose_of_mem_same R.obj.deg ha).symm.trans (decompose_of_mem_ne R.obj.deg ha' h.symm)

include hR in
theorem d_eq_zero_of_mem_zero {a : R.obj.carrier} (ha : a ∈ R.obj.deg 0) : R.obj.d a = 0 :=
  hR _ (by norm_num : (0 : ℤ) - 1 < 0) _ (R.obj.d_mem ha)

theorem coeffClass_of_mem_zero {a : R.obj.carrier} (ha : a ∈ R.obj.deg 0) :
    coeffClass hR a = toZeroHomology R ⟨a, ha, d_eq_zero_of_mem_zero hR ha⟩ :=
  congrArg (toZeroHomology R) (Subtype.ext (decompose_of_mem_same R.obj.deg ha))

theorem coeffClass_of_ne {m : ℤ} (hm : m ≠ 0) {a : R.obj.carrier} (ha : a ∈ R.obj.deg m) :
    coeffClass hR a = 0 :=
  (congrArg (toZeroHomology R) (Subtype.ext (decompose_of_mem_ne R.obj.deg ha hm) :
    zeroPartHom hR a = 0)).trans (map_zero _)

theorem exists_coeffClass_eq (r : R.zeroHomology) :
    ∃ a ∈ R.obj.deg 0, coeffClass hR a = r := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨a.1, a.2.1, coeffClass_of_mem_zero hR a.2.1⟩

/-- The base change to `H₀`, on elements. -/
noncomputable def classMap : (F.basis →₀ R.obj.carrier) →+ F.basis →₀ R.zeroHomology :=
  Finsupp.mapRange.addMonoidHom (coeffClass hR).toRingHom.toAddMonoidHom

theorem classMap_apply (x : F.basis →₀ R.obj.carrier) (i : F.basis) :
    F.classMap hR x i = coeffClass hR (x i) := rfl

theorem classMap_single (i : F.basis) (a : R.obj.carrier) :
    F.classMap hR (Finsupp.single i a) = Finsupp.single i (coeffClass hR a) :=
  Finsupp.mapRange_single (hf := map_zero (coeffClass hR))

theorem classMap_smul (a : R.obj.carrier) (x : F.basis →₀ R.obj.carrier) :
    F.classMap hR (a • x) = coeffClass hR a • F.classMap hR x :=
  Finsupp.ext fun i => map_mul (coeffClass hR) a (x i)

theorem classMap_mem {q : ℤ} {x : F.basis →₀ R.obj.carrier} (hx : x ∈ F.degSubgroup q) :
    F.classMap hR x ∈ F.classPiece q :=
  (Finsupp.mem_supported _ _).2 fun i hi => by
    by_contra h
    exact Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hi)
      (coeffClass_of_ne hR (m := q - F.degree i) (sub_ne_zero.2 (Ne.symm h)) (hx i))

theorem classMap_d (x : F.basis →₀ R.obj.carrier) :
    F.classMap hR (extendD R.obj F.differential x) = F.classD hR (F.classMap hR x) := by
  have hd : ∀ a : R.obj.carrier, coeffClass hR (R.obj.d a) = 0 := fun a => by
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | @homogeneous m a =>
      rcases eq_or_ne m 1 with rfl | hm
      · rw [coeffClass_of_mem_zero hR (by simpa using R.obj.d_mem a.2)]
        exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨a.1, a.2, rfl⟩
      · exact coeffClass_of_ne hR (sub_ne_zero.2 hm) (R.obj.d_mem a.2)
  have ht : ∀ a : R.obj.carrier, coeffClass hR (Twist.twist R.obj a) = coeffClass hR a :=
    fun a => by
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | @homogeneous m a =>
      rw [Twist.twist_apply a.2, map_zsmul]
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [coeffClass_of_ne hR hm a.2, smul_zero]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i c =>
    rw [extendD_single, map_add, classMap_single, hd, Finsupp.single_zero, zero_add,
      classMap_smul, ht, classMap_single, ← Finsupp.smul_single_one i (coeffClass hR c), map_smul,
      classD_single]
    rfl

/-- Combinations over `H₀` lift to elements with coefficients of degree zero. -/
theorem exists_classMap_eq {q : ℤ} {v : F.basis →₀ R.zeroHomology} (hv : v ∈ F.classPiece q) :
    ∃ x ∈ F.degSubgroup q, (∀ i, x i ≠ 0 → F.degree i = q) ∧ F.classMap hR x = v := by
  classical
  choose a ha hav using exists_coeffClass_eq hR
  refine ⟨∑ i ∈ v.support, Finsupp.single i (a (v i)), sum_mem fun i hi => F.single_mem (ha _)
    (by rw [zero_add]; exact (Finsupp.mem_supported _ _).1 hv hi), fun i hi => ?_, ?_⟩
  · refine (Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 fun h => hi ?_)
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne fun e : i = j =>
      Finsupp.mem_support_iff.1 hj (e ▸ h)
  · rw [map_sum]
    conv_rhs => rw [← v.sum_single, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [classMap_single, hav]

/-- The base change to `H₀` splits in degree `q` at the prime `p`, up to a scalar outside it. -/
def IsSplitAt (p : Ideal R.zeroHomology) (q : ℤ) : Prop :=
  ∃ c ∉ p, ∃ G K : (F.basis →₀ R.zeroHomology) →ₗ[R.zeroHomology] F.basis →₀ R.zeroHomology,
    (∀ x ∈ F.classPiece q, G x ∈ F.classPiece (q + 1)) ∧
    (∀ x ∈ F.classPiece (q - 1), K x ∈ F.classPiece q) ∧
    ∀ x ∈ F.classPiece q, c • x = F.classD hR (G x) + K (F.classD hR x)

section Part

variable {n t : ℤ} {x : F.basis →₀ R.obj.carrier}

include hR in
theorem apply_eq_zero_of_lt_zero (hx : x ∈ F.degSubgroup n) {i : F.basis}
    (h : n - F.degree i < 0) : x i = 0 :=
  hR _ h _ (hx i)

include hR in
/-- Below the first coefficient degree the differential is that of the coefficient. -/
theorem extendD_apply_of_lt (h : ∀ i, n - F.degree i < t → x i = 0) {l : F.basis}
    (hl : n - 1 - F.degree l < t) :
    extendD R.obj F.differential x l = R.obj.d (x l) :=
  extendD_apply_of_forall_eq_zero fun i hi => by_contra fun hne => by
    have := degree_lt_of_differential (fun e he => eq_bot_iff.2 fun x hx => hR e he x hx) hne
    exact Finsupp.mem_support_iff.1 hi (h i (by omega))

/-- The class of an element as a cycle of degree `t`, zero if it is none. -/
noncomputable def cycleClass (t : ℤ) (a : R.obj.carrier) : (DGModule.self R.obj).homology t :=
  open scoped Classical in
  if h : a ∈ (DGModule.self R.obj).cycles t then QuotientAddGroup.mk ⟨a, h⟩ else 0

omit hR in
theorem cycleClass_zero : cycleClass (R := R) t 0 = 0 := by
  exact (dif_pos (zero_mem _)).trans rfl

omit hR in
theorem cycleClass_of_mem {a : R.obj.carrier} (h : a ∈ (DGModule.self R.obj).cycles t) :
    cycleClass t a = QuotientAddGroup.mk ⟨a, h⟩ :=
  dif_pos h

include hR in
theorem mul_mem_cycles {a b : R.obj.carrier} (ha : a ∈ R.obj.deg 0)
    (hb : b ∈ (DGModule.self R.obj).cycles t) : a * b ∈ (DGModule.self R.obj).cycles t := by
  refine ⟨?_, ?_⟩
  · have := (DGModule.self R.obj).smul_mem ha hb.1
    rwa [zero_add] at this
  · change R.obj.d (a * b) = 0
    simp [R.obj.d_mul b ha, d_eq_zero_of_mem_zero hR ha, show R.obj.d b = 0 from hb.2]

/-- The classes of the coefficients of degree `t`. -/
noncomputable def classVector (t : ℤ) (x : F.basis →₀ R.obj.carrier) :
    F.basis →₀ (DGModule.self R.obj).homology t :=
  x.mapRange (cycleClass t) cycleClass_zero

omit hR in
theorem classVector_mem (hx : x ∈ F.degSubgroup n) :
    F.classVector t x ∈ Finsupp.supported _ R.zeroHomology {i | F.degree i = n - t} :=
  (Finsupp.mem_supported _ _).2 fun i hi => by_contra fun hne : ¬ F.degree i = n - t => by
    refine Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hi) ?_
    change cycleClass t (x i) = 0
    by_cases h : x i ∈ (DGModule.self R.obj).cycles t
    · have h0 : x i = 0 := eq_zero_of_mem_deg (m := n - F.degree i) (by omega) (hx i) h.1
      rw [h0, cycleClass_zero]
    · exact dif_neg h

/-- The first part of the differential is the extension of the differential over `H₀`. -/
theorem classVector_extendD (hx : x ∈ F.degSubgroup n)
    (h : ∀ i, n - F.degree i < t → x i = 0)
    (hcyc : ∀ i, F.degree i = n - t → R.obj.d (x i) = 0) {l : F.basis}
    (hl : n - 1 - F.degree l = t) :
    ∃ hy : extendD R.obj F.differential x l - R.obj.d (x l) ∈ (DGModule.self R.obj).cycles t,
      QuotientAddGroup.mk ⟨_, hy⟩ = (t.negOnePow : ℤ) •
        Finsupp.scalarExtend (F.classD hR) (F.classVector t x) l := by
  classical
  let s := x.support.filter fun i => F.degree i = n - t
  have hsum : extendD R.obj F.differential x l - R.obj.d (x l) =
      ∑ i ∈ s, (t.negOnePow : ℤ) • (F.differential i l * x i) := by
    rw [extendD_apply, add_sub_cancel_left, Finsupp.sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    split_ifs with hit
    · have hxi : x i ∈ R.obj.deg t := by
        have := hx i
        rwa [hit, sub_sub_cancel] at this
      have hδ : F.differential i l ∈ R.obj.deg 0 := by
        have := F.differential_mem i l
        rwa [show F.degree i - 1 - F.degree l = 0 by omega] at this
      rw [Twist.twist_apply hxi, smul_mul_assoc, mul_comm_of_deg_zero hδ (x i)]
    · by_cases hδ : F.differential i l = 0
      · rw [hδ, mul_zero]
      · have := degree_lt_of_differential (fun e he => eq_bot_iff.2 fun x hx => hR e he x hx) hδ
        exact absurd (h i (by omega)) (Finsupp.mem_support_iff.1 hi)
  have hxc : ∀ i ∈ s, x i ∈ (DGModule.self R.obj).cycles t := fun i hi => by
    have hit := (Finset.mem_filter.1 hi).2
    refine ⟨?_, hcyc i hit⟩
    have := hx i
    rwa [hit, sub_sub_cancel] at this
  have hδ : ∀ i ∈ s, F.differential i l ∈ R.obj.deg 0 := fun i hi => by
    have hit := (Finset.mem_filter.1 hi).2
    have := F.differential_mem i l
    rwa [show F.degree i - 1 - F.degree l = 0 by omega] at this
  have hterm : ∀ i ∈ s,
      (t.negOnePow : ℤ) • (F.differential i l * x i) ∈ (DGModule.self R.obj).cycles t := fun i hi =>
    AddSubgroup.zsmul_mem _ (mul_mem_cycles hR (hδ i hi) (hxc i hi)) _
  refine ⟨hsum ▸ sum_mem hterm, ?_⟩
  let π := QuotientAddGroup.mk'
    (((DGModule.self R.obj).boundaries t).addSubgroupOf ((DGModule.self R.obj).cycles t))
  have e : (⟨extendD R.obj F.differential x l - R.obj.d (x l), hsum ▸ sum_mem hterm⟩ :
      (DGModule.self R.obj).cycles t) = ∑ i ∈ s.attach, ⟨_, hterm i.1 i.2⟩ := by
    refine Subtype.ext ?_
    rw [AddSubgroup.val_finsetSum]
    exact hsum.trans
      (Finset.sum_attach s fun i => (t.negOnePow : ℤ) • (F.differential i l * x i)).symm
  change π _ = _
  rw [e, map_sum]
  conv_rhs => rw [← (F.classVector t x).sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  rw [Finset.smul_sum]
  have hsub : (F.classVector t x).support ⊆ s := fun i hi => Finset.mem_filter.2
    ⟨Finsupp.support_mapRange hi, (Finsupp.mem_supported _ _).1 (F.classVector_mem hx) hi⟩
  rw [Finset.sum_subset hsub fun i _ hi => by
    rw [Finsupp.notMem_support_iff.1 hi, Finsupp.single_zero, map_zero, Finsupp.zero_apply,
      smul_zero]]
  rw [← Finset.sum_attach s fun i =>
    (t.negOnePow : ℤ) • Finsupp.scalarExtend (F.classD hR) (Finsupp.single i _) l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.scalarExtend_single, Finsupp.mapRange_apply, classD_single,
    LinearMap.toSpanSingleton_apply]
  change _ = (t.negOnePow : ℤ) •
    (coeffClass hR (F.differential i.1 l) • cycleClass t (x i.1))
  rw [coeffClass_of_mem_zero hR (hδ i.1 i.2), cycleClass_of_mem (hxc i.1 i.2)]
  exact map_zsmul π _ (⟨_, mul_mem_cycles hR (hδ i.1 i.2) (hxc i.1 i.2)⟩ :
    (DGModule.self R.obj).cycles t)

include hR in
/-- If the lowest coefficients are boundaries, a differential removes them. -/
theorem exists_sub_d_apply_eq_zero
    (h : ∀ i, n - F.degree i < t → x i = 0)
    (hb : ∀ i, n - F.degree i = t → x i ∈ (DGModule.self R.obj).boundaries t) :
    ∃ w ∈ F.degSubgroup (n + 1), (∀ i, n + 1 - F.degree i ≠ t + 1 → w i = 0) ∧
      ∀ i, n - F.degree i ≤ t → (x - extendD R.obj F.differential w) i = 0 := by
  classical
  choose c hc hdc using hb
  let f : F.basis → R.obj.carrier := fun i =>
    if h : n - F.degree i = t ∧ i ∈ x.support then c i h.1 else 0
  let w : F.basis →₀ R.obj.carrier :=
    Finsupp.onFinset x.support f fun i hi => by_contra fun h => hi (dif_neg fun h' => h h'.2)
  have hw₀ : ∀ i, n + 1 - F.degree i ≠ t + 1 → w i = 0 := fun i hi =>
    dif_neg fun h' => hi (by omega)
  refine ⟨w, fun i => ?_, hw₀, fun l hl => ?_⟩
  · change f i ∈ _
    by_cases h' : n - F.degree i = t ∧ i ∈ x.support
    · rw [show f i = c i h'.1 from dif_pos h', show n + 1 - F.degree i = t + 1 by omega]
      exact hc i h'.1
    · rw [show f i = 0 from dif_neg h']
      exact zero_mem _
  · rw [Finsupp.sub_apply, F.extendD_apply_of_lt hR (n := n + 1) (t := t + 1)
      (fun i hi => hw₀ i hi.ne) (by omega), sub_eq_zero]
    change x l = R.obj.d (f l)
    rcases hl.lt_or_eq with hlt | heq
    · rw [h l hlt, show f l = 0 from hw₀ l (by omega), map_zero]
    · by_cases hmem : l ∈ x.support
      · rw [show f l = c l heq from dif_pos ⟨heq, hmem⟩]
        exact (hdc l heq).symm
      · rw [show f l = 0 from dif_neg fun h' => hmem h'.2, map_zero,
          Finsupp.notMem_support_iff.1 hmem]

end Part

variable {n : ℤ} {x : F.basis →₀ R.obj.carrier}

/-- **Lowering.** Where the base change to `H₀` splits, an element whose differential has no
coefficients of degree below `T` is, up to a scalar outside the prime, a differential in the
coefficient degrees below `T`. -/
theorem exists_smul_sub_d_apply_eq_zero {p : Ideal R.zeroHomology} [p.IsPrime] (T : ℕ)
    (hs : ∀ t : ℕ, t < T → F.IsSplitAt hR p (n - t)) (hx : x ∈ F.degSubgroup n)
    (hdx : ∀ l, n - 1 - F.degree l < T → extendD R.obj F.differential x l = 0) :
    ∃ a ∈ R.obj.deg 0, coeffClass hR a ∉ p ∧ ∃ y ∈ F.degSubgroup (n + 1),
      ∀ i, n - F.degree i < T → (a • x - extendD R.obj F.differential y) i = 0 := by
  classical
  induction T with
  | zero =>
    refine ⟨1, SetLike.one_mem_graded _, ?_, 0, zero_mem _, fun i hi => ?_⟩
    · rw [map_one]
      exact (Ideal.ne_top_iff_one p).1 ‹p.IsPrime›.ne_top
    · rw [map_zero, sub_zero, one_smul]
      exact F.apply_eq_zero_of_lt_zero hR hx (by exact_mod_cast hi)
  | succ T ih =>
    obtain ⟨a, ha, hap, y, hy, hlow⟩ := ih (fun t ht => hs t (Nat.lt_succ_of_lt ht))
      fun l hl => hdx l (by push_cast; omega)
    obtain ⟨c, hc, G, K, hG, -, hsplit⟩ := hs T (Nat.lt_succ_self T)
    have hdsmul : ∀ {b : R.obj.carrier}, b ∈ R.obj.deg 0 → ∀ z : F.basis →₀ R.obj.carrier,
        extendD R.obj F.differential (b • z) = b • extendD R.obj F.differential z :=
      fun hb z => by
      rw [extendD_smul, d_eq_zero_of_mem_zero hR hb, zero_smul, zero_add, Twist.twist_apply hb]
      simp
    have hsmul : ∀ {b : R.obj.carrier}, b ∈ R.obj.deg 0 → ∀ {m : ℤ} {z : F.basis →₀ R.obj.carrier},
        z ∈ F.degSubgroup m → b • z ∈ F.degSubgroup m := fun hb m z hz => by
      have := F.toDGModule.smul_mem hb hz
      rwa [zero_add] at this
    let x' : F.basis →₀ R.obj.carrier := a • x - extendD R.obj F.differential y
    have hx' : x' ∈ F.degSubgroup n := sub_mem (hsmul ha hx) (by simpa using F.extendD_mem hy)
    have hdx' : extendD R.obj F.differential x' = a • extendD R.obj F.differential x := by
      rw [map_sub, hdsmul ha, F.extendD_extendD, sub_zero]
    have hcyc : ∀ i, F.degree i = n - T → R.obj.d (x' i) = 0 := fun i hi => by
      rw [← F.extendD_apply_of_lt hR hlow (by omega), hdx', Finsupp.smul_apply,
        hdx i (by push_cast; omega), smul_zero]
    let z := F.classVector T x'
    have hdz : Finsupp.scalarExtend (F.classD hR) z = 0 := Finsupp.ext fun l => by
      by_cases hl : n - 1 - F.degree l = T
      · obtain ⟨hy', he⟩ := F.classVector_extendD hR hx' hlow hcyc hl
        have hmem : extendD R.obj F.differential x' l - R.obj.d (x' l) ∈
            (DGModule.self R.obj).boundaries T := by
          rw [hdx', Finsupp.smul_apply, hdx l (by push_cast; omega), smul_zero, zero_sub]
          refine neg_mem ⟨x' l, ?_, rfl⟩
          have := hx' l
          rwa [show n - F.degree l = T + 1 by omega] at this
        rw [(QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 hmem)] at he
        have h' := congrArg (((T : ℤ).negOnePow : ℤ) • ·) he.symm
        simp only [smul_zero, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          one_smul] at h'
        exact h'
      · refine Finsupp.notMem_support_iff.1 fun hmem => hl ?_
        have hl' : F.degree l = n - T - 1 := (Finsupp.mem_supported _ _).1
          (Finsupp.scalarExtend_mem_supported (T := {i | F.degree i = n - T})
            (T' := {i | F.degree i = n - T - 1}) (fun v hv => F.classD_mem hR hv)
            (F.classVector_mem hx')) hmem
        omega
    let v := ((T : ℤ).negOnePow : ℤ) • Finsupp.scalarExtend G z
    have hv : v ∈ Finsupp.supported _ R.zeroHomology {i | F.degree i = n - T + 1} :=
      zsmul_mem (Finsupp.scalarExtend_mem_supported hG (F.classVector_mem hx')) _
    choose r hr using QuotientAddGroup.mk_surjective
      (s := ((DGModule.self R.obj).boundaries T).addSubgroupOf ((DGModule.self R.obj).cycles T))
    let fY : F.basis → R.obj.carrier := fun i => if i ∈ v.support then (r (v i)).1 else 0
    let Y : F.basis →₀ R.obj.carrier :=
      Finsupp.onFinset v.support fY fun i hi => by_contra fun h => hi (if_neg h)
    have hY₁ : ∀ i ∈ v.support, Y i = (r (v i)).1 := fun i hi => if_pos hi
    have hY₀ : ∀ i ∉ v.support, Y i = 0 := fun i hi => if_neg hi
    have hYdeg : Y ∈ F.degSubgroup (n + 1) := fun i => by
      by_cases hi : i ∈ v.support
      · have hi' : F.degree i = n - T + 1 := (Finsupp.mem_supported _ _).1 hv hi
        rw [hY₁ i hi, show n + 1 - F.degree i = T by omega]
        exact (r (v i)).2.1
      · rw [hY₀ i hi]
        exact zero_mem _
    have hYcyc : ∀ i, R.obj.d (Y i) = 0 := fun i => by
      by_cases hi : i ∈ v.support
      · rw [hY₁ i hi]
        exact (r (v i)).2.2
      · rw [hY₀ i hi, map_zero]
    have hYlow : ∀ i, n + 1 - F.degree i < T → Y i = 0 := fun i hi =>
      hY₀ i fun hm => by
        have hi' : F.degree i = n - T + 1 := (Finsupp.mem_supported _ _).1 hv hm
        omega
    have hYv : F.classVector T Y = v := Finsupp.ext fun i => by
      change cycleClass T (Y i) = _
      by_cases hi : i ∈ v.support
      · rw [hY₁ i hi]
        exact (cycleClass_of_mem (r (v i)).2).trans (hr (v i))
      · rw [hY₀ i hi, cycleClass_zero, Finsupp.notMem_support_iff.1 hi]
    obtain ⟨b, hb, hbc⟩ := exists_coeffClass_eq hR c
    let x'' : F.basis →₀ R.obj.carrier := b • x' - extendD R.obj F.differential Y
    obtain ⟨W, hW, -, hWlow⟩ := F.exists_sub_d_apply_eq_zero hR (t := T) (n := n) (x := x'')
      (fun i hi => by
      rw [Finsupp.sub_apply, Finsupp.smul_apply, hlow i hi, smul_zero,
        F.extendD_apply_of_lt hR hYlow (by omega), hYcyc, sub_zero]) fun i hi => by
      have hxi : x' i ∈ (DGModule.self R.obj).cycles T :=
        ⟨hi ▸ hx' i, hcyc i (by omega)⟩
      obtain ⟨hy', he⟩ := F.classVector_extendD hR hYdeg hYlow (fun i _ => hYcyc i) (l := i)
        (t := T) (by omega)
      have hbx : b * x' i ∈ (DGModule.self R.obj).cycles T := mul_mem_cycles hR hb hxi
      have heq : (QuotientAddGroup.mk ⟨_, hbx⟩ : (DGModule.self R.obj).homology T) =
          QuotientAddGroup.mk ⟨_, hy'⟩ := by
        rw [he, hYv, map_zsmul, Finsupp.smul_apply, smul_smul, ← Units.val_mul,
          Int.units_mul_self, Units.val_one, one_smul]
        refine Eq.trans ?_ ((DFunLike.congr_fun ((Finsupp.scalarExtend_identity hsplit
          (F.classVector_mem hx')).trans (by rw [hdz, map_zero, add_zero])) i))
        rw [Finsupp.smul_apply, ← hbc, coeffClass_of_mem_zero hR hb]
        change _ = toZeroHomology R _ • cycleClass (T : ℤ) (x' i)
        rw [cycleClass_of_mem hxi]
        rfl
      have hdiff := AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 heq)
      rw [Finsupp.sub_apply, Finsupp.smul_apply]
      refine Eq.subst (motive := (· ∈ _)) ?_ hdiff
      change b * x' i - (extendD R.obj F.differential Y i - R.obj.d (Y i)) = _
      rw [hYcyc, sub_zero]
      rfl
    refine ⟨b * a, by simpa using SetLike.mul_mem_graded hb ha, ?_, b • y + Y + W,
      add_mem (add_mem (hsmul hb hy) hYdeg) hW, fun i hi => ?_⟩
    · rw [map_mul, hbc]
      exact ‹p.IsPrime›.mul_notMem hc hap
    · refine Eq.trans ?_ (hWlow i (by push_cast at hi; omega))
      refine DFunLike.congr_fun ?_ i
      rw [map_add, map_add, hdsmul hb, mul_smul]
      change _ = b • (a • x - extendD R.obj F.differential y) -
        extendD R.obj F.differential Y - extendD R.obj F.differential W
      rw [smul_sub]
      abel

include hR in
/-- **Correction to a cycle.** If the homology of the algebra vanishes from degree `t₀` on, an
element whose differential has no coefficients of smaller degree becomes a cycle on subtracting
one with coefficients of larger degrees. -/
theorem exists_sub_mem_cycles {t₀ : ℤ}
    (hH : ∀ t, t₀ ≤ t → (DGModule.self R.obj).HomologyVanishes t) {a : ℤ}
    (ha : ∀ i, a ≤ F.degree i) (hx : x ∈ F.degSubgroup n)
    (hdx : ∀ l, n - 1 - F.degree l < t₀ → extendD R.obj F.differential x l = 0) :
    ∃ w ∈ F.degSubgroup n, (∀ i, n - F.degree i ≤ t₀ → w i = 0) ∧
      extendD R.obj F.differential (x - w) = 0 := by
  suffices h : ∀ j : ℕ, ∃ w ∈ F.degSubgroup n, (∀ i, n - F.degree i ≤ t₀ → w i = 0) ∧
      ∀ l, n - 1 - F.degree l < t₀ + j → extendD R.obj F.differential (x - w) l = 0 by
    obtain ⟨w, hw, hw₀, hlow⟩ := h (n - a - t₀).toNat
    refine ⟨w, hw, hw₀, Finsupp.ext fun l => hlow l ?_⟩
    have := ha l
    omega
  intro j
  induction j with
  | zero =>
    refine ⟨0, zero_mem _, fun _ _ => rfl, fun l hl => ?_⟩
    rw [sub_zero]
    exact hdx l (by simpa using hl)
  | succ j ih =>
    obtain ⟨w, hw, hw₀, hlow⟩ := ih
    let y : F.basis →₀ R.obj.carrier := extendD R.obj F.differential (x - w)
    have hy : y ∈ F.degSubgroup (n - 1) := F.extendD_mem (sub_mem hx hw)
    obtain ⟨v, hv, hv₀, hv₁⟩ := F.exists_sub_d_apply_eq_zero hR (t := t₀ + j) (n := n - 1)
      (x := y) hlow fun i hi =>
      hH _ (by omega) ⟨hi ▸ hy i, by
        change R.obj.d (y i) = 0
        rw [← F.extendD_apply_of_lt hR hlow (by omega), F.extendD_extendD, Finsupp.zero_apply]⟩
    refine ⟨w + v, add_mem hw (by simpa using hv), fun i hi => ?_, fun l hl => ?_⟩
    · rw [Finsupp.add_apply, hw₀ i hi, hv₀ i (by omega), add_zero]
    · refine Eq.trans ?_ (hv₁ l (by push_cast at hl; omega))
      refine DFunLike.congr_fun ?_ l
      rw [← sub_sub, map_sub]

end DerivedGeometry.SemifreeModule

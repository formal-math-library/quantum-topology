/-
The topology of the places of a complex curve field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Finiteness
import Canon.Lemmas.ClassicalLanglands.CurveField.ValuationRing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The surface of a complex curve field

Each element has at each place a value on the sphere.  The values embed the places in a product
of spheres with closed image: a family of values that is additive, multiplicative and compatible
with inversion is that of a valuation ring, which is a place.  So the places form a compact
Hausdorff space.

## Main definitions

* `CurveField.Complex.Surface K`, `sphereValue x f`, `value x f`.

## Main results

* `Surface.continuous_sphereValue`, the instances `CompactSpace` and `T2Space`.
-/

open Filter Set AlgebraicSet
open scoped Topology OnePoint

noncomputable section

namespace CurveField.Complex

/-- The surface of a complex curve field: its places. -/
def Surface (K : Type*) [Field K] [Algebra ℂ K] : Type _ := Place ℂ K

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- A point of the surface as a place. -/
def Surface.place (x : Surface K) : Place ℂ K := x

variable [IsCurveField ℂ K]

/-- The value of an element at a place, `0` at a pole. -/
def value (x : Surface K) (f : K) : ℂ :=
  open scoped Classical in
  if h : f ∈ x.place.ring then (exists_sub_algebraMap_mem_maximalIdeal x.place ⟨f, h⟩).choose else 0

/-- The value of an element at a place on the sphere. -/
def sphereValue (x : Surface K) (f : K) : OnePoint ℂ :=
  open scoped Classical in
  if f ∈ x.place.ring then (value x f : OnePoint ℂ) else ∞

/-- The value is characterised by the maximal ideal. -/
theorem value_eq_iff {x : Surface K} {f : K} (h : f ∈ x.place.ring) {c : ℂ} :
    value x f = c ↔
      (⟨f, h⟩ : x.place.ring) - algebraMap ℂ x.place.ring c ∈
        IsLocalRing.maximalIdeal x.place.ring := by
  have hs := (exists_sub_algebraMap_mem_maximalIdeal x.place ⟨f, h⟩).choose_spec
  rw [value, dif_pos h]
  refine ⟨fun he => he ▸ hs, fun hc => sub_eq_zero.1 ?_⟩
  rw [← algebraMap_mem_maximalIdeal_iff x.place, map_sub]
  have := Ideal.sub_mem _ hc hs
  rwa [sub_sub_sub_cancel_left] at this

/-- The value vanishes exactly on the maximal ideal. -/
theorem value_eq_zero_iff {x : Surface K} {f : K} (h : f ∈ x.place.ring) :
    value x f = 0 ↔ f = 0 ∨ 0 < ord x.place f := by
  rw [value_eq_iff h, map_zero, sub_zero]
  rcases eq_or_ne f 0 with rfl | hf
  · simp [show (⟨(0 : K), h⟩ : x.place.ring) = 0 from rfl]
  rw [or_iff_right hf]
  constructor
  · intro hm
    by_contra hle
    refine hm (IsUnit.of_mul_eq_one ⟨f⁻¹, mem_ring_of_ord_nonneg x.place ?_⟩
      (Subtype.ext (mul_inv_cancel₀ hf)))
    rw [ord_inv]; omega
  · intro hpos hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hb' : f * (b : K) = 1 := congrArg Subtype.val hb
    have hb0 : (b : K) ≠ 0 := fun h0 => by simp [h0] at hb'
    have h1 := congrArg (ord x.place) hb'
    rw [ord_mul _ hf hb0, ord_one] at h1
    have := (mem_ring_iff x.place hb0).1 b.2
    omega

/-- The value of a constant. -/
@[simp]
theorem value_algebraMap (x : Surface K) (c : ℂ) : value x (algebraMap ℂ K c) = c := by
  rw [value_eq_iff (x.place.algebraMap_mem c)]
  convert Submodule.zero_mem _
  exact sub_eq_zero.2 (Subtype.ext rfl)

/-- The value of a sum. -/
theorem value_add {x : Surface K} {f g : K} (hf : f ∈ x.place.ring) (hg : g ∈ x.place.ring) :
    value x (f + g) = value x f + value x g := by
  rw [value_eq_iff (add_mem hf hg), map_add]
  have := Ideal.add_mem _ ((value_eq_iff hf).1 rfl) ((value_eq_iff hg).1 rfl)
  rwa [sub_add_sub_comm] at this

/-- The value of a product. -/
theorem value_mul {x : Surface K} {f g : K} (hf : f ∈ x.place.ring) (hg : g ∈ x.place.ring) :
    value x (f * g) = value x f * value x g := by
  rw [value_eq_iff (mul_mem hf hg), map_mul]
  have := Ideal.add_mem _
    (Ideal.mul_mem_left _ (⟨f, hf⟩ : x.place.ring) ((value_eq_iff hg).1 rfl))
    (Ideal.mul_mem_right (algebraMap ℂ x.place.ring (value x g)) _ ((value_eq_iff hf).1 rfl))
  convert this using 1
  rw [show (⟨f * g, mul_mem hf hg⟩ : x.place.ring) = ⟨f, hf⟩ * ⟨g, hg⟩ from rfl]
  ring

/-- The value of a negative. -/
theorem value_neg {x : Surface K} {f : K} (hf : f ∈ x.place.ring) : value x (-f) = -value x f := by
  have h := value_add (neg_mem hf) hf
  rw [neg_add_cancel, ← map_zero (algebraMap ℂ K), value_algebraMap] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm

/-- The value of a difference. -/
theorem value_sub {x : Surface K} {f g : K} (hf : f ∈ x.place.ring) (hg : g ∈ x.place.ring) :
    value x (f - g) = value x f - value x g := by
  rw [sub_eq_add_neg, value_add hf (neg_mem hg), value_neg hg, ← sub_eq_add_neg]

/-- The value of a finite sum. -/
theorem value_sum {ι : Type*} {x : Surface K} (s : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ s, f i ∈ x.place.ring) : value x (∑ i ∈ s, f i) = ∑ i ∈ s, value x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← map_zero (algebraMap ℂ K), value_algebraMap]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, value_add (hf a (by simp))
      (sum_mem fun i hi => hf i (by simp [hi])), ih fun i hi => hf i (by simp [hi])]

/-- The value of a polynomial in a regular element. -/
theorem value_aeval {x : Surface K} {t : K} (ht : t ∈ x.place.ring) (p : Polynomial ℂ) :
    value x (Polynomial.aeval t p) = p.eval (value x t) := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, value_add (aeval_mem_ring x.place ht p) (aeval_mem_ring x.place ht q), hp, hq,
      Polynomial.eval_add]
  | monomial n a ih =>
    rw [show Polynomial.C a * Polynomial.X ^ (n + 1) =
      Polynomial.C a * Polynomial.X ^ n * Polynomial.X by ring, map_mul, Polynomial.aeval_X,
      value_mul (aeval_mem_ring x.place ht _) ht, ih]
    simp

/-- The value on the sphere of a regular element. -/
theorem sphereValue_of_mem {x : Surface K} {f : K} (h : f ∈ x.place.ring) :
    sphereValue x f = (value x f : OnePoint ℂ) := if_pos h

/-- The value on the sphere is infinite exactly at the poles. -/
theorem sphereValue_eq_infty_iff {x : Surface K} {f : K} :
    sphereValue x f = ∞ ↔ f ∉ x.place.ring := by
  by_cases h : f ∈ x.place.ring <;> simp [sphereValue, h]

/-- A finite value on the sphere. -/
theorem sphereValue_eq_coe_iff {x : Surface K} {f : K} {c : ℂ} :
    sphereValue x f = (c : OnePoint ℂ) ↔ f ∈ x.place.ring ∧ value x f = c := by
  by_cases h : f ∈ x.place.ring <;> simp [sphereValue, h]

/-- Conditions satisfied by the values at a place. -/
structure IsValueFamily (φ : K → OnePoint ℂ) : Prop where
  /-- Constants have their values. -/
  const : ∀ c : ℂ, φ (algebraMap ℂ K c) = (c : OnePoint ℂ)
  /-- Finite values add. -/
  add : ∀ f g : K, ∀ a b : ℂ, φ f = (a : OnePoint ℂ) → φ g = (b : OnePoint ℂ) →
    φ (f + g) = ((a + b : ℂ) : OnePoint ℂ)
  /-- Finite values multiply. -/
  mul : ∀ f g : K, ∀ a b : ℂ, φ f = (a : OnePoint ℂ) → φ g = (b : OnePoint ℂ) →
    φ (f * g) = ((a * b : ℂ) : OnePoint ℂ)
  /-- The inverse of an infinite value is zero. -/
  inv_of_infty : ∀ f : K, φ f = ∞ → φ f⁻¹ = ((0 : ℂ) : OnePoint ℂ)

/-- The values at a place form such a family. -/
theorem isValueFamily_sphereValue (x : Surface K) : IsValueFamily (sphereValue x) := by
  refine ⟨fun c => sphereValue_eq_coe_iff.2 ⟨x.place.algebraMap_mem c, value_algebraMap x c⟩,
    fun f g a b hf hg => ?_, fun f g a b hf hg => ?_, fun f hf => ?_⟩
  · obtain ⟨hfR, rfl⟩ := sphereValue_eq_coe_iff.1 hf
    obtain ⟨hgR, rfl⟩ := sphereValue_eq_coe_iff.1 hg
    exact sphereValue_eq_coe_iff.2 ⟨add_mem hfR hgR, value_add hfR hgR⟩
  · obtain ⟨hfR, rfl⟩ := sphereValue_eq_coe_iff.1 hf
    obtain ⟨hgR, rfl⟩ := sphereValue_eq_coe_iff.1 hg
    exact sphereValue_eq_coe_iff.2 ⟨mul_mem hfR hgR, value_mul hfR hgR⟩
  · have h := ord_neg_of_notMem x.place (sphereValue_eq_infty_iff.1 hf)
    have hmem : f⁻¹ ∈ x.place.ring := mem_ring_of_ord_nonneg x.place (by rw [ord_inv]; omega)
    exact sphereValue_eq_coe_iff.2
      ⟨hmem, (value_eq_zero_iff hmem).2 (Or.inr (by rw [ord_inv]; omega))⟩

omit [IsCurveField ℂ K] in
/-- Such families form a closed set. -/
theorem isClosed_setOf_isValueFamily : IsClosed {φ : K → OnePoint ℂ | IsValueFamily φ} := by
  refine isClosed_of_closure_subset fun φ hφ => ?_
  rw [mem_closure_iff_ultrafilter] at hφ
  obtain ⟨u, hu, hlim⟩ := hφ
  have hev : ∀ f, Tendsto (fun ψ : K → OnePoint ℂ => ψ f) u (𝓝 (φ f)) := fun f =>
    ((continuous_apply f).tendsto φ).mono_left hlim
  have hbin : ∀ (op : ℂ → ℂ → ℂ), Continuous (fun p : ℂ × ℂ => op p.1 p.2) →
      ∀ f g h : K, (∀ ψ : K → OnePoint ℂ, IsValueFamily ψ → ∀ a b : ℂ, ψ f = (a : OnePoint ℂ) →
        ψ g = (b : OnePoint ℂ) → ψ h = ((op a b : ℂ) : OnePoint ℂ)) →
      ∀ a b : ℂ, φ f = (a : OnePoint ℂ) → φ g = (b : OnePoint ℂ) →
        φ h = ((op a b : ℂ) : OnePoint ℂ) := by
    intro op hop f g h hψ a b ha hb
    let proj : OnePoint ℂ → ℂ := fun z => z.elim 0 id
    have hfin : ∀ {f : K} {a : ℂ}, φ f = (a : OnePoint ℂ) →
        (∀ᶠ ψ in (u : Filter (K → OnePoint ℂ)), ψ f = ((proj (ψ f) : ℂ) : OnePoint ℂ)) ∧
          Tendsto (fun ψ : K → OnePoint ℂ => proj (ψ f)) u (𝓝 a) := fun {f a} ha => by
      have hne : ∀ᶠ ψ in (u : Filter (K → OnePoint ℂ)), ψ f ≠ ∞ :=
        (hev f).eventually (isOpen_ne.mem_nhds (by rw [ha]; exact OnePoint.coe_ne_infty a))
      have he : ∀ᶠ ψ in (u : Filter (K → OnePoint ℂ)),
          ψ f = ((proj (ψ f) : ℂ) : OnePoint ℂ) := hne.mono fun ψ hψ => by
        obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hψ
        rw [← hz]; rfl
      refine ⟨he, ?_⟩
      rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff, ← ha]
      exact (hev f).congr' he
    obtain ⟨hf, hfl⟩ := hfin ha
    obtain ⟨hg, hgl⟩ := hfin hb
    refine tendsto_nhds_unique (hev h) (Tendsto.congr' ?_
      ((OnePoint.continuous_coe.tendsto _).comp
        ((hop.tendsto (a, b)).comp (hfl.prodMk_nhds hgl))))
    filter_upwards [hf, hg, (show ∀ᶠ ψ in (u : Filter (K → OnePoint ℂ)), IsValueFamily ψ from hu)]
      with ψ h1 h2 h3
    exact (hψ ψ h3 _ _ h1 h2).symm
  refine ⟨fun c => ?_, fun f g => hbin (· + ·) continuous_add f g _ fun ψ h => h.add f g,
    fun f g => hbin (· * ·) continuous_mul f g _ fun ψ h => h.mul f g, fun f hf => ?_⟩
  · refine tendsto_nhds_unique (hev _) (Tendsto.congr' ?_ tendsto_const_nhds)
    filter_upwards [(show ∀ᶠ ψ in (u : Filter (K → OnePoint ℂ)), IsValueFamily ψ from hu)]
      with ψ hψ using (hψ.const c).symm
  · rw [eq_comm]
    by_contra hne
    have hf0 : f ≠ 0 := fun h0 => by
      have h1 : φ (0 : K) = ((0 : ℂ) : OnePoint ℂ) := by
        refine tendsto_nhds_unique (hev _) (Tendsto.congr' ?_ tendsto_const_nhds)
        filter_upwards [(show ∀ᶠ ψ in (u : Filter (K → OnePoint ℂ)), IsValueFamily ψ from hu)]
          with ψ hψ
        simpa using (hψ.const 0).symm
      rw [h0] at hf
      simp [hf] at h1
    obtain ⟨U, hU, hUne⟩ : ∃ U ∈ 𝓝 (φ f⁻¹), ((0 : ℂ) : OnePoint ℂ) ∉ closure U := by
      obtain ⟨U, V, hU, hV, hUm, hVm, hd⟩ := t2_separation (Ne.symm hne)
      exact ⟨U, hU.mem_nhds hUm, fun h =>
        (hd.closure_left hV).le_bot ⟨h, hVm⟩⟩
    obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ c : ℂ, ‖c‖ < ε → (c : OnePoint ℂ) ∉ closure U := by
      have := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hUne)
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 this
      exact ⟨ε, hε, fun c hc => hb (by simpa using hc)⟩
    have hbig : ∀ᶠ ψ in (u : Filter (K → OnePoint ℂ)),
        ψ f ∉ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 ε⁻¹ :=
      (hev f).eventually ((((isCompact_closedBall (0 : ℂ) ε⁻¹).image
        OnePoint.continuous_coe).isClosed.isOpen_compl).mem_nhds (by rw [hf]; simp))
    obtain ⟨ψ, hψ, hψU, hψb⟩ :=
      ((show ∀ᶠ ψ in (u : Filter (K → OnePoint ℂ)), IsValueFamily ψ from hu).and
        (((hev f⁻¹).eventually hU).and hbig)).exists
    by_cases hinf : ψ f = ∞
    · refine hball 0 (by simpa using hε) (subset_closure ?_)
      rwa [← hψ.inv_of_infty f hinf]
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hinf
    by_cases hinf' : ψ f⁻¹ = ∞
    · have := hψ.inv_of_infty _ hinf'
      rw [inv_inv, ← ha] at this
      exact hψb ⟨a, by simp [OnePoint.coe_eq_coe.1 this, hε.le], ha⟩
    obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 hinf'
    have hab := hψ.mul f f⁻¹ a b ha.symm hb.symm
    rw [mul_inv_cancel₀ hf0, ← map_one (algebraMap ℂ K), hψ.const] at hab
    have hab' : (1 : ℂ) = a * b := OnePoint.coe_eq_coe.1 hab
    refine hball b ?_ (subset_closure (hb ▸ hψU))
    have hεa : ε⁻¹ < ‖a‖ := not_le.1 fun h => hψb ⟨a, by simpa using h, ha⟩
    have hpos : 0 < ‖a‖ := (inv_pos.2 hε).trans hεa
    have hn : ‖a‖ * ‖b‖ = 1 := by rw [← norm_mul, ← hab', norm_one]
    rw [inv_lt_iff_one_lt_mul₀ hε] at hεa
    nlinarith

/-- Every such family is that of a place. -/
theorem IsValueFamily.exists_eq {φ : K → OnePoint ℂ} (h : IsValueFamily φ) :
    ∃ x : Surface K, sphereValue x = φ := by
  have hone : φ 1 = ((1 : ℂ) : OnePoint ℂ) := by simpa using h.const 1
  have hneg : ∀ {f : K} {a : ℂ}, φ f = (a : OnePoint ℂ) → φ (-f) = ((-a : ℂ) : OnePoint ℂ) :=
    fun {f a} ha => by
    have h1 : φ (-1 : K) = ((-1 : ℂ) : OnePoint ℂ) := by simpa using h.const (-1)
    simpa using h.mul (-1) f (-1) a h1 ha
  let W : ValuationSubring K :=
    { carrier := {f | φ f ≠ ∞}
      mul_mem' := fun {f g} hf hg => by
        obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hf
        obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 hg
        simp [h.mul f g a b ha.symm hb.symm]
      one_mem' := by simp [hone]
      add_mem' := fun {f g} hf hg => by
        obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hf
        obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 hg
        simp [h.add f g a b ha.symm hb.symm]
      zero_mem' := by simpa using (h.const 0).trans_ne (OnePoint.coe_ne_infty _)
      neg_mem' := fun {f} hf => by
        obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hf
        simp [hneg ha.symm]
      mem_or_inv_mem' := fun f => by
        by_cases hf : φ f = ∞
        · exact Or.inr (by simp [h.inv_of_infty f hf])
        · exact Or.inl hf }
  have hW : ∀ c : ℂ, algebraMap ℂ K c ∈ W := fun c =>
    show φ (algebraMap ℂ K c) ≠ ∞ by simp [h.const]
  have hne : W ≠ ⊤ := fun htop => by
    obtain ⟨t, ht⟩ := exists_transcendental (k := ℂ) (K := K)
    have hfin : ∀ f : K, φ f ≠ ∞ := fun f => (htop ▸ ValuationSubring.mem_top f : f ∈ W)
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 (hfin t)
    obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 (hfin (t - algebraMap ℂ K a)⁻¹)
    have hd : φ (t - algebraMap ℂ K a) = ((0 : ℂ) : OnePoint ℂ) := by
      have := h.add t (-algebraMap ℂ K a) a (-a) ha.symm (hneg (h.const a))
      simpa [← sub_eq_add_neg] using this
    have := h.mul _ _ 0 b hd hb.symm
    have hta : t - algebraMap ℂ K a ≠ 0 := sub_ne_zero.2 fun h0 => by
      rw [h0] at ht
      exact ht (isAlgebraic_algebraMap a)
    rw [mul_inv_cancel₀ hta, hone, zero_mul] at this
    exact one_ne_zero (OnePoint.coe_eq_coe.1 this)
  obtain ⟨x, hx⟩ := exists_place_ring_eq W hW hne
  refine ⟨x, funext fun f => ?_⟩
  have hmem : ∀ f, f ∈ x.ring ↔ φ f ≠ ∞ := fun f => by rw [hx]; exact Iff.rfl
  by_cases hf : φ f = ∞
  · rw [hf]
    exact sphereValue_eq_infty_iff.2 fun h' => (hmem f).1 h' hf
  obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hf
  rw [← ha]
  refine sphereValue_eq_coe_iff.2 ⟨(hmem f).2 hf, (value_eq_iff ((hmem f).2 hf)).2 fun hu => ?_⟩
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 ((hmem b).1 b.2)
  have hd : φ (f - algebraMap ℂ K a) = ((0 : ℂ) : OnePoint ℂ) := by
    have := h.add f (-algebraMap ℂ K a) a (-a) ha.symm (hneg (h.const a))
    simpa [← sub_eq_add_neg] using this
  have := h.mul _ _ 0 c hd hc.symm
  rw [show (f - algebraMap ℂ K a) * (b : K) = 1 from congrArg Subtype.val hb, hone,
    zero_mul] at this
  exact one_ne_zero (OnePoint.coe_eq_coe.1 this)

/-- Two places with the same values are equal. -/
theorem sphereValue_injective :
    Function.Injective (sphereValue : Surface K → K → OnePoint ℂ) := fun x y h =>
  Place.ext_ring (SetLike.ext fun f => by
    have := congrFun h f
    rw [← not_iff_not]
    show f ∉ x.place.ring ↔ f ∉ y.place.ring
    rw [← sphereValue_eq_infty_iff, ← sphereValue_eq_infty_iff, this])

/-- The topology of the surface: the values are continuous. -/
instance : TopologicalSpace (Surface K) :=
  TopologicalSpace.induced sphereValue inferInstance

/-- The values embed the surface. -/
theorem isClosedEmbedding_sphereValue :
    Topology.IsClosedEmbedding (sphereValue : Surface K → K → OnePoint ℂ) := by
  refine ⟨⟨⟨rfl⟩, sphereValue_injective⟩, ?_⟩
  rw [show range (sphereValue : Surface K → K → OnePoint ℂ) = {φ | IsValueFamily φ} from
    Set.ext fun φ => ⟨fun ⟨x, hx⟩ => hx ▸ isValueFamily_sphereValue x, fun h => h.exists_eq⟩]
  exact isClosed_setOf_isValueFamily

instance : CompactSpace (Surface K) := isClosedEmbedding_sphereValue.compactSpace

instance : T2Space (Surface K) := isClosedEmbedding_sphereValue.isEmbedding.t2Space

/-- The value on the sphere is continuous. -/
theorem continuous_sphereValue (f : K) : Continuous fun x : Surface K => sphereValue x f :=
  (continuous_apply f).comp isClosedEmbedding_sphereValue.continuous

/-- An element is regular on an open set. -/
theorem isOpen_setOf_mem (f : K) : IsOpen {x : Surface K | f ∈ x.place.ring} := by
  have : {x : Surface K | f ∈ x.place.ring} = (fun x => sphereValue x f) ⁻¹' {∞}ᶜ := by
    ext x
    simp [sphereValue_eq_infty_iff]
  rw [this]
  exact isOpen_compl_singleton.preimage (continuous_sphereValue f)

/-- The value is continuous where the element is regular. -/
theorem continuousOn_value (f : K) :
    ContinuousOn (fun x : Surface K => value x f) {x | f ∈ x.place.ring} := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
  exact (continuous_sphereValue f).continuousOn.congr fun x hx => (sphereValue_of_mem hx).symm

end CurveField.Complex

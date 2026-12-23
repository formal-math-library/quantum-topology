/-
Tests of the coloured Jones polynomial of a framed link on the representation ring.
-/
import Canon.ColoredJones.MultilinearExtension
import Canon.ColoredJones.LinkFunction.Sanity
import Canon.Lemmas.ColoredJones.UprightUnknot
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.Sanity
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Tests of the coloured Jones polynomial on the representation ring

* The helper `ColoredJones.linkFunction L` is the coloured Jones function of the framed link
  `L`, the only one; it depends only on the isotopy class of `L`, and it is `n ↦ [n]` on the
  unknot with framing `0`.
* `ColoredJones.multilinearExtension hV L` takes on the classes `V_{n_1}, …, V_{n_p}` the value
  at the dimensions `n_i + 1` of every coloured Jones function of `L`, and it depends only on
  the isotopy class of the framed link; on finite combinations of classes it is given by the
  source's sum; it is additive and homogeneous in each colour, and it is the only such function
  with these values on the classes.  It does not depend on the model of the representation
  ring.
* Values: the unknot with framing `0` gets `[n + 1]` on `V_n`, and `[3] + 1` on `V_1 ⊗ V_1`; a
  kink multiplies the value on `V_n` by `T^(∓((n + 1)² - 1))`; a right-handed trefoil with
  framing `0` gets `[2] (t + t³ - t⁴)`, `t = T⁴`, on `V_1`; the unlink of two components gets
  the product of the values of two unknots; a Hopf link gets `[4]` on `(V_1, V_1)`; every framed
  link gets `1` when all colours are the class `V_0` of the trivial representation, and `0`
  when one of the colours is `0`.
* Non-examples: on a knot the extension is linear, but it is not multiplicative, as the kink
  shows; the two colours of a link cannot be exchanged.
* The source's rings, with `T` acting as the source's `v^{-1/2}`: scalars in a subring of
  `ℤ[T, T⁻¹]` such as `ℤ[T², T⁻²]`, the source's `ℤ[v, v⁻¹]`, where the scalar `T²` multiplies
  the values by the square of `T`, and scalars in a subring of the field of fractions such as
  `ℚ(v)`, where the normalised class `V_n / [n + 1]` has the value `1` on the unknot.
* A model: in the polynomial ring `S[X]` with the Chebyshev polynomials as classes, the unknot
  gets `[3] + 1` on `X²` and a Hopf link gets `[4]` on `(X, X)`.
-/

namespace ColoredJones.MultilinearExtensionSanity

open LaurentPolynomial QuantumSl2

section Helper

variable {p : ℕ}

/-- `linkFunction L` is a coloured Jones function of the framed link `L`. -/
theorem isColoredJonesFunction_linkFunction
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) :
    IsColoredJonesFunction L (linkFunction L) :=
  (IsColoredJonesFunction.existsUnique L).choose_spec.1

/-- `linkFunction L` is the only coloured Jones function of the framed link `L`. -/
theorem linkFunction_eq {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
    {J : (Fin p → ℕ) → ℤ[T;T⁻¹]} (h : IsColoredJonesFunction L J) : linkFunction L = J :=
  isColoredJonesFunction_unique (isColoredJonesFunction_linkFunction L) h

/-- The function depends only on the isotopy class of the framed link. -/
theorem linkFunction_eq_of_isotopic {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
    (h : L.IsotopicB L') : linkFunction L = linkFunction L' :=
  (linkFunction_eq (isColoredJonesFunction_of_isotopic (isColoredJonesFunction_linkFunction L')
    h.symm)).symm ▸ rfl

/-- The round circle with the vertical field, the unknot with framing `0`, has the function
`n ↦ [n]`. -/
theorem linkFunction_unknot (n : Fin 1 → ℕ) :
    linkFunction (Braid.upright Knot.unknot Braid.isBraided_unknot) n =
      QuantumGroup.qInt v (n 0) := by
  rw [linkFunction_eq isColoredJonesFunction_upright_unknot]

end Helper

section General

variable {B : Type*} [CommRing B] {A : Subring B} {R : Type*} [Ring R] [Algebra A R]
  {V : ℕ → R} (hV : IsRepresentationRing A V) {p : ℕ}

/-- The product of the coefficients of `y_1, …, y_p` at the classes `V_{n_1}, …, V_{n_p}`, as a
multilinear form in `y`. -/
noncomputable def coeffForm (n : Fin p → ℕ) : MultilinearMap A (fun _ : Fin p => R) A :=
  (MultilinearMap.mkPiAlgebra A (Fin p) A).compLinearMap fun i =>
    (Module.Basis.mk hV.linearIndependent hV.span_range.ge).coord (n i)

/-- The form `coeffForm hV n` takes on `y` the product of the coefficients of the `y_i` at the
classes `V_{n_i}`. -/
theorem coeffForm_apply (n : Fin p → ℕ) (y : Fin p → R) :
    coeffForm hV n y =
      ∏ i, (Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr (y i) (n i) := by
  simp [coeffForm]

variable [Algebra ℤ[T;T⁻¹] B] (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p)

/-- The sum of the definition can be taken over any finite sets of indices that contain the
indices of the nonzero coefficients. -/
theorem multilinearExtension_eq_sum_of_subset (y : Fin p → R) (s : Fin p → Finset ℕ)
    (hs : ∀ i, ((Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr (y i)).support ⊆
      s i) :
    (multilinearExtension hV L y : B) = ∑ n ∈ Fintype.piFinset s,
      coeffForm hV n y • algebraMap ℤ[T;T⁻¹] B (linkFunction L fun i => n i + 1) := by
  simp only [coeffForm_apply, Subring.smul_def, smul_eq_mul, SubmonoidClass.coe_finsetProd]
  rw [multilinearExtension]
  refine Finset.sum_subset (Fintype.piFinset_subset _ _ hs) fun n _ hn => ?_
  rw [Fintype.mem_piFinset] at hn
  obtain ⟨i, hi⟩ := not_forall.1 hn
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hi), zero_mul]

/-- **The values on the classes**: with the class `V_{n_i}` of the irreducible representation
of rank `n_i + 1` on the `i`-th component, the value is that of the coloured Jones function of
the link at the dimensions `n_i + 1`. -/
theorem multilinearExtension_classes (n : Fin p → ℕ) :
    (multilinearExtension hV L (fun i => V (n i)) : B) =
      algebraMap ℤ[T;T⁻¹] B (linkFunction L fun i => n i + 1) := by
  have hrepr : ∀ i, (Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr (V (n i)) =
      Finsupp.single (n i) 1 := fun i => by
    have e := (Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr_self (n i)
    rwa [Module.Basis.mk_apply] at e
  rw [multilinearExtension_eq_sum_of_subset hV L _ (fun i => {n i}) (fun i => by
    rw [hrepr]
    exact Finsupp.support_single_subset), Fintype.piFinset_singleton, Finset.sum_singleton,
    coeffForm_apply]
  simp [hrepr]

/-- **The values on the classes are those of the coloured Jones function of the link**: if `J`
is a coloured Jones function of the framed link `L`, read off any closed braid that presents
`L`, then with the class `V_{n_i}` on the `i`-th component the value is
`J (n_1 + 1, …, n_p + 1)`. -/
theorem multilinearExtension_classes_of_isColoredJonesFunction {J : (Fin p → ℕ) → ℤ[T;T⁻¹]}
    (hJ : IsColoredJonesFunction L J) (n : Fin p → ℕ) :
    (multilinearExtension hV L (fun i => V (n i)) : B) =
      algebraMap ℤ[T;T⁻¹] B (J fun i => n i + 1) := by
  rw [multilinearExtension_classes, linkFunction_eq hJ]

/-- **Invariance**: isotopic framed links have the same coloured Jones polynomial on the
representation ring. -/
theorem multilinearExtension_eq_of_isotopic {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
    (h : L.IsotopicB L') (y : Fin p → R) :
    (multilinearExtension hV L y : B) = multilinearExtension hV L' y := by
  rw [multilinearExtension, multilinearExtension, linkFunction_eq_of_isotopic h]

/-- **The source's sum**: if `y_i = ∑_{k ∈ s_i} a_{i,k} V_k`, then
`J_L(y_1, …, y_p) = ∑ a_{1,n_1} ⋯ a_{p,n_p} J_L(V_{n_1}, …, V_{n_p})`, the sum over the
`n_i ∈ s_i`. -/
theorem multilinearExtension_sum_smul (s : Fin p → Finset ℕ) (a : Fin p → ℕ → A) :
    (multilinearExtension hV L (fun i => ∑ k ∈ s i, a i k • V k) : B) =
      ∑ n ∈ Fintype.piFinset s,
        (∏ i, a i (n i)) • algebraMap ℤ[T;T⁻¹] B (linkFunction L fun i => n i + 1) := by
  have hrepr : ∀ i, (Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr
      (∑ k ∈ s i, a i k • V k) = ∑ k ∈ s i, Finsupp.single k (a i k) := fun i => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e := (Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr_self k
    rw [Module.Basis.mk_apply] at e
    rw [map_smul, e, Finsupp.smul_single, smul_eq_mul, mul_one]
  have happ : ∀ i k, k ∈ s i → (∑ j ∈ s i, Finsupp.single j (a i j) : ℕ →₀ A) k = a i k := by
    intro i k hk
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
    · exact Finsupp.single_eq_same
    · intro j _ hj
      exact Finsupp.single_eq_of_ne hj.symm
    · intro h
      exact absurd hk h
  rw [multilinearExtension_eq_sum_of_subset hV L _ s (fun i => by
    rw [hrepr]
    intro k hk
    by_contra hks
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hk
    refine hk (Finset.sum_eq_zero fun j hj => ?_)
    exact Finsupp.single_eq_of_ne fun h => hks (h ▸ hj))]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [coeffForm_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hrepr, happ i (n i) (Fintype.mem_piFinset.1 hn i)]

/-- **Additivity in each colour.** -/
theorem multilinearExtension_update_add (y : Fin p → R) (i : Fin p) (x x' : R) :
    (multilinearExtension hV L (Function.update y i (x + x')) : B) =
      multilinearExtension hV L (Function.update y i x) +
        multilinearExtension hV L (Function.update y i x') := by
  classical
  set b := Module.Basis.mk hV.linearIndependent hV.span_range.ge with hb
  set s : Fin p → Finset ℕ := fun j =>
    if j = i then (b.repr x).support ∪ (b.repr x').support else (b.repr (y j)).support with hs
  have hsub : ∀ z : R, (b.repr z).support ⊆ (b.repr x).support ∪ (b.repr x').support →
      ∀ j, (b.repr (Function.update y i z j)).support ⊆ s j := by
    intro z hz j
    by_cases hj : j = i
    · subst hj
      simpa [hs] using hz
    · simp [hs, hj]
  rw [multilinearExtension_eq_sum_of_subset hV L _ s (hsub _ (by
      rw [map_add]
      exact Finsupp.support_add)),
    multilinearExtension_eq_sum_of_subset hV L _ s (hsub _ Finset.subset_union_left),
    multilinearExtension_eq_sum_of_subset hV L _ s (hsub _ Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MultilinearMap.map_update_add, add_smul]

/-- **Homogeneity in each colour.** -/
theorem multilinearExtension_update_smul (y : Fin p → R) (i : Fin p) (c : A) (x : R) :
    (multilinearExtension hV L (Function.update y i (c • x)) : B) =
      c • multilinearExtension hV L (Function.update y i x) := by
  classical
  set b := Module.Basis.mk hV.linearIndependent hV.span_range.ge with hb
  set s : Fin p → Finset ℕ := fun j =>
    if j = i then (b.repr x).support else (b.repr (y j)).support with hs
  have hsub : ∀ z : R, (b.repr z).support ⊆ (b.repr x).support →
      ∀ j, (b.repr (Function.update y i z j)).support ⊆ s j := by
    intro z hz j
    by_cases hj : j = i
    · subst hj
      simpa [hs] using hz
    · simp [hs, hj]
  rw [multilinearExtension_eq_sum_of_subset hV L _ s (hsub _ (by
      rw [map_smul]
      exact Finsupp.support_smul)),
    multilinearExtension_eq_sum_of_subset hV L _ s (hsub _ subset_rfl), Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MultilinearMap.map_update_smul, smul_assoc]

/-- The extension as a multilinear map on `p` copies of the representation ring. -/
noncomputable def extensionMap : MultilinearMap A (fun _ : Fin p => R) B where
  toFun := multilinearExtension hV L
  map_update_add' := fun y i x x' => by
    convert multilinearExtension_update_add (B := B) hV L y i x x'
  map_update_smul' := fun y i c x => by
    convert multilinearExtension_update_smul (B := B) hV L y i c x

/-- **The extension is the only multilinear one.**  A function on `p` copies of the
representation ring that is `A`-linear in each argument and takes on the classes the values of
the coloured Jones function is the function of the definition. -/
theorem eq_multilinearExtension (f : MultilinearMap A (fun _ : Fin p => R) B)
    (hf : ∀ n : Fin p → ℕ, f (fun i => V (n i)) =
      algebraMap ℤ[T;T⁻¹] B (linkFunction L fun i => n i + 1)) (y : Fin p → R) :
    f y = multilinearExtension hV L y := by
  have e : f = extensionMap hV L := by
    refine Module.Basis.ext_multilinear
      (fun _ : Fin p => Module.Basis.mk hV.linearIndependent hV.span_range.ge) fun n => ?_
    simp only [Module.Basis.mk_apply]
    rw [hf]
    exact (multilinearExtension_classes hV L n).symm
  rw [e]
  rfl

/-- The value is `0` as soon as one of the colours is `0`. -/
theorem multilinearExtension_eq_zero (y : Fin p → R) (i : Fin p) (hi : y i = 0) :
    (multilinearExtension hV L y : B) = 0 :=
  (extensionMap (B := B) hV L).map_coord_zero i hi

/-- **The model of the representation ring does not matter.**  If `(R, V)` and `(R', V')` are
two models of the representation ring over `A` and `e` is the linear map with `e V_n = V'_n`,
the isomorphism of the two models, then the values on `y` and on its image agree. -/
theorem multilinearExtension_comp {R' : Type*} [Ring R'] [Algebra A R'] {V' : ℕ → R'}
    (hV' : IsRepresentationRing A V') (e : R →ₗ[A] R') (he : ∀ n, e (V n) = V' n)
    (y : Fin p → R) :
    (multilinearExtension hV' L (fun i => e (y i)) : B) = multilinearExtension hV L y := by
  have h := eq_multilinearExtension (B := B) hV L
    ((extensionMap (B := B) hV' L).compLinearMap fun _ => e) (fun n => by
      rw [MultilinearMap.compLinearMap_apply]
      simp only [he]
      exact multilinearExtension_classes hV' L n) y
  rw [← h]
  rfl

end General

section Values

/-- `[2] = T² + T⁻²`, the quantum integer at the library's unit `v = T²`; this unit is the
inverse of the source's `v`, and both have the same quantum integers. -/
theorem qInt_v_two : (QuantumGroup.qInt v 2 : ℤ[T;T⁻¹]) = T 2 + T (-2) := by
  have h := QuantumGroup.qInt_natCast (v := v) 2
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at h
  rw [h]
  simp [Finset.sum_range_succ, val_v_zpow]

/-- `[3] = T⁴ + 1 + T⁻⁴`, the quantum integer at the library's unit `v = T²`. -/
theorem qInt_v_three : (QuantumGroup.qInt v 3 : ℤ[T;T⁻¹]) = T 4 + 1 + T (-4) := by
  have h := QuantumGroup.qInt_natCast (v := v) 3
  rw [show ((3 : ℕ) : ℤ) = 3 from rfl] at h
  rw [h]
  simp [Finset.sum_range_succ, val_v_zpow]

variable {B : Type*} [CommRing B] [Algebra ℤ[T;T⁻¹] B] {A : Subring B} {R : Type*} [Ring R]
  [Algebra A R] {V : ℕ → R} (hV : IsRepresentationRing A V)

/-- On a framed knot the extension is additive in the colour. -/
theorem multilinearExtension_knot_add (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (x x' : R) :
    (multilinearExtension hV K (fun _ => x + x') : B) =
      multilinearExtension hV K (fun _ => x) + multilinearExtension hV K fun _ => x' := by
  have e : ∀ z : R, Function.update (fun _ : Fin 1 => (0 : R)) 0 z = fun _ => z := fun z => by
    funext j
    rw [Subsingleton.elim j 0, Function.update_self]
  have h := multilinearExtension_update_add (B := B) hV K (fun _ => 0) 0 x x'
  rwa [e, e, e] at h

/-- On a framed knot the extension is homogeneous in the colour. -/
theorem multilinearExtension_knot_smul (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (c : A) (x : R) :
    (multilinearExtension hV K (fun _ => c • x) : B) =
      c • multilinearExtension hV K fun _ => x := by
  have e : ∀ z : R, Function.update (fun _ : Fin 1 => (0 : R)) 0 z = fun _ => z := fun z => by
    funext j
    rw [Subsingleton.elim j 0, Function.update_self]
  have h := multilinearExtension_update_smul (B := B) hV K (fun _ => 0) 0 c x
  rwa [e, e] at h

/-- **All colours trivial.**  When every component carries the unit of the representation ring,
the class `V_0` of the trivial representation, the value is `1`, for every framed link. -/
theorem multilinearExtension_one {p : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) :
    (multilinearExtension hV L (fun _ => 1) : B) = 1 := by
  have h := multilinearExtension_classes (B := B) hV L fun _ => 0
  rw [hV.V_zero] at h
  rw [h, isColoredJonesFunction_apply_one (isColoredJonesFunction_linkFunction L), map_one]

/-- The round circle with the vertical field, the unknot with framing `0`, gets the quantum
integer `[n + 1]` on the class `V_n`. -/
theorem multilinearExtension_unknot (n : ℕ) :
    (multilinearExtension hV (Braid.upright Knot.unknot Braid.isBraided_unknot)
        (fun _ => V n) : B) =
      algebraMap ℤ[T;T⁻¹] B (QuantumGroup.qInt v (n + 1 : ℕ)) := by
  rw [multilinearExtension_classes hV _ fun _ => n, linkFunction_unknot]

/-- The unknot with framing `0` gets `2` on the class `V_0 + V_0` of the trivial representation
of rank `2`. -/
theorem multilinearExtension_unknot_add_self :
    (multilinearExtension hV (Braid.upright Knot.unknot Braid.isBraided_unknot)
        (fun _ => V 0 + V 0) : B) = 2 := by
  rw [multilinearExtension_knot_add, multilinearExtension_unknot,
    show ((0 + 1 : ℕ) : ℤ) = 1 from rfl, QuantumGroup.qInt_one, map_one, one_add_one_eq_two]

/-- The unknot with framing `0` gets `[3] + 1 = [2]²` on the product `V_1 V_1 = V_0 + V_2`, the
class of `V_1 ⊗ V_1`: on the unknot the extension is the quantum dimension. -/
theorem multilinearExtension_unknot_mul :
    (multilinearExtension hV (Braid.upright Knot.unknot Braid.isBraided_unknot)
        (fun _ => V 1 * V 1) : B) = algebraMap ℤ[T;T⁻¹] B (QuantumGroup.qInt v 3 + 1) ∧
      (multilinearExtension hV (Braid.upright Knot.unknot Braid.isBraided_unknot)
        (fun _ => V 1 * V 1) : B) =
        multilinearExtension hV (Braid.upright Knot.unknot Braid.isBraided_unknot)
            (fun _ => V 1) *
          multilinearExtension hV (Braid.upright Knot.unknot Braid.isBraided_unknot)
            fun _ => V 1 := by
  have h : (multilinearExtension hV (Braid.upright Knot.unknot Braid.isBraided_unknot)
      (fun _ => V 1 * V 1) : B) = algebraMap ℤ[T;T⁻¹] B (QuantumGroup.qInt v 3 + 1) := by
    rw [hV.V_one_mul_V_one, multilinearExtension_knot_add, multilinearExtension_unknot,
      multilinearExtension_unknot, ← map_add]
    congr 1
    rw [show ((0 + 1 : ℕ) : ℤ) = 1 from rfl, show ((2 + 1 : ℕ) : ℤ) = 3 from rfl,
      QuantumGroup.qInt_one, add_comm]
  refine ⟨h, ?_⟩
  rw [h, multilinearExtension_unknot, ← map_mul]
  congr 1
  rw [show ((1 + 1 : ℕ) : ℤ) = 2 from rfl, qInt_v_two, qInt_v_three]
  simp only [mul_add, add_mul, ← T_add]
  norm_num
  abel

/-- **Framing and chirality.**  The closed braid of one crossing of two strands with the
vertical field, an unknot with one kink, gets on the class `V_n` the value `[n + 1]` of the
unknot times `T^(-((n + 1)² - 1))` for the generator and `T^((n + 1)² - 1)` for its inverse.
The source's unknot with framing `1` has the value `v^{n(n+2)/2} [n + 1]` on `V_n`, its twist
having the factor `q^{n(n+2)/4}` with `q = v²`; so the variable `T` is the source's
`v^{-1/2}`. -/
theorem exists_multilinearExtension_kink (s : Bool) :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid [((0 : Fin (2 - 1)), s)] K.toLink ∧ K.IsBlackboard ∧
        ∀ n : ℕ, (multilinearExtension hV K (fun _ => V n) : B) =
          algebraMap ℤ[T;T⁻¹] B
            (T (-((((n + 1 : ℕ) : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) *
              QuantumGroup.qInt v (n + 1 : ℕ)) := by
  obtain ⟨K, hK, hb, hJ⟩ := exists_isColoredJonesFunction_kink s
  refine ⟨K, hK, hb, fun n => ?_⟩
  rw [multilinearExtension_classes hV K fun _ => n, linkFunction_eq hJ]

/-- The closed braid of `σ₀³ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands with the vertical field, a
right-handed trefoil with framing `0`, gets on the class `V_1` the value
`[2] (t + t³ - t⁴)`, `t = T⁴`. -/
theorem exists_multilinearExtension_trefoil :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid [((0 : Fin (5 - 1)), true), (0, true), (0, true), (1, false),
          (2, false), (3, false)] K.toLink ∧ K.IsBlackboard ∧
        (multilinearExtension hV K (fun _ => V 1) : B) =
          algebraMap ℤ[T;T⁻¹] B ((T 2 + T (-2)) * (T 4 + T 12 - T 16)) := by
  obtain ⟨K, J, hK, hb, hJ, h2⟩ := exists_isColoredJonesFunction_trefoil
  refine ⟨K, hK, hb, ?_⟩
  rw [multilinearExtension_classes hV K fun _ => 1, linkFunction_eq hJ, ← h2]
  congr 2
  funext i
  fin_cases i
  rfl

/-- **A split link.**  The closed braid of the trivial braid on two strands with the vertical
field, an unlink of two round circles, gets on every pair of elements of the representation
ring the product of the values of the unknot on the two elements. -/
theorem exists_multilinearExtension_unlink :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2,
      Braid.IsClosedBraid ([] : List (Fin (2 - 1) × Bool)) K.toLink ∧ K.IsBlackboard ∧
        ∀ y : Fin 2 → R, (multilinearExtension hV K y : B) =
          multilinearExtension hV (Braid.upright Knot.unknot Braid.isBraided_unknot)
              (fun _ => y 0) *
            multilinearExtension hV (Braid.upright Knot.unknot Braid.isBraided_unknot)
              fun _ => y 1 := by
  obtain ⟨K, hK, hb, hJ⟩ := exists_isColoredJonesFunction_unlink
  refine ⟨K, hK, hb, fun y => ?_⟩
  set g : R →ₗ[A] B := (MultilinearMap.ofSubsingleton A R B (0 : Fin 1)).symm
    (extensionMap hV (Braid.upright Knot.unknot Braid.isBraided_unknot)) with hg
  have hgx : ∀ x : R, g x = multilinearExtension hV
      (Braid.upright Knot.unknot Braid.isBraided_unknot) fun _ => x := fun x => rfl
  have h := eq_multilinearExtension (B := B) hV K
    ((MultilinearMap.mkPiAlgebra A (Fin 2) B).compLinearMap fun _ => g) (fun n => by
      rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        Fin.prod_univ_two, hgx, hgx, multilinearExtension_unknot,
        multilinearExtension_unknot, linkFunction_eq hJ, ← map_mul]) y
  rw [← h, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Fin.prod_univ_two, hgx, hgx]

/-- The closed braid of the square of the generator on two strands with the vertical field, a
Hopf link, gets `[4]` on the classes `(V_1, V_1)`, `[2]` on `(V_0, V_1)` and `[6]` on
`(V_1, V_2)`; so it gets `[2] + [4]` on `(V_0 + V_1, V_1)`. -/
theorem exists_multilinearExtension_hopf :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2,
      Braid.IsClosedBraid [((0 : Fin (2 - 1)), true), (0, true)] K.toLink ∧ K.IsBlackboard ∧
        (multilinearExtension hV K ![V 1, V 1] : B) =
          algebraMap ℤ[T;T⁻¹] B (T 6 + T 2 + T (-2) + T (-6)) ∧
        (multilinearExtension hV K ![V 0, V 1] : B) = algebraMap ℤ[T;T⁻¹] B (T 2 + T (-2)) ∧
        (multilinearExtension hV K ![V 1, V 2] : B) =
          algebraMap ℤ[T;T⁻¹] B (T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10)) ∧
        (multilinearExtension hV K ![V 0 + V 1, V 1] : B) =
          algebraMap ℤ[T;T⁻¹] B (T 2 + T (-2)) +
            algebraMap ℤ[T;T⁻¹] B (T 6 + T 2 + T (-2) + T (-6)) := by
  obtain ⟨K, J, hK, hb, hJ, h22, h12, h23⟩ := exists_isColoredJonesFunction_hopf
  have hcl : ∀ a b : ℕ, (multilinearExtension hV K ![V a, V b] : B) =
      algebraMap ℤ[T;T⁻¹] B (J ![a + 1, b + 1]) := fun a b => by
    have h := multilinearExtension_classes (B := B) hV K ![a, b]
    rw [linkFunction_eq hJ] at h
    have e1 : (fun i : Fin 2 => V ((![a, b] : Fin 2 → ℕ) i)) = ![V a, V b] := by
      funext i
      fin_cases i <;> rfl
    have e2 : (fun i : Fin 2 => (![a, b] : Fin 2 → ℕ) i + 1) = ![a + 1, b + 1] := by
      funext i
      fin_cases i <;> rfl
    rwa [e1, e2] at h
  have h11 := hcl 1 1
  have h01 := hcl 0 1
  rw [h22] at h11
  rw [h12] at h01
  refine ⟨K, hK, hb, h11, h01, by rw [hcl 1 2, h23], ?_⟩
  have hu : ∀ z : R, Function.update ![V 0, V 1] 0 z = ![z, V 1] := fun z => by
    funext i
    fin_cases i <;> simp
  have hadd := multilinearExtension_update_add (B := B) hV K ![V 0, V 1] 0 (V 0) (V 1)
  rwa [hu, hu, hu, h01, h11] at hadd

end Values

section NonExamples

variable {A : Subring ℤ[T;T⁻¹]} {R : Type*} [Ring R] [Algebra A R] {V : ℕ → R}
  (hV : IsRepresentationRing A V)

/-- **Not multiplicative.**  On the unknot with framing `0` the extension is multiplicative on
`V_1 V_1`, but on a knot it is only linear: the unknot with one positive kink gets
`1 + T⁻⁸ [3]` on `V_1 V_1 = V_0 + V_2` and `T⁻⁶ [2]²` on the square of its value on `V_1`. -/
theorem exists_multilinearExtension_mul_ne :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid [((0 : Fin (2 - 1)), true)] K.toLink ∧ K.IsBlackboard ∧
        (multilinearExtension hV K (fun _ => V 1 * V 1) : ℤ[T;T⁻¹]) ≠
          multilinearExtension hV K (fun _ => V 1) * multilinearExtension hV K fun _ => V 1 := by
  obtain ⟨K, hK, hb, hval⟩ := exists_multilinearExtension_kink (B := ℤ[T;T⁻¹]) hV true
  refine ⟨K, hK, hb, fun h => ?_⟩
  rw [hV.V_one_mul_V_one, multilinearExtension_knot_add, hval 0, hval 1, hval 2] at h
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [show ((0 + 1 : ℕ) : ℤ) = 1 from rfl, show ((1 + 1 : ℕ) : ℤ) = 2 from rfl,
    show ((2 + 1 : ℕ) : ℤ) = 3 from rfl, QuantumGroup.qInt_one, qInt_v_two, qInt_v_three] at h
  have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 (by norm_num))) h
  simp only [map_mul, map_add, map_one, eval₂_T] at h2
  norm_num at h2

/-- **The colours cannot be exchanged.**  The closed braid of the generator `σ₀` on three
strands, an unknot with one kink next to a round unknot, gets `T⁻³ [2]` when the component
with the kink carries `V_1` and the other one `V_0`, and `[2]` the other way round. -/
theorem exists_multilinearExtension_swap_ne :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2,
      Braid.IsClosedBraid [((0 : Fin (3 - 1)), true)] K.toLink ∧ K.IsBlackboard ∧
        (multilinearExtension hV K ![V 1, V 0] : ℤ[T;T⁻¹]) = T (-3) * (T 2 + T (-2)) ∧
        (multilinearExtension hV K ![V 0, V 1] : ℤ[T;T⁻¹]) = T 2 + T (-2) ∧
        (multilinearExtension hV K ![V 1, V 0] : ℤ[T;T⁻¹]) ≠
          multilinearExtension hV K ![V 0, V 1] := by
  obtain ⟨K, J, hK, hb, -, -, hJ, h21, h12⟩ := exists_isColoredJonesFunction_kink_unknot
  have hcl : ∀ a b : ℕ, (multilinearExtension hV K ![V a, V b] : ℤ[T;T⁻¹]) =
      J ![a + 1, b + 1] := fun a b => by
    have h := multilinearExtension_classes (B := ℤ[T;T⁻¹]) hV K ![a, b]
    rw [linkFunction_eq hJ] at h
    have e1 : (fun i : Fin 2 => V ((![a, b] : Fin 2 → ℕ) i)) = ![V a, V b] := by
      funext i
      fin_cases i <;> rfl
    have e2 : (fun i : Fin 2 => (![a, b] : Fin 2 → ℕ) i + 1) = ![a + 1, b + 1] := by
      funext i
      fin_cases i <;> rfl
    rwa [e1, e2] at h
  have h10 := hcl 1 0
  have h01 := hcl 0 1
  rw [h21] at h10
  rw [h12] at h01
  refine ⟨K, hK, hb, h10, h01, fun h => ?_⟩
  rw [h10, h01] at h
  have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 (by norm_num))) h
  simp only [map_mul, map_add, eval₂_T] at h2
  norm_num at h2

end NonExamples

section SourceRings

/-- **The source's first case.**  When the scalars are a subring `S` of `ℤ[T, T⁻¹]`, the
source's `ℤ[v^{1/2}, v^{-1/2}]` with `T = v^{-1/2}`, such as the subring `ℤ[v, v⁻¹]` generated
by `T²` and `T⁻²`, and the values are taken in `ℤ[T, T⁻¹]`, the extension is the source's sum:
the coefficients in `S` of the classes, multiplied in `ℤ[T, T⁻¹]`, times the coloured Jones
polynomials of the classes. -/
theorem multilinearExtension_subring (S : Subring ℤ[T;T⁻¹]) {R : Type*} [Ring R] [Algebra S R]
    {V : ℕ → R} (hV : IsRepresentationRing S V) {p : ℕ}
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) (s : Fin p → Finset ℕ)
    (a : Fin p → ℕ → S) :
    (multilinearExtension hV L (fun i => ∑ k ∈ s i, a i k • V k) : ℤ[T;T⁻¹]) =
      ∑ n ∈ Fintype.piFinset s,
        (∏ i, (a i (n i) : ℤ[T;T⁻¹])) * linkFunction L fun i => n i + 1 := by
  rw [multilinearExtension_sum_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Subring.smul_def, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  exact SubmonoidClass.coe_finsetProd _ _

/-- **A scalar acts through the value ring.**  Let the scalars be a subring `S` of `ℤ[T, T⁻¹]`
that contains `T²`, the source's `v⁻¹`, such as the source's `ℤ[v, v⁻¹]`.  The unknot with
framing `0` gets on `T² • V_1` the value `T · T · [2]`: a scalar of the representation ring
multiplies the values as an element of the value ring, the scalar `v⁻¹` by the square of the
variable `T = v^{-1/2}` of the coloured Jones function. -/
theorem multilinearExtension_unknot_v_smul (S : Subring ℤ[T;T⁻¹]) (hv : T 2 ∈ S) {R : Type*}
    [Ring R] [Algebra S R] {V : ℕ → R} (hV : IsRepresentationRing S V) :
    (multilinearExtension hV (Braid.upright Knot.unknot Braid.isBraided_unknot)
        (fun _ => (⟨T 2, hv⟩ : S) • V 1) : ℤ[T;T⁻¹]) = T 1 * T 1 * (T 2 + T (-2)) := by
  rw [multilinearExtension_knot_smul, multilinearExtension_unknot, Subring.smul_def, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply, show ((1 + 1 : ℕ) : ℤ) = 2 from rfl, qInt_v_two,
    ← T_add]
  rfl

/-- **The source's second case.**  Let the values lie in the field of fractions of
`ℤ[v^{1/2}, v^{-1/2}]` and the scalars in a subring `S` of it that contains the inverse of the
quantum integer `[n + 1]`, such as the subfield `ℚ(v)`.  Then the class `V_n` can be divided by
`[n + 1]`: the normalised class `V_n / [n + 1]` has the value `1` on the unknot with framing
`0`. -/
theorem multilinearExtension_normalizedClass (S : Subring (FractionRing ℤ[T;T⁻¹])) {R : Type*}
    [Ring R] [Algebra S R] {V : ℕ → R} (hV : IsRepresentationRing S V) (n : ℕ)
    (hn : (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
      (QuantumGroup.qInt v (n + 1 : ℕ)))⁻¹ ∈ S) :
    (multilinearExtension hV (Braid.upright Knot.unknot Braid.isBraided_unknot)
        (fun _ => (⟨_, hn⟩ : S) • V n) : FractionRing ℤ[T;T⁻¹]) = 1 := by
  rw [multilinearExtension_knot_smul, multilinearExtension_unknot, Subring.smul_def, smul_eq_mul]
  refine inv_mul_cancel₀ fun h0 => ?_
  have h1 := (IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))
    (h0.trans (map_zero _).symm)
  have h2 := qInt_v_succ_ne_zero n
  push_cast at h1
  exact h2 h1

end SourceRings

section Model

open Polynomial

/-- **A model.**  For a subring `S` of `ℤ[T, T⁻¹]` take the polynomial ring `S[X]` with the
Chebyshev polynomials `S_n` as the classes `V_n`, so that `V_1 = X`
(`QuantumSl2.IsRepresentationRing.chebyshev`).  There the unknot with framing `0` gets
`[3] + 1` on the polynomial `X²`, and a Hopf link gets `[4]` on the pair `(X, X)`. -/
theorem multilinearExtension_chebyshev (S : Subring ℤ[T;T⁻¹]) :
    (multilinearExtension (IsRepresentationRing.chebyshev S)
        (Braid.upright Knot.unknot Braid.isBraided_unknot)
        (fun _ => (X : S[X]) ^ 2) : ℤ[T;T⁻¹]) = T 4 + 1 + T (-4) + 1 ∧
      ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2,
        Braid.IsClosedBraid [((0 : Fin (2 - 1)), true), (0, true)] K.toLink ∧ K.IsBlackboard ∧
          (multilinearExtension (IsRepresentationRing.chebyshev S) K ![(X : S[X]), X] :
            ℤ[T;T⁻¹]) = T 6 + T 2 + T (-2) + T (-6) := by
  have hX : Chebyshev.S S ((1 : ℕ) : ℤ) = (X : S[X]) := by
    rw [Nat.cast_one, Chebyshev.S_one]
  refine ⟨?_, ?_⟩
  · have h := (multilinearExtension_unknot_mul (B := ℤ[T;T⁻¹])
      (IsRepresentationRing.chebyshev S)).1
    simp only [hX] at h
    rw [← sq] at h
    rw [h, Algebra.algebraMap_self, RingHom.id_apply, qInt_v_three]
  · obtain ⟨K, hK, hb, h11, -⟩ := exists_multilinearExtension_hopf (B := ℤ[T;T⁻¹])
      (IsRepresentationRing.chebyshev S)
    simp only [hX] at h11
    exact ⟨K, hK, hb, by rw [h11, Algebra.algebraMap_self, RingHom.id_apply]⟩

end Model

end ColoredJones.MultilinearExtensionSanity

/-
Places under an extension of the constants.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.ConstantExtension
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch
import Canon.Lemmas.ClassicalLanglands.CurveField.ValuationRing

/-!
# Places under an extension of the constants

Every place of `K₀` extends to exactly one place of `K`, and there the order of a combination of
elements of `K₀` with coefficients independent over `k₀` is the least of their orders: the
leading coefficients cannot cancel.  A place of `K` over no place of `K₀` has all of `K₀` in its
ring.

## Main definitions

* `CurveField.Descent.LiesOver`, `CurveField.Descent.extendPlace`,
  `CurveField.Descent.extendDivisor`.

## Main results

* `CurveField.Descent.LiesOver.ord_algebraMap`, `CurveField.Descent.LiesOver.mem_ordGE_of_repr`,
  `CurveField.Descent.LiesOver.unique`.
* `CurveField.Descent.IsConstantExtension.exists_liesOver`,
  `CurveField.Descent.extendDivisor_principal`.
-/

open AlgebraicSet

namespace CurveField.Descent

variable {k₀ K₀ k K : Type*} [Field k₀] [Field K₀] [Field k] [Field K] [Algebra k₀ K₀]
  [Algebra k₀ k] [Algebra k K] [Algebra K₀ K] [Algebra k₀ K] [IsScalarTower k₀ k K]
  [IsScalarTower k₀ K₀ K]

/-- A place of `K` lies over one of `K₀` when its ring meets `K₀` in the ring of the latter. -/
def LiesOver (x : Place k K) (P : Place k₀ K₀) : Prop :=
  x.ring.comap (algebraMap K₀ K) = P.ring

omit [Algebra k₀ k] [Algebra k₀ K] [IsScalarTower k₀ k K] [IsScalarTower k₀ K₀ K] in
/-- The criterion for membership. -/
theorem LiesOver.mem_iff {x : Place k K} {P : Place k₀ K₀} (hx : LiesOver x P) {z : K₀} :
    algebraMap K₀ K z ∈ x.ring ↔ z ∈ P.ring := by
  rw [← ValuationSubring.mem_comap, hx]

omit [Algebra k₀ k] [Algebra k₀ K] [IsScalarTower k₀ k K] [IsScalarTower k₀ K₀ K] in
/-- The orders of `K₀` at a place over `P` are those at `P` up to a positive factor. -/
theorem LiesOver.exists_ord_eq_mul {x : Place k K} {P : Place k₀ K₀} (hx : LiesOver x P) :
    ∃ e : ℤ, 0 < e ∧ ∀ z : K₀, ord x (algebraMap K₀ K z) = e * ord P z := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one P
  have hι0 : ∀ {z : K₀}, z ≠ 0 → algebraMap K₀ K z ≠ 0 := fun h => (_root_.map_ne_zero _).2 h
  refine ⟨ord x (algebraMap K₀ K π), ?_, fun z => ?_⟩
  · have h : algebraMap K₀ K π⁻¹ ∉ x.ring := fun h =>
      notMem_ring_of_ord_neg P (by rw [ord_inv, hπ]; omega) (hx.mem_iff.1 h)
    have := ord_neg_of_notMem x h
    rw [map_inv₀, ord_inv] at this
    omega
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hu := ord_mul_zpow_neg P hz hπ0 hπ
  set u := z * π ^ (-ord P z) with hu'
  have hu0 : u ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ hπ0)
  have h1 := (mem_ring_iff x (hι0 hu0)).1 (hx.mem_iff.2 (mem_ring_of_ord_nonneg P hu.ge))
  have h2 := (mem_ring_iff x (hι0 (inv_ne_zero hu0))).1
    (hx.mem_iff.2 (mem_ring_of_ord_nonneg P (by rw [ord_inv]; omega)))
  rw [map_inv₀, ord_inv] at h2
  have hu1 : ord x (algebraMap K₀ K u) = 0 := by omega
  rw [hu', map_mul, ord_mul x (hι0 hz) (hι0 (zpow_ne_zero _ hπ0)), map_zpow₀, ord_zpow] at hu1
  linear_combination hu1

variable [IsAlgClosed k₀] [IsCurveField k₀ K₀]

/-- The least order of the coefficients gives the order of a combination. -/
theorem exists_ord_eq_of_repr {x : Place k K} {P : Place k₀ K₀}
    {e : ℤ} (he : 0 < e) (hord : ∀ z : K₀, ord x (algebraMap K₀ K z) = e * ord P z) {n : ℕ}
    {c : Fin n → k} (hc : LinearIndependent k₀ c) {u : Fin n → K₀} (hu : ∃ i, u i ≠ 0) :
    ∃ m : ℤ, (∀ i, u i ∈ ordGE P m) ∧ ∑ i, c i • algebraMap K₀ K (u i) ≠ 0 ∧
      ord x (∑ i, c i • algebraMap K₀ K (u i)) = e * m := by
  classical
  obtain ⟨i₀, hi₀, hmin⟩ := (Finset.univ.filter fun i => u i ≠ 0).exists_min_image
    (fun i => ord P (u i)) (hu.imp fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
  have hu₀ : u i₀ ≠ 0 := (Finset.mem_filter.1 hi₀).2
  set m := ord P (u i₀)
  have hmem : ∀ i, u i ∈ ordGE P m := fun i =>
    or_iff_not_imp_left.2 fun h => hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one P
  have hι : algebraMap K₀ K π ^ m ≠ 0 := zpow_ne_zero _ ((_root_.map_ne_zero _).2 hπ0)
  let v : Fin n → P.ring := fun i => ⟨u i * π ^ (-m), by
    rcases eq_or_ne (u i) 0 with h | h
    · simp [h]
    refine mem_ring_of_ord_nonneg P ?_
    rw [ord_mul P h (zpow_ne_zero _ hπ0), ord_zpow, hπ]
    have := (hmem i).resolve_left h
    omega⟩
  choose a ha using fun i => exists_sub_algebraMap_mem_maximalIdeal P (v i)
  have hrest : ∀ i, algebraMap K₀ K ((v i - algebraMap k₀ P.ring (a i) : P.ring) : K₀) ∈
      ordGE x 1 := fun i => by
    rcases eq_or_ne ((v i - algebraMap k₀ P.ring (a i) : P.ring) : K₀) 0 with h | h
    · exact Or.inl (by rw [h, map_zero])
    refine Or.inr ?_
    have h0 : 0 ≤ ord P ((v i - algebraMap k₀ P.ring (a i) : P.ring) : K₀) :=
      (mem_ring_iff P h).1 (v i - algebraMap k₀ P.ring (a i)).2
    rw [hord]
    have hpos : 1 ≤ ord P ((v i - algebraMap k₀ P.ring (a i) : P.ring) : K₀) := by
      by_contra hle
      refine (ha i) ((IsUnit.of_mul_eq_one ⟨_, mem_ring_of_ord_nonneg P (f :=
        ((v i - algebraMap k₀ P.ring (a i) : P.ring) : K₀)⁻¹) (by rw [ord_inv]; omega)⟩
        (Subtype.ext (mul_inv_cancel₀ h))))
    nlinarith
  have ha₀ : a i₀ ≠ 0 := fun h0 => by
    have h := ha i₀
    rw [h0, map_zero, sub_zero] at h
    refine h (IsUnit.of_mul_eq_one ⟨_, mem_ring_of_ord_nonneg P (f := (v i₀ : K₀)⁻¹) ?_⟩
      (Subtype.ext (mul_inv_cancel₀ (mul_ne_zero hu₀ (zpow_ne_zero _ hπ0)))))
    rw [ord_inv, ord_mul P hu₀ (zpow_ne_zero _ hπ0), ord_zpow, hπ]
    omega
  set C := ∑ i, a i • c i with hC
  have hC0 : algebraMap k K C ≠ 0 := (_root_.map_ne_zero _).2 fun h =>
    ha₀ (Fintype.linearIndependent_iff.1 hc a h i₀)
  set R := ∑ i, c i • algebraMap K₀ K ((v i - algebraMap k₀ P.ring (a i) : P.ring) : K₀) with hR'
  have hR : R ∈ ordGE x 1 := sum_mem fun i _ => Submodule.smul_mem _ _ (hrest i)
  have hsum : ∑ i, c i • algebraMap K₀ K (u i) =
      algebraMap K₀ K π ^ m * (algebraMap k K C + R) := by
    rw [hC, hR', map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def (a i), map_mul,
      ← IsScalarTower.algebraMap_apply k₀ k K, AddSubgroupClass.coe_sub, CurveField.coe_algebraMap,
      map_sub, ← IsScalarTower.algebraMap_apply k₀ K₀ K, Algebra.smul_def, map_mul, map_zpow₀,
      zpow_neg]
    field_simp
    ring
  have hCR : algebraMap k K C + R ≠ 0 ∧ ord x (algebraMap k K C + R) = 0 := by
    rcases eq_or_ne R 0 with h | h
    · simp [h, hC0]
    have := ord_add_eq_of_lt x hC0 h (by rw [ord_algebraMap]; exact hR.resolve_left h)
    rwa [ord_algebraMap] at this
  refine ⟨m, hmem, ?_, ?_⟩ <;> rw [hsum]
  · exact mul_ne_zero hι hCR.1
  · rw [ord_mul x hι hCR.1, hCR.2, ord_zpow, hord, hπ]
    ring

variable (h : IsConstantExtension k₀ K₀ k K)

include h in
/-- The factor is one: every order is a difference of two orders on the span. -/
theorem LiesOver.ord_algebraMap {x : Place k K} {P : Place k₀ K₀} (hx : LiesOver x P) (z : K₀) :
    ord x (algebraMap K₀ K z) = ord P z := by
  obtain ⟨e, he, hord⟩ := hx.exists_ord_eq_mul
  have hdvd : ∀ f ∈ scalarSpan K₀ k K, e ∣ ord x f := fun f hf => by
    obtain ⟨n, c, u, hc, rfl⟩ := IsConstantExtension.exists_linearIndependent_repr (k₀ := k₀) hf
    by_cases hu : ∃ i, u i ≠ 0
    · obtain ⟨m, -, -, hm⟩ := exists_ord_eq_of_repr he hord hc hu
      exact ⟨m, hm⟩
    · push Not at hu
      simp [hu]
  obtain ⟨ϖ, hϖ0, hϖ⟩ := exists_ord_eq_one x
  obtain ⟨a, b, ha, hb, rfl⟩ := h.exists_div ϖ
  obtain ⟨ha0, hb0⟩ := div_ne_zero_iff.1 hϖ0
  rw [div_eq_mul_inv, ord_mul x ha0 (inv_ne_zero hb0), ord_inv, ← sub_eq_add_neg] at hϖ
  have he1 : e = 1 := Int.eq_one_of_dvd_one he.le (hϖ ▸ dvd_sub (hdvd a ha) (hdvd b hb))
  rw [hord, he1, one_mul]

include h in
/-- **A combination is in `ordGE x m` only when all its members are in `ordGE P m`.** -/
theorem LiesOver.mem_ordGE_of_repr {x : Place k K} {P : Place k₀ K₀} (hx : LiesOver x P) {n : ℕ}
    {c : Fin n → k} (hc : LinearIndependent k₀ c) {u : Fin n → K₀} {m : ℤ}
    (hm : ∑ i, c i • algebraMap K₀ K (u i) ∈ ordGE x m) (i : Fin n) : u i ∈ ordGE P m := by
  by_cases hu : ∃ i, u i ≠ 0
  · obtain ⟨m', hm', hne, hord⟩ := exists_ord_eq_of_repr one_pos
      (fun z => by rw [hx.ord_algebraMap h z, one_mul]) hc hu
    rw [one_mul] at hord
    have := hm.resolve_left hne
    exact (hm' i).imp id fun hi => by omega
  · push Not at hu
    exact Or.inl (hu i)

include h in
/-- **Only one place lies over a given one.** -/
theorem LiesOver.unique {x y : Place k K} {P : Place k₀ K₀} (hx : LiesOver x P)
    (hy : LiesOver y P) : x = y := by
  have hspan : ∀ f ∈ scalarSpan K₀ k K, ord x f = ord y f := fun f hf => by
    obtain ⟨n, c, u, hc, rfl⟩ := IsConstantExtension.exists_linearIndependent_repr (k₀ := k₀) hf
    by_cases hu : ∃ i, u i ≠ 0
    · obtain ⟨m, hm, hne, hxm⟩ := exists_ord_eq_of_repr one_pos
        (fun z => by rw [hx.ord_algebraMap h z, one_mul]) hc hu
      obtain ⟨m', hm', -, hym⟩ := exists_ord_eq_of_repr one_pos
        (fun z => by rw [hy.ord_algebraMap h z, one_mul]) hc hu
      set f := ∑ i, c i • algebraMap K₀ K (u i)
      have hle : ∀ {z : Place k K}, LiesOver z P → ∀ m, (∀ i, u i ∈ ordGE P m) → m ≤ ord z f :=
        fun {z} hz m hm => (show f ∈ ordGE z m from sum_mem fun i _ => Submodule.smul_mem _ _ <| by
          rcases hm i with h0 | h0
          · exact Or.inl (by rw [h0, map_zero])
          · exact Or.inr (by rwa [hz.ord_algebraMap h])).resolve_left hne
      have h1 := hle hx m' hm'
      have h2 := hle hy m hm
      omega
    · push Not at hu
      simp [hu]
  refine Place.ext_ring (SetLike.ext fun f => ?_)
  rcases eq_or_ne f 0 with rfl | hf
  · exact iff_of_true (zero_mem _) (zero_mem _)
  obtain ⟨a, b, ha, hb, rfl⟩ := h.exists_div f
  obtain ⟨ha0, hb0⟩ := div_ne_zero_iff.1 hf
  have : ord x (a / b) = ord y (a / b) := by
    rw [div_eq_mul_inv, ord_mul x ha0 (inv_ne_zero hb0), ord_mul y ha0 (inv_ne_zero hb0), ord_inv,
      ord_inv, hspan a ha, hspan b hb]
  rw [mem_ring_iff x hf, mem_ring_iff y hf, this]

/-- A place of `K` lies over a place of `K₀` or has all of `K₀` in its ring. -/
theorem forall_mem_or_exists_liesOver (x : Place k K) :
    (∀ z : K₀, algebraMap K₀ K z ∈ x.ring) ∨ ∃ P : Place k₀ K₀, LiesOver x P := by
  by_cases htop : x.ring.comap (algebraMap K₀ K) = ⊤
  · exact Or.inl fun z => ValuationSubring.mem_comap.1 (htop ▸ ValuationSubring.mem_top z)
  obtain ⟨P, hP⟩ := exists_place_ring_eq (x.ring.comap (algebraMap K₀ K)) (fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply k₀ K₀ K,
      IsScalarTower.algebraMap_apply k₀ k K]
    exact x.algebraMap_mem _) htop
  exact Or.inr ⟨P, hP.symm⟩

variable [IsAlgClosed k] [IsCurveField k K]

include h in
/-- **Every place of `K₀` has a place of `K` over it.** -/
theorem IsConstantExtension.exists_liesOver (P : Place k₀ K₀) : ∃ x : Place k K, LiesOver x P := by
  classical
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one P
  have hπP : π ∈ P.ring := mem_ring_of_ord_nonneg P (by omega)
  let S : Submonoid K :=
    P.ring.toSubring.toSubmonoid.map (algebraMap K₀ K : K₀ →+* K).toMonoidHom
  let A := Algebra.adjoin k (S : Set K)
  let I : Ideal A.toSubring :=
    Ideal.span {⟨algebraMap K₀ K π, Algebra.subset_adjoin ⟨π, hπP, rfl⟩⟩}
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨⟨a, ha⟩, hab⟩
    have hab' : (1 : K) = algebraMap K₀ K π * a := congrArg Subtype.val hab
    have ha' : a ∈ Submodule.span k (S : Set K) := by
      have : a ∈ Subalgebra.toSubmodule A := ha
      rwa [Algebra.adjoin_eq_span, Submonoid.closure_eq] at this
    obtain ⟨n, μ, v, rfl⟩ := Submodule.mem_span_set'.1 ha'
    choose w hw hwv using fun j => Submonoid.mem_map.1 (v j).2
    -- the multiples of `π` span a space without `1`
    let W := Submodule.span k₀ (Set.range fun j => π * w j)
    have : FiniteDimensional k₀ W := FiniteDimensional.span_of_finite k₀ (Set.finite_range _)
    have hWP : W ≤ ordGE P 1 := Submodule.span_le.2 fun z ⟨j, hj⟩ => by
      rw [← hj]
      have := mul_mem_ordGE (x := P) (n := 1) (m := 0) (f := π) (g := w j) (Or.inr hπ.ge)
        (ordGE_zero P ▸ mem_regular.2 (hw j))
      simpa using this
    have h1 : (1 : K₀) ∉ W := fun h1 => by
      rcases hWP h1 with h0 | h0
      · exact one_ne_zero h0
      · rw [ord_one] at h0; omega
    let b := Module.finBasis k₀ W
    have hb : Submodule.span k₀ (Set.range fun i => (b i : K₀)) = W := by
      rw [show (fun i => (b i : K₀)) = W.subtype ∘ b from rfl, Set.range_comp,
        Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    have hli : LinearIndependent k₀ (Fin.cons (1 : K₀) (fun i => (b i : K₀))) :=
      linearIndependent_finCons.2 ⟨b.linearIndependent.map' W.subtype W.ker_subtype, hb.symm ▸ h1⟩
    have hK := h.linearIndependent hli
    rw [show (fun i => algebraMap K₀ K
          ((Fin.cons (1 : K₀) fun i => (b i : K₀) : Fin (_ + 1) → K₀) i)) =
        (Fin.cons (1 : K) fun i => algebraMap K₀ K (b i : K₀) : Fin (_ + 1) → K) from
      funext (Fin.cases (by simp) fun i => by simp), linearIndependent_finCons] at hK
    refine hK.2 (hab' ▸ ?_)
    rw [Finset.mul_sum]
    refine sum_mem fun j _ => ?_
    rw [mul_smul_comm, ← hwv j]
    refine Submodule.smul_mem _ _ ?_
    change algebraMap K₀ K π * algebraMap K₀ K (w j) ∈ _
    have hj := congrArg W.subtype (b.sum_repr ⟨π * w j, Submodule.subset_span ⟨j, rfl⟩⟩)
    rw [map_sum] at hj
    rw [← map_mul, show π * w j = _ from hj.symm, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, Submodule.subtype_apply, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply k₀ K₀ K, IsScalarTower.algebraMap_apply k₀ k K,
      ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨W, hAW, hIW⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hπW : algebraMap K₀ K π⁻¹ ∉ W := by
    have : algebraMap K₀ K π ∈ W.nonunits := hIW ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
    rw [map_inv₀]
    intro hinv
    rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal] at this
    obtain ⟨hm, hmax⟩ := this
    exact hmax (IsUnit.of_mul_eq_one ⟨_, hinv⟩
      (Subtype.ext (mul_inv_cancel₀ ((_root_.map_ne_zero _).2 hπ0))))
  obtain ⟨x, hx⟩ := exists_place_ring_eq W (fun c => hAW (A.algebraMap_mem c))
    fun htop => hπW (htop ▸ ValuationSubring.mem_top _)
  refine ⟨x, ?_⟩
  rcases forall_mem_or_exists_liesOver (k₀ := k₀) (K₀ := K₀) x with hall | ⟨Q, hQ⟩
  · exact absurd (hx ▸ hall π⁻¹) hπW
  have hPQ : P = Q := Place.eq_of_ring_le fun z hz => by
    rw [← hQ, ValuationSubring.mem_comap, hx]
    exact hAW (Algebra.subset_adjoin ⟨z, hz, rfl⟩)
  exact hPQ ▸ hQ

/-- The place of `K` over a place of `K₀`. -/
noncomputable def extendPlace (h : IsConstantExtension k₀ K₀ k K) (P : Place k₀ K₀) : Place k K :=
  (h.exists_liesOver P).choose

/-- The defining property of `extendPlace`. -/
theorem liesOver_extendPlace (P : Place k₀ K₀) : LiesOver (extendPlace h P) P :=
  (h.exists_liesOver P).choose_spec

/-- The extension of places is injective. -/
theorem extendPlace_injective : Function.Injective (extendPlace h) := fun P Q hPQ =>
  Place.ext_ring ((liesOver_extendPlace h P).symm.trans
    (hPQ ▸ liesOver_extendPlace h Q))

/-- The extension of divisors. -/
noncomputable def extendDivisor (h : IsConstantExtension k₀ K₀ k K) :
    (Place k₀ K₀ →₀ ℤ) →+ (Place k K →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (extendPlace h)

/-- The coefficient at an extended place. -/
@[simp]
theorem extendDivisor_extendPlace (D : Place k₀ K₀ →₀ ℤ) (P : Place k₀ K₀) :
    extendDivisor h D (extendPlace h P) = D P :=
  Finsupp.mapDomain_apply (extendPlace_injective h) D P

/-- The coefficient at a place over none is zero. -/
theorem extendDivisor_of_forall_mem (D : Place k₀ K₀ →₀ ℤ) {x : Place k K}
    (hx : ∀ z : K₀, algebraMap K₀ K z ∈ x.ring) : extendDivisor h D x = 0 := by
  refine Finsupp.mapDomain_of_notMem_range D x ?_
  rintro ⟨P, rfl⟩
  obtain ⟨z, hz⟩ := P.exists_notMem_ring
  exact hz ((liesOver_extendPlace h P).mem_iff.1 (hx z))

/-- The degree is kept. -/
@[simp]
theorem degree_extendDivisor (D : Place k₀ K₀ →₀ ℤ) :
    degree (extendDivisor h D) = degree D :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl

/-- A place is an extended one or has all of `K₀` in its ring. -/
theorem forall_mem_or_eq_extendPlace (x : Place k K) :
    (∀ z : K₀, algebraMap K₀ K z ∈ x.ring) ∨ ∃ P, x = extendPlace h P :=
  (forall_mem_or_exists_liesOver x).imp id fun ⟨P, hP⟩ =>
    ⟨P, hP.unique h (liesOver_extendPlace h P)⟩

/-- **The divisor of an element of `K₀` extends to its divisor in `K`.** -/
theorem extendDivisor_principal (f : K₀) :
    extendDivisor h (principal f) = principal (k := k) (algebraMap K₀ K f) := by
  refine Finsupp.ext fun x => ?_
  rw [principal_apply]
  rcases forall_mem_or_eq_extendPlace h x with hall | ⟨P, rfl⟩
  · rw [extendDivisor_of_forall_mem h _ hall]
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    have h1 := (mem_ring_iff x ((_root_.map_ne_zero _).2 hf)).1 (hall f)
    have h2 := (mem_ring_iff x ((_root_.map_ne_zero _).2 (inv_ne_zero hf))).1 (hall f⁻¹)
    rw [map_inv₀, ord_inv] at h2
    omega
  · rw [extendDivisor_extendPlace, principal_apply, (liesOver_extendPlace h P).ord_algebraMap h]

end CurveField.Descent

/-
The adelic quotient of the upper triangular matrices of SL_2 is a circle.
-/
import Canon.Lemmas.ComplementaryLemmas.Automorphic.IdeleQuotient
import Canon.Lemmas.Links3.FunctionField.Approximation
import Canon.NumberTheory.Automorphic.InteriorCohomology

/-!
# The adelic quotient of the upper triangular matrices of `SL_2`

Let `B` be the group of upper triangular matrices of determinant one and `K` the group of its
integral points in the finite adelic points.

* `nonempty_homeomorph_circle`: the quotient of `B` by its rational points, by `K` and by all real
  diagonal matrices is a circle.
* `not_compactSpace`: when only the signs are divided out, then the quotient is not compact.
* `exists_sub_mem_integers`: strong approximation for the finite adeles of a Dedekind domain.
-/

open IsDedekindDomain HeightOneSpectrum
open scoped IsDedekindDomain.FiniteAdeleRing

noncomputable section

namespace ComplementaryLemmas.SplitCentre

section Adele

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **Strong approximation for finite adeles.** A finite adele differs from an element of the field
by an adele that is integral at every place. -/
theorem exists_sub_mem_integers (x : FiniteAdeleRing R K) :
    ∃ r : K, ∀ v : HeightOneSpectrum R,
      x v - algebraMap K (v.adicCompletion K) r ∈ v.adicCompletionIntegers K := by
  have h (v : HeightOneSpectrum R) : ∃ r : K, (x v ∈ v.adicCompletionIntegers K → r = 0) ∧
      x v - algebraMap K (v.adicCompletion K) r ∈ v.adicCompletionIntegers K := by
    by_cases hv : x v ∈ v.adicCompletionIntegers K
    · exact ⟨0, fun _ => rfl, by simpa using hv⟩
    · obtain ⟨r, hr⟩ := (v.denseRange_algebraMap K).exists_mem_open
        ((Valued.isOpen_valuationSubring (v.adicCompletion K)).preimage
          (continuous_const (y := x v) |>.sub continuous_id)) ⟨x v, by simp⟩
      exact ⟨r, fun h => absurd h hv, hr⟩
  choose r hr hr' using h
  obtain ⟨f, hf⟩ := exists_forall_valuation_sub_le_one r
    ((Filter.eventually_cofinite.1 x.2).subset fun v hv hx => hv (by simp [hr v hx]))
  refine ⟨f, fun v => ?_⟩
  have h : algebraMap K (v.adicCompletion K) (r v - f) ∈ v.adicCompletionIntegers K :=
    (v.valuedAdicCompletion_eq_valuation' (r v - f)).trans_le (hf v)
  rw [map_sub] at h
  simpa using add_mem (hr' v) h

end Adele

section Borel

variable {B : LinearAlgebraicGroup 2} (hB : ∀ (A : Type) [CommRing A] [Algebra ℚ A]
  (g : GL (Fin 2) A), g ∈ B.points A ↔ g.val 1 0 = 0 ∧ g.val 0 0 * g.val 1 1 = 1)

/-- The matrix `(a x; 0 1/a)` of the group of upper triangular matrices of determinant one. -/
def upper {A : Type} [CommRing A] [Algebra ℚ A] (a : Aˣ) (x : A) : B.points A :=
  ⟨⟨!![(a : A), x; 0, (a⁻¹ : Aˣ)], !![((a⁻¹ : Aˣ) : A), -x; 0, a],
    by simp [Matrix.one_fin_two, mul_comm],
    by simp [Matrix.one_fin_two, mul_comm]⟩, (hB A _).2 (by simp)⟩

variable {K : Subgroup (B.points 𝔸ᶠ[ℤ, ℚ])} (hK : ∀ g, g ∈ K ↔
  ∀ i j, ∀ v : HeightOneSpectrum ℤ, g.1.val i j v ∈ v.adicCompletionIntegers ℚ)

include hB hK in
/-- Every finite adelic point is the product of a rational and an integral point. -/
theorem exists_mul_mem_integral (f : B.points 𝔸ᶠ[ℤ, ℚ]) :
    ∃ g : B.points ℚ, B.pointsMap (Algebra.ofId ℚ _) g * f ∈ K := by
  obtain ⟨f10, f1⟩ := (hB _ _).1 f.2
  let a : 𝔸ᶠ[ℤ, ℚ]ˣ := ⟨f.1.val 0 0, f.1.val 1 1, f1, by rw [mul_comm, f1]⟩
  obtain ⟨q, hq⟩ := exists_valuation_eq_finiteIdele (K := ℚ) a
  obtain ⟨h0, h1⟩ := mem_integralUnits_iff.1 (inv_mul_mem_integralUnits hq)
  set u : 𝔸ᶠ[ℤ, ℚ]ˣ := (FiniteAdeleRing.unitEmbedding ℤ ℚ q)⁻¹ * a with hu
  have hu1 : (u : 𝔸ᶠ[ℤ, ℚ]) = algebraMap ℚ _ ((q⁻¹ : ℚˣ) : ℚ) * f.1.val 0 0 := by
    rw [hu, ← map_inv]
    rfl
  have hu2 : ((u⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) =
      algebraMap ℚ _ (q : ℚ) * f.1.val 1 1 := by
    rw [hu, mul_inv_rev, inv_inv, mul_comm]
    rfl
  obtain ⟨r, hr⟩ := exists_sub_mem_integers
    ((u : 𝔸ᶠ[ℤ, ℚ]) * (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] (q⁻¹ : ℚˣ) * f.1.val 0 1))
  refine ⟨upper hB q⁻¹ (-(r * q)), (hK _).2 fun i j v => ?_⟩
  have e : (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]).mapMatrix (upper hB q⁻¹ (-(r * q))).1.val *
      f.1.val = !![(u : 𝔸ᶠ[ℤ, ℚ]), ((u⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) *
        (u * (algebraMap ℚ _ ((q⁻¹ : ℚˣ) : ℚ) * f.1.val 0 1) - algebraMap ℚ _ r);
          0, ((u⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ])] := by
    have hq1 : algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] (q : ℚ) * algebraMap ℚ _ (q : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ q.ne_zero, map_one]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, upper, f10, hu1, hu2]
    linear_combination -(algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] (q : ℚ)⁻¹ * f.1.val 0 1) * hq1 -
      (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] (q : ℚ)⁻¹ * f.1.val 0 1 *
        algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] (q : ℚ) * algebraMap ℚ _ (q : ℚ)⁻¹) * f1
  refine (congrFun₂ e i j ▸ ?_ : ((algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]).mapMatrix
    (upper hB q⁻¹ (-(r * q))).1.val * f.1.val) i j v ∈ v.adicCompletionIntegers ℚ)
  fin_cases i <;> fin_cases j
  · exact h0 v
  · exact mul_mem (h1 v) (hr v)
  · exact zero_mem _
  · exact h1 v

variable {H : Subgroup (B.points ℝ)} (hH : ∀ g, g ∈ H ↔ g.1.val 0 1 = 0)

include hH in
/-- The points of the quotient that are given by the unipotent matrix `(1 x; 0 1)`. -/
theorem mk_eq_mk_upper_iff (b : B.points ℝ) (f : B.points 𝔸ᶠ[ℤ, ℚ]) (x : ℝ) :
    (DoubleCoset.mk _ _ (b, f) : B.AdelicQuotient H K) = DoubleCoset.mk _ _ (upper hB 1 x, 1) ↔
      ∃ g : B.points ℚ, B.pointsMap (Algebra.ofId ℚ _) g * f ∈ K ∧
        (B.pointsMap (Algebra.ofId ℚ ℝ) g * b).1.val 0 0 *
          (B.pointsMap (Algebra.ofId ℚ ℝ) g * b).1.val 0 1 = x := by
  refine (DoubleCoset.eq _ _ _ _).trans ⟨?_, ?_⟩
  · rintro ⟨_, ⟨g, rfl⟩, ⟨h, k⟩, hk, e⟩
    obtain ⟨hh, hk⟩ := Subgroup.mem_prod.1 hk
    refine ⟨g, ?_, ?_⟩
    · have e2 : 1 = B.pointsMap (Algebra.ofId ℚ _) g * f * k := congrArg Prod.snd e
      exact (eq_inv_of_mul_eq_one_left e2.symm) ▸ inv_mem hk
    · have e1 : upper hB 1 x = B.pointsMap (Algebra.ofId ℚ ℝ) g * b * h := congrArg Prod.fst e
      have e3 : B.pointsMap (Algebra.ofId ℚ ℝ) g * b = upper hB 1 x * h⁻¹ := by
        rw [e1, mul_inv_cancel_right]
      have h01 := (hH _).1 (inv_mem hh)
      obtain ⟨h10, h1⟩ := (hB _ _).1 (h⁻¹).2
      rw [e3]
      simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
      simp only [upper, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one]
      linear_combination x * h1
  · rintro ⟨g, hg, hx⟩
    set s := B.pointsMap (Algebra.ofId ℚ ℝ) g * b with hs
    obtain ⟨h10, h1⟩ := (hB _ _).1 s.2
    refine ⟨_, ⟨g, rfl⟩, (upper hB ⟨s.1.val 1 1, s.1.val 0 0, by rw [mul_comm, h1], h1⟩ 0,
      (B.pointsMap (Algebra.ofId ℚ _) g * f)⁻¹), Subgroup.mem_prod.2 ⟨(hH _).2 rfl, inv_mem hg⟩,
      Prod.ext (Subtype.ext (Units.ext ?_)) (mul_inv_cancel _).symm⟩
    change _ = s.1.val * _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, h10, h1, ← hx, mul_comm]
    exact mul_comm _ _

include hK in
/-- A rational point that is integral at every place has integers as entries. -/
theorem exists_int_of_mem {g : B.points ℚ}
    (hg : B.pointsMap (Algebra.ofId ℚ 𝔸ᶠ[ℤ, ℚ]) g ∈ K) (i j : Fin 2) :
    ∃ n : ℤ, g.1.val i j = n := by
  obtain ⟨n, hn⟩ := mem_integers_of_valuation_le_one (R := ℤ) ℚ (g.1.val i j) fun v => by
    rw [← v.valuedAdicCompletion_eq_valuation' (g.1.val i j)]
    exact (hK _).1 hg i j v
  exact ⟨n, hn.symm⟩

include hH hK in
/-- Two unipotent matrices give the same point when they differ by an integer. -/
theorem mk_upper_eq_iff (x y : ℝ) :
    (DoubleCoset.mk _ _ (upper hB 1 x, 1) : B.AdelicQuotient H K) =
      DoubleCoset.mk _ _ (upper hB 1 y, 1) ↔ ∃ n : ℤ, y = x + n := by
  rw [mk_eq_mk_upper_iff hB hH]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [mul_one] at hg
    obtain ⟨a, ha⟩ := exists_int_of_mem hK hg 0 0
    obtain ⟨b, hb⟩ := exists_int_of_mem hK hg 1 1
    obtain ⟨n, hn⟩ := exists_int_of_mem hK hg 0 1
    have h1 := ((hB _ _).1 g.2).2
    rw [ha, hb] at h1
    have h2 : a * a = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : a * b = 1) with
        rfl | rfl <;> rfl
    refine ⟨a * n, ?_⟩
    change ((algebraMap ℚ ℝ).mapMatrix g.1.val * (upper hB 1 x).1.val) 0 0 *
      ((algebraMap ℚ ℝ).mapMatrix g.1.val * (upper hB 1 x).1.val) 0 1 = _
    have h3 : (a : ℝ) * a = 1 := by exact_mod_cast h2
    simp [Matrix.mul_apply, upper, ha, hn]
    linear_combination x * h3
  · rintro ⟨n, rfl⟩
    refine ⟨upper hB 1 n, ?_, ?_⟩
    · rw [mul_one, hK]
      intro i j v
      change algebraMap ℚ (v.adicCompletion ℚ) ((upper hB 1 (n : ℚ)).1.val i j) ∈ _
      fin_cases i <;> fin_cases j <;> simp [upper]
    · change ((algebraMap ℚ ℝ).mapMatrix (upper hB 1 (n : ℚ)).1.val * (upper hB 1 x).1.val) 0 0 *
        ((algebraMap ℚ ℝ).mapMatrix (upper hB 1 (n : ℚ)).1.val * (upper hB 1 x).1.val) 0 1 = _
      simp [Matrix.mul_apply, upper]

include hK in
/-- The integral points are open in the finite adelic points. -/
theorem isOpen_integral : IsOpen (K : Set (B.points 𝔸ᶠ[ℤ, ℚ])) := by
  have h : IsOpen {x : 𝔸ᶠ[ℤ, ℚ] | ∀ v, x v ∈ v.adicCompletionIntegers ℚ} :=
    RestrictedProduct.isOpen_forall_mem fun _ => Valued.isOpen_valuationSubring _
  have e : (K : Set (B.points 𝔸ᶠ[ℤ, ℚ])) = ⋂ i, ⋂ j, (fun g => g.1.val i j) ⁻¹'
      {x | ∀ v : HeightOneSpectrum ℤ, x v ∈ v.adicCompletionIntegers ℚ} := by
    ext g
    simp [hK]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => h.preimage (by fun_prop)

include hH hK in
/-- The real line covers the quotient by an open map. -/
theorem isOpenQuotientMap_mk_upper : IsOpenQuotientMap (X := ℝ) (Y := B.AdelicQuotient H K)
    fun x => DoubleCoset.mk _ _ (upper hB 1 x, 1) := by
  refine ⟨fun z => ?_, ?_, fun U hU => ?_⟩
  · obtain ⟨⟨b, f⟩, rfl⟩ := Quotient.exists_rep z
    obtain ⟨g, hg⟩ := exists_mul_mem_integral hB hK f
    exact ⟨_, ((mk_eq_mk_upper_iff hB hH b f _).2 ⟨g, hg, rfl⟩).symm⟩
  · refine continuous_quotient_mk'.comp (.prodMk (Continuous.subtype_mk (Units.continuous_iff.2
      ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩) _) continuous_const) <;>
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · have e : (DoubleCoset.mk _ _ : _ → B.AdelicQuotient H K) ⁻¹'
        ((fun x => DoubleCoset.mk _ _ (upper hB 1 x, 1)) '' U) = ⋃ g : B.points ℚ,
          {p | B.pointsMap (Algebra.ofId ℚ _) g * p.2 ∈ K ∧
            (B.pointsMap (Algebra.ofId ℚ ℝ) g * p.1).1.val 0 0 *
              (B.pointsMap (Algebra.ofId ℚ ℝ) g * p.1).1.val 0 1 ∈ U} := by
      ext ⟨b, f⟩
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨g, hg, rfl⟩ := (mk_eq_mk_upper_iff hB hH b f x).1 h.symm
        exact ⟨g, hg, hx⟩
      · rintro ⟨g, hg, hx⟩
        exact ⟨_, hx, ((mk_eq_mk_upper_iff hB hH b f _).2 ⟨g, hg, rfl⟩).symm⟩
    have hq : Topology.IsQuotientMap (X := B.points ℝ × B.points 𝔸ᶠ[ℤ, ℚ])
        (Y := B.AdelicQuotient H K) (DoubleCoset.mk _ _) := isQuotientMap_quotient_mk'
    refine hq.isOpen_preimage.1 (Eq.subst (motive := IsOpen) e.symm (isOpen_iUnion fun g => ?_))
    have h1 : Continuous fun p : B.points ℝ × B.points 𝔸ᶠ[ℤ, ℚ] =>
        B.pointsMap (Algebra.ofId ℚ _) g * p.2 := by fun_prop
    have h2 : Continuous fun p : B.points ℝ × B.points 𝔸ᶠ[ℤ, ℚ] =>
        (B.pointsMap (Algebra.ofId ℚ ℝ) g * p.1).1.val 0 0 *
          (B.pointsMap (Algebra.ofId ℚ ℝ) g * p.1).1.val 0 1 := by fun_prop
    exact ((isOpen_integral hK).preimage h1).inter (hU.preimage h2)

include hB hH hK in
/-- **A circle.** The quotient of the upper triangular matrices of determinant one by the rational
points, the integral points and the real diagonal matrices is a circle. -/
theorem nonempty_homeomorph_circle : Nonempty (UnitAddCircle ≃ₜ B.AdelicQuotient H K) := by
  have h1 := (isOpenQuotientMap_mk_upper hB hK hH).isQuotientMap
  have h2 : Topology.IsQuotientMap ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.isQuotientMap_mk _
  let f : C(ℝ, B.AdelicQuotient H K) := ⟨_, h1.continuous⟩
  let g : C(ℝ, UnitAddCircle) := ⟨_, h2.continuous⟩
  have h : Setoid.ker g = Setoid.ker f := Setoid.ext fun x y => by
    refine Iff.trans ?_ (mk_upper_eq_iff hB hK hH x y).symm
    refine QuotientAddGroup.eq.trans ?_
    exact AddSubgroup.mem_zmultiples_iff.trans (exists_congr fun n => by
      rw [zsmul_eq_mul, mul_one, eq_neg_add_iff_add_eq, eq_comm])
  exact ⟨(Topology.IsQuotientMap.homeomorph (f := g) h2).symm.trans
    (h ▸ Topology.IsQuotientMap.homeomorph (f := f) h1)⟩

include hB hK in
/-- When the diagonal entries of the real subgroup are only signs, then the quotient is not even
compact: it has one dimension more. -/
theorem not_compactSpace {H : Subgroup (B.points ℝ)} (hH : ∀ g ∈ H, |g.1.val 0 0| = 1) :
    ¬ CompactSpace (B.AdelicQuotient H K) := by
  intro hc
  let V (n : ℕ) : Set (B.points ℝ × B.points 𝔸ᶠ[ℤ, ℚ]) := ⋃ g : B.points ℚ,
    {p | B.pointsMap (Algebra.ofId ℚ _) g * p.2 ∈ K ∧
      |(B.pointsMap (Algebra.ofId ℚ ℝ) g * p.1).1.val 0 0| < n}
  have hV (n : ℕ) : IsOpen (V n) := isOpen_iUnion fun g => by
    have h1 : Continuous fun p : B.points ℝ × B.points 𝔸ᶠ[ℤ, ℚ] =>
        B.pointsMap (Algebra.ofId ℚ _) g * p.2 := by fun_prop
    have h2 : Continuous fun p : B.points ℝ × B.points 𝔸ᶠ[ℤ, ℚ] =>
        |(B.pointsMap (Algebra.ofId ℚ ℝ) g * p.1).1.val 0 0| := by fun_prop
    exact ((isOpen_integral hK).preimage h1).inter (isOpen_Iio.preimage h2)
  let π : B.points ℝ × B.points 𝔸ᶠ[ℤ, ℚ] → B.AdelicQuotient H K := DoubleCoset.mk _ _
  have hπ (n : ℕ) : π ⁻¹' (π '' V n) = V n := by
    refine (Set.subset_preimage_image _ _).antisymm' ?_
    rintro p ⟨q, hq, e⟩
    obtain ⟨_, ⟨d, rfl⟩, ⟨h, k⟩, hk, rfl⟩ := (DoubleCoset.eq _ _ _ _).1 e
    obtain ⟨g, hg, hn⟩ := Set.mem_iUnion.1 hq
    refine Set.mem_iUnion.2 ⟨g * d⁻¹, ?_, ?_⟩
    · change B.pointsMap _ (g * d⁻¹) * (B.pointsMap (Algebra.ofId ℚ _) d * q.2 * k) ∈ K
      rw [map_mul, map_inv]
      simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem hg (Subgroup.mem_prod.1 hk).2
    · change |(B.pointsMap _ (g * d⁻¹) *
        (B.pointsMap (Algebra.ofId ℚ ℝ) d * q.1 * h)).1.val 0 0| < (n : ℝ)
      rw [map_mul, map_inv, mul_assoc, mul_assoc, inv_mul_cancel_left, ← mul_assoc,
        Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ((hB _ _).1 h.2).1,
        mul_zero, add_zero, abs_mul, hH h (Subgroup.mem_prod.1 hk).1, mul_one]
      exact hn
  have hq : Topology.IsQuotientMap π := isQuotientMap_quotient_mk'
  have hcov : Set.univ ⊆ ⋃ n, π '' V n := fun z _ => by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep z
    obtain ⟨g, hg⟩ := exists_mul_mem_integral hB hK p.2
    obtain ⟨n, hn⟩ := exists_nat_gt |(B.pointsMap (Algebra.ofId ℚ ℝ) g * p.1).1.val 0 0|
    exact Set.mem_iUnion.2 ⟨n, p, Set.mem_iUnion.2 ⟨g, hg, hn⟩, rfl⟩
  have hmono : Monotone fun n => π '' V n := fun m n hmn => Set.image_mono
    (Set.iUnion_mono fun g p hp => ⟨hp.1, hp.2.trans_le (Nat.cast_le.2 hmn)⟩)
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover _
    (fun n => hq.isOpen_preimage.1 ((hπ n).symm ▸ hV n)) hcov hmono.directed_le
  have h1 : (upper hB (Units.mk0 (n + 1 : ℝ) n.cast_add_one_ne_zero) 0, 1) ∈ V n :=
    (hπ n).subset (hn (Set.mem_univ _))
  obtain ⟨g, hg, h2⟩ := Set.mem_iUnion.1 h1
  rw [mul_one] at hg
  obtain ⟨a, ha⟩ := exists_int_of_mem hK hg 0 0
  have ha0 : a ≠ 0 := by
    rintro rfl
    simpa [ha] using ((hB _ _).1 g.2).2
  have h3 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha0
  have h4 : |((algebraMap ℚ ℝ).mapMatrix g.1.val * (upper hB (Units.mk0 (n + 1 : ℝ)
      n.cast_add_one_ne_zero) 0).1.val : Matrix (Fin 2) (Fin 2) ℝ) 0 0| < (n : ℝ) := h2
  have h5 : |(a : ℝ)| * (n + 1) < n := by
    simpa [Matrix.mul_apply, upper, ha, abs_mul, abs_of_pos (n.cast_add_one_pos (α := ℝ))] using h4
  nlinarith [n.cast_nonneg (α := ℝ)]

end Borel

end ComplementaryLemmas.SplitCentre

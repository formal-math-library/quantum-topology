import Canon.Lemmas.DerivedGeometry.IndCoherent.AffineSmoothCoefficients

/-!
# The base change to `H₀` of a perfect resolution

For a retract of a finite semifree module the base change to `H₀` splits in large degrees.  Over
a discrete algebra it is exact where the homology vanishes.  Over a bounded algebra, if the
module has homology in degree zero alone, not killed outside the prime `p`, then `p` annihilates
exactly no class of the algebra of positive top degree: in the highest degree `N` where the base
change does not split at `p`, such a class would give homology in degree `N + s`.

## Main results

* `DerivedGeometry.SemifreeModule.IsRetractOfFinite.exists_homotopy_classD`: the splitting.
* `DerivedGeometry.SemifreeModule.exists_classD_eq`: exactness over a discrete algebra.
* `DerivedGeometry.SemifreeModule.false_of_isRetractOfFinite`: the top homology has no such class.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.SemifreeModule

open CommDGAlgCat

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
  {hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0} {F : SemifreeModule R.obj}

/-- The base change of a graded map is linear over `H₀`. -/
theorem classMap_gradedHom {P : SemifreeModule R.obj} {m : ℤ}
    {f : P.toDGModule.carrier →+ F.toDGModule.carrier}
    (hf : f ∈ DGModule.gradedHom P.toDGModule F.toDGModule m) (y : P.basis →₀ R.obj.carrier) :
    F.classMap hR (f y) = Finsupp.linearCombination R.zeroHomology
      (fun j => F.classMap hR (f (Finsupp.single j 1 : P.basis →₀ R.obj.carrier)))
      (P.classMap hR y) := by
  let f' : (P.basis →₀ R.obj.carrier) →+ (F.basis →₀ R.obj.carrier) := f
  change F.classMap hR (f' y) = _
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single j c =>
    rw [classMap_single, Finsupp.linearCombination_single]
    induction c using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add a b ha hb => simp only [Finsupp.single_add, map_add, ha, hb, add_smul]
    | @homogeneous e a =>
      have h : f' (Finsupp.single j a.1) =
          ((m * e).negOnePow : ℤ) • (a.1 • f' (Finsupp.single j 1)) := by
        rw [← Finsupp.smul_single_one j a.1]
        exact hf.2 a.2 _
      rw [h, map_zsmul, classMap_smul]
      rcases eq_or_ne e 0 with rfl | he
      · simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
        rfl
      · rw [coeffClass_of_ne hR he a.2, zero_smul, zero_smul, smul_zero]

/-- In degrees above the generators of a finite module the base change of a retract of it
splits. -/
theorem IsRetractOfFinite.exists_homotopy_classD (hF : F.IsRetractOfFinite) :
    ∃ D : ℤ, ∃ H : (F.basis →₀ R.zeroHomology) →ₗ[R.zeroHomology] F.basis →₀ R.zeroHomology,
      (∀ q, ∀ x ∈ F.classPiece q, H x ∈ F.classPiece (q + 1)) ∧
      ∀ q, D < q → ∀ x ∈ F.classPiece q, x = F.classD hR (H x) + H (F.classD hR x) := by
  obtain ⟨P, hP, i, hi, r, hr, h, hh, hhD⟩ := hF
  rw [zero_add] at hh hhD
  obtain ⟨D, hD⟩ := (Set.finite_range P.degree).bddAbove
  let h' : (F.basis →₀ R.obj.carrier) →+ (F.basis →₀ R.obj.carrier) := h
  let H := Finsupp.linearCombination R.zeroHomology
    (fun l => F.classMap hR (h' (Finsupp.single l 1)))
  have hH : ∀ y : F.basis →₀ R.obj.carrier, F.classMap hR (h' y) = H (F.classMap hR y) :=
    fun y => classMap_gradedHom hh y
  have hgen : ∀ l, (Finsupp.single l (1 : R.obj.carrier)) ∈ F.degSubgroup (F.degree l) := fun l =>
    F.single_mem (SetLike.one_mem_graded _) (zero_add _)
  refine ⟨D, H, fun q x hx => ?_, fun q hq => ?_⟩
  · change Finsupp.linearCombination R.zeroHomology _ x ∈ _
    rw [Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ ?_
    refine classMap_mem hR F ?_
    have hl' : F.degree l = q := (Finsupp.mem_supported _ _).1 hx hl
    rw [← hl']
    exact hh.1 (hgen l)
  · suffices hle : F.classPiece q ≤
        LinearMap.ker (LinearMap.id - (F.classD hR ∘ₗ H + H ∘ₗ F.classD hR)) from
      fun x hx => sub_eq_zero.1 (hle hx)
    refine (Finsupp.supported_eq_span_single _ _).le.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨l, hl, rfl⟩
    change Finsupp.single l (1 : R.zeroHomology) - (F.classD hR (H _) + H (F.classD hR _)) = 0
    let g : F.basis →₀ R.obj.carrier := Finsupp.single l 1
    have hg : F.classMap hR g = Finsupp.single l (1 : R.zeroHomology) := by
      rw [classMap_single, map_one]
    let i' : (F.basis →₀ R.obj.carrier) →+ (P.basis →₀ R.obj.carrier) := i
    let r' : (P.basis →₀ R.obj.carrier) →+ (F.basis →₀ R.obj.carrier) := r
    have hz : P.classMap hR (i' g) = 0 := by
      have hmem : P.classMap hR (i' g) ∈ P.classPiece q := classMap_mem hR P (by
        have := hi.1.1 (x := g) (hgen l)
        rwa [show F.degree l = q from hl, add_zero] at this)
      refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun j hj => ?_)
      have hj' : P.degree j = q := (Finsupp.mem_supported _ _).1 hmem hj
      have := hD ⟨j, rfl⟩
      omega
    have e : F.classMap hR
          (extendD R.obj F.differential (h' g) + h' (extendD R.obj F.differential g)) =
        F.classMap hR g - F.classMap hR (r' (i' g)) := by
      have e' : extendD R.obj F.differential (h' g) -
          ((1 : ℤ).negOnePow : ℤ) • h' (extendD R.obj F.differential g) = g - r' (i' g) :=
        DFunLike.congr_fun hhD g
      rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
        sub_neg_eq_add] at e'
      rw [e', map_sub]
    have hr' : F.classMap hR (r' (i' g)) = _ := classMap_gradedHom (P := P) hr.1 (i' g)
    rw [hr', hz, map_zero, sub_zero, map_add, classMap_d, hH, hH, classMap_d, hg] at e
    exact sub_eq_zero.2 e.symm

/-- Where the base change is exact at a prime it splits. -/
theorem isSplitAt_of_exact {q : ℤ} {p : Ideal R.zeroHomology} [p.IsPrime]
    (hfin : ∀ q, {i | F.degree i = q}.Finite)
    (hexact : ∀ x ∈ F.classPiece q, (∀ i, F.classD hR x i ∈ p) →
      ∃ c ∉ p, ∃ u ∈ F.classPiece (q + 1), ∀ i, (c • x - F.classD hR u) i ∈ p) :
    F.IsSplitAt hR p q :=
  Finsupp.exists_split_of_exact_at_prime (F.classD hR) (F.classD_classD hR) p (hfin q)
    (hfin (q - 1)) (fun x hx => by simpa using F.classD_mem hR hx)
    (fun x hx => F.classD_mem hR hx) hexact

/-- Where the homology of the module vanishes, the base change to `H₀` of a discrete algebra is
exact. -/
theorem exists_classD_eq {q a : ℤ} (ha : ∀ i, a ≤ F.degree i)
    (hdisc : ∀ t : ℤ, 1 ≤ t → (DGModule.self R.obj).HomologyVanishes t)
    (hq : F.toDGModule.HomologyVanishes q) {v : F.basis →₀ R.zeroHomology}
    (hv : v ∈ F.classPiece q) (hdv : F.classD hR v = 0) :
    ∃ u ∈ F.classPiece (q + 1), F.classD hR u = v := by
  obtain ⟨x, hx, hx₀, hxv⟩ := exists_classMap_eq hR F hv
  have hb : ∀ l, q - 1 - F.degree l = 0 →
      extendD R.obj F.differential x l ∈ (DGModule.self R.obj).boundaries 0 := fun l hl => by
    have hmem : extendD R.obj F.differential x l ∈ R.obj.deg 0 := hl ▸ F.extendD_mem hx l
    have h0 : coeffClass hR (extendD R.obj F.differential x l) = 0 := by
      rw [← classMap_apply, classMap_d, hxv, hdv, Finsupp.zero_apply]
    rw [coeffClass_of_mem_zero hR hmem] at h0
    obtain ⟨c, hc, e⟩ := Ideal.Quotient.eq_zero_iff_mem.1 h0
    exact ⟨c, show c ∈ R.obj.deg (0 + 1) by simpa using hc, e⟩
  obtain ⟨w, hw, hw₀, hw₁⟩ := F.exists_sub_d_apply_eq_zero hR (t := 0) (n := q - 1)
    (x := extendD R.obj F.differential x)
    (fun i hi => F.apply_eq_zero_of_lt_zero hR (F.extendD_mem hx) hi) hb
  rw [sub_add_cancel] at hw hw₀
  obtain ⟨w', hw', hw'₀, hcyc⟩ := F.exists_sub_mem_cycles hR (t₀ := 1) (x := x - w) (n := q)
    hdisc ha (sub_mem hx hw) fun l hl => by
      rw [map_sub]
      exact hw₁ l (by omega)
  have hxw : x - w - w' ∈ F.degSubgroup q := sub_mem (sub_mem hx hw) hw'
  obtain ⟨y, hy, hdy⟩ := hq (show (x - w - w' : F.basis →₀ R.obj.carrier) ∈
    F.toDGModule.cycles q from ⟨hxw, hcyc⟩)
  let y' : F.basis →₀ R.obj.carrier := y
  refine ⟨F.classMap hR y', classMap_mem hR F hy, ?_⟩
  rw [← classMap_d, show extendD R.obj F.differential y' = x - w - w' from hdy, map_sub, map_sub,
    hxv]
  have hzero : ∀ z : F.basis →₀ R.obj.carrier, z ∈ F.degSubgroup q →
      (∀ i, q - F.degree i = 0 → z i = 0) → F.classMap hR z = 0 := fun z hz h =>
    Finsupp.ext fun i => by
      rcases eq_or_ne (q - F.degree i) 0 with e | e
      · rw [classMap_apply, h i e, map_zero, Finsupp.zero_apply]
      · exact coeffClass_of_ne hR e (hz i)
  rw [hzero w hw fun i hi => hw₀ i (by omega), hzero w' hw' fun i hi => hw'₀ i (by omega),
    sub_zero, sub_zero]

/-- **The top homology has no class with annihilator `p`.** -/
theorem false_of_isRetractOfFinite {p : Ideal R.zeroHomology} [p.IsPrime]
    (hF : F.IsRetractOfFinite) (hfin : ∀ q, {i | F.degree i = q}.Finite)
    (ha : ∀ i, 0 ≤ F.degree i) (hvan : ∀ q, 0 < q → F.toDGModule.HomologyVanishes q)
    {x₀ : F.basis →₀ R.obj.carrier} (hx₀ : x₀ ∈ F.toDGModule.cycles 0)
    (hp : ∀ a ∈ R.obj.deg 0, coeffClass hR a ∉ p → a • x₀ ∉ F.toDGModule.boundaries 0)
    {s : ℕ} (hs : 0 < s) (hH : ∀ t : ℤ, s < t → (DGModule.self R.obj).HomologyVanishes t)
    (σ : (DGModule.self R.obj).homology s) (hσ : ∀ r : R.zeroHomology, r • σ = 0 ↔ r ∈ p) :
    False := by
  classical
  -- the base change does not split in degree zero
  have h0 : ¬ F.IsSplitAt hR p 0 := fun h => by
    obtain ⟨a, ha', hap, y, hy, hlow⟩ := F.exists_smul_sub_d_apply_eq_zero hR (n := 0) 1
      (fun t ht => by
        obtain rfl : t = 0 := by omega
        simpa using h) hx₀.1 fun l _ => by
        rw [show extendD R.obj F.differential x₀ = 0 from hx₀.2, Finsupp.zero_apply]
    refine hp a ha' hap ⟨y, hy, Finsupp.ext fun i => ?_⟩
    exact (sub_eq_zero.1 (hlow i (by have := ha i; push_cast; omega))).symm
  -- and splits in large degrees
  obtain ⟨D, H, hH₁, hH₂⟩ := hF.exists_homotopy_classD (hR := hR)
  have hlarge : ∀ q, D < q → F.IsSplitAt hR p q := fun q hq =>
    ⟨1, (Ideal.ne_top_iff_one p).1 ‹p.IsPrime›.ne_top, H, H, hH₁ q,
      fun x hx => by simpa using hH₁ _ x hx, fun x hx => by rw [one_smul]; exact hH₂ q hq x hx⟩
  obtain ⟨N, hN, hNmax⟩ : ∃ N : ℕ, ¬ F.IsSplitAt hR p N ∧
      ∀ q : ℤ, (N : ℤ) < q → F.IsSplitAt hR p q := by
    refine ⟨Nat.findGreatest (fun n : ℕ => ¬ F.IsSplitAt hR p n) D.toNat,
      Nat.findGreatest_spec (P := fun n : ℕ => ¬ F.IsSplitAt hR p n) (Nat.zero_le _)
        (by simpa using h0), fun q hq => ?_⟩
    by_contra hq'
    have hqD : q ≤ D := not_lt.1 fun h => hq' (hlarge q h)
    have hle := Nat.le_findGreatest (P := fun n : ℕ => ¬ F.IsSplitAt hR p n) (m := q.toNat)
      (n := D.toNat) (by omega) (by rwa [Int.toNat_of_nonneg (by omega)])
    omega
  -- a vector that shows this
  obtain ⟨v, hv, hdv, hvp⟩ : ∃ v ∈ F.classPiece N, (∀ i, F.classD hR v i ∈ p) ∧
      ∀ c ∉ p, ∀ u ∈ F.classPiece ((N : ℤ) + 1), ¬ ∀ i, (c • v - F.classD hR u) i ∈ p := by
    by_contra hno
    push Not at hno
    exact hN (isSplitAt_of_exact hfin hno)
  obtain ⟨xv, hxv, hxv₀, hxvv⟩ := exists_classMap_eq hR F hv
  obtain ⟨σ₀, rfl⟩ := QuotientAddGroup.mk_surjective σ
  let s₀ : R.obj.carrier := σ₀.1
  let x : F.basis →₀ R.obj.carrier := xv.mapRange (· * s₀) (zero_mul _)
  have hxv0 : ∀ i, F.degree i = (N : ℤ) → xv i ∈ R.obj.deg 0 := fun i hi => by
    have := hxv i
    rwa [hi, sub_self] at this
  have hxi : ∀ i, F.degree i ≠ (N : ℤ) → x i = 0 := fun i hi => by
    have : xv i = 0 := by_contra fun h => hi (hxv₀ i h)
    change xv i * s₀ = 0
    rw [this, zero_mul]
  have hxc : ∀ i, x i ∈ (DGModule.self R.obj).cycles s := fun i => by
    by_cases hi : F.degree i = (N : ℤ)
    · exact mul_mem_cycles hR (hxv0 i hi) σ₀.2
    · rw [hxi i hi]
      exact zero_mem _
  have hxd : ∀ i, R.obj.d (x i) = 0 := fun i => (hxc i).2
  have hx : x ∈ F.degSubgroup (N + s) := fun i => by
    by_cases hi : F.degree i = (N : ℤ)
    · rw [show (N : ℤ) + s - F.degree i = s by omega]
      exact (hxc i).1
    · rw [hxi i hi]
      exact zero_mem _
  have hxlow : ∀ i, (N : ℤ) + s - F.degree i < s → x i = 0 := fun i hi => hxi i (by omega)
  let φ : R.zeroHomology →ₗ[R.zeroHomology] (DGModule.self R.obj).homology s :=
    LinearMap.toSpanSingleton _ _ (QuotientAddGroup.mk σ₀)
  have hvec : F.classVector s x = v.mapRange φ (map_zero φ) := Finsupp.ext fun i => by
    rw [Finsupp.mapRange_apply, ← hxvv, classMap_apply]
    change cycleClass (s : ℤ) (x i) = _
    by_cases hi : F.degree i = (N : ℤ)
    · rw [cycleClass_of_mem (hxc i), coeffClass_of_mem_zero hR (hxv0 i hi)]
      rfl
    · rw [hxi i hi, cycleClass_zero, show xv i = 0 from by_contra fun h => hi (hxv₀ i h),
        map_zero, map_zero]
  -- its correction to a cycle
  obtain ⟨w, hw, hw₀, hw₁⟩ := F.exists_sub_d_apply_eq_zero hR (t := s) (n := (N : ℤ) + s - 1)
    (x := extendD R.obj F.differential x) (fun l hl => by
      rw [F.extendD_apply_of_lt hR hxlow hl, hxd]) fun l hl => by
      obtain ⟨hy, he⟩ := F.classVector_extendD hR hx hxlow (fun i _ => hxd i) hl
      rw [hvec, Finsupp.scalarExtend_mapRange] at he
      replace he := he.trans ((congrArg (((s : ℤ).negOnePow : ℤ) • ·)
        (show (F.classD hR v).mapRange φ (map_zero φ) l = 0 from (hσ _).2 (hdv l))).trans
          (smul_zero _))
      have he' := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 he)
      simp only [hxd, sub_zero] at he'
      exact he'
  rw [sub_add_cancel] at hw hw₀
  obtain ⟨w', hw', hw'₀, hcyc⟩ := F.exists_sub_mem_cycles hR (t₀ := (s : ℤ) + 1) (x := x - w)
    (n := (N : ℤ) + s) (fun t ht => hH t (by omega)) ha (sub_mem hx hw) fun l hl => by
      rw [map_sub]
      exact hw₁ l (by omega)
  -- which is a boundary, whose lowering contradicts the choice of the vector
  have hxw : x - w - w' ∈ F.degSubgroup ((N : ℤ) + s) := sub_mem (sub_mem hx hw) hw'
  obtain ⟨(y : F.basis →₀ R.obj.carrier), hy, hdy⟩ := hvan ((N : ℤ) + s) (by omega)
    (show (x - w - w' : F.basis →₀ R.obj.carrier) ∈ F.toDGModule.cycles _ from ⟨hxw, hcyc⟩)
  have hdy' : extendD R.obj F.differential y = x - w - w' := hdy
  have hx' : ∀ i, (N : ℤ) + s - F.degree i ≤ s → (x - w - w') i = x i := fun i hi => by
    rw [Finsupp.sub_apply, Finsupp.sub_apply, hw₀ i (by omega), hw'₀ i (by omega), sub_zero,
      sub_zero]
  obtain ⟨a, ha', hap, z, hz, hlow⟩ := F.exists_smul_sub_d_apply_eq_zero hR (p := p) s
    (fun t ht => hNmax _ (by omega)) (n := (N : ℤ) + s + 1) hy fun l hl => by
      rw [hdy', hx' l (by omega), hxlow l (by omega)]
  let y' : F.basis →₀ R.obj.carrier := a • y - extendD R.obj F.differential z
  have hy' : y' ∈ F.degSubgroup ((N : ℤ) + s + 1) := sub_mem
    (by have := F.toDGModule.smul_mem ha' hy; rwa [zero_add] at this)
    (by simpa using F.extendD_mem hz)
  have hdy'' : extendD R.obj F.differential y' = a • (x - w - w') := by
    rw [map_sub, F.extendD_extendD, sub_zero, extendD_smul, d_eq_zero_of_mem_zero hR ha',
      zero_smul, zero_add, Twist.twist_apply ha', hdy']
    simp
  have hycyc : ∀ i, F.degree i = (N : ℤ) + s + 1 - s → R.obj.d (y' i) = 0 := fun i hi => by
    rw [← F.extendD_apply_of_lt hR hlow (by omega), hdy'', Finsupp.smul_apply,
      hx' i (by omega), hxlow i (by omega), smul_zero]
  let Z := ((s : ℤ).negOnePow : ℤ) • F.classVector s y'
  have hZ : Z ∈ Finsupp.supported _ R.zeroHomology {i | F.degree i = (N : ℤ) + 1} :=
    zsmul_mem (by
      have := F.classVector_mem (t := (s : ℤ)) hy'
      rwa [show (N : ℤ) + s + 1 - s = N + 1 by ring] at this) _
  let ab : R.zeroHomology := coeffClass hR a
  have hdZ : Finsupp.scalarExtend (F.classD hR) Z = (ab • v).mapRange φ (map_zero φ) :=
    Finsupp.ext fun l => by
    by_cases hl : F.degree l = (N : ℤ)
    · obtain ⟨hmem, he⟩ := F.classVector_extendD hR hy' hlow hycyc (l := l) (t := (s : ℤ))
        (by omega)
      have hal : a * x l ∈ (DGModule.self R.obj).cycles s := mul_mem_cycles hR ha' (hxc l)
      rw [map_zsmul, Finsupp.smul_apply, ← he, Finsupp.mapRange_apply, Finsupp.smul_apply,
        map_smul]
      have hv' : φ (v l) = cycleClass (s : ℤ) (x l) := (DFunLike.congr_fun hvec l).symm
      rw [hv', cycleClass_of_mem (hxc l)]
      change _ = coeffClass hR a • _
      rw [coeffClass_of_mem_zero hR ha']
      refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
      change extendD R.obj F.differential y' l - R.obj.d (y' l) - a * x l ∈ _
      rw [hdy'', Finsupp.smul_apply, hx' l (by omega), smul_eq_mul, sub_sub_cancel_left]
      refine neg_mem ⟨y' l, ?_, rfl⟩
      have := hy' l
      rwa [show (N : ℤ) + s + 1 - F.degree l = s + 1 by omega] at this
    · have h1 : Finsupp.scalarExtend (F.classD hR) Z l = 0 :=
        Finsupp.notMem_support_iff.1 fun hm => hl ((Finsupp.mem_supported _ _).1
          (Finsupp.scalarExtend_mem_supported (T' := {i | F.degree i = (N : ℤ)})
            (fun u hu => by simpa using F.classD_mem hR hu) hZ) hm)
      rw [h1, Finsupp.mapRange_apply, Finsupp.smul_apply,
        show v l = 0 from Finsupp.notMem_support_iff.1 fun hm =>
          hl ((Finsupp.mem_supported _ _).1 hv hm), smul_zero, map_zero]
  obtain ⟨c, hc, G, K, -, hK, hsplit⟩ := hNmax ((N : ℤ) + 1) (by omega)
  have key := congrArg (Finsupp.scalarExtend (F.classD hR))
    (Finsupp.scalarExtend_identity hsplit hZ)
  rw [map_smul, map_add, Finsupp.scalarExtend_scalarExtend_eq_zero (F.classD_classD hR), zero_add,
    hdZ, Finsupp.scalarExtend_mapRange, Finsupp.scalarExtend_mapRange,
    ← Finsupp.mapRange.linearMap_apply, ← Finsupp.mapRange.linearMap_apply, ← map_smul] at key
  refine hvp (c * ab) (‹p.IsPrime›.mul_notMem hc hap) (K (ab • v))
    (hK _ (by simpa using Submodule.smul_mem _ ab hv)) fun i => (hσ _).1 ?_
  have := DFunLike.congr_fun (sub_eq_zero.2 key) i
  rw [← map_sub, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] at this
  rw [mul_smul]
  exact this

end DerivedGeometry.SemifreeModule

/-
The top of the minus complex over any domain.
-/
import Canon.Lemmas.HeegaardFloer.TowerDuality

/-!
# The top of `HF⁻` is two below the bottom of the tower of `HF⁺`

For finitely many generators with counts that lower the degree `M x + 2 i` of `[x, i]` by one, the
map `ι` from the minus to the infinity homology is not zero in degree `k` exactly if a folded class
is supported in the generators of the parity of `k` and of degree at least `k + 2`.  A class of the
image of `π` in degree `k` that no scalar kills is a folded class no multiple of which is such a one
up to a boundary.  When `HF^∞` is one tower over a domain all folded classes are commensurable and
live in one parity, so the greatest degree of the first kind is two below the least of the second.

## Main definition

* `FloerAnalysis.MinusTop.IsTop`: the greatest degree in which `ι` is not zero.

## Main results

* `FloerAnalysis.MinusTop.isLevelTowerBottom_iff_forall`: the bottom from the folded complex.
* `FloerAnalysis.MinusTop.isTop_iff`: the greatest degree is two below the bottom.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.PolynomialHomology
open FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower

noncomputable section

namespace FloerAnalysis.MinusTop

variable {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R} {M : G → ℤ}

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (R G : Type*) [CommRing R] (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {L L' : Set ℤ} (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · rw [Finsupp.single_apply, if_neg]
          intro h'
          have : (i : ℤ) = (k : ℤ) - e := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          exact he (by omega)
        · rfl
      refine Eq.trans ?_ hL.symm
      split_ifs with hi
      · rw [Finsupp.smul_single, Finsupp.single_apply, if_neg]
        intro h'
        exact he (congrArg (fun p : G × L' => (p.2 : ℤ)) h')
      · simp

/-- The inclusion of the minus complex, of the pairs `[x, i]` with `i < 0`, in the infinity
complex. -/
abbrev inclusion (R G : Type*) [CommRing R] :
    (G × Flavour.minus.levels →₀ R) →ₗ[R] G × Flavour.infinity.levels →₀ R :=
  levelShift R G 0 Flavour.minus.levels Flavour.infinity.levels

/-- The number `q` is the greatest degree in which `ι : HF⁻ → HF^∞` is not zero: that of a
homogeneous cycle of the minus complex which is no boundary in the infinity complex. -/
def IsTop (c : G → G → ℤ → R) (M : G → ℤ) (a q : ℚ) : Prop :=
  IsGreatest {q : ℚ | ∃ k : ℤ,
    (∃ v ∈ Finsupp.supported R R {p | levelDegree M p = k},
      levelDifferential c Flavour.minus.levels v = 0 ∧
        inclusion R G v ∉ LinearMap.range (levelDifferential c Flavour.infinity.levels)) ∧
      q = k + a} q

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

variable [Finite G]

/-- A coordinate of the differential of a generator. -/
private theorem levelDifferential_single_apply (H : IsGradedBy c M) (L : Set ℤ) (x y : G)
    (i j : L) (r : R) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, j) = r * c x y ((i : ℤ) - j) := by
  classical
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => finite_of_finite H.finite L x y i))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  have e : (∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2))) (y, j) =
      ∑ᶠ p : G × L, (Finsupp.single p (c x p.1 ((i : ℤ) - p.2))) (y, j) :=
    (Finsupp.applyAddHom (y, j)).map_finsum hs
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  refine e.trans ?_
  rw [finsum_eq_single _ (y, j)]
  · simp
  · intro p hp
    simp [Finsupp.single_apply, hp]

/-- The inclusion of the minus complex is a chain map. -/
private theorem inclusion_levelDifferential (H : IsGradedBy c M)
    (v : G × Flavour.minus.levels →₀ R) :
    inclusion R G (levelDifferential c Flavour.minus.levels v) =
      levelDifferential c Flavour.infinity.levels (inclusion R G v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    have hi : (i : ℤ) < 0 := i.2
    have hs : inclusion R G (Finsupp.single (x, i) r) =
        Finsupp.single (x, (⟨(i : ℤ), trivial⟩ : Flavour.infinity.levels)) r := by
      have h0 : (i : ℤ) + 0 ∈ Flavour.infinity.levels := trivial
      have e₁ : (⟨(i : ℤ) + 0, h0⟩ : Flavour.infinity.levels) = ⟨(i : ℤ), trivial⟩ :=
        Subtype.ext (add_zero (i : ℤ))
      simp only [inclusion, levelShift, Finsupp.linearCombination_single]
      rw [dif_pos h0, e₁, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs]
    refine Finsupp.ext fun ⟨y, j⟩ => ?_
    rw [levelShift_apply]
    split_ifs with hj
    · simp only [levelDifferential_single_apply H, sub_zero]
    · have hj' : ¬ (j : ℤ) - 0 < 0 := hj
      have h0 : c x y ((i : ℤ) - j) = 0 := by
        apply H.eq_zero_of_neg
        omega
      exact ((levelDifferential_single_apply H _ x y _ j r).trans
        ((congrArg (r * ·) h0).trans (mul_zero r))).symm

/-- A homogeneous combination whose folding is a boundary is a boundary. -/
theorem mem_range_of_fold (H : IsGradedBy c M) {k : ℤ} {v : G × Flavour.infinity.levels →₀ R}
    (hs : v ∈ Finsupp.supported R R {p | levelDegree M p = k})
    (h : Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G) v ∈
      LinearMap.range (foldedDifferential c)) :
    v ∈ LinearMap.range (levelDifferential c Flavour.infinity.levels) := by
  classical
  obtain ⟨z, hz⟩ := h
  set z' := z.filter fun x => (2 : ℤ) ∣ k + 1 - M x with hz'
  have hz's : z' ∈ Finsupp.supported R R {x | 2 ∣ k + 1 - M x} :=
    (Finsupp.mem_supported' R _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
  have hd := differential_mem H (lift_mem (M := M) hz's)
  rw [add_sub_cancel_right] at hd
  refine ⟨liftDegree M (k + 1) z', eq_of_fold_eq hd hs ?_⟩
  rw [mapDomain_fst_levelDifferential H, fold_lift, hz', folded_filter H, hz, add_sub_cancel_right]
  exact (Finsupp.filter_eq_self_iff _ _).2 fun x hx => fold_mem hs (Finsupp.mem_support_iff.2 hx)

/-- In degree `k` the map `ι` is not zero exactly if a folded class is supported in the generators
of the parity of `k` and of degree at least `k + 2`. -/
theorem exists_minus_cycle_iff (H : IsGradedBy c M) (k : ℤ) :
    (∃ v ∈ Finsupp.supported R R {p | levelDegree M p = k},
      levelDifferential c Flavour.minus.levels v = 0 ∧
        inclusion R G v ∉ LinearMap.range (levelDifferential c Flavour.infinity.levels)) ↔
      ∃ w ∈ Finsupp.supported R R {x | 2 ∣ k - M x ∧ k + 2 ≤ M x},
        foldedDifferential c w = 0 ∧ w ∉ LinearMap.range (foldedDifferential c) := by
  classical
  have hj : ∀ v, inclusion R G (levelDifferential c _ v) =
      levelDifferential c _ (inclusion R G v) := fun v => inclusion_levelDifferential H v
  constructor
  · rintro ⟨v, hs, hv, hne⟩
    have hjs : ∀ p ∈ (inclusion R G v).support, levelDegree M p = k ∧ (p.2 : ℤ) < 0 := by
      rintro ⟨x, i⟩ hp
      rw [Finsupp.mem_support_iff, levelShift_apply] at hp
      split_ifs at hp with hi
      · have := hs (Finsupp.mem_support_iff.2 hp)
        have hi' : (i : ℤ) - 0 < 0 := hi
        simp only [Set.mem_ofPred_eq, levelDegree] at this ⊢
        omega
      · exact absurd rfl hp
    have hdeg : inclusion R G v ∈ Finsupp.supported R R {p | levelDegree M p = k} :=
      fun p hp => (hjs p hp).1
    refine ⟨Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G) (inclusion R G v),
      fun x hx => ?_, ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
      obtain ⟨e, hi⟩ := hjs p hp
      simp only [levelDegree] at e
      exact ⟨⟨p.2, by omega⟩, by omega⟩
    · rw [← mapDomain_fst_levelDifferential H, ← hj, hv, map_zero, map_zero]
    · exact fun h => hne (mem_range_of_fold H hdeg h)
  · rintro ⟨w, hw, hwd, hwn⟩
    have hpar : w ∈ Finsupp.supported R R {x | 2 ∣ k - M x} := fun x hx => (hw hx).1
    set v := levelShift R G 0 Flavour.infinity.levels Flavour.minus.levels
      (liftDegree M k w) with hv_def
    have hjv : inclusion R G v = liftDegree M k w := by
      refine Finsupp.ext fun ⟨x, i⟩ => ?_
      rw [levelShift_apply]
      split_ifs with hi
      · rw [hv_def, levelShift_apply, dif_pos (show ((i : ℤ) - 0) - 0 ∈ Flavour.infinity.levels
          from trivial)]
        simp only [sub_zero]
      · refine (Finsupp.notMem_support_iff.1 fun hp => hi ?_).symm
        have e : levelDegree M (x, i) = k := lift_mem hpar hp
        obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
        obtain rfl : y = x := congrArg Prod.fst hxy
        have := (hw hy).2
        simp only [levelDegree] at e
        show (i : ℤ) - 0 < 0
        omega
    refine ⟨v, ?_, ?_, fun ⟨y, hy⟩ => hwn ?_⟩
    · rintro ⟨x, i⟩ hp
      have h : (liftDegree M k w) (x, ⟨(i : ℤ) - 0, trivial⟩) ≠ 0 := by
        rw [Finset.mem_coe, Finsupp.mem_support_iff, hv_def, levelShift_apply,
          dif_pos (show (i : ℤ) - 0 ∈ Flavour.infinity.levels from trivial)] at hp
        exact hp
      simpa [levelDegree] using lift_mem hpar (Finsupp.mem_support_iff.2 h)
    · have h0 : inclusion R G (levelDifferential c _ v) = 0 := by
        rw [hj, hjv, differential_lift H hpar hwd]
      refine Finsupp.ext fun ⟨x, i⟩ => ?_
      have := DFunLike.congr_fun h0 (x, (⟨i, trivial⟩ : Flavour.infinity.levels))
      rw [levelShift_apply, dif_pos (by simp)] at this
      simpa using this
    · rw [hjv] at hy
      exact ⟨_, by rw [← mapDomain_fst_levelDifferential H, hy, fold_lift]⟩

/-- **The bottom from the folded complex**, over any ring: the least degree of a folded class of
which no multiple lies, up to a boundary, off the generators of its parity and of degree at most
it. -/
theorem isLevelTowerBottom_iff_forall (H : IsGradedBy c M) (a d : ℚ) :
    IsLevelTowerBottom c M a d ↔ IsLeast {q : ℚ | ∃ k : ℤ,
      (∃ w, foldedDifferential c w = 0 ∧ ∀ r : R, r ≠ 0 →
        r • w ∉ Finsupp.supported R R {x | 2 ∣ k - M x ∧ M x ≤ k}ᶜ ⊔
          LinearMap.range (foldedDifferential c)) ∧ q = k + a} d := by
  classical
  refine iff_of_eq (congrArg (IsLeast · d) (Set.ext fun q => ?_))
  constructor
  · rintro ⟨k, g, hg, hgi, hne, rfl⟩
    obtain ⟨h, hh, hπ⟩ := exists_mem_infinityPiece H hg hgi
    obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hh
    obtain rfl := (mapsToPlus_iff H v hv g).1 hπ
    refine ⟨k, ⟨Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G) v,
      by rw [← mapDomain_fst_levelDifferential H, hv, map_zero],
      fun r hr hmem => hne r hr ?_⟩, rfl⟩
    refine (C_smul_cycleClass (H.commute Flavour.plus) r _ _).trans
      ((cycleClass_eq_zero (H.commute Flavour.plus)).2 ?_)
    rw [← map_smul] at hmem ⊢
    exact (projection_mem_range_iff H (Submodule.smul_mem _ r hs)).2 hmem
  · rintro ⟨k, ⟨w, hw, hn⟩, rfl⟩
    set wk := w.filter fun x => (2 : ℤ) ∣ k - M x with hwk_def
    have hwk : wk ∈ Finsupp.supported R R {x | 2 ∣ k - M x} :=
      (Finsupp.mem_supported' R _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
    have hv := differential_lift H hwk (folded_filter_cycle H k hw)
    refine ⟨k, cycleClass (H.commute Flavour.plus) (plusProjection R G (liftDegree M k wk))
      (by rw [← projection_differential H, hv, map_zero]), ?_,
      Submodule.subset_span ⟨_, (mapsToPlus_iff H _ hv _).2 rfl⟩, fun r hr h0 => hn r hr ?_, rfl⟩
    · refine cycleClass_mem_piece (H.commute Flavour.plus) ?_
      rw [← (Finsupp.filter_eq_self_iff (fun p => levelDegree M p = k) (liftDegree M k wk)).2
        fun p hp => lift_mem hwk (Finsupp.mem_support_iff.2 hp), projection_filter H]
      exact filter_mem_supported _ _
    · have h1 := (cycleClass_eq_zero (H.commute Flavour.plus)).1
        ((C_smul_cycleClass (H.commute Flavour.plus) r _ _).symm.trans h0)
      rw [← map_smul] at h1
      have h2 := (projection_mem_range_iff H (Submodule.smul_mem _ r (lift_mem hwk))).1 h1
      rw [map_smul, fold_lift] at h2
      rw [← Finsupp.filter_add_filter_not w fun x => (2 : ℤ) ∣ k - M x, smul_add]
      exact add_mem h2 (Submodule.mem_sup_left (Submodule.smul_mem _ r
        ((Finsupp.mem_supported' R _).2 fun x hx =>
          Finsupp.filter_apply_neg _ _ (not_not_intro (not_not.1 hx).1))))

/-- When some class of `HF^∞` is killed by no scalar, so is some folded class of one parity. -/
theorem exists_folded_class [_root_.IsDomain R] (H : IsGradedBy c M)
    (hne : ∃ h : levelHomology c Flavour.infinity.levels, ∀ r : R, r ≠ 0 → C r • h ≠ 0) :
    ∃ (k : ℤ) (u : G →₀ R), u ∈ Finsupp.supported R R {x | 2 ∣ k - M x} ∧
      foldedDifferential c u = 0 ∧
        ∀ r : R, r ≠ 0 → r • u ∉ LinearMap.range (foldedDifferential c) := by
  classical
  obtain ⟨h₀, h₀ne⟩ := hne
  obtain ⟨k, h, hh, hhne⟩ := exists_mem_piece_forall_C_smul_ne_zero (H.commute Flavour.infinity)
    (H.lowersByOne _) h₀ne
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hh
  refine ⟨k, _, fold_mem hs, by rw [← mapDomain_fst_levelDifferential H, hv, map_zero],
    fun r hr hmem => hhne r hr ?_⟩
  refine (C_smul_cycleClass (H.commute Flavour.infinity) r _ _).trans
    ((cycleClass_eq_zero (H.commute Flavour.infinity)).2 ?_)
  rw [← map_smul] at hmem
  exact mem_range_of_fold H (Submodule.smul_mem _ r hs) hmem

/-- **`d⁻ = d - 2`**: when `HF^∞` is one tower over a domain, the greatest degree in which `ι` is
not zero is two below the bottom of the tower of the plus complex. -/
theorem isTop_iff [_root_.IsDomain R] (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[R[X]] R[T;T⁻¹]) (a d : ℚ) :
    IsTop c M a (d - 2) ↔ IsLevelTowerBottom c M a d := by
  classical
  obtain ⟨k₀, u, hus, hu, hun⟩ := exists_folded_class H (exists_forall_C_smul_ne_zero e)
  obtain ⟨w₀, hw₀⟩ := exists_folded_generator H e
  obtain ⟨s, hs⟩ := hw₀ u hu
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hun 1 one_ne_zero (by simpa using hs)
  -- a cycle that is no boundary is commensurable with `u`
  have hcomm : ∀ w, foldedDifferential c w = 0 → ∃ t : R,
      s • w - t • u ∈ LinearMap.range (foldedDifferential c) ∧
        (w ∉ LinearMap.range (foldedDifferential c) → t ≠ 0) := fun w hw => by
    obtain ⟨t, ht⟩ := hw₀ w hw
    refine ⟨t, ?_, ?_⟩
    · rw [show s • w - t • u = s • (w - t • w₀) - t • (u - s • w₀) by
        simp only [smul_sub, smul_smul, mul_comm s t]; abel]
      exact sub_mem (Submodule.smul_mem _ _ ht) (Submodule.smul_mem _ _ hs)
    · rintro hwn rfl
      exact hwn (by simpa using ht)
  -- such a cycle of one parity has that of `u`
  have hpar : ∀ (k : ℤ) w, w ∈ Finsupp.supported R R {x | 2 ∣ k - M x} →
      foldedDifferential c w = 0 → w ∉ LinearMap.range (foldedDifferential c) → 2 ∣ k - k₀ := by
    intro k w hwk hw hwn
    obtain ⟨t, ⟨z, hz⟩, ht⟩ := hcomm w hw
    by_contra hk
    refine hun (-t) (neg_ne_zero.2 (ht hwn)) ⟨z.filter fun x => (2 : ℤ) ∣ k₀ + 1 - M x, ?_⟩
    rw [folded_filter H, hz, add_sub_cancel_right, sub_eq_add_neg, Finsupp.filter_add, ← neg_smul,
      (Finsupp.filter_eq_self_iff (fun x => (2 : ℤ) ∣ k₀ - M x) (-t • u)).2 fun x hx =>
        Submodule.smul_mem _ (-t) hus (Finsupp.mem_support_iff.2 hx), add_eq_right]
    refine Finsupp.filter_eq_zero_iff _ _ |>.2 fun x hx => ?_
    refine (Finsupp.mem_supported' R _).1 (Submodule.smul_mem _ s hwk) x fun hx' => hk ?_
    have : (2 : ℤ) ∣ k - M x := hx'
    omega
  have key : ∀ {q : ℚ}, IsLevelTowerBottom c M a q → IsTop c M a (q - 2) := by
    intro q hq
    rw [isLevelTowerBottom_iff_forall H] at hq
    obtain ⟨⟨b, ⟨w, hw, hwn⟩, rfl⟩, hmin⟩ := hq
    obtain ⟨t, ⟨z, hz⟩, -⟩ := hcomm w hw
    -- `u` has the parity of `b`
    have hb : (2 : ℤ) ∣ b - k₀ := by
      by_contra hb
      refine hwn s hs0 (Submodule.mem_sup.2 ⟨t • u, Submodule.smul_mem _ t fun x hx => ?_, _,
        ⟨z, hz⟩, by abel⟩)
      rintro ⟨h, -⟩
      have : (2 : ℤ) ∣ k₀ - M x := hus hx
      omega
    -- no minus class lies in degree `b`
    have hno : ∀ v ∈ Finsupp.supported R R {x | 2 ∣ b - M x ∧ b + 2 ≤ M x},
        foldedDifferential c v = 0 → v ∈ LinearMap.range (foldedDifferential c) := by
      intro v hv hvd
      by_contra hvn
      obtain ⟨r, ⟨y, hy⟩, hr⟩ := hcomm v hvd
      refine hwn (r * s) (mul_ne_zero (hr hvn) hs0) (Submodule.mem_sup.2 ⟨(t * s) • v,
        Submodule.smul_mem _ _ fun x hx => ?_, r • foldedDifferential c z -
          t • foldedDifferential c y, sub_mem (Submodule.smul_mem _ _ ⟨z, rfl⟩)
          (Submodule.smul_mem _ _ ⟨y, rfl⟩), ?_⟩)
      · have : (2 : ℤ) ∣ b - M x ∧ b + 2 ≤ M x := hv hx
        rintro ⟨-, h⟩
        omega
      · rw [hz, hy]
        simp only [smul_sub, smul_smul, mul_comm r t]
        abel
    constructor
    · refine ⟨b - 2, (exists_minus_cycle_iff H (b - 2)).2 ?_, by push_cast; ring⟩
      by_contra hnone
      have hle : (b : ℚ) + a ≤ ((b - 2 : ℤ) : ℚ) + a :=
        hmin ⟨b - 2, ⟨u, hu, fun r hr hmem => ?_⟩, rfl⟩
      · push_cast at hle
        linarith
      obtain ⟨v, y, hv, -, hvy⟩ := exists_filter_eq_add H (k := b - 2) (Submodule.smul_mem _ r
        fun x hx => by
          have : (2 : ℤ) ∣ k₀ - M x := hus hx
          simp only [Set.mem_ofPred_eq]
          omega) hmem
      refine hnone ⟨v, fun x hx => ?_, ?_, fun hvr => hun r hr ?_⟩
      · obtain ⟨h₁, h₂ : (2 : ℤ) ∣ b - 2 - M x⟩ := hv hx
        have : ¬ M x ≤ b - 2 := fun h => h₁ ⟨h₂, h⟩
        simp only [Set.mem_ofPred_eq]
        omega
      · have := congrArg (foldedDifferential c) hvy
        rwa [map_add, folded_folded H hsq, add_zero, map_smul, hu, smul_zero] at this
      · exact hvy ▸ add_mem hvr ⟨y, rfl⟩
    · rintro q ⟨k, hk, rfl⟩
      obtain ⟨v, hv, hvd, hvn⟩ := (exists_minus_cycle_iff H k).1 hk
      have hk := hpar k v (fun x hx => (hv hx).1) hvd hvn
      have hkb : k + 2 ≤ b := by
        by_contra hlt
        refine hvn (hno v (fun x hx => ?_) hvd)
        have : (2 : ℤ) ∣ k - M x ∧ k + 2 ≤ M x := hv hx
        simp only [Set.mem_ofPred_eq]
        omega
      have : (k : ℚ) + 2 ≤ b := by exact_mod_cast hkb
      linarith
  obtain ⟨q, hq, -⟩ := existsUnique_isTowerBottom H a (exists_forall_C_smul_ne_zero e)
  refine ⟨fun hd => ?_, key⟩
  have : d - 2 = q - 2 := hd.unique (key hq)
  rwa [show d = q by linarith]

end FloerAnalysis.MinusTop

end

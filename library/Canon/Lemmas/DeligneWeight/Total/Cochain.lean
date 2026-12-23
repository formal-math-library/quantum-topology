/-
The cochains of a compactified hypercovering and the total complex of its levels.
-/
import Canon.Lemmas.DeligneWeight.PullBack
import Canon.Lemmas.DeligneWeight.Total.Singular

/-!
# The weight filtration from the total complex

The cochains of a compactified hypercovering are, up to signs, the total complex of the Čech
complexes of the singular cochains of the open parts.  So the classes of weight at most `k` can be
read off from this total complex with its weight filtration.

## Main definitions

* `FurtherNotions.DeligneWeight.rationalLevels H`: the Čech complexes of the levels, with rational
  coefficients.
* `FurtherNotions.DeligneWeight.cochainEquiv H`: the isomorphism.

## Main results

* `FurtherNotions.DeligneWeight.cochainEquiv_coboundary` and
  `FurtherNotions.DeligneWeight.cochainEquiv_mem_weight_iff`: it respects differentials and weights.
* `FurtherNotions.DeligneWeight.mem_weightLE_of_sub_mem` and
  `FurtherNotions.DeligneWeight.exists_sub_mem_of_mem_weightLE`: the classes of weight at most `k`.
-/

open AlgebraicTopology Module Topology

noncomputable section

attribute [local instance] Grassmannian.classicalTopology

namespace FurtherNotions.DeligneWeight

open LocalComplex

/-- The canonical truncations of the singular cochains are those of the definition. -/
theorem mem_truncate_singular_iff {U : Type} [TopologicalSpace U] {V : Set U} {n m : ℤ}
    {a : ∀ q, singularCochain U ℚ q} : a ∈ (singular U ℚ).truncate.P V n m ↔
      a ∈ singularDegree U ℚ n ∧ ∀ q, a q ∈ truncatedCochains V m q := by
  have h0 (b : ∀ q, singularCochain U ℚ q) (k : ℤ) : b ∈ (singular U ℚ).P V k (-1) ↔
      b ∈ singularDegree U ℚ k ∧ b ∈ singularVanishing U ℚ V := Iff.rfl
  rw [mem_truncate, h0, h0]
  constructor
  · rintro ⟨⟨ha, -⟩, h1, h2⟩
    refine ⟨ha, fun q => ?_⟩
    rcases eq_or_ne (q : ℤ) n with rfl | hq
    · rcases lt_trichotomy (q : ℤ) m with h | rfl | h
      · exact mem_truncatedCochains_of_lt h
      · exact mem_truncatedCochains_self_iff.2 ((h2 le_rfl).2 (q + 1))
      · exact (mem_truncatedCochains_of_gt_iff h).2 ((h1 h).2 q)
    · rw [ha q hq]
      exact zero_mem _
  · rintro ⟨ha, h⟩
    have h1 (hm : m < n) : a ∈ singularVanishing U ℚ V := fun q => by
      rcases eq_or_ne (q : ℤ) n with rfl | hq
      · exact (mem_truncatedCochains_of_gt_iff hm).1 (h q)
      · rw [ha q hq]
        exact isVanishingOn_zero q V
    refine ⟨⟨ha, trivial⟩, fun hm => ⟨ha, h1 hm⟩, fun hm => ⟨singularD_mem ha, fun q => ?_⟩⟩
    cases q with
    | zero => exact isVanishingOn_zero 0 V
    | succ q =>
      rcases hm.eq_or_lt with rfl | hm
      · rcases eq_or_ne (q : ℤ) m with rfl | hq
        · exact mem_truncatedCochains_self_iff.1 (h q)
        · rw [singularD_succ, ha q hq, map_zero]
          exact isVanishingOn_zero _ V
      · exact (h1 hm q).singularCoboundary ℤ

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  {H : CompactifiedHypercovering X r}

variable (H) in
/-- The Čech complexes of the singular cochains of the open parts of the levels, with rational
coefficients. -/
abbrev rationalLevels : FilteredLevels.{0} (r + 1) :=
  ((singularFunctor ℚ).levels (openLevels H)).cech

/-- The **signs** that change the differential of the cochains of a hypercovering to that of the
total complex. -/
def cochainSign (p b q : ℕ) : ℤ := (-1) ^ (p * b + p * q + b * q)

theorem cochainSign_mul_self (p b q : ℕ) : cochainSign p b q * cochainSign p b q = 1 := by
  rw [cochainSign, ← mul_pow]
  simp

theorem cochainSign_succ_left (p b q : ℕ) :
    cochainSign (p + 1) b q = (-1) ^ (q + b) * cochainSign p b q := by
  rw [cochainSign, cochainSign, ← pow_add]
  congr 1
  ring

theorem cochainSign_succ_middle (p b q : ℕ) :
    cochainSign p (b + 1) q = (-1) ^ (p + q) * cochainSign p b q := by
  rw [cochainSign, cochainSign, ← pow_add]
  congr 1
  ring

theorem cochainSign_succ_right (p b q : ℕ) :
    cochainSign p b (q + 1) = (-1) ^ (p + b) * cochainSign p b q := by
  rw [cochainSign, cochainSign, ← pow_add]
  congr 1
  ring

variable (H) in
/-- The **cochains of a hypercovering** are, up to signs, the elements of the total complex. -/
def cochainEquiv : H.Cochain ≃+ (rationalLevels H).total where
  toFun v p b x q := cochainSign p b q • v p b q x
  invFun w p b q x := cochainSign p b q • w p b x q
  left_inv v := by
    funext p b q x
    exact (smul_smul _ _ _).trans (by rw [cochainSign_mul_self, one_smul])
  right_inv w := by
    funext p b x q
    exact (smul_smul _ _ _).trans (by rw [cochainSign_mul_self, one_smul])
  map_add' v w := by
    funext p b x q
    exact smul_add _ _ _

theorem neg_one_pow_mul_self (n : ℕ) : (-1 : ℤ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow]
  simp

theorem neg_one_pow_smul {A : Type*} [AddCommGroup A] [Module ℚ A] (n : ℕ) (a : A) :
    (-1 : ℚ) ^ n • a = (-1 : ℤ) ^ n • a := by
  rw [← Int.cast_smul_eq_zsmul ℚ]
  simp

section

variable (v : H.Cochain) (p : ℕ) (hp : p < r + 1) (b q : ℕ)
  (x : Fin (b + 1) → (H.levels.obj ⟨p, hp⟩).points)

theorem cochainSign_simplexCoboundary : cochainSign p b q • H.simplexCoboundary v ⟨p, hp⟩ b q x =
    (-1 : ℤ) ^ p • (-1 : ℤ) ^ b • singularD _ ℚ (cochainEquiv H v ⟨p, hp⟩ b x) q := by
  cases q with
  | zero =>
    rw [singularD_zero, smul_zero, smul_zero]
    exact smul_zero _
  | succ q =>
    change _ = (-1 : ℤ) ^ p • (-1 : ℤ) ^ b •
      singularCoboundary ℤ _ ℚ q (cochainSign p b q • v ⟨p, hp⟩ b q x)
    rw [map_zsmul, smul_smul, smul_smul, ← pow_add, ← cochainSign_succ_right]
    rfl

theorem cochainSign_cechCoboundary :
    cochainSign p b q • (-1 : ℚ) ^ q • H.cechCoboundary v ⟨p, hp⟩ b q x =
      (-1 : ℤ) ^ p • LocalComplex.cechFace _ (cochainEquiv H v ⟨p, hp⟩) b x q := by
  cases b with
  | zero =>
    rw [cechFace_zero, Pi.zero_apply, smul_zero]
    exact (congrArg _ (smul_zero _)).trans (smul_zero _)
  | succ b =>
    rw [cechFace_succ, Finset.sum_apply, neg_one_pow_smul]
    simp only [CompactifiedHypercovering.cechCoboundary, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (-1 : ℤ) ^ p • (-1 : ℤ) ^ (j : ℕ) • cochainSign p b q • v ⟨p, hp⟩ b q _
    rw [neg_one_pow_smul, smul_smul, smul_smul, smul_smul, smul_smul, cochainSign_succ_middle]
    congr 1
    linear_combination ((-1) ^ p * cochainSign p b q * (-1) ^ (j : ℕ)) * neg_one_pow_mul_self q

theorem cochainSign_faceCoboundary :
    cochainSign p b q • (-1 : ℚ) ^ (q + b) • H.faceCoboundary v ⟨p, hp⟩ b q x =
      (rationalLevels H).faceSum (cochainEquiv H v) ⟨p, hp⟩ b x q := by
  cases p with
  | zero => exact (congrArg _ (smul_zero _)).trans (smul_zero _)
  | succ p =>
    rw [FilteredLevels.faceSum_succ, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
      neg_one_pow_smul]
    simp only [CompactifiedHypercovering.faceCoboundary, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (-1 : ℤ) ^ (j : ℕ) • singularCochainMap ℤ ℚ q (H.openPartFace p hp j)
      (cochainSign p b q • v ⟨p, _⟩ b q _)
    rw [neg_one_pow_smul, map_zsmul, smul_smul, smul_smul, smul_smul, cochainSign_succ_left]
    refine congrArg₂ (· • ·) ?_ rfl
    linear_combination (cochainSign p b q * (-1) ^ (j : ℕ)) * neg_one_pow_mul_self (q + b)

end

/-- The isomorphism commutes with the differentials. -/
theorem cochainEquiv_coboundary (v : H.Cochain) :
    cochainEquiv H (H.coboundary v) = (rationalLevels H).totalD (cochainEquiv H v) := by
  funext ⟨p, hp⟩ b x q
  rw [FilteredLevels.totalD_apply]
  change cochainSign p b q • (H.simplexCoboundary v ⟨p, hp⟩ b q x +
    (-1 : ℚ) ^ q • H.cechCoboundary v ⟨p, hp⟩ b q x +
    (-1 : ℚ) ^ (q + b) • H.faceCoboundary v ⟨p, hp⟩ b q x) = _
  rw [smul_add, smul_add, cochainSign_simplexCoboundary, cochainSign_cechCoboundary,
    cochainSign_faceCoboundary]
  exact congrArg₂ HAdd.hAdd (smul_add _ _ _).symm rfl

section

variable {n m : ℤ}

/-- The coboundary in degree `n + 1` depends on the cochain in degree `n`. -/
theorem coboundary_congr {v w : H.Cochain}
    (h : ∀ (p : Fin (r + 1)) (b q : ℕ) x, (p + b + q : ℤ) = n → v p b q x = w p b q x)
    (p : Fin (r + 1)) (b q : ℕ) (x) (hn : (p + b + q : ℤ) = n + 1) :
    H.coboundary v p b q x = H.coboundary w p b q x := by
  obtain ⟨p, hp⟩ := p
  rw [HypercoveringHom.coboundary_apply, HypercoveringHom.coboundary_apply]
  congr 1
  · congr 1
    · cases q with
      | zero => rfl
      | succ q => exact congrArg (singularCoboundary ℚ _ ℚ q) (h _ b q x (by grind))
    · congr 1
      cases b with
      | zero => rfl
      | succ b => exact Finset.sum_congr rfl fun j _ => congrArg _ (h _ b q _ (by grind))
  · congr 1
    cases p with
    | zero => rfl
    | succ p =>
      exact Finset.sum_congr rfl fun j _ => congrArg _ (congrArg _ (h ⟨p, _⟩ b q _ (by grind)))

variable (H n) in
/-- The **part of degree `n`** of a cochain of the hypercovering `H`. -/
def degreePart : H.Cochain →+ H.Cochain where
  toFun v p b q x := if (p + b + q : ℤ) = n then v p b q x else 0
  map_zero' := by
    funext p b q x
    exact ite_self 0
  map_add' v w := by
    funext p b q x
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · exact (add_zero 0).symm

theorem degreePart_apply (v : H.Cochain) (p : Fin (r + 1)) (b q : ℕ)
    (x : Fin (b + 1) → (H.levels.obj p).points) :
    degreePart H n v p b q x = if (p + b + q : ℤ) = n then v p b q x else 0 := rfl

/-- The coboundary raises the degree by one. -/
theorem coboundary_degreePart (v : H.Cochain) :
    H.coboundary (degreePart H n v) = degreePart H (n + 1) (H.coboundary v) := by
  funext p b q x
  rw [degreePart_apply]
  split_ifs with h
  · exact coboundary_congr (fun p b q x h => if_pos h) p b q x h
  · refine (coboundary_congr (n := p + b + q - 1) (w := 0) (fun p b q x h' => if_neg ?_) p b q x
      (by ring)).trans (by rw [map_zero]; rfl)
    omega

theorem coboundary_degreePart_sub_one (v : H.Cochain) :
    H.coboundary (degreePart H (n - 1) v) = degreePart H n (H.coboundary v) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [add_sub_cancel_right, coboundary_degreePart]

/-- The parts of a truncated cochain are truncated. -/
theorem degreePart_mem_truncation {m : ℤ} {v : H.Cochain} (hv : v ∈ H.truncation m) :
    degreePart H n v ∈ H.truncation m := by
  obtain ⟨N, hN, hv⟩ := hv
  refine ⟨N, hN, fun p b q x => ?_⟩
  rw [degreePart_apply]
  split_ifs
  · exact hv p b q x
  · exact zero_mem _

theorem degreePart_degreePart (v : H.Cochain) :
    degreePart H n (degreePart H n v) = degreePart H n v := by
  funext p b q x
  rw [degreePart_apply, degreePart_apply]
  split_ifs <;> rfl

theorem degreePart_pullback (i : ℕ) (a : singularCochain M ℚ i) :
    degreePart H i (H.pullback i a) = H.pullback i a := by
  funext p b q x
  rw [degreePart_apply]
  split_ifs with h
  · rfl
  · exact (H.pullback_ne a (by rintro ⟨rfl, rfl, rfl⟩; simp at h) x).symm

/-- A cochain of degree `n` belongs to all truncations to degrees from `n + 1` on. -/
theorem degreePart_mem_truncation_of_lt {m : ℤ} (h : n < m) (v : H.Cochain) :
    degreePart H n v ∈ H.truncation m := by
  refine ⟨fun _ _ => Set.univ, fun _ _ => Filter.univ_mem, fun p b q x => ?_⟩
  rw [degreePart_apply]
  split_ifs
  · exact mem_truncatedCochains_of_lt (by omega)
  · exact zero_mem _

theorem degreePart_eq_self_iff {v : H.Cochain} : degreePart H n v = v ↔
    ∀ (p : Fin (r + 1)) (b q : ℕ) x, (p + b + q : ℤ) ≠ n → v p b q x = 0 := by
  constructor
  · intro h p b q x hn
    rw [← h, degreePart_apply, if_neg hn]
  · intro h
    funext p b q x
    rw [degreePart_apply]
    split_ifs with hn
    · rfl
    · exact (h p b q x hn).symm

theorem cochainSign_smul_mem_iff {A : Type*} [AddCommGroup A] {B : AddSubgroup A} {p b q : ℕ}
    {a : A} : cochainSign p b q • a ∈ B ↔ a ∈ B := by
  refine ⟨fun h => ?_, fun h => zsmul_mem h _⟩
  have h' := zsmul_mem h (cochainSign p b q)
  rwa [smul_smul, cochainSign_mul_self, one_smul] at h'

/-- The elements of degree `n` and weight at most `m` of the total complex are the cochains of
degree `n` with values in the canonical truncations. -/
theorem cochainEquiv_mem_weight_iff {v : H.Cochain} :
    cochainEquiv H v ∈ (rationalLevels H).total.weight n m ↔
      v ∈ H.truncation m ∧ degreePart H n v = v := by
  have hset {p : Fin (r + 1)} {b : ℕ} (N : (H.levels.obj p).points → Set (H.levels.obj p).points)
      (x : Fin (b + 1) → (H.levels.obj p).points) :
      (fun y : H.openPart p => y.1.1) ⁻¹' (⋂ j, N (x j)) = {y | ∀ j, y.1.1 ∈ N (x j)} :=
    Set.ext fun y => Set.mem_iInter
  rw [FilteredLevels.mem_total_weight, degreePart_eq_self_iff]
  constructor
  · intro h
    choose N hN h using h
    refine ⟨⟨N, hN, fun p b q x => ?_⟩, fun p b q x hn => ?_⟩
    · have h1 : cochainSign p b q • v p b q x ∈
          truncatedCochains ((fun y : H.openPart p => y.1.1) ⁻¹' ⋂ j, N p (x j)) (m + p) q :=
        (mem_truncate_singular_iff.1 (h p b x)).2 q
      rw [hset] at h1
      exact cochainSign_smul_mem_iff (B := (truncatedCochains _ _ q).toAddSubgroup).1 h1
    · have h1 := (mem_truncate_singular_iff.1 (h p b x)).1 q (by omega)
      exact cochainSign_smul_mem_iff (B := ⊥).1 h1
  · rintro ⟨⟨N, hN, h⟩, h'⟩ p
    refine ⟨N p, hN p, fun b x => mem_truncate_singular_iff.2 ⟨fun q hq => ?_, fun q => ?_⟩⟩
    · exact (congrArg _ (h' p b q x (by omega))).trans (smul_zero (cochainSign p b q))
    · change cochainSign p b q • v p b q x ∈
        truncatedCochains ((fun y : H.openPart p => y.1.1) ⁻¹' ⋂ j, N p (x j)) (m + p) q
      rw [hset]
      exact zsmul_mem (h p b q x) _

end

/-- The pull-back of a singular cochain of the variety is constant on level `0`. -/
theorem cochainEquiv_pullback {i : ℕ} (a : singularCochain M ℚ i) :
    cochainEquiv H (H.pullback i a) = Pi.single (0 : Fin (r + 1))
      (LocalComplex.cechConst _ (Pi.single i (singularCochainMap ℤ ℚ i H.openPartMap a))) := by
  funext p b x q
  change cochainSign p b q • H.pullback i a p b q x = _
  rcases eq_or_ne p 0 with rfl | hp
  · rw [Pi.single_eq_same]
    rcases b with _ | b
    · rcases eq_or_ne q i with rfl | hq
      · have h : cochainSign (0 : Fin (r + 1)) 0 q = 1 := by simp [cochainSign]
        rw [H.pullback_same, cechConst_zero, Pi.single_eq_same, h, one_smul]
        rfl
      · rw [H.pullback_ne a (by simp [hq]), cechConst_zero, Pi.single_eq_of_ne hq, smul_zero]
    · rw [H.pullback_ne a (by simp), smul_zero]
      rfl
  · rw [H.pullback_ne a (by simp [hp]), smul_zero, Pi.single_eq_of_ne hp]
    rfl

/-- The pull-back of a coboundary of the variety is a coboundary. -/
theorem pullback_mem_range_coboundary {i : ℕ} {b : singularCochain M ℚ i}
    (hb : b ∈ singularCoboundariesB ℚ M ℚ i) :
    H.pullback i b ∈ LinearMap.range H.coboundary := by
  cases i with
  | zero =>
    rw [show b = 0 from hb, map_zero]
    exact zero_mem _
  | succ i =>
    obtain ⟨c, rfl⟩ : b ∈ LinearMap.range (singularCoboundary ℚ M ℚ i) := hb
    exact ⟨H.pullback i c, H.coboundary_pullback c⟩

section

variable {i : ℕ} {H : CompactifiedHypercovering X (i + 1)} {k : ℕ} {a : singularCocyclesB ℚ M ℚ i}

/-- A class has weight at most `k` if and only if the pull-back of a cocycle is cohomologous to a
truncated cochain. -/
theorem mem_weightLE_iff : Submodule.mkQ _ a ∈ H.weightLE k ↔
    H.pullback i a ∈ H.truncation (k - i) ⊔ LinearMap.range H.coboundary := by
  refine SetLike.ext_iff.1 ((Submodule.comap_map_mkQ _ _).trans (sup_eq_right.2 ?_)) a
  exact fun b hb => Submodule.mem_sup_right (pullback_mem_range_coboundary hb)

/-- A class has weight at most `k` if the pull-back of a cocycle is of weight at most `k - i` up to
a differential. -/
theorem mem_weightLE_of_sub_mem {z : (rationalLevels H).total}
    (hz : cochainEquiv H (H.pullback i a) - (rationalLevels H).total.d z ∈
      (rationalLevels H).total.weight i (k - i)) : Submodule.mkQ _ a ∈ H.weightLE k := by
  obtain ⟨v, rfl⟩ := (cochainEquiv H).surjective z
  rw [← cochainEquiv_coboundary, ← map_sub, cochainEquiv_mem_weight_iff] at hz
  exact mem_weightLE_iff.2 (Submodule.mem_sup.2 ⟨_, hz.1, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩)

/-- The pull-back of a cocycle of a class of weight at most `k` is of weight at most `k - i` up to
the differential of an element of degree `i - 1`. -/
theorem exists_sub_mem_of_mem_weightLE (ha : Submodule.mkQ _ a ∈ H.weightLE k) :
    ∃ z ∈ (rationalLevels H).total.weight (i - 1) i,
      cochainEquiv H (H.pullback i a) - (rationalLevels H).total.d z ∈
        (rationalLevels H).total.weight i (k - i) := by
  obtain ⟨w, hw, -, ⟨v, rfl⟩, h⟩ := Submodule.mem_sup.1 (mem_weightLE_iff.1 ha)
  have h' : degreePart H i w + H.coboundary (degreePart H (i - 1) v) = H.pullback i a := by
    rw [coboundary_degreePart_sub_one]
    exact ((map_add _ _ _).symm.trans (congrArg _ h)).trans (degreePart_pullback i a.1)
  have h'' : cochainEquiv H (H.pullback i a) -
      (rationalLevels H).total.d (cochainEquiv H (degreePart H (i - 1) v)) =
        cochainEquiv H (degreePart H i w) := by
    rw [← h', map_add, cochainEquiv_coboundary]
    exact add_sub_cancel_right _ _
  refine ⟨cochainEquiv H (degreePart H (i - 1) v), cochainEquiv_mem_weight_iff.2
    ⟨degreePart_mem_truncation_of_lt (by omega) v, degreePart_degreePart v⟩, ?_⟩
  rw [h'', cochainEquiv_mem_weight_iff]
  exact ⟨degreePart_mem_truncation hw, degreePart_degreePart w⟩

end

end FurtherNotions.DeligneWeight

end

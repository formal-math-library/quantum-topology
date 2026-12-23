/-
The laws of the maps given by coefficients between complexes on pairs of a generator and a level.
-/
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Data.Int.Interval

/-!
# Maps with coefficients that vanish for negative multiplicities

A chain map of Heegaard Floer complexes counts polygons with their multiplicities `n ≥ 0` at the
basepoint.  On the levels of each flavour, which form an interval, composing two such maps
convolves the coefficients, and each commutes with `U`.  So an identity between convolutions of
coefficients is an identity between maps in every flavour in which the sums are finite.

## Main definitions

* `FloerAnalysis.FlavourLevels.convolve c d`: the coefficients of a composite.
* `FloerAnalysis.FlavourLevels.IsSummable c L`: the sums of `levelMap c L` are finite.

## Main results

* `FloerAnalysis.FlavourLevels.levelMap_apply`: a coordinate of the image of a chain.
* `FloerAnalysis.FlavourLevels.levelMap_comp`: the composite.
* `FloerAnalysis.FlavourLevels.lowerLevel_levelMap`: the maps commute with `U`.
-/

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G G' G'' : Type*} {L : Set ℤ}

/-- The coefficients of the composite of two maps given by coefficients that vanish for negative
multiplicities: the convolution in the multiplicity. -/
def convolve (c : G → G' → ℤ → R) (d : G' → G'' → ℤ → R) (x : G) (z : G'') (n : ℤ) : R :=
  ∑ᶠ y, ∑ k ∈ Finset.Icc 0 n, c x y k * d y z (n - k)

/-- On the levels `L` the sums of the map with coefficients `c` are finite. -/
def IsSummable (c : G → G' → ℤ → R) (L : Set ℤ) : Prop :=
  ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite

/-- The sums are finite on levels bounded below. -/
theorem isSummable_of_bddBelow {c : G → G' → ℤ → R} (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hL : BddBelow L) : IsSummable c L := by
  obtain ⟨m, hm⟩ := hL
  refine fun x y i _ => (Set.finite_Icc m i).subset fun k hk => ⟨hm hk.1, ?_⟩
  by_contra h
  exact hk.2 (hneg x y _ (by omega))

/-- The sums are finite on all levels when finitely many multiplicities occur. -/
theorem isSummable_of_finite {c : G → G' → ℤ → R} (hf : ∀ x y, {n | c x y n ≠ 0}.Finite)
    (L : Set ℤ) : IsSummable c L :=
  fun x y i _ => ((hf x y).image fun n => i - n).subset fun k hk =>
    ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- The levels of a flavour form an interval. -/
theorem ordConnected_levels (f : Flavour) : f.levels.OrdConnected := by
  rcases f.levels_eq with h | h | h | h <;> rw [h] <;> infer_instance

/-- A coordinate of the map on a generator. -/
theorem levelMap_single_apply [Finite G'] {c : G → G' → ℤ → R} (hfin : IsSummable c L) (x : G)
    (i : L) (r : R) (y : G') (k : L) :
    levelMap c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G' × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G')).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G' × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelMap, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- A coordinate of the image of a chain. -/
theorem levelMap_apply [Finite G'] {c : G → G' → ℤ → R} (hfin : IsSummable c L) (v : G × L →₀ R)
    (y : G') (k : L) :
    levelMap c L v (y, k) = v.sum fun p r => r * c p.1 y ((p.2 : ℤ) - k) := by
  conv_lhs => rw [← Finsupp.sum_single v, map_finsuppSum, Finsupp.sum_apply]
  exact Finsupp.sum_congr fun p _ => levelMap_single_apply hfin p.1 p.2 _ y k

/-- **The composite** of two maps given by coefficients is given by their convolution, on levels
that form an interval. -/
theorem levelMap_comp [Finite G'] [Finite G''] [L.OrdConnected] {c : G → G' → ℤ → R}
    {d : G' → G'' → ℤ → R} (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hd : ∀ y z n, n < 0 → d y z n = 0) (hcL : IsSummable c L) (hdL : IsSummable d L)
    (hcdL : IsSummable (convolve c d) L) :
    levelMap d L ∘ₗ levelMap c L = levelMap (convolve c d) L := by
  classical
  have := Fintype.ofFinite G'
  refine Finsupp.lhom_ext fun p r => Finsupp.ext fun q => ?_
  obtain ⟨x, i⟩ := p
  obtain ⟨z, k⟩ := q
  rw [LinearMap.comp_apply, levelMap_apply hdL, levelMap_single_apply hcdL]
  set T : Finset (G' × L) := Finset.univ ×ˢ (Finset.Icc (k : ℤ) i).subtype (· ∈ L)
  set u := levelMap c L (Finsupp.single (x, i) r)
  set t : G' × L → R := fun p => u p * d p.1 z ((p.2 : ℤ) - k)
  have hT : u.sum (fun p r => r * d p.1 z ((p.2 : ℤ) - k)) = ∑ p ∈ T, t p := by
    refine Finset.sum_congr_of_eq_on_inter (fun p _ hp => ?_) (fun p _ hp => ?_) fun p _ _ => rfl
    · simp only [T, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_subtype,
        Finset.mem_Icc, not_and_or, not_le] at hp
      rcases hp with h | h
      · simp only [hd _ _ _ (sub_neg.2 h), mul_zero]
      · simp only [u, levelMap_single_apply hcL, hc _ _ _ (sub_neg.2 h), mul_zero, zero_mul]
    · simp only [t, Finsupp.notMem_support_iff.1 hp, zero_mul]
  rw [hT, Finset.sum_product, convolve, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hmem : ∀ j ∈ Finset.Icc (k : ℤ) i, j ∈ L := fun j hj =>
    Set.OrdConnected.out ‹_› k.2 i.2 (Finset.mem_Icc.1 hj)
  rw [Finset.sum_congr rfl fun (j : L) _ => show t (y, j) =
      r * (c x y ((i : ℤ) - j) * d y z ((j : ℤ) - k)) by
    simp only [t, u, levelMap_single_apply hcL, mul_assoc], ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_subtype_of_mem (fun j : ℤ => c x y ((i : ℤ) - j) * d y z (j - (k : ℤ))) hmem]
  refine Finset.sum_nbij' (fun j => (i : ℤ) - j) (fun n => (i : ℤ) - n) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j _
    simp
  · intro j _
    simp
  · intro j _
    congr 2
    ring

open Classical in
/-- A coordinate of `U` times a chain. -/
private theorem lowerLevel_coord (v : G × L →₀ R) (x : G) (k : L) :
    lowerLevel R G L v (x, k) =
      if h : (k : ℤ) + 1 ∈ L then v (x, ⟨(k : ℤ) + 1, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) - 1 = k
    · have hk : (k : ℤ) + 1 ∈ L := by rw [← he, sub_add_cancel]; exact i.2
      have hi : (i : ℤ) - 1 ∈ L := by rw [he]; exact k.2
      have e₁ : (⟨(i : ℤ) - 1, hi⟩ : L) = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) + 1, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) + 1 = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) + 1 ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) + 1, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) + 1 = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L => (p.2 : ℤ)) h').symm
      · simp

/-- On the levels of a flavour a map given by coefficients that vanish for negative multiplicities
commutes with `U`. -/
theorem lowerLevel_levelMap [Finite G'] {c : G → G' → ℤ → R} (f : Flavour)
    (hfin : IsSummable c f.levels) (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (v : G × f.levels →₀ R) :
    lowerLevel R G' f.levels (levelMap c f.levels v) =
      levelMap c f.levels (lowerLevel R G f.levels v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    have hR : levelMap c f.levels (lowerLevel R G f.levels (Finsupp.single (x, i) r)) (y, k) =
        if (i : ℤ) - 1 ∈ f.levels then r * c x y ((i : ℤ) - 1 - k) else 0 := by
      simp only [lowerLevel, Finsupp.linearCombination_single]
      split_ifs with h
      · rw [Finsupp.smul_single, smul_eq_mul, mul_one, levelMap_single_apply hfin]
      · simp
    rw [hR, lowerLevel_coord]
    have hi := i.2
    have hk := k.2
    by_cases hk1 : (k : ℤ) + 1 ∈ f.levels
    · rw [dif_pos hk1, levelMap_single_apply hfin]
      split_ifs with h
      · congr 2
        show (i : ℤ) - ((k : ℤ) + 1) = (i : ℤ) - 1 - k
        ring
      · rw [hneg _ _ _ ?_, mul_zero]
        dsimp only
        rcases f.levels_eq with e | e | e | e <;>
          simp only [e, Set.mem_singleton_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_univ,
            not_true_eq_false] at hi hk hk1 h <;> omega
    · rw [dif_neg hk1]
      split_ifs with h
      · rw [hneg _ _ _ ?_, mul_zero]
        rcases f.levels_eq with e | e | e | e <;>
          simp only [e, Set.mem_singleton_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_univ,
            not_true_eq_false] at hi hk hk1 h <;> omega
      · rfl

end FloerAnalysis.FlavourLevels

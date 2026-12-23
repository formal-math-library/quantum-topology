import Canon.Lemmas.Checks.Soergel.CrossingTermMaps
import Canon.Lemmas.Soergel.Singular.Homotopy
import Canon.Lemmas.Soergel.Singular.SquarePoint
import Canon.Soergel.Singular.Crossing

/-!
# The complexes of a crossing are unique

For two strands of any colours and over any commutative ring of coefficients the two maps
`M_(i+1) → M_i` and `M_i → M_(i+1)` of the complexes of a crossing are, up to scalars, the only maps
of bimodules of their degrees, and no map of degree zero goes against them.  So over a field each of
the complexes `Soergel.Singular.positiveCrossing` and `Soergel.Singular.negativeCrossing` is, up to
scalars, the only one with its terms in which no map between consecutive terms is zero.

## Main results

* `Checks.CrossingUniqueness.eq_zero_of_isBimodHom_positive`,
  `Checks.CrossingUniqueness.eq_zero_of_isBimodHom_negative`: no maps against the differentials.
* `Checks.CrossingUniqueness.exists_eq_scaleTerms_comp_positive`,
  `Checks.CrossingUniqueness.exists_eq_scaleTerms_comp_negative`: the maps of their degrees.
* `Checks.CrossingUniqueness.exists_units_positive`,
  `Checks.CrossingUniqueness.exists_units_negative`: the complexes are unique.
-/

open TensorProduct Polynomial Soergel.Singular Lagrange Checks.SquareSheets
open Checks.SeparatedCharacters Checks.CrossingTermMaps

noncomputable section

namespace Checks.CrossingUniqueness

variable {k : Type} [CommRing k] {I : Type} [Fintype I] [DecidableEq I] {a b i j : ℕ}
  {A Z V : Finset I}

section Constants

/-- Elements of degree at most zero are scalars. -/
theorem exists_smul_one {d : ℤ} (hd : d ≤ 0) {m : SquareRing k a b i}
    (hm : m ∈ squarePiece k a b i d) : ∃ c : k, m = c • 1 ∧ (d < 0 → c = 0) := by
  obtain ⟨u, hu, rfl⟩ := hm
  have hw : ∀ g, 0 < squareWeight a b i g := fun g => by
    rcases g with r | r | r | r | r <;> simp only [squareWeight] <;> omega
  have key : ∀ e, u.coeff e ≠ 0 → e = 0 ∧ 0 ≤ d := fun e he => by
    have h1 := hu he
    rw [Finsupp.weight_apply] at h1
    by_cases h0 : e = 0
    · exact ⟨h0, by rw [← h1, h0, Finsupp.sum_zero_index]⟩
    · obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.mpr h0
      have := Finset.sum_pos (s := e.support) (f := fun g => e g • squareWeight a b i g)
        (fun g hg => by
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hg)
          rw [nsmul_eq_mul]
          exact mul_pos (by exact_mod_cast this) (hw g)) ⟨g, hg⟩
      rw [Finsupp.sum] at h1
      omega
  have hC : u = MvPolynomial.C (u.coeff 0) := MvPolynomial.ext _ _ fun e => by
    rw [MvPolynomial.coeff_C]
    split_ifs with h
    · rw [h]
    · by_contra he
      exact h (key e he).1.symm
  refine ⟨u.coeff 0, ?_, fun h => by_contra fun h0 => ?_⟩
  · conv_lhs => rw [hC]
    exact Algebra.algebraMap_eq_smul_one (A := SquareRing k a b i) (u.coeff 0)
  · exact absurd (key 0 h0).2 (by omega)

end Constants

section Up

/-- The map `M_i → M_(i+1)` of the complexes of a crossing. -/
theorem isTermMap_squareUp (ha : i < a) (hb : i < b) :
    IsTermMap (squareUp k ha hb) (-(2 * i)) where
  left x m := squareUp_mul k ha hb (upHom_leftValue k ha hb x) m
  right x m := squareUp_mul k ha hb (upHom_rightValue k ha hb x) m
  mem _ _ hm := mem_of_eq (squareUp_mem k ha hb hm) (by ring)

/-- **Uniqueness of the map** `M_i → M_(i+1)`: it is, up to scalars, the only one of its degree. -/
theorem exists_eq_smul_squareUp (ha : i < a) (hb : i < b)
    {f : SquareRing k a b i →ₗ[k] SquareRing k a b (i + 1)} (hf : IsTermMap f (-(2 * i))) :
    ∃ c : k, f = c • squareUp k ha hb := by
  have hcoeff : ∀ r : ℕ,
      (squarePoly k a b i .common).coeff r ∈ squarePiece k a b i (2 * i - 2 * r) :=
    isHomogeneousPoly_squarePoly k a b i (g := .common) fun _ => rfl
  obtain ⟨c, hc, -⟩ := exists_smul_one (by omega) (hf.mem _ _ (hcoeff 0))
  refine ⟨c, sub_eq_zero.mp ?_⟩
  have hf' := hf.sub_smul (isTermMap_squareUp ha hb) c
  have hzero : ∀ r, (f - c • squareUp k ha hb) ((squarePoly k a b i .common).coeff r) = 0 :=
    fun r => by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, hc, squareUp_coeff_zero, sub_self]
      · obtain ⟨e, he, he'⟩ := exists_smul_one (by omega) (hf'.mem _ _ (hcoeff r))
        rw [he, he' (by omega), zero_smul]
  refine hf'.eq_zero_of_degree ha.le hb.le ha hb fun n hi hj => ?_
  rcases eq_or_lt_of_le hj with rfl | hj
  · refine .inr fun Z V g hg hn T hT => ?_
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
    rw [rootValues, Finset.prod_singleton, ← mul_one (tensorValue k _ _),
      Algebra.TensorProduct.one_def, tensorValue_mul_tmul (Nat.lt_succ_self _), map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, mul_one (coeff _ r), hzero, map_zero,
      smul_zero]
  · left
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hj
    push_cast
    nlinarith

end Up

section Down

/-- The value of a polynomial at the point where one root is one and the others are zero. -/
def rootPoint (s : I) : MvPolynomial I k →ₐ[k] k :=
  MvPolynomial.aeval fun t => if t = s then 1 else 0

omit [Fintype I] in
/-- The polynomial with some of the variables as roots at such a point. -/
theorem map_nodal_rootPoint (s : I) (U : Finset I) :
    (nodal U MvPolynomial.X).map (rootPoint (k := k) s).toRingHom =
      if s ∈ U then (X - 1) * X ^ (U.card - 1) else X ^ U.card := by
  have h : ∀ W : Finset I, s ∉ W →
      (nodal W MvPolynomial.X).map (rootPoint (k := k) s).toRingHom = X ^ W.card := fun W hW => by
    rw [nodal, Polynomial.map_prod, Finset.prod_congr rfl fun t ht => ?_, Finset.prod_const]
    have : t ≠ s := fun h => hW (h ▸ ht)
    simp [rootPoint, this]
  split_ifs with hs
  · rw [nodal_eq_mul_nodal_erase hs, Polynomial.map_mul, h _ (Finset.notMem_erase s U),
      Finset.card_erase_of_mem hs]
    simp [rootPoint]
  · exact h U hs

/-- The point of `M_i` at which all alphabets are zero except for one common root of the rests of
the first left and of the first right one, which is one. -/
structure IsBasePoint (p : SquareRing k a b i →ₐ[k] k) : Prop where
  common : (squarePoly k a b i .common).map p.toRingHom = X ^ i
  leftFirst : (squarePoly k a b i .leftFirst).map p.toRingHom = (X - 1) * X ^ (a - i - 1)
  leftSecond : (squarePoly k a b i .leftSecond).map p.toRingHom = X ^ b
  rightFirst : (squarePoly k a b i .rightFirst).map p.toRingHom = (X - 1) * X ^ (b - i - 1)
  rightSecond : (squarePoly k a b i .rightSecond).map p.toRingHom = X ^ a

/-- There is only one such point. -/
theorem IsBasePoint.eq {p q : SquareRing k a b i →ₐ[k] k} (hp : IsBasePoint p)
    (hq : IsBasePoint q) : p = q :=
  FurtherTheory.SingularSoergel.squareHom_ext (hp.common.trans hq.common.symm)
    (hp.leftFirst.trans hq.leftFirst.symm) (hp.leftSecond.trans hq.leftSecond.symm)
    (hp.rightFirst.trans hq.rightFirst.symm) (hp.rightSecond.trans hq.rightSecond.symm)

/-- A point at which the first left and the first right alphabet have one root in common besides
the common alphabet specialises to it. -/
theorem isBasePoint_comp (ha : A.card = a) (hb : Aᶜ.card = b) (hib : i ≤ b) {s : I}
    {g : SquareRing k a b i →ₐ[k] MvPolynomial I k} (hg : IsSheet A Z V g) (hs : A ∩ V = {s}) :
    IsBasePoint ((rootPoint s).comp g) := by
  have hs' : s ∈ A ∩ V := hs ▸ Finset.mem_singleton_self s
  obtain ⟨hsA, hsV⟩ := Finset.mem_inter.mp hs'
  have hsZ : s ∉ Z := fun h => Finset.disjoint_left.mp hg.disjoint h hsV
  have hcomp : ((rootPoint (k := k) s).comp g).toRingHom =
      (rootPoint s).toRingHom.comp g.toRingHom := rfl
  have hC : (Z ∪ V)ᶜ.card = a := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hg.disjoint, hg.card_common,
      hg.card_rightFirst, ← Finset.card_add_card_compl A, ha, hb]
    omega
  constructor <;> rw [hcomp, ← Polynomial.map_map]
  · rw [hg.common, map_nodal_rootPoint, if_neg hsZ, hg.card_common]
  · rw [hg.leftFirst, map_nodal_rootPoint, if_pos (Finset.mem_sdiff.mpr ⟨hsA, hsZ⟩),
      Finset.card_sdiff_of_subset hg.subset, ha, hg.card_common]
  · rw [hg.leftSecond, map_nodal_rootPoint, if_neg (fun h => Finset.mem_compl.mp h hsA), hb]
  · rw [hg.rightFirst, map_nodal_rootPoint, if_pos hsV, hg.card_rightFirst]
  · rw [hg.rightSecond, map_nodal_rootPoint,
      if_neg (fun h => Finset.mem_compl.mp h (Finset.mem_union_right _ hsV)), hC]

/-- The point exists. -/
theorem exists_isBasePoint (ha : i < a) (hb : i < b) :
    ∃ p : SquareRing k a b i →ₐ[k] k, IsBasePoint p := by
  have hX : ∀ n, HasTop n (X ^ n : k[X]) := fun n => ⟨natDegree_X_pow_le n, by simp⟩
  have hX1 : ∀ n, HasTop (n + 1) ((X - 1) * X ^ n : k[X]) := fun n => by
    have := (hasTop_X_sub_C (1 : k)).mul (hX n)
    rwa [map_one, add_comm] at this
  obtain ⟨p, h1, h2, h3, h4, h5⟩ := FurtherTheory.SingularSoergel.exists_squareHom (k := k)
    (a := a) (b := b) (i := i) (hX i) (show a - i - 1 + 1 = a - i by omega ▸ hX1 (a - i - 1)) (hX b)
    (show b - i - 1 + 1 = b - i by omega ▸ hX1 (b - i - 1)) (hX a) (by
      rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, show a - i - 1 + b = b - i - 1 + a by omega])
  exact ⟨p, h1, h2, h3, h4, h5⟩

/-- The value there of the image of the unit under the map `M_(i+1) → M_i`. -/
theorem IsBasePoint.apply_squareDown_one {p : SquareRing k a b i →ₐ[k] k} (hp : IsBasePoint p)
    (ha : i < a) (hb : i < b) : p (squareDown k ha hb 1) = 1 := by
  nontriviality k
  have h1 : (X - 1 : k[X]).Monic := by simpa using monic_X_sub_C (1 : k)
  have hmonic : ((X - 1) * X ^ (a - i - 1) : k[X]).Monic := h1.mul (monic_X_pow _)
  have hmod : (X ^ a : k[X]) %ₘ ((X - 1) * X ^ (a - i - 1)) = X ^ (a - i - 1) := by
    rw [modByMonic_eq_of_dvd_sub hmonic (p₂ := X ^ (a - i - 1)),
      (modByMonic_eq_self_iff hmonic).mpr]
    · rw [degree_eq_natDegree (monic_X_pow _).ne_zero, degree_eq_natDegree hmonic.ne_zero,
        h1.natDegree_mul (monic_X_pow _), natDegree_X_pow, ← map_one C, natDegree_X_sub_C]
      exact_mod_cast by omega
    · have h2 : (X ^ a : k[X]) - X ^ (a - i - 1) = (X ^ (i + 1) - 1) * X ^ (a - i - 1) := by
        rw [sub_mul, ← pow_add, one_mul, show i + 1 + (a - i - 1) = a by omega]
      rw [h2]
      exact mul_dvd_mul_right (by simpa using sub_dvd_pow_sub_pow (X : k[X]) 1 (i + 1)) _
  change p.toRingHom _ = 1
  rw [squareDown_one, ← coeff_map, map_modByMonic _ (hasTop_squarePoly k _).monic, hp.rightSecond,
    hp.leftFirst, hmod, coeff_X_pow, if_pos rfl]

/-- The map `M_(i+1) → M_i` of the complexes of a crossing. -/
theorem isTermMap_squareDown (ha : i < a) (hb : i < b) :
    IsTermMap (squareDown k ha hb) (2 * (i + 1)) where
  left x m := by
    have h := squareDown_mul k ha hb (downClass_mul_leftValue k ha x) m
    rwa [mk_freeLeftValue] at h
  right x m := by
    have h := squareDown_mul k ha hb (downClass_mul_rightValue k hb x) m
    rwa [mk_freeRightValue] at h
  mem _ _ hm := squareDown_mem k ha hb hm

/-- **Uniqueness of the map** `M_(i+1) → M_i`: it is, up to scalars, the only one of its degree. -/
theorem exists_eq_smul_squareDown (ha : i < a) (hb : i < b)
    {f : SquareRing k a b (i + 1) →ₗ[k] SquareRing k a b i} (hf : IsTermMap f (2 * (i + 1))) :
    ∃ c : k, f = c • squareDown k ha hb := by
  obtain ⟨p, hp⟩ := exists_isBasePoint (k := k) ha hb
  have hA := card_firstRoots a b
  have hB := card_compl_firstRoots a b
  refine ⟨p (f 1), sub_eq_zero.mp ?_⟩
  have hf' := hf.sub_smul (isTermMap_squareDown ha hb) (p (f 1))
  have hp0 : p ((f - p (f 1) • squareDown k ha hb) 1) = 0 := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, hp.apply_squareDown_one,
      smul_eq_mul, mul_one, sub_self]
  refine hf'.eq_zero_of_degree ha hb ha.le hb.le fun n hi hj => ?_
  rcases eq_or_lt_of_le hi with rfl | hi
  · refine .inr fun Z V g hg hn T hT => ?_
    obtain rfl := Finset.card_eq_zero.mp (by omega : T.card = 0)
    rw [rootValues, Finset.prod_empty, Algebra.TensorProduct.one_def, LinearMap.liftBaseChange_tmul,
      one_smul]
    change g ((f - p (f 1) • squareDown k ha hb) 1) = 0
    obtain ⟨h1, h2⟩ := card_of_isSheet hA hB hb.le hg
    have h3 : (firstRoots a b ∩ V).card = 1 := by omega
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h3
    obtain ⟨c, hc⟩ := VariableDifferences.exists_eq_C_mul_of_prod_X_sub_X_dvd
      (apply_mem_rootPiece hA hB hb.le hg (hf'.mem 0 1 SetLike.GradedOne.one_mem))
      (by rw [Finset.card_product, h2, hn, h3]; push_cast; linarith)
      (prod_X_sub_X_dvd_apply hA hB hb.le hg fun Z' V' g' hg' hlt =>
        hf'.apply_eq_zero hA hB ha hb hb.le hg' (fun T hT => by omega) 1)
    have hc0 : rootPoint s (g ((f - p (f 1) • squareDown k ha hb) 1)) = 0 :=
      (DFunLike.congr_fun ((isBasePoint_comp hA hB hb.le hg hs).eq hp) _).trans hp0
    rw [hc, map_mul, map_prod, Finset.prod_eq_one fun q hq => ?_, mul_one, rootPoint,
      MvPolynomial.aeval_C] at hc0
    · rw [hc, show c = 0 from hc0, MvPolynomial.C_0, zero_mul]
    · obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have hq3 : q.1 = s := Finset.mem_singleton.mp (hs ▸ hq1)
      have hq4 : q.2 ≠ s := fun h => Finset.mem_compl.mp hq2 (Finset.mem_union_left _
        (h ▸ hq3 ▸ (Finset.mem_inter.mp hq1).1))
      simp [rootPoint, hq3, hq4]
  · left
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hi
    push_cast
    nlinarith

end Down

section Complexes

open Soergel GradedBimoduleComplex

/-- The part of a map of the sum of the terms of a crossing between two terms. -/
def part (f : CrossingModule k a b →ₗ[k] CrossingModule k a b) (i j : Fin (min a b + 1)) :
    SquareRing k a b i →ₗ[k] SquareRing k a b j :=
  LinearMap.proj j ∘ₗ f ∘ₗ LinearMap.single k (fun i : Fin (min a b + 1) => SquareRing k a b i) i

/-- A map is determined by its parts. -/
theorem apply_eq_sum_part (f : CrossingModule k a b →ₗ[k] CrossingModule k a b)
    (m : CrossingModule k a b) (j : Fin (min a b + 1)) : f m j = ∑ i, part f i j (m i) := by
  conv_lhs => rw [← Finset.univ_sum_single m, map_sum, Finset.sum_apply]
  rfl

/-- Multiplication of the terms by scalars. -/
def scaleTerms (u : Fin (min a b + 1) → k) : CrossingModule k a b →ₗ[k] CrossingModule k a b :=
  LinearMap.pi fun i => u i • LinearMap.proj i

variable {f : CrossingModule k a b →ₗ[k] CrossingModule k a b}
  {σ c : Fin (min a b + 1) → ℤ} {q : ℤ}
  (hl : ∀ x m, f (crossingMul k a b (fun i => leftValue k a b i x) m) =
    crossingMul k a b (fun i => leftValue k a b i x) (f m))
  (hr : ∀ x m, f (crossingMul k a b (fun i => rightValue k a b i x) m) =
    crossingMul k a b (fun i => rightValue k a b i x) (f m))
  (hf : ∀ p h m, m ∈ crossingPiece k a b σ c p h → f m ∈ crossingPiece k a b σ c (p + 0) (h + q))

include hf in
/-- The parts of a homogeneous map are homogeneous. -/
theorem part_mem {i j : Fin (min a b + 1)} {d : ℤ} {m : SquareRing k a b i}
    (hm : m ∈ squarePiece k a b i d) :
    (σ i + q = σ j → part f i j m ∈ squarePiece k a b j (d + (c j - c i))) ∧
      (σ i + q ≠ σ j → part f i j m = 0) := by
  have h := Internal.mem_placedPiece.mp (hf _ _ _ (Internal.single_mem_placedPiece
    (σ := σ) (c := c) (Q := fun i : Fin (min a b + 1) => squarePiece k a b i) hm)) j
  exact ⟨fun he => mem_of_eq (h.1 he) (by ring), h.2⟩

include hl hr hf in
/-- The parts of a bimodule map between terms in the right places. -/
theorem isTermMap_part {i j : Fin (min a b + 1)} (h : σ i + q = σ j) :
    IsTermMap (part f i j) (c j - c i) := by
  have hsingle : ∀ (v : ∀ i : Fin (min a b + 1), SquareRing k a b i) (m : SquareRing k a b i),
      crossingMul k a b v (Pi.single i m) = Pi.single i (v i * m) := fun v m => by
    funext l
    by_cases hl : l = i
    · subst hl
      simp [crossingMul]
    · simp [crossingMul, hl]
  refine ⟨fun x m => ?_, fun x m => ?_, fun d m hm => (part_mem hf hm).1 h⟩
  · have := congrFun (hl x (Pi.single i m)) j
    rwa [hsingle] at this
  · have := congrFun (hr x (Pi.single i m)) j
    rwa [hsingle] at this

include hf in
/-- The other parts vanish. -/
theorem part_eq_zero {i j : Fin (min a b + 1)} (h : σ i + q ≠ σ j) : part f i j = 0 :=
  Internal.ext_of_isInternal _ (isInternal_squarePiece k a b i (by omega) (by omega))
    fun _ _ hm => (part_mem hf hm).2 h

/-- **No map goes against the differential of a positive crossing**: all maps `M_i → M_(i+1)` of
degree zero between its terms vanish. -/
theorem eq_zero_of_isBimodHom_positive {f : CrossingModule k a b →ₗ[k] CrossingModule k a b}
    (hf : IsBimodHom (positiveCrossing k a b) (positiveCrossing k a b) 0 (-1) f) : f = 0 := by
  refine LinearMap.ext fun m => funext fun j => (apply_eq_sum_part f m j).trans
    (Finset.sum_eq_zero fun i _ => ?_)
  suffices h : part f i j = 0 by rw [h, LinearMap.zero_apply]
  by_cases hij : (i : ℤ) + 1 = j
  · refine (isTermMap_part hf.xl hf.xr hf.mem (by omega)).eq_zero_of_degree (by omega)
      (by omega) (by omega) (by omega) fun n hi hj => .inl ?_
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
    push_cast
    rw [← hij]
    nlinarith
  · exact part_eq_zero hf.mem (by omega)

/-- **No map goes against the differential of a negative crossing**: all maps `M_(i+1) → M_i` of
degree zero between its terms vanish. -/
theorem eq_zero_of_isBimodHom_negative {f : CrossingModule k a b →ₗ[k] CrossingModule k a b}
    (hf : IsBimodHom (negativeCrossing k a b) (negativeCrossing k a b) 0 (-1) f) : f = 0 := by
  refine LinearMap.ext fun m => funext fun j => (apply_eq_sum_part f m j).trans
    (Finset.sum_eq_zero fun i _ => ?_)
  suffices h : part f i j = 0 by rw [h, LinearMap.zero_apply]
  by_cases hij : (j : ℤ) + 1 = i
  · refine (isTermMap_part hf.xl hf.xr hf.mem (by omega)).eq_zero_of_degree (by omega)
      (by omega) (by omega) (by omega) fun n hi hj => .inl ?_
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi
    push_cast
    rw [← hij]
    nlinarith
  · exact part_eq_zero hf.mem (by omega)

/-- **The differential of a positive crossing is the only map of its degree**, up to a scalar for
each term. -/
theorem exists_eq_scaleTerms_comp_positive
    {f : CrossingModule k a b →ₗ[k] CrossingModule k a b}
    (hf : IsBimodHom (positiveCrossing k a b) (positiveCrossing k a b) 0 1 f) :
    ∃ u : Fin (min a b + 1) → k, f = scaleTerms u ∘ₗ positiveD k a b := by
  have key : ∀ j : Fin (min a b), ∃ c : k, part f j.succ j.castSucc =
      c • squareDown k (i := (j : ℕ)) (by omega) (by omega) := fun j => by
    have h := isTermMap_part (i := j.succ) (j := j.castSucc) hf.xl hf.xr hf.mem (by simp)
    have h1 : ((j.succ : ℕ) : ℤ) = (j : ℕ) + 1 := by simp
    have h2 : ((j.castSucc : ℕ) : ℤ) = (j : ℕ) := by simp
    rw [h1, h2, show ((a * b : ℤ) - (j : ℕ) * (j : ℕ) - (j : ℕ)) - ((a * b : ℤ) -
      ((j : ℕ) + 1) * ((j : ℕ) + 1) - ((j : ℕ) + 1)) = 2 * ((j : ℕ) + 1) by ring] at h
    exact exists_eq_smul_squareDown _ _ h
  choose u hu using key
  refine ⟨Fin.snoc u 0, LinearMap.ext fun m => funext fun j => (apply_eq_sum_part f m j).trans ?_⟩
  change _ = (Fin.snoc u 0 : Fin (min a b + 1) → k) j • positiveD k a b m j
  induction j using Fin.lastCases with
  | last =>
    rw [Finset.sum_eq_zero fun i _ => ?_, Fin.snoc_last, zero_smul]
    rw [part_eq_zero hf.mem, LinearMap.zero_apply]
    simp only [Fin.val_last]
    omega
  | cast j =>
    rw [Finset.sum_eq_single j.succ, hu, Fin.snoc_castSucc, positiveD_castSucc,
      LinearMap.smul_apply]
    · intro i _ hi
      rw [part_eq_zero hf.mem, LinearMap.zero_apply]
      intro h
      refine hi (Fin.ext ?_)
      simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
      omega
    · simp

/-- **The differential of a negative crossing is the only map of its degree**, up to a scalar for
each term. -/
theorem exists_eq_scaleTerms_comp_negative
    {f : CrossingModule k a b →ₗ[k] CrossingModule k a b}
    (hf : IsBimodHom (negativeCrossing k a b) (negativeCrossing k a b) 0 1 f) :
    ∃ u : Fin (min a b + 1) → k, f = scaleTerms u ∘ₗ negativeD k a b := by
  have key : ∀ j : Fin (min a b), ∃ c : k, part f j.castSucc j.succ =
      c • squareUp k (i := (j : ℕ)) (by omega) (by omega) := fun j => by
    have h := isTermMap_part (i := j.castSucc) (j := j.succ) hf.xl hf.xr hf.mem (by simp)
    have h1 : ((j.succ : ℕ) : ℤ) = (j : ℕ) + 1 := by simp
    have h2 : ((j.castSucc : ℕ) : ℤ) = (j : ℕ) := by simp
    rw [h1, h2, show ((a * b : ℤ) - ((j : ℕ) + 1) * ((j : ℕ) + 1) + ((j : ℕ) + 1)) - ((a * b : ℤ) -
      (j : ℕ) * (j : ℕ) + (j : ℕ)) = -(2 * (j : ℕ)) by ring] at h
    exact exists_eq_smul_squareUp _ _ h
  choose u hu using key
  refine ⟨Fin.cons 0 u, LinearMap.ext fun m => funext fun j => (apply_eq_sum_part f m j).trans ?_⟩
  change _ = (Fin.cons 0 u : Fin (min a b + 1) → k) j • negativeD k a b m j
  induction j using Fin.cases with
  | zero =>
    rw [Finset.sum_eq_zero fun i _ => ?_, Fin.cons_zero, zero_smul]
    rw [part_eq_zero hf.mem, LinearMap.zero_apply]
    simp only [Fin.val_zero]
    omega
  | succ j =>
    rw [Finset.sum_eq_single j.castSucc, hu, Fin.cons_succ, negativeD_succ, LinearMap.smul_apply]
    · intro i _ hi
      rw [part_eq_zero hf.mem, LinearMap.zero_apply]
      intro h
      refine hi (Fin.ext ?_)
      simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
      omega
    · simp

/-- **Uniqueness of the complex of a positive crossing**: over a field any other differential on its
terms that is not zero between two consecutive ones is carried to it by multiplying the terms by
scalars. -/
theorem exists_units_positive {k : Type} [Field k]
    {f : CrossingModule k a b →ₗ[k] CrossingModule k a b}
    (hf : IsBimodHom (positiveCrossing k a b) (positiveCrossing k a b) 0 1 f)
    (hne : ∀ j : Fin (min a b), part f j.succ j.castSucc ≠ 0) :
    ∃ v : Fin (min a b + 1) → kˣ,
      scaleTerms (fun j => (v j : k)) ∘ₗ f = positiveD k a b ∘ₗ scaleTerms fun j => (v j : k) := by
  obtain ⟨u, rfl⟩ := exists_eq_scaleTerms_comp_positive hf
  have hu : ∀ j : Fin (min a b), u j.castSucc ≠ 0 := fun j h => hne j <| LinearMap.ext fun m => by
    change u j.castSucc • positiveD k a b (Pi.single j.succ m) j.castSucc = 0
    rw [h, zero_smul]
  let v := Fin.partialProd fun j => Units.mk0 _ (hu j)
  refine ⟨v, LinearMap.ext fun m => funext fun j => ?_⟩
  change (v j : k) • u j • positiveD k a b m j =
    positiveD k a b (scaleTerms (fun j => (v j : k)) m) j
  induction j using Fin.lastCases with
  | last => rw [positiveD_last, positiveD_last, smul_zero, smul_zero]
  | cast j =>
    rw [positiveD_castSucc, positiveD_castSucc]
    change _ = squareDown k _ _ ((v j.succ : k) • m j.succ)
    rw [LinearMap.map_smul, show v j.succ = v j.castSucc * Units.mk0 _ (hu j) from
      Fin.partialProd_succ _ j, Units.val_mul, Units.val_mk0, mul_smul]

/-- **Uniqueness of the complex of a negative crossing**: over a field any other differential on its
terms that is not zero between two consecutive ones is carried to it by multiplying the terms by
scalars. -/
theorem exists_units_negative {k : Type} [Field k]
    {f : CrossingModule k a b →ₗ[k] CrossingModule k a b}
    (hf : IsBimodHom (negativeCrossing k a b) (negativeCrossing k a b) 0 1 f)
    (hne : ∀ j : Fin (min a b), part f j.castSucc j.succ ≠ 0) :
    ∃ v : Fin (min a b + 1) → kˣ,
      scaleTerms (fun j => (v j : k)) ∘ₗ f = negativeD k a b ∘ₗ scaleTerms fun j => (v j : k) := by
  obtain ⟨u, rfl⟩ := exists_eq_scaleTerms_comp_negative hf
  have hu : ∀ j : Fin (min a b), u j.succ ≠ 0 := fun j h => hne j <| LinearMap.ext fun m => by
    change u j.succ • negativeD k a b (Pi.single j.castSucc m) j.succ = 0
    rw [h, zero_smul]
  let v := Fin.partialProd fun j => (Units.mk0 _ (hu j))⁻¹
  refine ⟨v, LinearMap.ext fun m => funext fun j => ?_⟩
  change (v j : k) • u j • negativeD k a b m j =
    negativeD k a b (scaleTerms (fun j => (v j : k)) m) j
  induction j using Fin.cases with
  | zero => rw [negativeD_zero, negativeD_zero, smul_zero, smul_zero]
  | succ j =>
    rw [negativeD_succ, negativeD_succ]
    change _ = squareUp k _ _ ((v j.castSucc : k) • m j.castSucc)
    rw [LinearMap.map_smul, show v j.succ = v j.castSucc * (Units.mk0 _ (hu j))⁻¹ from
      Fin.partialProd_succ _ j, smul_smul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_mul_cancel_right₀ (hu j)]

end Complexes

end Checks.CrossingUniqueness

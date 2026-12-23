import Canon.CobordismSingularities.Collar.Proofs.ProductSimplex
import Canon.CobordismSingularities.Proofs.Excision.Config
import Canon.Lemmas.Bordism.Higher.Tangent

/-!
# Stand-ins that raise the strata to the top dimension

A family of dimension `n - j` in `ℝ^r` times a tagged unit sphere of dimension `j` is a family of
dimension `n`.  The tag is the coordinate `0`, the sphere occupies the coordinates `1, …, j + 1`,
those up to `n + 1` vanish and the coordinate `n + 2 + p` is the coordinate `p` of the family.
So strata of different codimensions become disjoint families of one dimension.

## Main definitions

* `CobordismSingularities.Excision.standInPiece j`: the tagged sphere.
* `CobordismSingularities.Excision.standInSet n j A`: its product with a set.

## Main results

* `CobordismSingularities.Excision.exists_pBordSimplex_standIn`: the product is a family.
-/

open Function Set HigherBord
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Excision

open Collar (place sumSet exists_pBordSimplex_sum)

variable {n d l r : ℕ}

/-- A set of points with stand-ins over the set `A`. -/
def standInSet (n j : ℕ) (A : Set (TotalInf d l)) : Set (TotalInf d l) :=
  {x | IsStandIn n j x.1 ∧ (coordPart n x.1, x.2) ∈ A}

/-- Points with stand-ins of different codimensions are different. -/
theorem disjoint_standInSet {j j' : ℕ} (h : j ≠ j') (A A' : Set (TotalInf d l)) :
    Disjoint (standInSet n j A) (standInSet n j' A') :=
  Set.disjoint_left.2 fun _ hx hx' ↦ h (Nat.cast_injective (hx.1.tag.symm.trans hx'.1.tag))

/-! ### The tagged sphere -/

/-- The positions of the tagged sphere of dimension `j`. -/
def standInValues (j : ℕ) : Set (Fin (j + 2) → ℝ) :=
  {v | v 0 = j ∧ ∑ q : Fin (j + 1), v q.succ ^ 2 = 1}

/-- The tagged sphere is compact. -/
theorem isCompact_standInValues (j : ℕ) : IsCompact (standInValues j) := by
  refine (isCompact_closedBall (0 : Fin (j + 2) → ℝ) ((j : ℝ) + 1)).of_isClosed_subset
    ((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq (continuous_finsetSum _ fun q _ ↦ (continuous_apply _).pow 2)
        continuous_const)) fun v hv ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  induction i using Fin.cases with
  | zero =>
    rw [hv.1, abs_of_nonneg (Nat.cast_nonneg j)]
    exact le_add_of_nonneg_right zero_le_one
  | succ q =>
    have hle : v q.succ ^ 2 ≤ 1 :=
      hv.2 ▸ Finset.single_le_sum (f := fun q ↦ v q.succ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ q)
    exact ((sq_le_one_iff_abs_le_one _).1 hle).trans (le_add_of_nonneg_left (Nat.cast_nonneg j))

/-- The tagged sphere as a closed manifold over the point. -/
def standInPiece (j : ℕ) : PBordSimplex (j + 2) j 0 ![] 0 where
  I i := i.elim0
  M := Prod.fst ⁻¹' standInValues j
  subset_box _ _ i := i.elim0
  isBounded := (isCompact_standInValues j).isBounded.subset fun _ ⟨_, hx, h⟩ ↦ h ▸ hx
  isClosed x hx _ := ((isCompact_standInValues j).isClosed.preimage continuous_fst).closure_subset
    hx
  proper K _ hK := by
    refine ((isCompact_standInValues j).prod hK).of_isClosed_subset
      (((isCompact_standInValues j).isClosed.preimage continuous_fst).inter
        (hK.isClosed.preimage continuous_snd)) fun x hx ↦ ⟨hx.1, hx.2⟩
  submersion x hx := by
    let E := Ambient (j + 2) 0 0
    let P : Fin (j + 2) → E →L[ℝ] ℝ := fun i ↦
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    let T : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    let F : E → Fin 3 → ℝ := fun e ↦
      ![T e - 1, P 0 e - j, (∑ q : Fin (j + 1), P q.succ e ^ 2) - 1]
    have hd : HasFDerivAt F (ContinuousLinearMap.pi
        ![T, P 0, ∑ q : Fin (j + 1), (2 * P q.succ x.toAmbient) • P q.succ]) x.toAmbient := by
      refine hasFDerivAt_pi.2 fun i ↦ ?_
      fin_cases i
      · exact T.hasFDerivAt.sub_const 1
      · exact (P 0).hasFDerivAt.sub_const _
      · refine HasFDerivAt.sub_const _ ?_
        simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦
          (P (Fin.succ q)).hasFDerivAt.pow (n := 2) (x := x.toAmbient)
    have hP : ∀ i e, P i e = e.1 i := fun _ _ ↦ rfl
    have hT : ∀ e, T e = e.2.2 0 := fun _ ↦ rfl
    have hsm : ContDiff ℝ ∞ F := contDiff_pi.2 fun i ↦ by
      fin_cases i
      · exact T.contDiff.sub contDiff_const
      · exact (P 0).contDiff.sub contDiff_const
      · exact (ContDiff.sum fun q _ ↦ (P (Fin.succ q)).contDiff.pow 2).sub contDiff_const
    have hsurj : Surjective (fderiv ℝ F x.toAmbient) := by
      rw [hd.fderiv]
      intro w
      refine ⟨(Fin.cons (w 1) fun q ↦ w 2 / 2 * x.1 q.succ, 0, fun _ ↦ w 0),
        funext fun i ↦ ?_⟩
      fin_cases i <;> simp [hT, hP, Total.toAmbient]
      rw [show (∑ q : Fin (j + 1), 2 * x.1 q.succ * (w 2 / 2 * x.1 q.succ)) =
        w 2 * ∑ q : Fin (j + 1), x.1 q.succ ^ 2 from by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by ring, hx.2, mul_one]
    refine ⟨Set.mem_image_of_mem _ hx, 3, F, ?_, ⟨hsm, hsurj, univ, isOpen_univ, trivial, ?_⟩,
      fun e he ↦ ?_, fun w hw ↦ ⟨0, map_zero _, ?_⟩⟩
    · simp
      ring
    · ext e
      simp only [mem_inter_iff, mem_univ, and_true, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hT1 : T y.toAmbient = 1 := Collar.apply_zero_eq_one y
        funext i
        fin_cases i
        · simp [F, hT1]
        · simpa [F, hP, Total.toAmbient, sub_eq_zero] using hy.1
        · simpa [F, hP, Total.toAmbient, sub_eq_zero] using hy.2
      · intro he
        have h0 : e.2.2 0 = 1 := by simpa [F, hT, sub_eq_zero] using congrFun he 0
        refine ⟨(e.1, e.2.1, ⟨e.2.2, by simpa using h0⟩), ⟨?_, ?_⟩, rfl⟩
        · simpa [F, hP, sub_eq_zero] using congrFun he 1
        · simpa [F, hP, sub_eq_zero] using congrFun he 2
    · rw [hd.fderiv] at he
      simpa [mem_simplexDirection, simplexProj, hT] using congrFun he 0
    · rw [map_zero]
      refine funext fun i ↦ ?_
      rw [Fin.fin_one_eq_zero i]
      simpa [mem_simplexDirection] using ((mem_simplexDirection w).1 hw).symm
  cut_submersive i := i.elim0

/-- The stand-in is compact. -/
theorem isCompact_standInPiece (j : ℕ) : IsCompact (standInPiece j).M := by
  have h : (standInPiece j).M = (fun v ↦ ((v, fun i ↦ i.elim0, ExtSimplex.vertex 0) :
      Total (j + 2) 0 0)) '' standInValues j :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨x.1, hx, Collar.total_ext_zero rfl⟩, fun ⟨_, hv, h⟩ ↦ h ▸ hv⟩
  rw [h]
  exact (isCompact_standInValues j).image (continuous_id.prodMk continuous_const)

/-! ### The product -/

/-- The coordinates of a family with a stand-in: injective, and `p ↦ n + 2 + p` below `r`. -/
def doubleSlot (n r p : ℕ) : ℕ := if p < r then n + 2 + p else n + r + 4 + 2 * p

/-- The coordinates of the stand-in: injective, and the first `n + 2` ones. -/
def standInSlot (n r p : ℕ) : ℕ := if p < n + 2 then p else n + r + 5 + 2 * p

/-- The coordinates of a family with a stand-in are distinct. -/
theorem injective_doubleSlot (n r : ℕ) : Injective (doubleSlot n r) := fun p q h ↦ by
  simp only [doubleSlot] at h
  split_ifs at h <;> omega

/-- The coordinates of a stand-in are distinct. -/
theorem injective_standInSlot (n r : ℕ) : Injective (standInSlot n r) := fun p q h ↦ by
  simp only [standInSlot] at h
  split_ifs at h <;> omega

/-- The coordinates of the family and of the stand-in are disjoint. -/
theorem disjoint_range_slot (n r : ℕ) :
    Disjoint (range (doubleSlot n r)) (range (standInSlot n r)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  simp only [standInSlot, doubleSlot] at hq
  split_ifs at hq <;> omega

/-- The coordinates of a sum: the stand-in first, the family from `n + 2` on. -/
theorem extendZero_place_slot {j : ℕ} (hj : j ≤ n) (a : Fin r → ℝ) (b : Fin (j + 2) → ℝ)
    (p : ℕ) :
    extendZero (n + 2 + r + 1) (place (doubleSlot n r) r (n + 2 + r + 1) a +
        place (standInSlot n r) (j + 2) (n + 2 + r + 1) b) p =
      if p < n + 2 then extendZero (j + 2) b p else extendZero r a (p - (n + 2)) := by
  have hι := injective_doubleSlot n r
  have hL := injective_standInSlot n r
  by_cases hp : p < n + 2
  · rw [if_pos hp, extendZero, dif_pos (show p < n + 2 + r + 1 by omega), Pi.add_apply,
      Collar.place_apply_notMem a _ (fun q h ↦ by
        have := q.2
        simp only [doubleSlot, if_pos this] at h
        omega), zero_add, extendZero]
    split_ifs with hpj
    · exact Collar.place_apply_mem hL b _ ⟨p, hpj⟩ (by simp [standInSlot, hp])
    · refine Collar.place_apply_notMem b _ fun q h ↦ hpj ?_
      have := q.2
      simp only [standInSlot, if_pos (show (q : ℕ) < n + 2 by omega)] at h
      omega
  · rw [if_neg hp]
    simp only [extendZero]
    by_cases hpN : p < n + 2 + r + 1
    · rw [dif_pos hpN, Pi.add_apply, Collar.place_apply_notMem b _ (fun q h ↦ by
        have := q.2
        simp only [standInSlot, if_pos (show (q : ℕ) < n + 2 by omega)] at h
        omega), add_zero]
      split_ifs with hpr
      · exact Collar.place_apply_mem hι a _ ⟨p - (n + 2), hpr⟩
          (by simp [doubleSlot, hpr]; omega)
      · refine Collar.place_apply_notMem a _ fun q h ↦ hpr ?_
        have := q.2
        simp only [doubleSlot, if_pos this] at h
        omega
    · rw [dif_neg hpN, dif_neg (show ¬ p - (n + 2) < r by omega)]

/-- **The product with a stand-in.**  A family of dimension `n - j` times the tagged sphere of
dimension `j` is a family of dimension `n` with the same intervals; its vertical vectors are the
sums of vertical vectors of the two factors. -/
theorem exists_pBordSimplex_standIn {j : ℕ} {K : Fin d → ℕ} (hj : j ≤ n)
    (σ : PBordSimplex r (n - j) d K l) :
    ∃ τ : PBordSimplex (n + 2 + r + 1) n d K l, τ.I = σ.I ∧
      Total.toInf '' τ.M = standInSet n j (Total.toInf '' σ.M) ∧
      ∀ a ∈ σ.M, ∀ b ∈ (standInPiece j).M, ∀ v,
        v ∈ verticalSpace τ.M
            ((place (doubleSlot n r) r _ a.1 + place (standInSlot n r) (j + 2) _ b.1, a.2) :
              Total (n + 2 + r + 1) d l) ↔
          ∃ vW ∈ verticalSpace σ.M a, ∃ vE ∈ verticalSpace (standInPiece j).M b,
            v = (place (doubleSlot n r) r _ vW.1 + place (standInSlot n r) (j + 2) _ vE.1,
              vW.2) := by
  obtain ⟨τ, hτI, hτM, hτV⟩ := exists_pBordSimplex_sum (B := n + 2 + r) σ (standInPiece j)
    (isCompact_standInPiece j) (injective_doubleSlot n r) (injective_standInSlot n r)
    (disjoint_range_slot n r) (fun q hq ↦ by simp only [doubleSlot, if_pos hq]; omega)
    (fun q hq ↦ by simp only [standInSlot, if_pos (show q < n + 2 by omega)]; omega)
  obtain ⟨τ', hI', hM'⟩ : ∃ τ' : PBordSimplex (n + 2 + r + 1) n d K l,
      τ'.I = τ.I ∧ τ'.M = τ.M := by
    have cast : ∀ {a b : ℕ} (_ : a = b) (ρ : PBordSimplex (n + 2 + r + 1) a d K l),
        ∃ ρ' : PBordSimplex (n + 2 + r + 1) b d K l, ρ'.I = ρ.I ∧ ρ'.M = ρ.M := by
      rintro a _ rfl ρ
      exact ⟨ρ, rfl, rfl⟩
    exact cast (Nat.add_sub_cancel' hj) τ
  refine ⟨τ', hI'.trans hτI, ?_, by rw [hM']; exact hτV⟩
  rw [hM', hτM]
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    have key := extendZero_place_slot (n := n) hj a.1 b.1
    refine ⟨⟨?_, (Finset.sum_range _).trans ?_, fun p hp hp' ↦ ?_⟩, a, ha,
      Prod.ext (funext fun p ↦ ?_) rfl⟩
    · refine (key 0).trans ?_
      rw [if_pos (show 0 < n + 2 by omega), extendZero, dif_pos (show 0 < j + 2 by omega)]
      exact hb.1
    · refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans hb.2
      refine congrArg (· ^ 2) ((key _).trans ?_)
      have := q.2
      rw [if_pos (show (q : ℕ) + 1 < n + 2 by omega), extendZero,
        dif_pos (show (q : ℕ) + 1 < j + 2 by omega)]
      rfl
    · refine (key p).trans ?_
      rw [if_pos hp', extendZero, dif_neg (by omega)]
    · refine ((key (n + 2 + p)).trans ?_).symm
      rw [if_neg (by omega), show n + 2 + p - (n + 2) = p by omega]
      rfl
  · rintro ⟨hstand, a, ha, hax⟩
    have h0 := hstand.tag
    have hsum := (Finset.sum_range fun q ↦ x.1 (q + 1) ^ 2).symm.trans hstand.sphere
    have hzero := hstand.rest
    let b : Total (j + 2) 0 0 := (fun i ↦ x.1 i, fun i ↦ i.elim0, ExtSimplex.vertex 0)
    refine ⟨_, ⟨a, ha, b, ⟨h0, hsum⟩, rfl⟩, Prod.ext (funext fun p ↦ ?_)
      (congrArg Prod.snd hax :)⟩
    refine (extendZero_place_slot hj a.1 b.1 p).trans ?_
    split_ifs with hp
    · simp only [extendZero]
      split_ifs with hpj
      · rfl
      · exact (hzero p (by omega) hp).symm
    · refine (congrFun (congrArg Prod.fst hax) (p - (n + 2))).trans ?_
      show x.1 (n + 2 + (p - (n + 2))) = x.1 p
      rw [Nat.add_sub_cancel' (by omega)]

end CobordismSingularities.Excision

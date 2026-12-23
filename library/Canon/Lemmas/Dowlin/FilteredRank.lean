/-
The homology of a filtered complex of finite matrices is at most the middle of its second page.
-/
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Ranks of filtered matrices

Let the index types of a matrix carry heights, and let the matrix have no entry that lowers the
height.  Its part of level `0` keeps the height and its part of level `1` raises it by one.  The
rank of the matrix is at least the rank of the part of level `0` plus the rank of the map that the
part of level `1` induces from the kernel of the first to its cokernel.  So in a complex of three
terms the homology is at most as large as the homology of the maps induced on the first page.

## Main results

* `Matrix.finrank_range_add_finrank_range_le`: the inequality of ranks.
* `Matrix.finrank_homology_le_secondPage`: the homology against the second page.
-/

open Module

namespace Matrix

variable {k I J L : Type*} [Field k] {hI : I → ℕ} {hJ : J → ℕ} {hL : L → ℕ}

/-- The entries of a matrix that raise the height by exactly `r`. -/
def heightPart (hI : I → ℕ) (hJ : J → ℕ) (r : ℕ) (A : Matrix I J k) : Matrix I J k :=
  of fun i j => if hJ j = hI i + r then A i j else 0

/-- The value of `heightPart`. -/
theorem heightPart_apply (r : ℕ) (A : Matrix I J k) (i : I) (j : J) :
    heightPart hI hJ r A i j = if hJ j = hI i + r then A i j else 0 := rfl

/-- The functions supported on the heights from `p` on. -/
def heightAtLeast (k : Type*) [Field k] (hJ : J → ℕ) (p : ℕ) : Submodule k (J → k) where
  carrier := {w | ∀ j, hJ j < p → w j = 0}
  add_mem' hv hw j hj := by simp [hv j hj, hw j hj]
  zero_mem' _ _ := rfl
  smul_mem' c w hw j hj := by simp [hw j hj]

/-- The component of a function at the height `p`. -/
def heightComponent (k : Type*) [Field k] (hJ : J → ℕ) (p : ℕ) : (J → k) →ₗ[k] (J → k) where
  toFun w j := if hJ j = p then w j else 0
  map_add' v w := by funext j; by_cases h : hJ j = p <;> simp [h]
  map_smul' c w := by funext j; by_cases h : hJ j = p <;> simp [h]

/-- The value of `heightComponent`. -/
theorem heightComponent_apply (p : ℕ) (w : J → k) (j : J) :
    heightComponent k hJ p w j = if hJ j = p then w j else 0 := rfl

variable [Fintype I] {A : Matrix I J k}

/-- A vector supported in the heights `q` with `q + r = p`, killed by the parts of level below
`r`, has its image in the heights from `p` on. -/
theorem vecMul_mem_heightAtLeast (hA : ∀ i j, A i j ≠ 0 → hI i ≤ hJ j) {r p : ℕ} {x : I → k}
    (hx : ∀ i, x i ≠ 0 → hI i + r = p) (h0 : ∀ s < r, x ᵥ* heightPart hI hJ s A = 0) :
    x ᵥ* A ∈ heightAtLeast k hJ p := by
  intro j hj
  by_contra hne
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hle := hA i j (right_ne_zero_of_mul hi)
  have hir := hx i (left_ne_zero_of_mul hi)
  have hz : ∑ i', x i' * heightPart hI hJ (hJ j - hI i) A i' j = 0 :=
    congrFun (h0 (hJ j - hI i) (by omega)) j
  apply hne
  rw [← hz]
  refine Finset.sum_congr rfl fun i' _ => ?_
  by_cases h' : x i' = 0
  · simp [h']
  · rw [heightPart_apply, if_pos (by have := hx i' h'; omega)]

/-- The component at `p` of the image of such a vector is its image under the part of level `r`. -/
theorem heightComponent_vecMul {r p : ℕ} {x : I → k} (hx : ∀ i, x i ≠ 0 → hI i + r = p) :
    heightComponent k hJ p (x ᵥ* A) = x ᵥ* heightPart hI hJ r A := by
  funext j
  rw [heightComponent_apply]
  simp only [Matrix.vecMul, dotProduct]
  by_cases hj : hJ j = p
  · rw [if_pos hj]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h' : x i = 0
    · simp [h']
    · rw [heightPart_apply, if_pos (by have := hx i h'; omega)]
  · rw [if_neg hj]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    by_cases h' : x i = 0
    · simp [h']
    · rw [heightPart_apply, if_neg (by have := hx i h'; omega), mul_zero]

/-- The component at `p` of an image under the part of level `r` is the image of the components
at the heights `q` with `q + r = p`. -/
theorem heightComponent_vecMul_heightPart (r p : ℕ) (x : I → k) :
    heightComponent k hJ p (x ᵥ* heightPart hI hJ r A) =
      heightComponent k (fun i => hI i + r) p x ᵥ* heightPart hI hJ r A := by
  funext j
  simp only [heightComponent_apply, Matrix.vecMul, dotProduct, heightPart_apply]
  by_cases hj : hJ j = p
  · rw [if_pos hj]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : hI i + r = p
    · rw [if_pos hi]
    · rw [if_neg hi, if_neg (by omega), mul_zero, zero_mul]
  · rw [if_neg hj]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    by_cases hi : hI i + r = p
    · rw [if_pos hi, if_neg (by omega), mul_zero]
    · rw [if_neg hi, zero_mul]

/-- The sum of the dimensions of the leading spaces of a subspace is its dimension. -/
theorem finrank_eq_sum_heightComponent [Finite J] (R : Submodule k (J → k)) (N : ℕ)
    (hN : ∀ j, hJ j < N) :
    finrank k R = ∑ p ∈ Finset.range N,
      finrank k ↥((R ⊓ heightAtLeast k hJ p).map (heightComponent k hJ p)) := by
  have step : ∀ p, finrank k ↥(R ⊓ heightAtLeast k hJ p) =
      finrank k ↥((R ⊓ heightAtLeast k hJ p).map (heightComponent k hJ p)) +
        finrank k ↥(R ⊓ heightAtLeast k hJ (p + 1)) := by
    intro p
    have h := ((heightComponent k hJ p).domRestrict
      (R ⊓ heightAtLeast k hJ p)).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict] at h
    have e : (LinearMap.ker ((heightComponent k hJ p).domRestrict
        (R ⊓ heightAtLeast k hJ p))).map (R ⊓ heightAtLeast k hJ p).subtype =
        R ⊓ heightAtLeast k hJ (p + 1) := by
      ext w
      constructor
      · rintro ⟨⟨v, hv⟩, hk, rfl⟩
        refine ⟨hv.1, fun j hj => ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq
        · exact hv.2 j hlt
        · simpa [heightComponent_apply, heq] using congrFun (LinearMap.mem_ker.1 hk) j
      · rintro ⟨hw, hw'⟩
        refine ⟨⟨w, hw, fun j hj => hw' j (hj.trans p.lt_succ_self)⟩,
          LinearMap.mem_ker.2 (funext fun j => ?_), rfl⟩
        rw [LinearMap.domRestrict_apply, heightComponent_apply]
        split_ifs with h'
        · exact hw' j (h' ▸ p.lt_succ_self)
        · rfl
    rw [← e, Submodule.finrank_map_subtype_eq]
    exact h.symm
  have tele : ∀ n, finrank k ↥(R ⊓ heightAtLeast k hJ 0) = (∑ p ∈ Finset.range n,
      finrank k ↥((R ⊓ heightAtLeast k hJ p).map (heightComponent k hJ p))) +
        finrank k ↥(R ⊓ heightAtLeast k hJ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, Finset.sum_range_succ, step n]; ring
  have h0 : heightAtLeast k hJ 0 = ⊤ :=
    eq_top_iff.2 fun w _ j hj => absurd hj (Nat.not_lt_zero _)
  have hbot : heightAtLeast k hJ N = ⊥ := (Submodule.eq_bot_iff _).2 fun w hw =>
    funext fun j => hw j (hN j)
  have := tele N
  rw [h0, inf_top_eq, hbot, inf_bot_eq, finrank_bot, add_zero] at this
  exact this

/-- A subspace whose components lie in the leading spaces of another is at most as large. -/
theorem finrank_le_of_heightComponent_mem [Finite J] (R G : Submodule k (J → k))
    (h : ∀ w ∈ G, ∀ p,
      heightComponent k hJ p w ∈ (R ⊓ heightAtLeast k hJ p).map (heightComponent k hJ p)) :
    finrank k G ≤ finrank k R := by
  have := Fintype.ofFinite J
  let N := Finset.univ.sup hJ + 1
  have hN : ∀ j, hJ j < N := fun j => Nat.lt_succ_iff.2 (Finset.le_sup (Finset.mem_univ j))
  let Φ : G →ₗ[k] ∀ p : Fin N,
      ↥((R ⊓ heightAtLeast k hJ p).map (heightComponent k hJ p)) :=
    LinearMap.pi fun p => ((heightComponent k hJ p).domRestrict G).codRestrict _ fun w => h w w.2 p
  have hΦ : Function.Injective Φ := fun v w hvw => by
    refine Subtype.ext (funext fun j => ?_)
    have := congrFun (congrArg Subtype.val (congrFun hvw ⟨hJ j, hN j⟩)) j
    change heightComponent k hJ (hJ j) v j = heightComponent k hJ (hJ j) w j at this
    simpa [heightComponent_apply] using this
  refine (LinearMap.finrank_le_finrank_of_injective hΦ).trans (le_of_eq ?_)
  rw [finrank_pi_fintype, finrank_eq_sum_heightComponent R N hN, Finset.sum_range]

/-- **The inequality of ranks.**  The part of level `0` and the image of its kernel under the part
of level `1` together span at most the rank of the matrix. -/
theorem finrank_sup_map_ker_le [Finite J] (hA : ∀ i j, A i j ≠ 0 → hI i ≤ hJ j) :
    finrank k ↥(LinearMap.range (heightPart hI hJ 0 A).vecMulLinear ⊔
        (LinearMap.ker (heightPart hI hJ 0 A).vecMulLinear).map
          (heightPart hI hJ 1 A).vecMulLinear) ≤
      finrank k (LinearMap.range A.vecMulLinear) := by
  refine finrank_le_of_heightComponent_mem (hJ := hJ) _ _ fun w hw p => ?_
  obtain ⟨u, ⟨a, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  rw [map_add]
  have hsupp : ∀ (r : ℕ) (x : I → k) (i : I),
      heightComponent k (fun i => hI i + r) p x i ≠ 0 → hI i + r = p := fun r x i hi => by
    by_contra hne
    exact hi (if_neg hne)
  have key : ∀ (r : ℕ) (x : I → k),
      (∀ s < r, heightComponent k (fun i => hI i + r) p x ᵥ* heightPart hI hJ s A = 0) →
      heightComponent k hJ p ((heightPart hI hJ r A).vecMulLinear x) ∈
        (LinearMap.range A.vecMulLinear ⊓ heightAtLeast k hJ p).map (heightComponent k hJ p) :=
    fun r x hx => ⟨heightComponent k (fun i => hI i + r) p x ᵥ* A,
      ⟨⟨_, rfl⟩, vecMul_mem_heightAtLeast hA (hsupp r x) hx⟩, by
      rw [vecMulLinear_apply, heightComponent_vecMul_heightPart,
        heightComponent_vecMul (hsupp r x)]⟩
  refine add_mem (key 0 a fun s hs => absurd hs (Nat.not_lt_zero s)) (key 1 b fun s hs => ?_)
  obtain rfl : s = 0 := Nat.lt_one_iff.1 hs
  have hb0 : b ᵥ* heightPart hI hJ 0 A = 0 := LinearMap.mem_ker.1 hb
  by_cases hp : p = 0
  · subst hp
    have e : heightComponent k (fun i => hI i + 1) 0 b = 0 := funext fun i => by
      rw [heightComponent_apply, if_neg (Nat.succ_ne_zero _)]
      rfl
    rw [e, zero_vecMul]
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have e : heightComponent k (fun i => hI i + 1) (q + 1) b =
        heightComponent k (fun i => hI i + 0) q b := funext fun i => by
      simp [heightComponent_apply]
    rw [e, ← heightComponent_vecMul_heightPart, hb0, map_zero]

/-- The rank of a matrix is at least the rank of its part of level `0` plus that of the map `a`
that the part of level `1` induces on given quotients. -/
theorem finrank_range_add_finrank_range_le [Finite J] (hA : ∀ i j, A i j ≠ 0 → hI i ≤ hJ j)
    {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (a : M →ₗ[k] N) (pI : LinearMap.ker (heightPart hI hJ 0 A).vecMulLinear →ₗ[k] M)
    (hpI : Function.Surjective pI) (Z : Submodule k (J → k)) (p : Z →ₗ[k] N)
    (hZ : LinearMap.range (heightPart hI hJ 0 A).vecMulLinear ≤ Z)
    (hp : ∀ z : Z, p z = 0 ↔ (z : J → k) ∈ LinearMap.range (heightPart hI hJ 0 A).vecMulLinear)
    (h1 : ∀ x : LinearMap.ker (heightPart hI hJ 0 A).vecMulLinear,
      ∃ h : (x : I → k) ᵥ* heightPart hI hJ 1 A ∈ Z, p ⟨_, h⟩ = a (pI x)) :
    finrank k (LinearMap.range (heightPart hI hJ 0 A).vecMulLinear) +
        finrank k (LinearMap.range a) ≤
      finrank k (LinearMap.range A.vecMulLinear) := by
  refine le_trans ?_ (finrank_sup_map_ker_le hA)
  set R := LinearMap.range (heightPart hI hJ 0 A).vecMulLinear with hR
  set G := R ⊔ (LinearMap.ker (heightPart hI hJ 0 A).vecMulLinear).map
    (heightPart hI hJ 1 A).vecMulLinear with hG
  have hGZ : G ≤ Z := sup_le hZ (by
    rintro _ ⟨x, hx, rfl⟩
    exact (h1 ⟨x, hx⟩).1)
  let q : G →ₗ[k] N := p ∘ₗ Submodule.inclusion hGZ
  have h := q.finrank_range_add_finrank_ker
  have hker : finrank k (LinearMap.ker q) = finrank k R := by
    rw [← Submodule.finrank_map_subtype_eq G (LinearMap.ker q)]
    have : (LinearMap.ker q).map G.subtype = R := by
      ext w
      constructor
      · rintro ⟨⟨v, hv⟩, hk, rfl⟩
        exact (hp ⟨v, hGZ hv⟩).1 hk
      · exact fun hw => ⟨⟨w, Submodule.mem_sup_left hw⟩, (hp ⟨w, hZ hw⟩).2 hw, rfl⟩
    rw [this]
  have hrange : LinearMap.range a ≤ LinearMap.range q := by
    rintro _ ⟨m, rfl⟩
    obtain ⟨x, rfl⟩ := hpI m
    obtain ⟨hmem, he⟩ := h1 x
    exact ⟨⟨_, Submodule.mem_sup_right (Submodule.mem_map_of_mem x.2)⟩, he⟩
  have := Submodule.finrank_mono hrange
  omega

variable [Fintype J] {B : Matrix J L k}

omit [Fintype I] in
/-- The parts of level at most one of a product of two matrices that do not lower the height. -/
theorem heightPart_mul (hA : ∀ i j, A i j ≠ 0 → hI i ≤ hJ j) (hB : ∀ j l, B j l ≠ 0 → hJ j ≤ hL l) :
    heightPart hI hL 0 (A * B) = heightPart hI hJ 0 A * heightPart hJ hL 0 B ∧
      heightPart hI hL 1 (A * B) = heightPart hI hJ 0 A * heightPart hJ hL 1 B +
        heightPart hI hJ 1 A * heightPart hJ hL 0 B := by
  constructor <;>
  · ext i l
    simp only [heightPart_apply, Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib,
      ite_mul, zero_mul, mul_ite, mul_zero]
    split_ifs with h
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases ha : A i j = 0
      · simp [ha]
      by_cases hb : B j l = 0
      · simp [hb]
      have := hA i j ha
      have := hB j l hb
      split_ifs <;> first | omega | simp
    · refine (Finset.sum_eq_zero fun j _ => ?_).symm
      split_ifs <;> first | omega | simp

/-- The image of the part of level `0` lies in the next kernel, and the part of level `1` carries
the kernel of the one into that of the other. -/
theorem heightPart_mem_ker (hA : ∀ i j, A i j ≠ 0 → hI i ≤ hJ j)
    (hB : ∀ j l, B j l ≠ 0 → hJ j ≤ hL l) (hAB : A * B = 0) :
    LinearMap.range (heightPart hI hJ 0 A).vecMulLinear ≤
        LinearMap.ker (heightPart hJ hL 0 B).vecMulLinear ∧
      ∀ x : LinearMap.ker (heightPart hI hJ 0 A).vecMulLinear,
        (x : I → k) ᵥ* heightPart hI hJ 1 A ∈
          LinearMap.ker (heightPart hJ hL 0 B).vecMulLinear := by
  obtain ⟨h0, h1⟩ := heightPart_mul hA hB
  have hz : ∀ r, heightPart hI hL r (0 : Matrix I L k) = 0 := fun r => by
    ext i l
    simp [heightPart_apply]
  rw [hAB, hz] at h0 h1
  refine ⟨?_, fun x => LinearMap.mem_ker.2 ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, vecMulLinear_apply, vecMulLinear_apply, vecMul_vecMul, ← h0, vecMul_zero]
  · have hx : (x : I → k) ᵥ* heightPart hI hJ 0 A = 0 := x.2
    rw [vecMulLinear_apply, vecMul_vecMul, eq_neg_of_add_eq_zero_right h1.symm, vecMul_neg,
      ← vecMul_vecMul, hx, zero_vecMul, neg_zero]

/-- **The homology is at most the second page.**  Let `pI` and `pJ` map the cycles of level `0`
onto `MI` and `MJ`, the latter with the boundaries of level `0` as its kernel, and let `pL` map a
space `Z` that contains the boundaries to `ML`, again with them as its kernel.  If `a` and `b` are
induced by the parts of level `1`, then the homology at `J` is at most as large as that of `a` and
`b` at `MJ`. -/
theorem finrank_homology_le_secondPage [Finite L] (hA : ∀ i j, A i j ≠ 0 → hI i ≤ hJ j)
    (hB : ∀ j l, B j l ≠ 0 → hJ j ≤ hL l) (hAB : A * B = 0)
    {MI MJ ML : Type*} [AddCommGroup MI] [Module k MI] [AddCommGroup MJ] [Module k MJ]
    [AddCommGroup ML] [Module k ML] (a : MI →ₗ[k] MJ) (b : MJ →ₗ[k] ML)
    (pI : LinearMap.ker (heightPart hI hJ 0 A).vecMulLinear →ₗ[k] MI)
    (hpI : Function.Surjective pI)
    (pJ : LinearMap.ker (heightPart hJ hL 0 B).vecMulLinear →ₗ[k] MJ)
    (hpJ : Function.Surjective pJ)
    (hkerJ : ∀ z, pJ z = 0 ↔
      (z : J → k) ∈ LinearMap.range (heightPart hI hJ 0 A).vecMulLinear)
    (Z : Submodule k (L → k)) (pL : Z →ₗ[k] ML)
    (hZ : LinearMap.range (heightPart hJ hL 0 B).vecMulLinear ≤ Z)
    (hkerL : ∀ z : Z, pL z = 0 ↔
      (z : L → k) ∈ LinearMap.range (heightPart hJ hL 0 B).vecMulLinear)
    (ha : ∀ x, a (pI x) = pJ ⟨_, (heightPart_mem_ker hA hB hAB).2 x⟩)
    (hb : ∀ y : LinearMap.ker (heightPart hJ hL 0 B).vecMulLinear,
      ∃ h : (y : J → k) ᵥ* heightPart hJ hL 1 B ∈ Z, pL ⟨_, h⟩ = b (pJ y)) :
    finrank k (↥(LinearMap.ker B.vecMulLinear) ⧸
        (LinearMap.range A.vecMulLinear).comap (LinearMap.ker B.vecMulLinear).subtype) ≤
      finrank k (↥(LinearMap.ker b) ⧸ (LinearMap.range a).comap (LinearMap.ker b).subtype) := by
  have hR0 := (heightPart_mem_ker hA hB hAB).1
  have rA := finrank_range_add_finrank_range_le hA a pI hpI _ pJ hR0 hkerJ
    fun x => ⟨_, (ha x).symm⟩
  have rB := finrank_range_add_finrank_range_le hB b pJ hpJ Z pL hZ hkerL hb
  have hfin : FiniteDimensional k MJ := Module.Finite.of_surjective pJ hpJ
  have hE1 := pJ.finrank_range_add_finrank_ker
  have hkerJ' : finrank k (LinearMap.ker pJ) =
      finrank k (LinearMap.range (heightPart hI hJ 0 A).vecMulLinear) := by
    have : LinearMap.ker pJ = (LinearMap.range (heightPart hI hJ 0 A).vecMulLinear).comap
        (LinearMap.ker (heightPart hJ hL 0 B).vecMulLinear).subtype := by
      ext z
      exact hkerJ z
    rw [this, (Submodule.comapSubtypeEquivOfLe hR0).finrank_eq]
  rw [LinearMap.range_eq_top.2 hpJ, finrank_top, hkerJ'] at hE1
  have hb1 := b.finrank_range_add_finrank_ker
  have hB0 := (heightPart hJ hL 0 B).vecMulLinear.finrank_range_add_finrank_ker
  have hB1 := B.vecMulLinear.finrank_range_add_finrank_ker
  have hH := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range A.vecMulLinear).comap (LinearMap.ker B.vecMulLinear).subtype)
  have hA1 : LinearMap.range A.vecMulLinear ≤ LinearMap.ker B.vecMulLinear := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, vecMulLinear_apply, vecMulLinear_apply, vecMul_vecMul, hAB, vecMul_zero]
  rw [(Submodule.comapSubtypeEquivOfLe hA1).finrank_eq] at hH
  have hE2 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range a).comap (LinearMap.ker b).subtype)
  have hle : finrank k ↥((LinearMap.range a).comap (LinearMap.ker b).subtype) ≤
      finrank k (LinearMap.range a) := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
  omega

end Matrix

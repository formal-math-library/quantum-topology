/-
Lemmas only: the homology of a complex of free modules against the page of its levels.
-/
import Canon.Lemmas.Dowlin.FilteredRank
import Canon.Lemmas.Homology.NullHomotopicQuotient
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Levels of a complex of free modules

Let the index type of a square-zero matrix over a `k`-algebra carry heights that it does not
lower.  If a finite matrix `d` is induced by the part of level one on a space that is the homology
of the part of level zero, the homology of the matrix is finite-dimensional and at most as large
as that of `d`; the chains need not be finite-dimensional.  For a finite matrix the homology is
also at most as large as that of its part of level zero.

## Main results

* `FarFloer.KhovanovRank.finite_and_finrank_homologyIn_le`: the page.
* `FarFloer.KhovanovRank.page_mul_self`: the page is a complex.
* `FarFloer.KhovanovRank.finrank_homologyIn_le_heightPart`: the part of level zero.
* `FarFloer.KhovanovRank.finrank_range_kronecker_one`: several copies of a matrix.
-/

open Module Matrix SubquotientHomology

namespace FarFloer.KhovanovRank

variable {k R I : Type} [Field k] [CommRing R] [Algebra k R] (h : I → ℕ) (A : Matrix I I R)

/-- The entries of a matrix over a ring that raise the height by exactly `r`. -/
def levelPart (r : ℕ) : Matrix I I R :=
  of fun i j => if h j = h i + r then A i j else 0

/-- The component of a vector at the height `p`. -/
def levelComponent (k : Type) [Field k] [Algebra k R] (p : ℕ) : (I → R) →ₗ[k] (I → R) where
  toFun w i := if h i = p then w i else 0
  map_add' v w := by funext i; by_cases hp : h i = p <;> simp [hp]
  map_smul' c w := by funext i; by_cases hp : h i = p <;> simp [hp]

/-- The value of `levelComponent`. -/
theorem levelComponent_apply (p : ℕ) (w : I → R) (i : I) :
    levelComponent h k p w i = if h i = p then w i else 0 := rfl

/-- The vectors supported in the heights from `p` on. -/
def levelAtLeast (k : Type) [Field k] [Algebra k R] (p : ℕ) : Submodule k (I → R) where
  carrier := {w | ∀ i, h i < p → w i = 0}
  add_mem' hv hw i hi := by simp [hv i hi, hw i hi]
  zero_mem' _ _ := rfl
  smul_mem' c w hw i hi := by simp [hw i hi]

variable {h A} [Fintype I] (hA : ∀ i j, A i j ≠ 0 → h i ≤ h j)

include hA in
/-- The matrix keeps the vectors from a height on. -/
theorem vecMul_mem_levelAtLeast {p : ℕ} {x : I → R} (hx : x ∈ levelAtLeast h k p) :
    x ᵥ* A ∈ levelAtLeast h k p := by
  intro j hj
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : h i < p
  · rw [hx i hi, zero_mul]
  · by_cases ha : A i j = 0
    · show x i * A i j = 0
      rw [ha, mul_zero]
    · exact absurd (hA i j ha) (by omega)

include hA in
/-- The lowest component of an image. -/
theorem levelComponent_vecMul {p : ℕ} {x : I → R} (hx : x ∈ levelAtLeast h k p) :
    levelComponent h k p (x ᵥ* A) = levelComponent h k p x ᵥ* levelPart h A 0 := by
  funext j
  simp only [levelComponent_apply, Matrix.vecMul, dotProduct, levelPart, of_apply, add_zero]
  split_ifs with hj
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : h i < p
    · rw [hx i hi]; simp
    · by_cases ha : A i j = 0
      · simp [ha]
      · have := hA i j ha
        rw [if_pos (by omega), if_pos (by omega)]
  · refine (Finset.sum_eq_zero fun i _ => ?_).symm
    split_ifs <;> first | omega | simp

include hA in
/-- The next component of an image. -/
theorem levelComponent_succ_vecMul {p : ℕ} {x : I → R} (hx : x ∈ levelAtLeast h k p) :
    levelComponent h k (p + 1) (x ᵥ* A) = levelComponent h k p x ᵥ* levelPart h A 1 +
      levelComponent h k (p + 1) x ᵥ* levelPart h A 0 := by
  funext j
  simp only [levelComponent_apply, Matrix.vecMul, dotProduct, levelPart, of_apply, Pi.add_apply,
    add_zero, ← Finset.sum_add_distrib]
  split_ifs with hj
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : h i < p
    · rw [hx i hi]; simp
    · by_cases ha : A i j = 0
      · simp [ha]
      · have := hA i j ha
        split_ifs <;> first | omega | simp
  · refine (Finset.sum_eq_zero fun i _ => ?_).symm
    split_ifs <;> first | omega | simp

/-- The part of level `r` shifts the components. -/
theorem levelComponent_vecMul_levelPart (r p : ℕ) (x : I → R) :
    levelComponent h k (p + r) (x ᵥ* levelPart h A r) =
      levelComponent h k p x ᵥ* levelPart h A r := by
  funext j
  simp only [levelComponent_apply, Matrix.vecMul, dotProduct, levelPart, of_apply]
  split_ifs with hj
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> first | omega | simp
  · refine (Finset.sum_eq_zero fun i _ => ?_).symm
    split_ifs <;> first | omega | simp

include hA in
/-- The parts of level at most one of a square-zero matrix. -/
theorem levelPart_mul_levelPart (hAA : A * A = 0) :
    levelPart h A 0 * levelPart h A 0 = 0 ∧
      levelPart h A 0 * levelPart h A 1 + levelPart h A 1 * levelPart h A 0 = 0 ∧
        levelPart h A 0 * levelPart h A 2 + levelPart h A 1 * levelPart h A 1 +
          levelPart h A 2 * levelPart h A 0 = 0 := by
  have hsum : ∀ i l, ∑ j, A i j * A j l = 0 := fun i l => by
    rw [← Matrix.mul_apply, hAA, Matrix.zero_apply]
  refine ⟨?_, ?_, ?_⟩ <;> ext i l <;>
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.zero_apply, levelPart, of_apply,
      ← Finset.sum_add_distrib, add_zero]
  · by_cases hl : h l = h i
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hsum i l)
      by_cases ha : A i j = 0
      · simp [ha]
      by_cases hb : A j l = 0
      · simp [hb]
      have := hA i j ha
      have := hA j l hb
      split_ifs <;> first | omega | simp
    · refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs <;> first | omega | simp
  · by_cases hl : h l = h i + 1
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hsum i l)
      by_cases ha : A i j = 0
      · simp [ha]
      by_cases hb : A j l = 0
      · simp [hb]
      have := hA i j ha
      have := hA j l hb
      split_ifs <;> first | omega | simp
    · refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs <;> first | omega | simp
  · by_cases hl : h l = h i + 2
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hsum i l)
      by_cases ha : A i j = 0
      · simp [ha]
      by_cases hb : A j l = 0
      · simp [hb]
      have := hA i j ha
      have := hA j l hb
      split_ifs <;> first | omega | simp
    · refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs <;> first | omega | simp

variable (h A) in
/-- The cycles of the part of level zero. -/
def levelCycles (k : Type) [Field k] [Algebra k R] : Submodule k (I → R) :=
  LinearMap.ker ((levelPart h A 0).vecMulLinear.restrictScalars k)

variable {J : Type} [Fintype J] (hJ : J → ℕ)

include hA in
/-- **The homology is at most that of the page.**  Let `Φ` map the kernel of the part of level
zero onto `J → k`, respecting the heights, with the image of that part as its kernel, and let `d`
raise the height by one and be induced by the part of level one.  Then the homology of `A` is at
most as large as that of `d`. -/
theorem finite_and_finrank_homologyIn_le (hAA : A * A = 0)
    (Φ : levelCycles h A k →ₗ[k] (J → k))
    (hsurj : Function.Surjective Φ)
    (hker : ∀ x : levelCycles h A k, Φ x = 0 → ∃ b : I → R, (x : I → R) = b ᵥ* levelPart h A 0)
    (hsupp : ∀ (x : levelCycles h A k) (p : ℕ), (∀ i, (x : I → R) i ≠ 0 → h i = p) →
      ∀ j, Φ x j ≠ 0 → hJ j = p)
    (d : Matrix J J k) (hd : ∀ i j, d i j ≠ 0 → hJ j = hJ i + 1)
    (hind : ∀ x : levelCycles h A k,
      ∀ hmem : (x : I → R) ᵥ* levelPart h A 1 ∈
          levelCycles h A k,
        Φ ⟨_, hmem⟩ = Φ x ᵥ* d)
    (hboundary : ∀ x : levelCycles h A k,
      (∃ b : I → R, (x : I → R) = b ᵥ* levelPart h A 0) → Φ x = 0) :
    Module.Finite k (homologyIn (A.vecMulLinear.restrictScalars k) ⊤ ⊤) ∧
      finrank k (homologyIn (A.vecMulLinear.restrictScalars k) ⊤ ⊤) ≤
        finrank k (homologyIn d.vecMulLinear ⊤ ⊤) := by
  classical
  obtain ⟨h00, h01, -⟩ := levelPart_mul_levelPart hA hAA
  set D := A.vecMulLinear.restrictScalars k with hD
  have hLmem : ∀ {x : I → R}, x ∈ levelCycles h A k ↔ x ᵥ* levelPart h A 0 = 0 := Iff.rfl
  have hcomp : ∀ p (x : levelCycles h A k), levelComponent h k p x.1 ∈ levelCycles h A k :=
    fun p x => hLmem.2 (by
      rw [← levelComponent_vecMul_levelPart (k := k) 0 p x.1, hLmem.1 x.2, map_zero])
  -- the map respects the components
  have hΦcomp : ∀ p (x : levelCycles h A k) j, hJ j = p →
      Φ ⟨_, hcomp p x⟩ j = Φ x j := by
    intro p x j hj
    have hrest : Φ (x - ⟨_, hcomp p x⟩) j = 0 := by
      have hx' : (x - ⟨_, hcomp p x⟩ : levelCycles h A k) =
          ∑ q ∈ (Finset.univ.image h).erase p, ⟨_, hcomp q x⟩ := by
        refine Subtype.ext (funext fun i => ?_)
        simp only [Submodule.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply,
          levelComponent_apply, Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_image,
          Finset.mem_univ, true_and]
        by_cases hi : h i = p <;> simp [hi]
      rw [hx', map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun q hq => ?_
      by_contra hne
      exact (Finset.mem_erase.1 hq).1 ((hsupp ⟨_, hcomp q x⟩ q (fun i hi => by
        by_contra h'
        exact hi (if_neg h')) j hne).symm.trans hj)
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at hrest
    exact hrest.symm
  -- the classes of the page from a height on
  set mkd := (boundariesIn d.vecMulLinear ⊤ ⊤).mkQ
  let S : ℕ → Submodule k (homologyIn d.vecMulLinear ⊤ ⊤) := fun p =>
    ((Matrix.heightAtLeast k hJ p).comap (cyclesIn d.vecMulLinear ⊤).subtype).map mkd
  let P : ℕ → Submodule k (homologyIn d.vecMulLinear ⊤ ⊤) := fun p =>
    ((LinearMap.ker (LinearMap.id - Matrix.heightComponent k hJ p)).comap
      (cyclesIn d.vecMulLinear ⊤).subtype).map mkd
  have hdcomp : ∀ p (y : J → k), Matrix.heightComponent k hJ p (y ᵥ* d) =
      (fun j => if hJ j + 1 = p then y j else 0) ᵥ* d := by
    intro p y
    funext j
    simp only [Matrix.heightComponent_apply, Matrix.vecMul, dotProduct]
    split_ifs with hj
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : d i j = 0
      · simp [h0]
      · rw [if_pos (by rw [← hj, hd i j h0])]
    · refine (Finset.sum_eq_zero fun i _ => ?_).symm
      by_cases h0 : d i j = 0
      · simp [h0]
      · rw [if_neg (by rw [← hd i j h0]; exact hj), zero_mul]
  have hSP : ∀ p, finrank k (P p) + finrank k (S (p + 1)) ≤ finrank k (S p) := by
    intro p
    have hdisj : P p ⊓ S (p + 1) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      obtain ⟨y, -, hy⟩ := (Submodule.Quotient.eq _).1 hab
      refine (Submodule.Quotient.mk_eq_zero _).2
        ⟨-fun j => if hJ j + 1 = p then y j else 0, trivial, ?_⟩
      have ha' : Matrix.heightComponent k hJ p a.1 = a.1 := (sub_eq_zero.1 ha).symm
      have hb' : Matrix.heightComponent k hJ p b.1 = 0 := funext fun j => by
        rw [Matrix.heightComponent_apply]
        split_ifs with hj
        · exact hb j (by omega)
        · rfl
      have hy' : y ᵥ* d = b.1 - a.1 := hy
      show (-fun j => if hJ j + 1 = p then y j else 0) ᵥ* d = a.1
      rw [Matrix.neg_vecMul, ← hdcomp, hy', map_sub, hb', ha', zero_sub, neg_neg]
    have hle : P p ⊔ S (p + 1) ≤ S p := by
      refine sup_le (Submodule.map_mono fun z hz => ?_) (Submodule.map_mono fun z hz j hj =>
        hz j (by omega))
      intro j hj
      have hz1 : z.1 - Matrix.heightComponent k hJ p z.1 = 0 := hz
      have hz' := congrFun (sub_eq_zero.1 hz1) j
      exact hz'.trans (by rw [Matrix.heightComponent_apply, if_neg (by omega)])
    have := Submodule.finrank_sup_add_finrank_inf_eq (P p) (S (p + 1))
    rw [hdisj, finrank_bot, add_zero] at this
    have := Submodule.finrank_mono hle
    omega
  -- the classes from a height on
  set mk := (boundariesIn D ⊤ ⊤).mkQ
  let Z : ℕ → Submodule k (cyclesIn D ⊤) := fun p =>
    (levelAtLeast h k p).comap (cyclesIn D ⊤).subtype
  let G : ℕ → Submodule k (homologyIn D ⊤ ⊤) := fun p => (Z p).map mk
  have hzA : ∀ z : cyclesIn D ⊤, z.1 ᵥ* A = 0 := fun z => z.2.1
  have hZ : ∀ p (z : Z p), z.1.1 ∈ levelAtLeast h k p := fun p z => z.2
  have hlead : ∀ p (z : Z p), levelComponent h k p z.1.1 ∈ levelCycles h A k := fun p z =>
    hLmem.2 (by rw [← levelComponent_vecMul hA (hZ p z), hzA, map_zero])
  have hnext : ∀ p (z : Z p), levelComponent h k p z.1.1 ᵥ* levelPart h A 1 +
      levelComponent h k (p + 1) z.1.1 ᵥ* levelPart h A 0 = 0 := fun p z => by
    rw [← levelComponent_succ_vecMul hA (hZ p z), hzA, map_zero]
  have hcyc : ∀ p (z : Z p), Φ ⟨_, hlead p z⟩ ∈ cyclesIn d.vecMulLinear ⊤ := by
    intro p z
    refine mem_cyclesIn.2 ⟨?_, trivial⟩
    rw [Matrix.vecMulLinear_apply, ← hind ⟨_, hlead p z⟩ (hLmem.2 (by
      rw [eq_neg_of_add_eq_zero_left (hnext p z), Matrix.neg_vecMul, Matrix.vecMul_vecMul, h00,
        Matrix.vecMul_zero, neg_zero]))]
    exact hboundary _ ⟨-levelComponent h k (p + 1) z.1.1,
      (eq_neg_of_add_eq_zero_left (hnext p z)).trans (Matrix.neg_vecMul _ _).symm⟩
  have step : ∀ p, Module.Finite k (G (p + 1)) →
      Module.Finite k (G p) ∧ finrank k (G p) ≤ finrank k (P p) + finrank k (G (p + 1)) := by
    intro p hfin
    let ψ : Z p →ₗ[k] homologyIn d.vecMulLinear ⊤ ⊤ := mkd ∘ₗ
      (Φ ∘ₗ ((levelComponent h k p ∘ₗ (cyclesIn D ⊤).subtype ∘ₗ (Z p).subtype).codRestrict
        (levelCycles h A k) (hlead p))).codRestrict (cyclesIn d.vecMulLinear ⊤) (hcyc p)
    have hψP : LinearMap.range ψ ≤ P p := by
      rintro _ ⟨z, rfl⟩
      refine ⟨⟨_, hcyc p z⟩, sub_eq_zero.2 (funext fun j => ?_), rfl⟩
      show Φ ⟨_, hlead p z⟩ j = Matrix.heightComponent k hJ p (Φ ⟨_, hlead p z⟩) j
      rw [Matrix.heightComponent_apply]
      split_ifs with hj
      · rfl
      · by_contra hne
        exact hj (hsupp ⟨_, hlead p z⟩ p (fun i hi => by
          by_contra h'
          exact hi (if_neg h')) j hne)
    obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective _ ψ.range_rangeRestrict
    have hG : G p ≤ LinearMap.range (mk ∘ₗ (Z p).subtype ∘ₗ sec) ⊔ G (p + 1) := by
      rintro _ ⟨z, hz, rfl⟩
      set z₀ : Z p := ⟨z, hz⟩ - sec (ψ.rangeRestrict ⟨z, hz⟩) with hz₀
      have h0 : ψ z₀ = 0 := by
        have h' := congrArg Subtype.val (LinearMap.congr_fun hsec (ψ.rangeRestrict ⟨z, hz⟩))
        rw [hz₀]
        refine ((map_sub ψ _ _).trans ?_)
        rw [sub_eq_zero]
        exact h'.symm
      obtain ⟨y, -, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
      change y ᵥ* d = Φ ⟨_, hlead p z₀⟩ at hy
      -- a preimage one height below
      obtain ⟨x, hx⟩ := hsurj fun j => if hJ j + 1 = p then y j else 0
      obtain ⟨c, hcmem, hcsupp, hcΦ⟩ : ∃ (c : I → R) (hc : c ∈ levelCycles h A k),
          (∀ i, c i ≠ 0 → h i + 1 = p) ∧
            Φ ⟨c, hc⟩ = fun j => if hJ j + 1 = p then y j else 0 := by
        rcases p with _ | q
        · refine ⟨0, zero_mem _, fun i hi => absurd rfl hi, funext fun j => ?_⟩
          rw [show (⟨0, zero_mem _⟩ : levelCycles h A k) = 0 from rfl, map_zero, Pi.zero_apply,
            if_neg (Nat.succ_ne_zero _)]
        · refine ⟨_, hcomp q x, fun i hi => ?_, funext fun j => ?_⟩
          · by_contra h'
            exact hi (if_neg fun h'' => h' (by rw [h'']))
          · by_cases hj : hJ j = q
            · rw [hΦcomp q x j hj, hx]
            · rw [if_neg (by omega)]
              by_contra hne
              exact hj (hsupp ⟨_, hcomp q x⟩ q (fun i hi => by
                by_contra h'
                exact hi (if_neg h')) j hne)
      have hcA1 : c ᵥ* levelPart h A 1 ∈ levelCycles h A k := hLmem.2 (by
        rw [Matrix.vecMul_vecMul, eq_neg_of_add_eq_zero_right h01, Matrix.vecMul_neg,
          ← Matrix.vecMul_vecMul, hLmem.1 hcmem, Matrix.zero_vecMul, neg_zero])
      obtain ⟨b, hb⟩ := hker (⟨_, hlead p z₀⟩ - ⟨_, hcA1⟩) (by
        rw [map_sub, hind ⟨c, hcmem⟩ hcA1, hcΦ, ← hdcomp, hy, sub_eq_zero]
        funext j
        rw [Matrix.heightComponent_apply]
        split_ifs with hj
        · rfl
        · by_contra hne
          exact hj (hsupp ⟨_, hlead p z₀⟩ p (fun i hi => by
            by_contra h'
            exact hi (if_neg h')) j hne))
      change levelComponent h k p z₀.1.1 - c ᵥ* levelPart h A 1 = b ᵥ* levelPart h A 0 at hb
      set w := c + levelComponent h k p b with hw
      have hwcyc : z₀.1.1 - w ᵥ* A ∈ cyclesIn D ⊤ := mem_cyclesIn.2 ⟨by
        show (z₀.1.1 - w ᵥ* A) ᵥ* A = 0
        rw [Matrix.sub_vecMul, hzA, Matrix.vecMul_vecMul, hAA, Matrix.vecMul_zero, sub_zero],
        trivial⟩
      have hmem : (⟨_, hwcyc⟩ : cyclesIn D ⊤) ∈ Z (p + 1) := by
        intro i hi
        show z₀.1.1 i - (w ᵥ* A) i = 0
        rw [hw, Matrix.add_vecMul, Pi.add_apply]
        have hb' : levelComponent h k p b ∈ levelAtLeast h k p := fun i hi => if_neg (by omega)
        have hcb : levelComponent h k p (levelComponent h k p b) = levelComponent h k p b := by
          funext i'; simp only [levelComponent_apply]; split_ifs <;> rfl
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt | heq
        · rw [hZ p z₀ i hlt, vecMul_mem_levelAtLeast hA hb' i hlt]
          rcases p with _ | q
          · exact absurd hlt (Nat.not_lt_zero _)
          · have hc' : c ∈ levelAtLeast h k q := fun i' hi' => by
              by_contra hne
              exact absurd (hcsupp i' hne) (by omega)
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with hlt' | heq'
            · rw [vecMul_mem_levelAtLeast hA hc' i hlt']; simp
            · have e := congrFun (levelComponent_vecMul hA hc') i
              rw [levelComponent_apply, if_pos heq'] at e
              rw [e, hLmem.1 (hcomp q ⟨c, hcmem⟩)]; simp
        · have hlev : levelComponent h k p (c ᵥ* A) = c ᵥ* levelPart h A 1 := by
            rcases p with _ | q
            · have hc0 : c = 0 := funext fun i' => by
                by_contra hne
                exact Nat.succ_ne_zero _ (hcsupp i' hne)
              simp [hc0]
            · have hc' : c ∈ levelAtLeast h k q := fun i' hi' => by
                by_contra hne
                exact absurd (hcsupp i' hne) (by omega)
              have e1 : levelComponent h k (q + 1) c = 0 := funext fun i' => by
                rw [levelComponent_apply]
                split_ifs with h'
                · by_contra hne
                  exact absurd (hcsupp i' hne) (by omega)
                · rfl
              have e2 : levelComponent h k q c = c := funext fun i' => by
                rw [levelComponent_apply]
                split_ifs with h'
                · rfl
                · by_contra hne
                  exact h' (by have := hcsupp i' (Ne.symm hne); omega)
              rw [levelComponent_succ_vecMul hA hc', e1, e2, Matrix.zero_vecMul, add_zero]
          have e : levelComponent h k p z₀.1.1 = levelComponent h k p (c ᵥ* A) +
              levelComponent h k p (levelComponent h k p b ᵥ* A) := by
            rw [hlev, levelComponent_vecMul hA hb', hcb]
            have e' := congrArg (levelComponent h k p) hb
            rw [map_sub, show levelComponent h k p (b ᵥ* levelPart h A 0) =
              levelComponent h k p b ᵥ* levelPart h A 0 from
              levelComponent_vecMul_levelPart (k := k) 0 p b] at e'
            have e1 : ∀ v : I → R, levelComponent h k p (levelComponent h k p v) =
                levelComponent h k p v := fun v => by
              funext i'; simp only [levelComponent_apply]; split_ifs <;> rfl
            rw [e1, ← hlev, e1, hlev, sub_eq_iff_eq_add'] at e'
            exact e'
          have e' := congrFun e i
          simp only [Pi.add_apply, levelComponent_apply, if_pos heq] at e'
          rw [e', sub_self]
      have hz' : mk z₀.1 ∈ G (p + 1) := by
        refine ⟨_, hmem, (Submodule.Quotient.eq _).2 ⟨-w, trivial, ?_⟩⟩
        show (-w) ᵥ* A = (z₀.1.1 - w ᵥ* A) - z₀.1.1
        rw [Matrix.neg_vecMul, sub_sub_cancel_left]
      refine Submodule.mem_sup.2 ⟨_, ⟨ψ.rangeRestrict ⟨z, hz⟩, rfl⟩, _, hz', ?_⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
      simp [hz₀]
    refine ⟨Submodule.finiteDimensional_of_le hG, ?_⟩
    refine (Submodule.finrank_mono hG).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_)
    refine Nat.add_le_add_right ((LinearMap.finrank_range_le _).trans ?_) _
    exact Submodule.finrank_mono hψP
  -- induction from above
  set N := Finset.univ.sup h + 1 with hN
  have hall : ∀ n, n ≤ N → Module.Finite k (G (N - n)) ∧ finrank k (G (N - n)) ≤
      finrank k (S (N - n)) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hbot : G N = ⊥ := (Submodule.eq_bot_iff _).2 (by
        rintro _ ⟨z, hz, rfl⟩
        rw [show z = 0 from Subtype.ext (funext fun i => hz i
          (Nat.lt_succ_iff.2 (Finset.le_sup (Finset.mem_univ i)))), map_zero])
      rw [Nat.sub_zero, hbot, finrank_bot]
      exact ⟨inferInstance, Nat.zero_le _⟩
    | succ n ih =>
      intro hn
      obtain ⟨hfin, hle⟩ := ih (by omega)
      rw [show N - n = N - (n + 1) + 1 by omega] at hfin hle
      obtain ⟨hfin', hle'⟩ := step _ hfin
      exact ⟨hfin', hle'.trans ((Nat.add_le_add_left hle _).trans (hSP _))⟩
  obtain ⟨hfin, hle⟩ := hall N le_rfl
  rw [Nat.sub_self] at hfin hle
  have htop : G 0 = ⊤ := eq_top_iff.2 fun q _ => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨z, fun i hi => absurd hi (Nat.not_lt_zero _), rfl⟩
  rw [htop] at hfin hle
  refine ⟨Module.Finite.equiv Submodule.topEquiv, ?_⟩
  rw [← finrank_top k (homologyIn D ⊤ ⊤)]
  exact hle.trans (Submodule.finrank_le _)

include hA in
/-- The matrix of the page squares to zero. -/
theorem page_mul_self (hAA : A * A = 0) (Φ : levelCycles h A k →ₗ[k] (J → k))
    (hsurj : Function.Surjective Φ) (d : Matrix J J k)
    (hind : ∀ x : levelCycles h A k,
      ∀ hmem : (x : I → R) ᵥ* levelPart h A 1 ∈ levelCycles h A k, Φ ⟨_, hmem⟩ = Φ x ᵥ* d)
    (hboundary : ∀ x : levelCycles h A k,
      (∃ b : I → R, (x : I → R) = b ᵥ* levelPart h A 0) → Φ x = 0) : d * d = 0 := by
  classical
  obtain ⟨-, h01, h02⟩ := levelPart_mul_levelPart hA hAA
  refine Matrix.ext fun i j => ?_
  obtain ⟨x, hx⟩ := hsurj (Pi.single i 1)
  have hx0 : x.1 ᵥ* levelPart h A 0 = 0 := x.2
  have hmem : ∀ y : levelCycles h A k, y.1 ᵥ* levelPart h A 1 ∈ levelCycles h A k := fun y => by
    show y.1 ᵥ* levelPart h A 1 ᵥ* levelPart h A 0 = 0
    rw [Matrix.vecMul_vecMul, eq_neg_of_add_eq_zero_right h01, Matrix.vecMul_neg,
      ← Matrix.vecMul_vecMul, show y.1 ᵥ* levelPart h A 0 = 0 from y.2, Matrix.zero_vecMul,
      neg_zero]
  have h := hboundary ⟨_, hmem ⟨_, hmem x⟩⟩ ⟨-(x.1 ᵥ* levelPart h A 2), by
    show x.1 ᵥ* levelPart h A 1 ᵥ* levelPart h A 1 = _
    have h' := congrArg (Matrix.vecMul x.1) h02
    simp only [Matrix.vecMul_add, Matrix.vecMul_zero, ← Matrix.vecMul_vecMul, hx0,
      Matrix.zero_vecMul, zero_add] at h'
    rw [Matrix.neg_vecMul]
    exact eq_neg_of_add_eq_zero_left h'⟩
  rw [hind ⟨_, hmem x⟩, hind x, hx, Matrix.vecMul_vecMul, Matrix.single_one_vecMul] at h
  exact congrFun h j

omit hA in
/-- Homology and rank of a square-zero map. -/
theorem finrank_homologyIn_add {f : (J → k) →ₗ[k] (J → k)} (hf : f ∘ₗ f = 0) :
    finrank k (homologyIn f ⊤ ⊤) + 2 * finrank k (LinearMap.range f) = Fintype.card J := by
  have h1 := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h1
  have h2 := Submodule.finrank_quotient_add_finrank (boundariesIn f ⊤ ⊤)
  have hle : LinearMap.range f ≤ cyclesIn f ⊤ := by
    rintro _ ⟨x, rfl⟩
    exact mem_cyclesIn.2 ⟨LinearMap.congr_fun hf x, trivial⟩
  have hb : finrank k (boundariesIn f ⊤ ⊤) = finrank k (LinearMap.range f) := by
    rw [boundariesIn, Submodule.map_top]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hc : finrank k (cyclesIn f ⊤) = finrank k (LinearMap.ker f) := by
    rw [cyclesIn, inf_top_eq]
  show finrank k (cyclesIn f ⊤ ⧸ boundariesIn f ⊤ ⊤) + _ = _
  omega

omit hA in
/-- **The homology is at most that of the part of level zero**, for a finite matrix. -/
theorem finrank_homologyIn_le_heightPart (w : J → ℕ) (d : Matrix J J k) (hdd : d * d = 0)
    (hd : ∀ i j, d i j ≠ 0 → w i ≤ w j) :
    finrank k (homologyIn d.vecMulLinear ⊤ ⊤) ≤
      finrank k (homologyIn (Matrix.heightPart w w 0 d).vecMulLinear ⊤ ⊤) := by
  have h0 : Matrix.heightPart w w 0 d * Matrix.heightPart w w 0 d = 0 := by
    rw [← (Matrix.heightPart_mul (hL := w) hd hd).1, hdd]
    ext i j
    simp [Matrix.heightPart_apply]
  have e1 := finrank_homologyIn_add (f := d.vecMulLinear)
    (LinearMap.ext fun x => by simp [Matrix.vecMul_vecMul, hdd])
  have e2 := finrank_homologyIn_add (f := (Matrix.heightPart w w 0 d).vecMulLinear)
    (LinearMap.ext fun x => by simp [Matrix.vecMul_vecMul, h0])
  have := (Submodule.finrank_mono le_sup_left).trans (Matrix.finrank_sup_map_ker_le (hI := w)
    (hJ := w) hd)
  omega

omit hA in
open scoped Kronecker in
/-- The rank of several copies of a matrix. -/
theorem finrank_range_kronecker_one (K : Matrix J J k) (m : ℕ) :
    finrank k (LinearMap.range (K ⊗ₖ (1 : Matrix (Fin m) (Fin m) k)).vecMulLinear) =
      m * finrank k (LinearMap.range K.vecMulLinear) := by
  classical
  let e : (J × Fin m → k) ≃ₗ[k] (Fin m → J → k) :=
    { toFun := fun w i j => w (j, i)
      invFun := fun w x => w x.2 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmul : ∀ x i, e (x ᵥ* (K ⊗ₖ (1 : Matrix (Fin m) (Fin m) k))) i = e x i ᵥ* K := by
    intro x i
    funext j
    show ∑ y : J × Fin m, x y * (K y.1 j * (1 : Matrix (Fin m) (Fin m) k) y.2 i) =
      ∑ y, x (y, i) * K y j
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [Matrix.one_apply]
  let f : LinearMap.range (K ⊗ₖ (1 : Matrix (Fin m) (Fin m) k)).vecMulLinear →ₗ[k]
      (Fin m → LinearMap.range K.vecMulLinear) :=
    LinearMap.pi fun i => (LinearMap.proj i ∘ₗ e.toLinearMap ∘ₗ Submodule.subtype _).codRestrict _
      fun w => by
        obtain ⟨_, x, rfl⟩ := w
        exact ⟨e x i, (hmul x i).symm⟩
  have hf : Function.Bijective f := by
    refine ⟨fun w w' h => Subtype.ext (e.injective (funext fun i =>
      congrArg Subtype.val (congrFun h i))), fun g => ?_⟩
    choose x hx using fun i => (g i).2
    refine ⟨⟨_, e.symm x, rfl⟩, funext fun i => Subtype.ext ?_⟩
    show e (e.symm x ᵥ* _) i = _
    rw [hmul, e.apply_symm_apply]
    exact hx i
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end FarFloer.KhovanovRank

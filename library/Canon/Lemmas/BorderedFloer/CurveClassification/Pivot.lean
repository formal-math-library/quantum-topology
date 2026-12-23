/-
An acyclic strictly triangular differential is conjugate to a matching.
-/
import Canon.Lemmas.BorderedFloer.CurveClassification.Graded

/-!
# Pivots

Over the field with two elements, an acyclic differential that strictly raises the side of a
corner is conjugate by a triangular matrix to a perfect matching of corners on different sides.
The basis is found without induction: fix a linear order of the corners refining the sides; for
every leading corner `l` of a cycle take a chain of latest possible leading corner whose boundary
leads at `l`.  These leading corners pair the corners, and the chains with their boundaries form
a unitriangular change of basis.

## Main definitions

* `BorderedFloer.CurveClassification.HasLead`: the first corner in the support of a vector.

## Main statements

* `BorderedFloer.CurveClassification.exists_pivot`: the conjugation to a matching.
-/

namespace BorderedFloer.CurveClassification

open Matrix

variable {I : Type*} {b : I → ℕ}

/-- The first corner in the support of a vector, for the order `b`, is `i`. -/
def HasLead (b : I → ℕ) (x : I → ZMod 2) (i : I) : Prop :=
  x i = 1 ∧ ∀ j, b j < b i → x j = 0

/-- A nonzero vector has a first corner. -/
theorem exists_hasLead [Fintype I] [DecidableEq I] {x : I → ZMod 2} (hx : x ≠ 0) :
    ∃ i, HasLead b x i := by
  have hne : (Finset.univ.filter fun i => x i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact ⟨i, by simpa using hi⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ b hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
  exact ⟨i, Fin.eq_one_of_ne_zero _ hi, fun j hj => by_contra fun h => (hmin j h).not_gt hj⟩

/-- The first corner of a vector is unique. -/
theorem HasLead.unique (hb : Function.Injective b) {x : I → ZMod 2} {i j : I}
    (hi : HasLead b x i) (hj : HasLead b x j) : i = j := by
  refine hb (le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_))
  · exact one_ne_zero (hj.1.symm.trans (hi.2 j h))
  · exact one_ne_zero (hi.1.symm.trans (hj.2 i h))

/-- Adding a vector that starts later keeps the first corner. -/
theorem HasLead.add_of_lt {x y : I → ZMod 2} {i j : I} (hi : HasLead b x i)
    (hj : HasLead b y j) (h : b i < b j) : HasLead b (x + y) i :=
  ⟨by simp [hi.1, hj.2 i h], fun k hk => by simp [hi.2 k hk, hj.2 k (hk.trans h)]⟩

/-- Two vectors with the same first corner have a sum that starts later, unless it is zero. -/
theorem HasLead.lt_of_add (hb : Function.Injective b) {x y : I → ZMod 2} {i j : I}
    (hx : HasLead b x i) (hy : HasLead b y i) (hj : HasLead b (x + y) j) : b i < b j := by
  rcases lt_trichotomy (b i) (b j) with h | h | h
  · exact h
  · obtain rfl := hb h
    exact absurd hj.1 (by rw [Pi.add_apply, hx.1, hy.1]; decide)
  · exact absurd hj.1 (by rw [Pi.add_apply, hx.2 j h, hy.2 j h]; decide)

variable [Fintype I] [DecidableEq I]

open Classical in
/-- An acyclic differential strictly raising the side is conjugate by a matrix triangular for the
sides to a matching of corners on different sides. -/
theorem exists_pivot (s : I → Fin 4) {d e : Matrix I I (ZMod 2)}
    (hd : ∀ i j, ¬ s i < s j → d i j = 0) (hdd : d * d = 0) (hde : d * e + e * d = 1) :
    ∃ (π : Equiv.Perm I) (P : (Matrix I I (ZMod 2))ˣ), (∀ i, π (π i) = i) ∧
      (∀ i, s (π i) ≠ s i) ∧ P.val.BlockTriangular s ∧
      P.val * d * (↑(P⁻¹) : Matrix I I (ZMod 2)) =
        Matrix.of fun i j => if j = π i ∧ s i < s j then (1 : ZMod 2) else 0 := by
  -- a linear order refining the sides
  let idx := Fintype.equivFin I
  let b : I → ℕ := fun i => (s i).val * Fintype.card I + (idx i).val
  have hsb : ∀ i j, s i < s j → b i < b j := fun i j h => by
    have h1 : ((s i).val + 1) * Fintype.card I ≤ (s j).val * Fintype.card I :=
      Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at h1
    have := (idx i).isLt
    simp only [b]
    omega
  have hb : Function.Injective b := fun i j h => by
    rcases lt_trichotomy (s i) (s j) with h' | h' | h'
    · exact absurd h (hsb i j h').ne
    · refine idx.injective (Fin.ext ?_)
      simp only [b, h'] at h
      omega
    · exact absurd h.symm (hsb j i h').ne
  have hbs : ∀ i j, b i ≤ b j → s i ≤ s j := fun i j h =>
    le_of_not_gt fun h' => (hsb j i h').not_ge h
  have hcyc : ∀ x, (x ᵥ* d) ᵥ* d = 0 := fun x => by rw [vecMul_vecMul, hdd, vecMul_zero]
  -- the leading corners of cycles
  let L : I → Prop := fun i => ∃ y, y ᵥ* d = 0 ∧ HasLead b y i
  have hL : ∀ x i, x ᵥ* d ≠ 0 → HasLead b (x ᵥ* d) i → L i := fun x i _ h => ⟨_, hcyc x, h⟩
  -- for each of them a chain of latest start whose boundary starts there
  have hbest : ∀ l : {i // L i}, ∃ i x, HasLead b x i ∧ HasLead b (x ᵥ* d) l.1 ∧
      ∀ j y, HasLead b y j → HasLead b (y ᵥ* d) l.1 → b j ≤ b i := by
    rintro ⟨l, y, hy, hyl⟩
    have hx : (y ᵥ* e) ᵥ* d = y := by
      have h1 : y ᵥ* (d * e + e * d) = y := by rw [hde, vecMul_one]
      rwa [vecMul_add, ← vecMul_vecMul, ← vecMul_vecMul, hy, zero_vecMul, zero_add] at h1
    have hne : (Finset.univ.filter fun i =>
        ∃ x, HasLead b x i ∧ HasLead b (x ᵥ* d) l).Nonempty := by
      obtain ⟨i, hi⟩ := exists_hasLead (b := b) (x := y ᵥ* e) fun h =>
        one_ne_zero (α := ZMod 2) (hyl.1.symm.trans (by rw [← hx, h, zero_vecMul]; rfl))
      exact ⟨i, by simpa using ⟨_, hi, hx.symm ▸ hyl⟩⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ b hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmax
    obtain ⟨x, h1, h2⟩ := hi
    exact ⟨i, x, h1, h2, fun j z hz hzl => hmax j ⟨z, hz, hzl⟩⟩
  choose g x hx hxd hmax using hbest
  -- such a chain starts at no leading corner of a cycle
  have hg : ∀ l, ¬ L (g l) := by
    rintro l ⟨k, hk, hkl⟩
    have himg : (x l + k) ᵥ* d = x l ᵥ* d := by rw [add_vecMul, hk, add_zero]
    obtain ⟨j, hj⟩ := exists_hasLead (b := b) (x := x l + k) fun h =>
      one_ne_zero (α := ZMod 2) ((hxd l).1.symm.trans (by rw [← himg, h, zero_vecMul]; rfl))
    exact (hmax l j _ hj (himg.symm ▸ hxd l)).not_gt ((hx l).lt_of_add hb hkl hj)
  let g' : {i // L i} → {i // ¬ L i} := fun l => ⟨g l, hg l⟩
  have hinj : Function.Injective g' := by
    intro l l' h
    have hgg : g l = g l' := congrArg Subtype.val h
    by_contra hne
    wlog hlt : b l.1 < b l'.1 generalizing l l'
    · exact this h.symm hgg.symm (Ne.symm hne) ((le_of_not_gt hlt).lt_of_ne fun e =>
        hne (Subtype.ext (hb e.symm)))
    have himg : HasLead b ((x l + x l') ᵥ* d) l.1 := by
      rw [add_vecMul]; exact (hxd l).add_of_lt (hxd l') hlt
    obtain ⟨j, hj⟩ := exists_hasLead (b := b) (x := x l + x l') fun e =>
      one_ne_zero (α := ZMod 2) (himg.1.symm.trans (by rw [e, zero_vecMul]; rfl))
    exact (hmax l j _ hj himg).not_gt ((hx l).lt_of_add hb (hgg ▸ hx l') hj)
  have hsurj : Function.Surjective g' := by
    rintro ⟨i, hi⟩
    -- the latest boundary of a chain starting at `i`
    have hstart : ∀ z, HasLead b z i → z ᵥ* d ≠ 0 := fun z hz h => hi ⟨z, h, hz⟩
    have hne : (Finset.univ.filter fun m =>
        ∃ z, HasLead b z i ∧ HasLead b (z ᵥ* d) m).Nonempty := by
      have h1 : HasLead b (Pi.single i 1) i := ⟨by simp, fun j hj =>
        Pi.single_eq_of_ne (fun e => hj.ne (congrArg b e)) _⟩
      obtain ⟨m, hm⟩ := exists_hasLead (b := b) (hstart _ h1)
      exact ⟨m, by simpa using ⟨_, h1, hm⟩⟩
    obtain ⟨m, hm, hmaxm⟩ := Finset.exists_max_image _ b hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hmaxm
    obtain ⟨z, hz, hzm⟩ := hm
    let l : {i // L i} := ⟨m, hL z m (hstart z hz) hzm⟩
    refine ⟨l, Subtype.ext (hb (le_antisymm (le_of_not_gt fun hlt => ?_) (hmax l i z hz hzm)))⟩
    have hsum : HasLead b (z + x l) i := hz.add_of_lt (hx l) hlt
    obtain ⟨m', hm'⟩ := exists_hasLead (b := b) (hstart _ hsum)
    refine (hmaxm m' ⟨_, hsum, hm'⟩).not_gt (HasLead.lt_of_add hb hzm (hxd l) ?_)
    rwa [← add_vecMul]
  let E : {i // L i} ≃ {i // ¬ L i} := Equiv.ofBijective g' ⟨hinj, hsurj⟩
  let p : I → I := fun i => if h : L i then g ⟨i, h⟩ else (E.symm ⟨i, h⟩).1
  have hp : ∀ i, p (p i) = i := by
    intro i
    by_cases h : L i
    · have h1 : p i = g ⟨i, h⟩ := dif_pos h
      rw [h1]
      show dite _ _ _ = _
      rw [dif_neg (hg _)]
      exact congrArg Subtype.val (E.symm_apply_apply ⟨i, h⟩)
    · have h1 : p i = (E.symm ⟨i, h⟩).1 := dif_neg h
      rw [h1]
      show dite _ _ _ = _
      rw [dif_pos (E.symm ⟨i, h⟩).2]
      exact congrArg Subtype.val (E.apply_symm_apply ⟨i, h⟩)
  have hside : ∀ l : {i // L i}, s (g l) < s l.1 := fun l => by
    by_contra h
    refine one_ne_zero (α := ZMod 2) ((hxd l).1.symm.trans (Finset.sum_eq_zero fun k _ => ?_))
    by_cases hk : b k < b (g l)
    · rw [(hx l).2 k hk, zero_mul]
    · show x l k * d k l.1 = 0
      rw [hd k l.1 fun h' => h ((hbs _ _ (le_of_not_gt hk)).trans_lt h'), mul_zero]
  -- the new basis
  let f : I → I → ZMod 2 := fun i =>
    if h : L i then x ⟨i, h⟩ ᵥ* d else x (E.symm ⟨i, h⟩)
  have hf : ∀ i, HasLead b (f i) i := by
    intro i
    simp only [f]
    split_ifs with h
    · exact hxd ⟨i, h⟩
    · convert hx (E.symm ⟨i, h⟩) using 1
      exact (congrArg Subtype.val (E.apply_symm_apply ⟨i, h⟩)).symm
  have hfd : ∀ i, f i ᵥ* d = if s i < s (p i) then f (p i) else 0 := by
    intro i
    by_cases h : L i
    · have h1 : p i = g ⟨i, h⟩ := dif_pos h
      rw [if_neg (by rw [h1]; exact (hside ⟨i, h⟩).not_gt)]
      simp only [f, dif_pos h, hcyc]
    · have h1 : p i = (E.symm ⟨i, h⟩).1 := dif_neg h
      have h2 : g (E.symm ⟨i, h⟩) = i := congrArg Subtype.val (E.apply_symm_apply ⟨i, h⟩)
      have h3 := hside (E.symm ⟨i, h⟩)
      rw [h2] at h3
      rw [if_pos (by rw [h1]; exact h3), h1]
      simp only [f, dif_neg h, dif_pos (E.symm ⟨i, h⟩).2, Subtype.coe_eta]
  have htri : (Matrix.of f).BlockTriangular b := fun i j h => (hf i).2 j h
  obtain ⟨P, hP⟩ := isUnit_of_diag_eq_one htri fun i j h => by
    obtain rfl := hb h
    rw [Matrix.of_apply, (hf i).1, one_apply_eq]
  refine ⟨Function.Involutive.toPerm p hp, P, hp, fun i h => ?_, ?_, ?_⟩
  · replace h : s (p i) = s i := h
    by_cases hi : L i
    · exact (hside ⟨i, hi⟩).ne (by rwa [show p i = g ⟨i, hi⟩ from dif_pos hi] at h)
    · have h2 : g (E.symm ⟨i, hi⟩) = i := congrArg Subtype.val (E.apply_symm_apply ⟨i, hi⟩)
      have h3 := hside (E.symm ⟨i, hi⟩)
      rw [h2] at h3
      exact h3.ne' (by rwa [show p i = (E.symm ⟨i, hi⟩).1 from dif_neg hi] at h)
  · exact fun i j h => hP ▸ (hf i).2 j (hsb j i h)
  · set M : Matrix I I (ZMod 2) :=
      Matrix.of fun i j => if j = Function.Involutive.toPerm p hp i ∧ s i < s j then 1 else 0
      with hM
    have hπ : ∀ i, Function.Involutive.toPerm p hp i = p i := fun _ => rfl
    have key : P.val * d = M * P.val := by
      rw [hP]
      ext i j
      rw [show (Matrix.of f * d) i j = (f i ᵥ* d) j from rfl, hfd, Matrix.mul_apply,
        Finset.sum_eq_single (p i)]
      · by_cases h : s i < s (p i) <;> simp [hM, hπ, h]
      · intro k _ hk
        simp [hM, hπ, hk]
      · simp
    rw [key, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

end BorderedFloer.CurveClassification

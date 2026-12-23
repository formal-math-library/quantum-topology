/-
The coefficients of surgery shifts are determined by the class of the line.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Glue.Changemaker

/-!
# The class of the shifts determines the coefficients

Two systems of surgery shifts on one lattice along congruent covectors, or opposite ones, have the
same coefficients.  Reversing a string exchanges the pairing with the tail numerators and the
weighted sum by the head numerators, so the changemaker of a lens space surgery gives shifts on
one of the two strings along a covector whose pairing is the class of the Berge list.  A second
knot with shifts along that class has therefore the same coefficients.

## Main results

* `FarFloer.LensSpace.HasShifts.apply_min_eq`: the coefficients from the class.
* `FarFloer.LensSpace.HasShifts.neg`, `FarFloer.LensSpace.HasShifts.reverse`.
* `FarFloer.LensSpace.exists_hasShifts_bergeParameter`: shifts along the class of the Berge list.
-/

open Matrix Finset Greene

namespace FarFloer.LensSpace

variable {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} {p : ℕ} {ν ν' ξ₀ ξ₀' : Fin n → ℤ} {V V' : ℕ → ℕ}

/-- The shifts of a class depend on the covector modulo twice the image of the matrix. -/
theorem shiftSet_add_mulVec (ξ z : Fin n → ℤ) :
    shiftSet G (ξ + (2 : ℤ) • (G *ᵥ z)) = shiftSet G ξ := by
  ext r
  constructor <;> rintro ⟨y, rfl⟩
  · exact ⟨z + y, by rw [mulVec_add, smul_add, add_assoc]⟩
  · exact ⟨y - z, by rw [mulVec_sub, smul_sub, add_assoc, add_sub_cancel]⟩

/-- The chain matrix of a reversed string. -/
theorem chainMatrix_submatrix_rev (l : List ℤ) :
    (chainMatrix l).submatrix (Fin.revPerm.trans (finCongr l.length_reverse))
      (Fin.revPerm.trans (finCongr l.length_reverse)) = chainMatrix l.reverse := by
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  simp only [List.length_reverse] at ha hb
  simp only [chainMatrix, submatrix_apply, of_apply, Equiv.trans_apply, Fin.revPerm_apply,
    finCongr_apply, List.get_eq_getElem, Fin.ext_iff, Fin.val_cast, Fin.val_rev,
    List.length_reverse, List.getElem_reverse]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

namespace HasShifts

/-- A covector of pairing `0` modulo one with `ν` and the origin of the shifts. -/
theorem exists_origin (h : HasShifts G p ν ξ₀ V) (hG : G.IsSymm) (hdet : G.det = (p : ℤ))
    (hp : 2 ≤ p) : ∃ (m : ℤ) (z₀ : Fin n → ℤ), invPairing G ν ν + 1 / (p : ℚ) = m ∧
      ξ₀ = G *ᵥ z₀ ∧ Even (z₀ ⬝ᵥ ν + m + 1) ∧ (∃ y, (p : ℤ) • ν = G *ᵥ y) ∧
      ∀ η : Fin n → ℤ, ∃ (y : Fin n → ℤ) (t : ℤ), η = G *ᵥ y + t • ν := by
  have hd : G.det ≠ 0 := by rw [hdet]; exact_mod_cast (by omega : p ≠ 0)
  have hp0 : 0 < p := by omega
  obtain ⟨m, s, hm, hs, hsm⟩ := h.exists_glueInt hG hd hp
  obtain ⟨σ, -, -, hpν⟩ := exists_glue_normal hG hdet hp0 hm
  have hu : IsUnit (glueMatrix G ν m).det := by rw [det_glueMatrix hdet hp0 hm]; exact isUnit_one
  have hsol : ∀ (η : Fin n → ℤ) (a : ℤ), ∃ x : Fin n ⊕ Unit → ℤ,
      glueMatrix G ν m *ᵥ x = Sum.elim η fun _ => a := fun η a =>
    ⟨(glueMatrix G ν m)⁻¹ *ᵥ Sum.elim η fun _ => a, by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]⟩
  obtain ⟨x, hx⟩ := hsol ξ₀ s
  have ht : x (Sum.inr ()) = -(p : ℤ) := by
    have := (glue_square hG hdet hp0 hm hx).2
    rw [hs] at this
    qify
    field_simp at this
    linarith
  rw [glueMatrix_mulVec] at hx
  have hξ : G *ᵥ (x ∘ Sum.inl) + x (Sum.inr ()) • ν = ξ₀ := funext fun i => congrFun hx (Sum.inl i)
  have hx₀ : ξ₀ = G *ᵥ (x ∘ Sum.inl + σ ∘ Sum.inl) := by
    rw [← hξ, ht, neg_smul, hpν, mulVec_add, mulVec_neg, neg_neg]
  refine ⟨m, x ∘ Sum.inl + σ ∘ Sum.inl, hm, hx₀, ?_, ⟨_, hpν⟩, fun η => ?_⟩
  · have e : ((((x ∘ Sum.inl + σ ∘ Sum.inl) ⬝ᵥ ν : ℤ)) : ℚ) = invPairing G ξ₀ ν := by
      rw [hx₀, invPairing_comm hG, invPairing_mulVec_right hd, dotProduct_comm]
    rw [hs] at e
    have e' : (x ∘ Sum.inl + σ ∘ Sum.inl) ⬝ᵥ ν = s + 1 := by exact_mod_cast e
    rw [e', show s + 1 + m + 1 = s + m + 2 by ring]
    exact hsm.add even_two
  · obtain ⟨y, hy⟩ := hsol η 0
    rw [glueMatrix_mulVec] at hy
    exact ⟨_, _, funext fun i => (congrFun hy (Sum.inl i)).symm⟩

/-- **The coefficients are determined by the class.** -/
theorem apply_min_eq (h : HasShifts G p ν ξ₀ V) (h' : HasShifts G p ν' ξ₀' V') (hG : G.IsSymm)
    (hdet : G.det = (p : ℤ)) (hp : 2 ≤ p) (hν : ∃ z, ν' = ν + G *ᵥ z) {i : ℕ} (hi : i ≤ p) :
    V (min i (p - i)) = V' (min i (p - i)) := by
  have hd : G.det ≠ 0 := by rw [hdet]; exact_mod_cast (by omega : p ≠ 0)
  obtain ⟨z, rfl⟩ := hν
  obtain ⟨m, z₀, hm, hz₀, hev, ⟨σ, hσ⟩, hgen⟩ := h.exists_origin hG hdet hp
  obtain ⟨m', z₀', hm', hz₀', hev', -, -⟩ := h'.exists_origin hG hdet hp
  -- the two origins differ by twice a vector of the image
  have hmm : m' = m + 2 * (ν ⬝ᵥ z) + z ⬝ᵥ G *ᵥ z := by
    have e := invPairing_add_smul_self hG 1 ν (G *ᵥ z)
    rw [one_smul, invPairing_mulVec_right hd, invPairing_mulVec_right hd,
      dotProduct_comm (G *ᵥ z)] at e
    have : (m' : ℚ) = m + 2 * (ν ⬝ᵥ z : ℤ) + (z ⬝ᵥ G *ᵥ z : ℤ) := by
      rw [← hm, ← hm', e]; push_cast; ring
    exact_mod_cast this
  set d := z₀' - z₀ with hd'
  have hgd : ∀ j, ∃ η : ℤ, (G *ᵥ d) j = η + η := fun j => by
    have := (h'.even_add_diag j).sub (h.even_add_diag j)
    rwa [add_sub_add_right_eq_sub, hz₀, hz₀', ← Pi.sub_apply, ← mulVec_sub] at this
  choose η hη using hgd
  obtain ⟨y, t, hyt⟩ := hgen η
  have hdy : G *ᵥ (d - (2 : ℤ) • y) = (2 * t) • ν := by
    rw [mulVec_sub, mulVec_smul]
    funext j
    have e := congrFun hyt j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hη]
    linarith
  have hpar : Even (d ⬝ᵥ ν) := by
    have hz : Even (ξ₀' ⬝ᵥ z + z ⬝ᵥ G *ᵥ z) :=
      even_dotProduct_add_dotProduct_mulVec hG h'.even_add_diag z
    obtain ⟨a, ha⟩ := hev
    obtain ⟨b, hb⟩ := hev'
    obtain ⟨c, hc⟩ := hz
    have e : z₀' ⬝ᵥ G *ᵥ z = ξ₀' ⬝ᵥ z := by
      rw [hz₀', dotProduct_mulVec, ← mulVec_transpose, hG.eq]
    rw [dotProduct_add, e, hmm] at hb
    refine ⟨b - a - c - ν ⬝ᵥ z, ?_⟩
    rw [hd', sub_dotProduct]
    linarith
  obtain ⟨j, hj⟩ : ∃ j : ℤ, 2 * t = p * (2 * j) := by
    obtain ⟨a, ha⟩ := hpar
    have e : ((((d - (2 : ℤ) • y) ⬝ᵥ ν : ℤ)) : ℚ) = 2 * t * (m - 1 / (p : ℚ)) := by
      rw [dotProduct_comm, ← invPairing_mulVec_right hd, hdy, invPairing_smul_right,
        show invPairing G ν ν = m - 1 / (p : ℚ) by linarith]
      push_cast; ring
    have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [sub_dotProduct, smul_dotProduct, ha, smul_eq_mul] at e
    push_cast at e
    refine ⟨t * m - a + y ⬝ᵥ ν, ?_⟩
    qify
    field_simp at e
    linarith
  have ht : t = p * j := by linarith [hj]
  have hy' : ξ₀' = ξ₀ + (2 : ℤ) • (G *ᵥ (y + j • σ)) := by
    rw [mulVec_add, mulVec_smul, ← hσ, smul_smul, mul_comm j, ← ht, ← hyt]
    funext i
    have := hη i
    rw [hd', mulVec_sub, Pi.sub_apply, ← hz₀, ← hz₀'] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have e : ξ₀' + (2 * (i : ℤ)) • (ν + G *ᵥ z) =
      ξ₀ + (2 * (i : ℤ)) • ν + (2 : ℤ) • (G *ᵥ (y + j • σ + (i : ℤ) • z)) := by
    simp only [hy', mulVec_add, mulVec_smul]
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 := h'.isGreatest i hi
  rw [e, shiftSet_add_mulVec] at h1
  have := (h.isGreatest i hi).unique h1
  have : (V (min i (p - i)) : ℚ) = V' (min i (p - i)) := by linarith
  exact_mod_cast this

/-- The opposite covector carries the same shifts. -/
theorem neg (h : HasShifts G p ν ξ₀ V) (hG : G.IsSymm) (hdet : G.det = (p : ℤ)) (hp : 2 ≤ p) :
    HasShifts G p (-ν) ξ₀ V := by
  obtain ⟨-, -, -, -, -, ⟨σ, hσ⟩, -⟩ := h.exists_origin hG hdet hp
  refine ⟨h.even_add_diag, fun i hi => ?_⟩
  have h1 := h.isGreatest (p - i) (Nat.sub_le _ _)
  have e : ξ₀ + (2 * ((p - i : ℕ) : ℤ)) • ν =
      ξ₀ + (2 * (i : ℤ)) • -ν + (2 : ℤ) • (G *ᵥ σ) := by
    rw [← hσ, Nat.cast_sub hi]
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [e, shiftSet_add_mulVec, Nat.sub_sub_self hi, min_comm, Nat.cast_sub hi] at h1
  convert h1 using 2
  ring

/-- The shifts with the indices permuted. -/
theorem submatrix (h : HasShifts G p ν ξ₀ V) {m : ℕ} (φ : Fin m ≃ Fin n) :
    HasShifts (G.submatrix φ φ) p (ν ∘ φ) (ξ₀ ∘ φ) V := by
  obtain rfl : m = n := by simpa using Fintype.card_congr φ
  refine ⟨fun j => h.even_add_diag (φ j), fun i hi => ?_⟩
  convert h.isGreatest i hi using 1
  have hmul : ∀ y : Fin m → ℤ, G.submatrix φ φ *ᵥ (y ∘ φ) = (G *ᵥ y) ∘ φ := fun y => by
    rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hinv : ∀ y : Fin m → ℤ,
      invPairing (G.submatrix φ φ) (y ∘ φ) (y ∘ φ) = invPairing G y y := fun y => by
    simp only [invPairing, ← submatrix_map, inv_submatrix_equiv]
    rw [show (fun j => ((y ∘ φ) j : ℚ)) = (fun j => (y j : ℚ)) ∘ φ from rfl,
      submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
      comp_equiv_dotProduct_comp_equiv]
  ext r
  constructor <;> rintro ⟨z, rfl⟩
  · obtain ⟨z, rfl⟩ : ∃ z', z = z' ∘ φ := ⟨z ∘ φ.symm, by ext; simp⟩
    exact ⟨z, by rw [hmul, ← hinv]; rfl⟩
  · exact ⟨z ∘ φ, by rw [hmul, ← hinv]; rfl⟩

/-- The shifts on the reversed string. -/
theorem reverse {l : List ℤ} {ν ξ₀ : Fin l.length → ℤ}
    (h : HasShifts (chainMatrix l) p ν ξ₀ V) :
    HasShifts (chainMatrix l.reverse) p (ν ∘ Fin.cast l.length_reverse ∘ Fin.rev)
      (ξ₀ ∘ Fin.cast l.length_reverse ∘ Fin.rev) V := by
  have h' := h.submatrix (Fin.revPerm.trans (finCongr l.length_reverse))
  rwa [chainMatrix_submatrix_rev] at h'

end HasShifts

/-- The pairing with the tail numerators of a reversed string is the weighted sum by the head
numerators. -/
theorem firstPairing_reverse (l : List ℤ) (η : Fin l.length → ℤ) :
    firstPairing l.reverse (η ∘ Fin.cast l.length_reverse ∘ Fin.rev) =
      ∑ i : Fin l.length, num (l.take i) * η i := by
  rw [firstPairing, dotProduct, ← Equiv.sum_comp (Fin.revPerm.trans (finCongr l.length_reverse))
    fun i : Fin l.length => num (l.take i) * η i]
  refine sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  simp only [List.length_reverse] at hi
  simp only [Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply,
    tailNums, List.drop_reverse, num_reverse]
  congr 3
  simp only [Fin.val_cast, Fin.val_rev, List.length_reverse]

/-- Congruent pairings differ by the image of the chain matrix. -/
theorem exists_eq_add_mulVec_of_modEq {l : List ℤ} {ν ν' : Fin l.length → ℤ}
    (h : firstPairing l ν ≡ firstPairing l ν' [ZMOD num l]) :
    ∃ z, ν' = ν + chainMatrix l *ᵥ z := by
  obtain ⟨z, hz⟩ := exists_mulVec_eq_of_dvd_firstPairing (ν' - ν) (by
    rw [firstPairing, dotProduct_sub]
    exact Int.modEq_iff_dvd.1 h)
  exact ⟨z, by rw [← hz, add_sub_cancel]⟩

/-- **Shifts along the class of the Berge list.**  From the least squares of a lens space surgery:
some `(p, k)` is on the Berge list and for one of the two strings of the lens space the shifts
hold along a covector of pairing `k`, with `q' k² ≡ -1` for the denominator `q'` of the other. -/
theorem exists_hasShifts_bergeParameter {l : List ℤ} (hl : ∀ b ∈ l, (2 : ℤ) ≤ b)
    (hnum : num l = (p : ℤ)) (hp : 2 ≤ p) {N₀ a : ℤ} (hN : Even (N₀ + num l + den l + 1)) {g : ℕ}
    (hV : Antitone V) (hg : IsLeast {i | V i = 0} g)
    (h : ∀ i : ℕ, i ≤ p → leastSquare l (N₀ + 2 * a * i) =
      l.length + 1 - (2 * (i : ℚ) - p) ^ 2 / p + 8 * V (min i (p - i))) :
    ∃ (l' : List ℤ) (ν ξ : Fin l'.length → ℤ), (l' = l ∨ l' = l.reverse) ∧
      HasShifts (chainMatrix l') p ν ξ V ∧ IsBergeParameter p (firstPairing l' ν) ∧
      (p : ℤ) ∣ den l'.reverse * firstPairing l' ν ^ 2 + 1 := by
  obtain ⟨-, -, -, -, -, l₁, ν₁, ξ₁, k, hl₁, hs, hk, hdvd, hsum⟩ :=
    exists_changemaker_of_leastSquare hl hnum hp hN hV hg h
  have hl' : l₁.reverse = l ∨ l₁.reverse = l.reverse := by
    rcases hl₁ with e | e <;> simp [e]
  rcases hsum with hsum | hsum
  · refine ⟨l₁.reverse, _, _, hl', hs.reverse, ?_, ?_⟩
    · rwa [firstPairing_reverse, ← hsum]
    · rwa [firstPairing_reverse, ← hsum, List.reverse_reverse]
  · have htwo : ∀ b ∈ l₁.reverse, (2 : ℤ) ≤ b := fun b hb => by
      rcases hl₁ with e | e <;> subst e <;> simp at hb <;> exact hl b hb
    have hdet : (chainMatrix l₁.reverse).det = (p : ℤ) := by
      rcases hl' with e | e <;> rw [det_chainMatrix, e] <;> simp [num_reverse, hnum]
    refine ⟨l₁.reverse, -(ν₁ ∘ Fin.cast l₁.length_reverse ∘ Fin.rev), _, hl',
      hs.reverse.neg (isSymm_and_pos_chainMatrix htwo).1 hdet hp, ?_, ?_⟩
    all_goals rw [show firstPairing l₁.reverse (-(ν₁ ∘ Fin.cast l₁.length_reverse ∘ Fin.rev)) =
        -firstPairing l₁.reverse (ν₁ ∘ Fin.cast l₁.length_reverse ∘ Fin.rev) from
          dotProduct_neg _ _, firstPairing_reverse, ← hsum]
    · exact hk
    · rwa [List.reverse_reverse]

end FarFloer.LensSpace

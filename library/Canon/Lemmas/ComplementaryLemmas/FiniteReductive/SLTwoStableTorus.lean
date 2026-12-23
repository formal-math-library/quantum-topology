import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoFrobenius
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoSplitting

/-!
# The tori of `SL₂` stable under Frobenius

Over an algebraically closed field of characteristic `p` let Frobenius raise the entries of the
matrices of `SL₂` to the power `q = p ^ f`. A torus of `SL₂` that is stable under Frobenius is
conjugate to the diagonal torus by a matrix that Frobenius fixes (a split torus) or multiplies by
the Weyl element (the other kind).

## Main definitions

* `ComplementaryLemmas.SLTwoFrobenius.diagHom`, `upperHom`, `weyl`: the diagonal matrices, the upper
  unitriangular matrices and the Weyl element.

## Main results

* `ComplementaryLemmas.SLTwoFrobenius.exists_conj_of_stable`: the two kinds of stable tori, for every
  splitting of `SL₂` and every base of its roots.
-/

noncomputable section

open scoped MatrixGroups
open HopfAlgebra HopfAlgebra.SLTwo Matrix

namespace ComplementaryLemmas.SLTwoFrobenius

section Matrices

variable {k : Type*} [Field k]

/-- The diagonal matrix with the entries `a` and `a⁻¹`. -/
def diagHom : kˣ →* SL(2, k) where
  toFun a := ⟨!![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)], by simp⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := Subtype.ext <| by
    show _ = !![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)] * !![(b : k), 0; 0, ((b⁻¹ : kˣ) : k)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- The upper unitriangular matrix with the entry `b`. -/
def upperHom : Multiplicative k →* SL(2, k) where
  toFun b := ⟨!![1, b.toAdd; 0, 1], by simp⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := Subtype.ext <| by
    show _ = !![1, a.toAdd; 0, 1] * !![1, b.toAdd; 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- The matrix with the rows `0, -1` and `1, 0`. -/
def weyl : SL(2, k) := ⟨!![0, -1; 1, 0], by simp⟩

/-- The entries of a diagonal matrix. -/
theorem coe_diagHom (a : kˣ) : (diagHom a).1 = !![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)] := rfl

/-- The entries of an upper unitriangular matrix. -/
theorem coe_upperHom (b : Multiplicative k) : (upperHom b).1 = !![1, b.toAdd; 0, 1] := rfl

/-- A diagonal matrix scales the entry of an upper unitriangular matrix. -/
theorem diagHom_mul_upperHom (a : kˣ) (b : k) :
    diagHom a * upperHom (.ofAdd b) = upperHom (.ofAdd ((a : k) ^ 2 * b)) * diagHom a := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_diagHom, coe_upperHom,
    coe_upperHom]
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp
    field_simp
  · simp
  · simp

/-- A matrix that conjugates a diagonal matrix with distinct entries to a diagonal matrix is
diagonal or has zero diagonal. -/
theorem eq_diag_or_eq_antidiag {n : SL(2, k)} {d b : kˣ} (hd : (d : k) ≠ ((d⁻¹ : kˣ) : k))
    (h : n * diagHom d = diagHom b * n) :
    (∃ c : kˣ, n = diagHom c) ∨ ∃ c : kˣ, n = weyl * diagHom c := by
  have h' := congrArg Subtype.val h
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_diagHom, coe_diagHom,
    ← Matrix.ext_iff] at h'
  have h00 := h' 0 0
  have h01 := h' 0 1
  have h10 := h' 1 0
  have h11 := h' 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, zero_mul, mul_zero, add_zero, zero_add, cons_val_fin_one] at h00 h01 h10 h11
  have hdet := n.2
  rw [det_fin_two] at hdet
  have hd' : ∀ {x : k}, x * d = ((d⁻¹ : kˣ) : k) * x ∨ x * ((d⁻¹ : kˣ) : k) = d * x → x = 0 := by
    intro x hx
    by_contra hx0
    rcases hx with hx | hx
    · exact hd (mul_left_cancel₀ hx0 (hx.trans (mul_comm _ _)))
    · exact hd (mul_left_cancel₀ hx0 (hx.trans (mul_comm _ _))).symm
  by_cases hn : n.1 0 0 = 0
  · right
    rw [hn, zero_mul, zero_sub] at hdet
    have hn01 : n.1 0 1 ≠ 0 := fun h => by simp [h] at hdet
    have hn10 : n.1 1 0 ≠ 0 := fun h => by simp [h] at hdet
    have hb : d⁻¹ = b := Units.ext (mul_left_cancel₀ hn01 (h01.trans (mul_comm _ _)))
    rw [← hb, inv_inv] at h11
    refine ⟨Units.mk0 _ hn10, ?_⟩
    ext i j
    show n.1 i j = (!![0, -1; 1, 0] * !![n.1 1 0, 0; 0, (n.1 1 0)⁻¹] : Matrix _ _ k) i j
    fin_cases i <;> fin_cases j
    · simpa using hn
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp
      field_simp
      linear_combination -hdet
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simpa using hd' (Or.inr h11)
  · left
    have hb : d = b := Units.ext (mul_left_cancel₀ hn (h00.trans (mul_comm _ _)))
    rw [← hb] at h01 h10
    rw [hd' (Or.inr h01), zero_mul, sub_zero] at hdet
    refine ⟨Units.mk0 _ hn, ?_⟩
    ext i j
    show n.1 i j = !![n.1 0 0, 0; 0, (n.1 0 0)⁻¹] i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hd' (Or.inr h01)
    · exact hd' (Or.inl h10)
    · exact eq_inv_of_mul_eq_one_right hdet

/-- The Weyl element inverts the diagonal matrices. -/
theorem diagHom_mul_weyl (a : kˣ) : diagHom a * weyl = weyl * diagHom a⁻¹ := Subtype.ext <| by
  show !![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)] * !![0, -1; 1, 0] =
    !![0, -1; 1, 0] * !![((a⁻¹ : kˣ) : k), 0; 0, (((a⁻¹)⁻¹ : kˣ) : k)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

variable {φ : k →+* k} {q : ℕ}

/-- Frobenius raises a diagonal matrix to the power `q`. -/
theorem map_diagHom (hφ : ∀ x, φ x = x ^ q) (a : kˣ) :
    SpecialLinearGroup.map φ (diagHom a) = diagHom (a ^ q) := by
  ext i j
  rw [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, map_apply, coe_diagHom,
    coe_diagHom]
  fin_cases i <;> fin_cases j
  · exact hφ _
  · exact map_zero φ
  · exact map_zero φ
  · show φ _ = _
    simp [hφ]

/-- Frobenius raises the entry of an upper unitriangular matrix to the power `q`. -/
theorem map_upperHom (hφ : ∀ x, φ x = x ^ q) (b : k) :
    SpecialLinearGroup.map φ (upperHom (.ofAdd b)) = upperHom (.ofAdd (b ^ q)) := by
  ext i j
  rw [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, map_apply, coe_upperHom,
    coe_upperHom]
  fin_cases i <;> fin_cases j
  · exact map_one φ
  · exact hφ _
  · exact map_zero φ
  · exact map_one φ

variable [IsAlgClosed k]

/-- A matrix that conjugates the diagonal torus to a torus stable under Frobenius differs by a
diagonal matrix from one that is fixed by Frobenius or multiplied by the Weyl element. -/
theorem exists_mul_diagHom (hφ : ∀ x, φ x = x ^ q) (hq : 1 < q) {h : SL(2, k)}
    (hT : ∀ a : kˣ, ∃ b : kˣ, SpecialLinearGroup.map φ (h * diagHom a * h⁻¹) =
      h * diagHom b * h⁻¹) :
    ∃ a : kˣ, SpecialLinearGroup.map φ (h * diagHom a) = h * diagHom a ∨
      SpecialLinearGroup.map φ (h * diagHom a) = h * diagHom a * weyl := by
  classical
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  obtain ⟨hd0, hd1, hd2⟩ := hd
  have hdd : (Units.mk0 d hd0 : k) ≠ (((Units.mk0 d hd0)⁻¹ : kˣ) : k) := fun h => by
    have h1 : d * d = 1 := by
      simpa [hd0] using congrArg (d * ·) h
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · exact hd1 h
    · exact hd2 h
  have hroot : ∀ (m : ℕ) (_ : 0 < m) (c : kˣ), ∃ a : kˣ, a ^ m = c := fun m hm c => by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (c : k) hm
    have ha0 : a ≠ 0 := fun h => c.ne_zero (by rw [← ha, h, zero_pow hm.ne'])
    exact ⟨Units.mk0 a ha0, Units.ext ha⟩
  obtain ⟨a, ha⟩ := hroot q (by omega) (Units.mk0 d hd0)
  obtain ⟨b, hb⟩ := hT a
  rw [map_mul, map_mul, map_inv, map_diagHom hφ, ha] at hb
  have hn : h⁻¹ * SpecialLinearGroup.map φ h * diagHom (Units.mk0 d hd0) =
      diagHom b * (h⁻¹ * SpecialLinearGroup.map φ h) := by
    rw [mul_inv_eq_iff_eq_mul] at hb
    rw [mul_assoc, hb]
    group
  rcases eq_diag_or_eq_antidiag hdd hn with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨s, hs⟩ := hroot (q - 1) (by omega) c⁻¹
    refine ⟨s, Or.inl ?_⟩
    have hs' : c * s ^ q = s := by
      rw [show q = q - 1 + 1 by omega, pow_succ, hs, mul_inv_cancel_left]
    rw [map_mul, map_diagHom hφ, inv_mul_eq_iff_eq_mul.1 hc, mul_assoc, ← map_mul, hs']
  · obtain ⟨s, hs⟩ := hroot (q + 1) (by omega) c⁻¹
    refine ⟨s, Or.inr ?_⟩
    have hs' : c * s ^ q = s⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, mul_assoc, ← pow_succ, hs, mul_inv_cancel]
    rw [map_mul, map_diagHom hφ, inv_mul_eq_iff_eq_mul.1 hc, mul_assoc h (diagHom s),
      diagHom_mul_weyl, mul_assoc, mul_assoc, ← map_mul, hs']

end Matrices

section Splittings

variable {k : Type} [Field k] [IsAlgClosed k] {p f : ℕ} [Fact p.Prime] [CharP k p]
  {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y]

/-- The torus of a splitting of `SL₂` that is stable under Frobenius, with the root subgroup of the
positive root, is conjugate to the diagonal torus with the upper unitriangular matrices by a matrix
`h` that Frobenius either fixes or multiplies by the Weyl element. -/
theorem exists_conj_of_stable (hf : 1 ≤ f) (S : SplitReductiveGroup k (Coord k) ι X Y)
    (b : S.rootDatum.Base)
    (hS : ∀ t : Multiplicative X →* k, ∃ t' : Multiplicative X →* k,
      pointsEnd (frobenius k p f) k
        (torusPoint (S.torus : Coord k →ₐ[k] AddMonoidAlgebra k X) t) =
          torusPoint (S.torus : Coord k →ₐ[k] AddMonoidAlgebra k X) t') :
    ∃ h : SL(2, k), (SpecialLinearGroup.map (iterateFrobenius k p f) h = h ∨
        SpecialLinearGroup.map (iterateFrobenius k p f) h = h * weyl) ∧
      (∀ g : SL(2, k), (∃ t, torusPoint (S.torus : Coord k →ₐ[k] AddMonoidAlgebra k X) t =
        pointsEquiv k k g) ↔ ∃ a, h * diagHom a * h⁻¹ = g) ∧
      (∃ i, b.IsPos i) ∧
      ∀ i, b.IsPos i → ∀ u : Coord k →ₐ[k] Polynomial k,
        IsRootHom (S.torus : Coord k →ₐ[k] AddMonoidAlgebra k X) (S.rootDatum.root i) u →
          ∀ g : SL(2, k), (∃ x : k, rootPoint u x = pointsEquiv k k g) ↔
            ∃ c, h * upperHom c * h⁻¹ = g := by
  obtain ⟨h₀, hT, hpos, hU⟩ := SLTwoSplitting.exists_conj (S := S) b
  obtain ⟨h, rfl⟩ := (pointsEquiv k k).surjective h₀
  have key : ∀ g : SL(2, k), ptMat k ((pointsEquiv k k h)⁻¹ * pointsEquiv k k g *
      pointsEquiv k k h) = (h⁻¹ * g * h).1 := fun g => by
    rw [← map_inv, ← map_mul, ← map_mul, ptMat_pointsEquiv]
  have hval : ∀ g x : SL(2, k), (h⁻¹ * g * h).1 = x.1 ↔ h * x * h⁻¹ = g := fun g x => by
    refine Subtype.ext_iff.symm.trans ⟨fun e => ?_, fun e => ?_⟩
    · have e' : h⁻¹ * g * h = x := e
      rw [← e']
      group
    · show h⁻¹ * g * h = x
      rw [← e]
      group
  have hT' : ∀ g : SL(2, k), (∃ t, torusPoint (S.torus : Coord k →ₐ[k] AddMonoidAlgebra k X) t =
      pointsEquiv k k g) ↔ ∃ a, h * diagHom a * h⁻¹ = g := fun g => by
    rw [hT, key]
    exact exists_congr fun a => hval g (diagHom a)
  have hU' : ∀ i, b.IsPos i → ∀ u : Coord k →ₐ[k] Polynomial k,
      IsRootHom (S.torus : Coord k →ₐ[k] AddMonoidAlgebra k X) (S.rootDatum.root i) u →
        ∀ g : SL(2, k), (∃ x : k, rootPoint u x = pointsEquiv k k g) ↔
          ∃ c, h * upperHom c * h⁻¹ = g := fun i hi u hu g => by
    rw [hU i hi u hu, key]
    exact exists_congr fun c => hval g (upperHom c)
  obtain ⟨a, ha⟩ := exists_mul_diagHom (φ := iterateFrobenius k p f) (q := p ^ f)
    (fun x => iterateFrobenius_def p f x) (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
    (h := h) fun a => by
      obtain ⟨t, ht⟩ := (hT' _).2 ⟨a, rfl⟩
      obtain ⟨t', ht'⟩ := hS t
      rw [ht, pointsEnd_pointsEquiv] at ht'
      obtain ⟨b, hb⟩ := (hT' _).1 ⟨t', ht'.symm⟩
      exact ⟨b, hb.symm⟩
  refine ⟨h * diagHom a, ha, fun g => ?_, hpos, fun i hi u hu g => ?_⟩
  · rw [hT']
    refine exists_congr fun b => ?_
    have e : h * diagHom a * diagHom b * (h * diagHom a)⁻¹ = h * diagHom b * h⁻¹ := by
      rw [mul_assoc h, ← map_mul, mul_comm a b, map_mul]
      group
    rw [e]
  · rw [hU' i hi u hu]
    have e : ∀ c : k, h * diagHom a * upperHom (.ofAdd c) * (h * diagHom a)⁻¹ =
        h * upperHom (.ofAdd ((a : k) ^ 2 * c)) * h⁻¹ := fun c => by
      rw [mul_assoc h, diagHom_mul_upperHom]
      group
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨.ofAdd (((a : k) ^ 2)⁻¹ * c.toAdd), ?_⟩
      rw [e, mul_inv_cancel_left₀ (pow_ne_zero 2 a.ne_zero), ofAdd_toAdd]
    · rintro ⟨c, rfl⟩
      exact ⟨_, (e c.toAdd).symm⟩

end Splittings

end ComplementaryLemmas.SLTwoFrobenius

import Canon.AlgebraicGeometry.Group.Reductive.TotallyPositivePart
import Canon.Lemmas.AlgebraicGroup.GL2RealPoints
import Canon.Lemmas.AlgebraicGroup.GLThree.Points
import Canon.Lemmas.AlgebraicGroup.GLThree.Split
import Canon.Lemmas.Matrix.TotallyPositiveThree
import Canon.Lemmas.RootSystem.GL3ReducedWords
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Mathlib.Tactic

/-!
# Tests for the totally positive parts `U⁺(ℝ>0)` and `H(ℝ>0)`

The tests are run on `GL₂` over `ℝ` with its standard pinning (`gl2Split`, `gl2Pinning`): a real
point `g` is the matrix of its values `g(x i j)` on the coordinate functions, the torus is the
diagonal one and `x_α(t)` is the upper unitriangular matrix with off-diagonal entry `t`.

The last part runs the tests in rank two, on `GL₃` over `ℝ` with its standard pinning
(`gl3Split`, `gl3Pinning`), where the longest element of the Weyl group has the two reduced words
`s_α s_β s_α` and `s_β s_α s_β`: `U⁺(ℝ>0)` is the set of the matrices `(1 a b; 0 1 c; 0 0 1)`
with `a, b, c > 0` and `b < a c`, each of the two reduced words alone gives all of it, and it is
the totally positive part of the upper unitriangular subgroup of `SL₃(ℝ)`.
-/

namespace HopfAlgebra.SplitReductiveGroup.TotallyPositiveTests

open ReductivePinningSanity.GL2 RootPairing HopfAlgebra.GL2RealPoints

/-- `U⁺(ℝ>0)` of `GL₂` is the set of the `x_α(t)` with `t > 0`. -/
theorem mem_positiveUnipotent_gl2_iff (g : Points ℝ (GL2 ℝ) ℝ) :
    g ∈ (gl2Pinning (k := ℝ)).positiveUnipotent ↔
      ∃ t : ℝ, 0 < t ∧ g = rootPoint (rootHomGL2 ℝ true) t := by
  constructor
  · rintro ⟨l, hl, hpos, rfl⟩
    have hl' : l.map (fun a => (a.1 : Bool)) = [true] := (isReducedWordOfLongest_gl2_iff _).1 hl
    obtain ⟨a, rfl⟩ : ∃ a, l = [a] := by
      have h1 := congrArg List.length hl'
      rw [List.length_map, List.length_singleton] at h1
      exact List.length_eq_one_iff.mp h1
    refine ⟨a.2, hpos a (List.mem_singleton_self a), ?_⟩
    have ha : (a.1 : Bool) = true := by simpa using hl'
    rw [List.map_singleton, List.prod_singleton]
    show rootPoint (rootHomGL2 ℝ (a.1 : Bool)) a.2 = _
    rw [ha]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨[(⟨true, Finset.mem_singleton_self true⟩, t)], ?_, ?_, ?_⟩
    · exact (isReducedWordOfLongest_gl2_iff _).2 rfl
    · intro a ha
      rw [List.mem_singleton] at ha
      rw [ha]
      exact ht
    · rw [List.map_singleton, List.prod_singleton]
      rfl

/-- `U⁺(ℝ>0)` of `GL₂` in matrix entries: the upper unitriangular matrices with positive
off-diagonal entry. -/
theorem mem_positiveUnipotent_gl2_iff_entry (g : Points ℝ (GL2 ℝ) ℝ) :
    g ∈ (gl2Pinning (k := ℝ)).positiveUnipotent ↔
      entry g 0 0 = 1 ∧ 0 < entry g 0 1 ∧ entry g 1 0 = 0 ∧ entry g 1 1 = 1 := by
  rw [mem_positiveUnipotent_gl2_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [entry_rootPoint_true]
    simpa using ht
  · rintro ⟨h00, h01, h10, h11⟩
    refine ⟨entry g 0 1, h01, point_ext fun i j => ?_⟩
    have := entry_rootPoint_true (entry g 0 1) i j
    simp only [entry] at this h00 h10 h11
    rw [this]
    fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]

/-- `H(ℝ>0)` of `GL₂` in matrix entries: the diagonal matrices with positive diagonal entries. -/
theorem mem_positiveTorus_gl2_iff (h : Points ℝ (GL2 ℝ) ℝ) :
    h ∈ (gl2Split (k := ℝ)).positiveTorus ↔
      entry h 0 1 = 0 ∧ entry h 1 0 = 0 ∧ 0 < entry h 0 0 ∧ 0 < entry h 1 1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    change entry (torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG) t) 0 1 = 0 ∧
      entry (torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG) t) 1 0 = 0 ∧
      0 < entry (torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG) t) 0 0 ∧
      0 < entry (torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG) t) 1 1
    simp only [entry_torusPoint]
    exact ⟨by simp, by simp, by simpa using ht _, by simpa using ht _⟩
  · rintro ⟨h01, h10, h00, h11⟩
    refine ⟨diagHom (Units.mk0 _ h00.ne') (Units.mk0 _ h11.ne'), fun χ => ?_, ?_⟩
    · rw [diagHom_apply]
      exact mul_pos (zpow_pos h00 _) (zpow_pos h11 _)
    · refine point_ext fun i j => ?_
      have := entry_torusPoint (diagHom (Units.mk0 _ h00.ne') (Units.mk0 _ h11.ne')) i j
      simp only [entry] at this h01 h10
      change _ = (torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG) _).val.ofConv _
      rw [this]
      fin_cases i <;> fin_cases j <;> simp [h01, h10, diagHom_apply]

/-- The identity is not totally positive: `U⁺(ℝ>0)` is not a subgroup, and the parameters are
strictly positive. -/
theorem one_notMem_positiveUnipotent_gl2 :
    (1 : Points ℝ (GL2 ℝ) ℝ) ∉ (gl2Pinning (k := ℝ)).positiveUnipotent := by
  rw [mem_positiveUnipotent_gl2_iff_entry, entry_one, entry_one]
  simp

/-- `x_α(1) ∈ U⁺(ℝ>0)`. -/
theorem rootPoint_one_mem_positiveUnipotent_gl2 :
    rootPoint (rootHomGL2 ℝ true) (1 : ℝ) ∈ (gl2Pinning (k := ℝ)).positiveUnipotent :=
  (mem_positiveUnipotent_gl2_iff _).2 ⟨1, one_pos, rfl⟩

/-- `x_α(t)` is totally positive only for `t > 0`: the one-parameter subgroup `x_α` meets
`U⁺(ℝ>0)` in a half-line. -/
theorem rootPoint_mem_positiveUnipotent_gl2_iff (t : ℝ) :
    rootPoint (rootHomGL2 ℝ true) t ∈ (gl2Pinning (k := ℝ)).positiveUnipotent ↔ 0 < t := by
  rw [mem_positiveUnipotent_gl2_iff_entry]
  simp only [entry_rootPoint_true]
  simp

/-- The lower unitriangular matrices `x_{-α}(t)` are never in `U⁺(ℝ>0)`. -/
theorem rootPoint_false_notMem_positiveUnipotent_gl2 (t : ℝ) :
    rootPoint (rootHomGL2 ℝ false) t ∉ (gl2Pinning (k := ℝ)).positiveUnipotent := by
  rw [mem_positiveUnipotent_gl2_iff_entry]
  rintro ⟨-, h, -⟩
  rw [entry, rootPoint_val, rootHomGL2_false_x] at h
  simp at h

/-- `U⁺(ℝ>0)` of `GL₂` is closed under multiplication: `x_α(s) x_α(t) = x_α(s + t)`. -/
theorem mul_mem_positiveUnipotent_gl2 {g g' : Points ℝ (GL2 ℝ) ℝ}
    (hg : g ∈ (gl2Pinning (k := ℝ)).positiveUnipotent)
    (hg' : g' ∈ (gl2Pinning (k := ℝ)).positiveUnipotent) :
    g * g' ∈ (gl2Pinning (k := ℝ)).positiveUnipotent := by
  rw [mem_positiveUnipotent_gl2_iff_entry] at hg hg' ⊢
  obtain ⟨a00, a01, a10, a11⟩ := hg
  obtain ⟨b00, b01, b10, b11⟩ := hg'
  simp only [entry_mul, a00, a10, a11, b00, b10, b11]
  refine ⟨by simp, by linarith, by simp, by simp⟩

/-- The identity lies in `H(ℝ>0)`. -/
theorem one_mem_positiveTorus_gl2 :
    (1 : Points ℝ (GL2 ℝ) ℝ) ∈ (gl2Split (k := ℝ)).positiveTorus := by
  rw [mem_positiveTorus_gl2_iff]
  simp [entry_one]

/-- `H(ℝ>0)` of `GL₂` is closed under multiplication. -/
theorem mul_mem_positiveTorus_gl2 {h h' : Points ℝ (GL2 ℝ) ℝ}
    (hh : h ∈ (gl2Split (k := ℝ)).positiveTorus) (hh' : h' ∈ (gl2Split (k := ℝ)).positiveTorus) :
    h * h' ∈ (gl2Split (k := ℝ)).positiveTorus := by
  rw [mem_positiveTorus_gl2_iff] at hh hh' ⊢
  obtain ⟨a01, a10, a00, a11⟩ := hh
  obtain ⟨b01, b10, b00, b11⟩ := hh'
  simp only [entry_mul, a01, a10, b01, b10]
  refine ⟨by simp, by simp, by simpa using mul_pos a00 b00, by simpa using mul_pos a11 b11⟩

/-- The real torus point `diag(a, b)` lies in `H(ℝ>0)` exactly when `a > 0` and `b > 0`: so
`diag(-1, -1)` and `diag(1, -1)` are points of the torus outside `H(ℝ>0)`, and the positivity of
one character does not suffice. -/
theorem torusPoint_diagHom_mem_positiveTorus_iff (a b : ℝˣ) :
    torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG) (diagHom a b) ∈
      (gl2Split (k := ℝ)).positiveTorus ↔ 0 < (a : ℝ) ∧ 0 < (b : ℝ) := by
  rw [mem_positiveTorus_gl2_iff]
  simp only [entry_torusPoint]
  simp [diagHom_apply]

/-- `U⁺(ℝ>0)` and `H(ℝ>0)` are disjoint. -/
theorem disjoint_positiveUnipotent_positiveTorus_gl2 :
    Disjoint (gl2Pinning (k := ℝ)).positiveUnipotent (gl2Split (k := ℝ)).positiveTorus := by
  rw [Set.disjoint_left]
  intro g hg hh
  rw [mem_positiveUnipotent_gl2_iff_entry] at hg
  rw [mem_positiveTorus_gl2_iff] at hh
  exact hg.2.1.ne' hh.1

/-- `H(ℝ>0)` acts on `U⁺(ℝ>0)` by conjugation: for `h = diag(a, b)` with `a, b > 0`,
`h x_α(t) h⁻¹ = x_α((a / b) t)`. -/
theorem conj_mem_positiveUnipotent_gl2 {h g : Points ℝ (GL2 ℝ) ℝ}
    (hh : h ∈ (gl2Split (k := ℝ)).positiveTorus)
    (hg : g ∈ (gl2Pinning (k := ℝ)).positiveUnipotent) :
    h * g * h⁻¹ ∈ (gl2Pinning (k := ℝ)).positiveUnipotent := by
  rw [mem_positiveTorus_gl2_iff] at hh
  obtain ⟨a01, a10, a00, a11⟩ := hh
  obtain ⟨t, ht, rfl⟩ := (mem_positiveUnipotent_gl2_iff g).1 hg
  refine (mem_positiveUnipotent_gl2_iff _).2 ⟨entry h 0 0 / entry h 1 1 * t,
    mul_pos (div_pos a00 a11) ht, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  refine point_ext fun i j => ?_
  have e1 := entry_mul h (rootPoint (rootHomGL2 ℝ true) t) i j
  have e2 := entry_mul (rootPoint (rootHomGL2 ℝ true) (entry h 0 0 / entry h 1 1 * t)) h i j
  simp only [entry] at e1 e2 a01 a10
  rw [e1, e2]
  have r1 := entry_rootPoint_true t
  have r2 := entry_rootPoint_true (entry h 0 0 / entry h 1 1 * t)
  simp only [entry] at r1 r2
  simp only [r1, r2]
  fin_cases i <;> fin_cases j <;> simp [a01, a10]
  field_simp

/-- For every split reductive group over `ℝ`, `H(ℝ>0)` is the set of squares of the real points
of the torus (the identity component of the torus): a point `t` of the torus is positive on all
characters exactly when `t = s²` for a real point `s` of the torus. -/
theorem mem_positiveTorus_iff_exists_sq {H : Type} [CommRing H] [HopfAlgebra ℝ H] {ι X Y : Type}
    [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
    (G : SplitReductiveGroup ℝ H ι X Y) (h : Points ℝ H ℝ) :
    h ∈ G.positiveTorus ↔ ∃ s : Multiplicative X →* ℝ,
      h = torusPoint (G.torus : H →ₐ[ℝ] AddMonoidAlgebra ℝ X) (s * s) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨{ toFun := fun χ => Real.sqrt (t χ)
              map_one' := by rw [map_one, Real.sqrt_one]
              map_mul' := fun χ ψ => by rw [map_mul, Real.sqrt_mul (ht χ).le] }, ?_⟩
    congr 1
    refine MonoidHom.ext fun χ => ?_
    exact (Real.mul_self_sqrt (ht χ).le).symm
  · rintro ⟨s, rfl⟩
    refine ⟨s * s, fun χ => ?_, rfl⟩
    have hne : s χ ≠ 0 := fun h0 => by
      have h1 : s χ * s χ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    exact mul_self_pos.mpr hne

section OtherPinning

/-- For the pinning `x'(t) = x_α(-t)` the totally positive part is the opposite half-line
`{x_α(t) : t < 0}`. -/
theorem mem_positiveUnipotent_gl2PinningNeg_iff (g : Points ℝ (GL2 ℝ) ℝ) :
    g ∈ gl2PinningNeg.positiveUnipotent ↔
      ∃ t : ℝ, t < 0 ∧ g = rootPoint (rootHomGL2 ℝ true) t := by
  constructor
  · rintro ⟨l, hl, hpos, rfl⟩
    have hl' : l.map (fun a => (a.1 : Bool)) = [true] := (isReducedWordOfLongest_gl2_iff _).1 hl
    obtain ⟨a, rfl⟩ : ∃ a, l = [a] := by
      have h1 := congrArg List.length hl'
      rw [List.length_map, List.length_singleton] at h1
      exact List.length_eq_one_iff.mp h1
    refine ⟨-a.2, neg_lt_zero.mpr (hpos a (List.mem_singleton_self a)), ?_⟩
    rw [List.map_singleton, List.prod_singleton]
    exact rootPoint_rootHomNeg a.2
  · rintro ⟨t, ht, rfl⟩
    refine ⟨[(⟨true, Finset.mem_singleton_self true⟩, -t)], ?_, ?_, ?_⟩
    · exact (isReducedWordOfLongest_gl2_iff _).2 rfl
    · intro a ha
      rw [List.mem_singleton] at ha
      rw [ha]
      exact neg_pos.mpr ht
    · rw [List.map_singleton, List.prod_singleton]
      exact ((rootPoint_rootHomNeg (-t)).trans (by rw [neg_neg])).symm

/-- `U⁺(ℝ>0)` depends on the pinning and not only on the Borel subgroups: the two pinnings
`gl2Pinning` and `gl2PinningNeg` have the same base, and their totally positive parts are
disjoint. -/
theorem positiveUnipotent_depends_on_pinning :
    gl2PinningNeg.base = (gl2Pinning (k := ℝ)).base ∧
      Disjoint gl2PinningNeg.positiveUnipotent (gl2Pinning (k := ℝ)).positiveUnipotent := by
  refine ⟨rfl, Set.disjoint_left.mpr fun g hg hg' => ?_⟩
  obtain ⟨t, ht, rfl⟩ := (mem_positiveUnipotent_gl2PinningNeg_iff g).1 hg
  exact absurd ((rootPoint_mem_positiveUnipotent_gl2_iff t).1 hg') (not_lt.mpr ht.le)

end OtherPinning

section MatrixLink

open Matrix Matrix.SpecialLinearGroup

/-- A strictly monotone map `Fin k → Fin 2` has `k ≤ 2`. -/
theorem le_two_of_strictMono {k : ℕ} {r : Fin k → Fin 2} (hr : StrictMono r) : k ≤ 2 := by
  simpa using Fintype.card_le_of_injective r hr.injective

/-- The only strictly monotone map `Fin 2 → Fin 2` is the identity. -/
theorem strictMono_fin_two {r : Fin 2 → Fin 2} (hr : StrictMono r) : r 0 = 0 ∧ r 1 = 1 := by
  have h1 := (r 1).isLt
  have h2 : (r 0).val < (r 1).val := hr (show (0 : Fin 2) < 1 by decide)
  exact ⟨Fin.ext (by show (r 0).val = 0; omega), Fin.ext (by show (r 1).val = 1; omega)⟩

/-- A `2 × 2` upper unitriangular real matrix is totally positive, in the sense of the minors that
do not vanish identically on upper triangular matrices, exactly when its off-diagonal entry is
positive. -/
theorem isTotallyPositiveUpperTriangular_fin_two_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = 1) (h10 : A 1 0 = 0) (h11 : A 1 1 = 1) :
    A.IsTotallyPositiveUpperTriangular ↔ 0 < A 0 1 := by
  constructor
  · intro hA
    have h := hA.2 1 (fun _ => 0) (fun _ => 1) (Subsingleton.strictMono _)
      (Subsingleton.strictMono _) ⟨!![1, 1; 0, 1], fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp_all, by rw [det_unique]; simp⟩
    rwa [det_unique] at h
  · intro h01
    refine ⟨fun i j hij => ?_, fun k r c hr hc hB => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · have hk := le_two_of_strictMono hr
      interval_cases k
      · rw [det_isEmpty]
        exact one_pos
      · obtain ⟨B, hBt, hBd⟩ := hB
        rw [det_unique] at hBd ⊢
        simp only [submatrix_apply] at hBd ⊢
        generalize r default = i at hBd ⊢
        generalize c default = j at hBd ⊢
        fin_cases i <;> fin_cases j
        · simp [h00]
        · exact h01
        · exact absurd (hBt (show id (0 : Fin 2) < id 1 by decide)) hBd
        · simp [h11]
      · rw [det_fin_two]
        simp only [submatrix_apply, (strictMono_fin_two hr).1, (strictMono_fin_two hr).2,
          (strictMono_fin_two hc).1, (strictMono_fin_two hc).2, h00, h10, h11]
        norm_num

/-- Link with the matrix form of `U⁺(ℝ>0)` for `SL_n` (`n = 2`): a matrix of `SL₂(ℝ)` lies in
`Matrix.SpecialLinearGroup.positiveUpperUnipotent` exactly when it is the matrix of a point of
`U⁺(ℝ>0)` of `GL₂` for the standard pinning. -/
theorem mem_positiveUpperUnipotent_fin_two_iff (A : SpecialLinearGroup (Fin 2) ℝ) :
    A ∈ positiveUpperUnipotent ↔
      ∃ g ∈ (gl2Pinning (k := ℝ)).positiveUnipotent, ∀ i j, entry g i j = A.1 i j := by
  constructor
  · rintro ⟨hU, hP⟩
    have h00 := hU 0
    have h11 := hU 1
    have h10 : A.1 1 0 = 0 := hP.1 (show id (0 : Fin 2) < id 1 by decide)
    have h01 := (isTotallyPositiveUpperTriangular_fin_two_iff h00 h10 h11).1 hP
    refine ⟨rootPoint (rootHomGL2 ℝ true) (A.1 0 1),
      (rootPoint_mem_positiveUnipotent_gl2_iff _).2 h01, fun i j => ?_⟩
    rw [entry_rootPoint_true]
    fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]
  · rintro ⟨g, hg, hA⟩
    obtain ⟨g00, g01, g10, g11⟩ := (mem_positiveUnipotent_gl2_iff_entry g).1 hg
    rw [hA] at g00 g01 g10 g11
    exact ⟨Fin.forall_fin_two.2 ⟨g00, g11⟩,
      (isTotallyPositiveUpperTriangular_fin_two_iff g00 g10 g11).2 g01⟩

/-- Link with the matrix form of `H(ℝ>0)` for `SL_n` (`n = 2`): a matrix of `SL₂(ℝ)` lies in
`Matrix.SpecialLinearGroup.positiveCartan` exactly when it is the matrix of a point of `H(ℝ>0)`
of `GL₂`. -/
theorem mem_positiveCartan_fin_two_iff (A : SpecialLinearGroup (Fin 2) ℝ) :
    A ∈ positiveCartan ↔
      ∃ h ∈ (gl2Split (k := ℝ)).positiveTorus, ∀ i j, entry h i j = A.1 i j := by
  constructor
  · rintro ⟨hdiag, hpos⟩
    have h10 : A.1 1 0 = 0 := hdiag (show (1 : Fin 2) ≠ 0 by decide)
    have h01 : A.1 0 1 = 0 := hdiag (show (0 : Fin 2) ≠ 1 by decide)
    refine ⟨torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG)
      (diagHom (Units.mk0 _ (hpos 0).ne') (Units.mk0 _ (hpos 1).ne')),
      (torusPoint_diagHom_mem_positiveTorus_iff _ _).2 ⟨hpos 0, hpos 1⟩, fun i j => ?_⟩
    rw [entry_torusPoint]
    fin_cases i <;> fin_cases j <;> simp [h01, h10, diagHom_apply]
  · rintro ⟨h, hh, hA⟩
    obtain ⟨e01, e10, e00, e11⟩ := (mem_positiveTorus_gl2_iff h).1 hh
    rw [hA] at e01 e10 e00 e11
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i
      · exact e00
      · exact e11

end MatrixLink

end HopfAlgebra.SplitReductiveGroup.TotallyPositiveTests

namespace HopfAlgebra.SplitReductiveGroup.TotallyPositiveTestsGLThree

open HopfAlgebra.GLThree RootPairingExamples RootPairing Matrix

/-- The simple root `α = e₁ - e₂` of the base of the standard pinning of `GL₃`. -/
abbrev α : (gl3Pinning (k := ℝ)).base.support := ⟨0, by decide⟩

/-- The simple root `β = e₂ - e₃` of the base of the standard pinning of `GL₃`. -/
abbrev β : (gl3Pinning (k := ℝ)).base.support := ⟨1, by decide⟩

/-- A list of three simple roots with parameters is determined by its word and its
parameters. -/
theorem exists_eq_of_map_eq {l : List ((gl3Pinning (k := ℝ)).base.support × ℝ)}
    {i j m : (gl3Pinning (k := ℝ)).base.support}
    (h : l.map (fun a => (a.1 : Fin 6)) = [(i : Fin 6), j, m]) :
    ∃ t₁ t₂ t₃ : ℝ, l = [(i, t₁), (j, t₂), (m, t₃)] := by
  have hlen : l.length = 3 := by simpa using congrArg List.length h
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨ha, hb, hc⟩ := h
  exact ⟨a.2, b.2, c.2, by rw [← Subtype.ext ha, ← Subtype.ext hb, ← Subtype.ext hc]⟩

/-- The members of `U⁺(ℝ>0)` of `GL₃` are the products `x_α(t₁) x_β(t₂) x_α(t₃)` and
`x_β(t₁) x_α(t₂) x_β(t₃)` with positive parameters, along the two reduced words of the longest
element of the Weyl group. -/
theorem mem_positiveUnipotent_gl3_iff_exists (g : Points ℝ (GL3 ℝ) ℝ) :
    g ∈ (gl3Pinning (k := ℝ)).positiveUnipotent ↔
      ∃ t₁ t₂ t₃ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧ 0 < t₃ ∧
        (g = rootPoint (rootHomGL3 ℝ 0) t₁ * rootPoint (rootHomGL3 ℝ 1) t₂ *
            rootPoint (rootHomGL3 ℝ 0) t₃ ∨
          g = rootPoint (rootHomGL3 ℝ 1) t₁ * rootPoint (rootHomGL3 ℝ 0) t₂ *
            rootPoint (rootHomGL3 ℝ 1) t₃) := by
  constructor
  · rintro ⟨l, hl, hpos, rfl⟩
    rcases (gl3_isReducedWordOfLongest_iff _).1 hl with h | h
    · obtain ⟨t₁, t₂, t₃, rfl⟩ := exists_eq_of_map_eq (i := α) (j := β) (m := α) h
      refine ⟨t₁, t₂, t₃, hpos (α, t₁) (by simp), hpos (β, t₂) (by simp), hpos (α, t₃) (by simp),
        Or.inl ?_⟩
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      rfl
    · obtain ⟨t₁, t₂, t₃, rfl⟩ := exists_eq_of_map_eq (i := β) (j := α) (m := β) h
      refine ⟨t₁, t₂, t₃, hpos (β, t₁) (by simp), hpos (α, t₂) (by simp), hpos (β, t₃) (by simp),
        Or.inr ?_⟩
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      rfl
  · rintro ⟨t₁, t₂, t₃, h₁, h₂, h₃, rfl | rfl⟩
    · refine ⟨[(α, t₁), (β, t₂), (α, t₃)], (gl3_isReducedWordOfLongest_iff _).2 (Or.inl rfl),
        ?_, ?_⟩
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          mul_assoc]
        rfl
    · refine ⟨[(β, t₁), (α, t₂), (β, t₃)], (gl3_isReducedWordOfLongest_iff _).2 (Or.inr rfl),
        ?_, ?_⟩
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          mul_assoc]
        rfl

/-- Value in rank two: `U⁺(ℝ>0)` of `GL₃` is the set of the upper unitriangular matrices
`(1 a b; 0 1 c; 0 0 1)` with `a, b, c > 0` and `b < a c`, the totally positive ones. -/
theorem mem_positiveUnipotent_gl3_iff (g : Points ℝ (GL3 ℝ) ℝ) :
    g ∈ (gl3Pinning (k := ℝ)).positiveUnipotent ↔
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ b < a * c ∧
        toMatrix g = !![1, a, b; 0, 1, c; 0, 0, 1] := by
  rw [mem_positiveUnipotent_gl3_iff_exists]
  constructor
  · rintro ⟨t₁, t₂, t₃, h₁, h₂, h₃, rfl | rfl⟩
    · exact ⟨t₁ + t₃, t₁ * t₂, t₂, by positivity, by positivity, h₂, by nlinarith,
        toMatrix_prod_aba t₁ t₂ t₃⟩
    · exact ⟨t₂, t₂ * t₃, t₁ + t₃, h₂, by positivity, by positivity, by nlinarith,
        toMatrix_prod_bab t₁ t₂ t₃⟩
  · rintro ⟨a, b, c, ha, hb, hc, hlt, hg⟩
    refine ⟨b / c, c, a - b / c, by positivity, hc, ?_, Or.inl (toMatrix_injective ?_)⟩
    · rw [sub_pos, div_lt_iff₀ hc]
      exact hlt
    · rw [hg, toMatrix_prod_aba, add_sub_cancel, div_mul_cancel₀ b hc.ne']

/-- Independence of the reduced expression in rank two: the products
`x_α(t₁) x_β(t₂) x_α(t₃)` with positive parameters, along the reduced word `s_α s_β s_α` alone,
already make up all of `U⁺(ℝ>0)` of `GL₃`. -/
theorem mem_positiveUnipotent_gl3_iff_exists_αβα (g : Points ℝ (GL3 ℝ) ℝ) :
    g ∈ (gl3Pinning (k := ℝ)).positiveUnipotent ↔
      ∃ t₁ t₂ t₃ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧ 0 < t₃ ∧
        g = rootPoint (rootHomGL3 ℝ 0) t₁ * rootPoint (rootHomGL3 ℝ 1) t₂ *
          rootPoint (rootHomGL3 ℝ 0) t₃ := by
  constructor
  · intro hg
    obtain ⟨a, b, c, ha, hb, hc, hlt, hg⟩ := (mem_positiveUnipotent_gl3_iff g).1 hg
    refine ⟨b / c, c, a - b / c, by positivity, hc, ?_, toMatrix_injective ?_⟩
    · rw [sub_pos, div_lt_iff₀ hc]
      exact hlt
    · rw [hg, toMatrix_prod_aba, add_sub_cancel, div_mul_cancel₀ b hc.ne']
  · rintro ⟨t₁, t₂, t₃, h₁, h₂, h₃, rfl⟩
    exact (mem_positiveUnipotent_gl3_iff_exists _).2 ⟨t₁, t₂, t₃, h₁, h₂, h₃, Or.inl rfl⟩

/-- Independence of the reduced expression in rank two: the products
`x_β(t₁) x_α(t₂) x_β(t₃)` with positive parameters, along the other reduced word
`s_β s_α s_β`, make up the same set `U⁺(ℝ>0)` of `GL₃`. -/
theorem mem_positiveUnipotent_gl3_iff_exists_βαβ (g : Points ℝ (GL3 ℝ) ℝ) :
    g ∈ (gl3Pinning (k := ℝ)).positiveUnipotent ↔
      ∃ t₁ t₂ t₃ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧ 0 < t₃ ∧
        g = rootPoint (rootHomGL3 ℝ 1) t₁ * rootPoint (rootHomGL3 ℝ 0) t₂ *
          rootPoint (rootHomGL3 ℝ 1) t₃ := by
  constructor
  · intro hg
    obtain ⟨a, b, c, ha, hb, hc, hlt, hg⟩ := (mem_positiveUnipotent_gl3_iff g).1 hg
    refine ⟨c - b / a, a, b / a, ?_, ha, by positivity, toMatrix_injective ?_⟩
    · rw [sub_pos, div_lt_iff₀ ha, mul_comm]
      exact hlt
    · rw [hg, toMatrix_prod_bab, sub_add_cancel, mul_div_cancel₀ b ha.ne']
  · rintro ⟨t₁, t₂, t₃, h₁, h₂, h₃, rfl⟩
    exact (mem_positiveUnipotent_gl3_iff_exists _).2 ⟨t₁, t₂, t₃, h₁, h₂, h₃, Or.inr rfl⟩

/-- The identity of `GL₃` is not totally positive. -/
theorem one_notMem_positiveUnipotent_gl3 :
    (1 : Points ℝ (GL3 ℝ) ℝ) ∉ (gl3Pinning (k := ℝ)).positiveUnipotent := by
  rw [mem_positiveUnipotent_gl3_iff]
  rintro ⟨a, b, c, ha, -, -, -, h⟩
  have h01 := congrFun (congrFun h 0) 1
  rw [map_one] at h01
  simp at h01
  exact ha.ne h01

/-- In rank two a single one-parameter subgroup of the pinning does not meet `U⁺(ℝ>0)`: the
matrix `x_α(t) = (1 t 0; 0 1 0; 0 0 1)` of `GL₃` is not totally positive, for any `t`. -/
theorem rootPoint_notMem_positiveUnipotent_gl3 (t : ℝ) :
    rootPoint (rootHomGL3 ℝ 0) t ∉ (gl3Pinning (k := ℝ)).positiveUnipotent := by
  rw [mem_positiveUnipotent_gl3_iff]
  rintro ⟨a, b, c, -, hb, -, -, h⟩
  have h02 := congrFun (congrFun h 0) 2
  rw [toMatrix_rootPoint] at h02
  simp [pos, Matrix.transvection] at h02
  exact hb.ne h02

/-- The products `x_α(s) x_β(t)` along the word `s_α s_β`, which is not a word of the longest
element, are not in `U⁺(ℝ>0)` of `GL₃`: their matrix `(1 s st; 0 1 t; 0 0 1)` has the minor
`a c - b = 0`. -/
theorem rootPoint_mul_rootPoint_notMem_positiveUnipotent_gl3 (s t : ℝ) :
    rootPoint (rootHomGL3 ℝ 0) s * rootPoint (rootHomGL3 ℝ 1) t ∉
      (gl3Pinning (k := ℝ)).positiveUnipotent := by
  rw [mem_positiveUnipotent_gl3_iff]
  rintro ⟨a, b, c, -, -, -, hlt, h⟩
  have h' : toMatrix (rootPoint (rootHomGL3 ℝ 0) s * rootPoint (rootHomGL3 ℝ 1) t *
      rootPoint (rootHomGL3 ℝ 0) 0) = !![1, a, b; 0, 1, c; 0, 0, 1] := by
    rw [map_mul, h, toMatrix_rootPoint, Matrix.transvection_zero, mul_one]
  rw [toMatrix_prod_aba] at h'
  have h01 := congrFun (congrFun h' 0) 1
  have h02 := congrFun (congrFun h' 0) 2
  have h12 := congrFun (congrFun h' 1) 2
  simp at h01 h02 h12
  rw [← h01, ← h02, ← h12] at hlt
  exact lt_irrefl _ hlt

/-- `U⁺(ℝ>0)` of `GL₃` is closed under multiplication. -/
theorem mul_mem_positiveUnipotent_gl3 {g g' : Points ℝ (GL3 ℝ) ℝ}
    (hg : g ∈ (gl3Pinning (k := ℝ)).positiveUnipotent)
    (hg' : g' ∈ (gl3Pinning (k := ℝ)).positiveUnipotent) :
    g * g' ∈ (gl3Pinning (k := ℝ)).positiveUnipotent := by
  rw [mem_positiveUnipotent_gl3_iff] at hg hg' ⊢
  obtain ⟨a, b, c, ha, hb, hc, hlt, h⟩ := hg
  obtain ⟨a', b', c', ha', hb', hc', hlt', h'⟩ := hg'
  refine ⟨a + a', b + b' + a * c', c + c', by positivity, by positivity, by positivity,
    by nlinarith [mul_pos ha' hc], ?_⟩
  rw [map_mul, h, h']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `H(ℝ>0)` of `GL₃` in matrix form: the diagonal matrices with positive diagonal entries. -/
theorem mem_positiveTorus_gl3_iff (h : Points ℝ (GL3 ℝ) ℝ) :
    h ∈ (gl3Split (k := ℝ)).positiveTorus ↔
      ∃ d : Fin 3 → ℝ, (∀ a, 0 < d a) ∧ toMatrix h = Matrix.diagonal d := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨fun a => t (Multiplicative.ofAdd (e a)), fun a => ht _, toMatrix_torusPoint t⟩
  · rintro ⟨d, hd, hh⟩
    have hne : ∀ a, d a ≠ 0 := fun a => (hd a).ne'
    let t : Multiplicative XG →* ℝ :=
      { toFun := fun χ => d 0 ^ χ.toAdd.1 * d 1 ^ χ.toAdd.2.1 * d 2 ^ χ.toAdd.2.2
        map_one' := by simp
        map_mul' := fun χ ψ => by
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add₀ (hne _)]
          ring }
    refine ⟨t, fun χ => mul_pos (mul_pos (zpow_pos (hd 0) _) (zpow_pos (hd 1) _))
      (zpow_pos (hd 2) _), toMatrix_injective ?_⟩
    rw [hh]
    refine (toMatrix_torusPoint t).trans ?_ |>.symm
    congr 1
    funext a
    fin_cases a <;> simp [t, e]

/-- The identity lies in `H(ℝ>0)` of `GL₃`, and `diag(1, -1, -1)`, a real point of the torus, does
not. -/
theorem one_mem_positiveTorus_gl3 :
    (1 : Points ℝ (GL3 ℝ) ℝ) ∈ (gl3Split (k := ℝ)).positiveTorus ∧
      ∀ h : Points ℝ (GL3 ℝ) ℝ, toMatrix h = Matrix.diagonal ![1, -1, -1] →
        h ∉ (gl3Split (k := ℝ)).positiveTorus := by
  refine ⟨(mem_positiveTorus_gl3_iff 1).2 ⟨fun _ => 1, fun _ => one_pos, ?_⟩, fun h hh hmem => ?_⟩
  · rw [map_one]
    exact Matrix.diagonal_one.symm
  · obtain ⟨d, hd, hdiag⟩ := (mem_positiveTorus_gl3_iff h).1 hmem
    have h11 := congrFun (congrFun (hh.symm.trans hdiag) 1) 1
    simp at h11
    linarith [hd 1]

/-- Link with the matrix form of `U⁺(ℝ>0)` for `SL_n` (`n = 3`): a matrix of `SL₃(ℝ)` lies in
`Matrix.SpecialLinearGroup.positiveUpperUnipotent`, the upper unitriangular matrices all of
whose minors that do not vanish identically are positive, exactly when it is the matrix of a
point of `U⁺(ℝ>0)` of `GL₃` for the standard pinning. -/
theorem mem_positiveUpperUnipotent_fin_three_iff (A : SpecialLinearGroup (Fin 3) ℝ) :
    A ∈ SpecialLinearGroup.positiveUpperUnipotent ↔
      ∃ g ∈ (gl3Pinning (k := ℝ)).positiveUnipotent, toMatrix g = A.1 := by
  rw [SpecialLinearGroup.mem_positiveUpperUnipotent_fin_three_iff]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hlt, hA⟩
    refine ⟨rootPoint (rootHomGL3 ℝ 0) (b / c) * rootPoint (rootHomGL3 ℝ 1) c *
      rootPoint (rootHomGL3 ℝ 0) (a - b / c), (mem_positiveUnipotent_gl3_iff_exists_αβα _).2
        ⟨b / c, c, a - b / c, by positivity, hc, ?_, rfl⟩, ?_⟩
    · rw [sub_pos, div_lt_iff₀ hc]
      exact hlt
    · rw [hA, toMatrix_prod_aba, add_sub_cancel, div_mul_cancel₀ b hc.ne']
  · rintro ⟨g, hg, hA⟩
    obtain ⟨a, b, c, ha, hb, hc, hlt, h⟩ := (mem_positiveUnipotent_gl3_iff g).1 hg
    exact ⟨a, b, c, ha, hb, hc, hlt, hA.symm.trans h⟩

end HopfAlgebra.SplitReductiveGroup.TotallyPositiveTestsGLThree

/-
Chains of length one.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Charts
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.HomogeneousBases

/-!
# Chains of length one

A chain of length one is a line in `ker z`.  In the chart of the letter `c` it is spanned by the
vector with coordinate one at the bottom of the block `c` and a coordinate `a` at the bottom of
the other block; it lies in both charts exactly when `a` is a unit.

## Main definitions and results

* `CautisKamnitzer.lineVector`
* `CautisKamnitzer.exists_member_one_eq`, `CautisKamnitzer.exists_lineChain`
* `CautisKamnitzer.eq_of_member_one_eq`
-/

noncomputable section

namespace CautisKamnitzer

open Chain Submodule Matrix

variable {A B : Type} [CommRing A] [CommRing B] {N : ℕ}

/-- The vector at the bottom of the two blocks with `1` in the block `c` and `a` in the other. -/
def lineVector (c : Fin 2) (a : A) : Fin 2 × Fin N → A :=
  fun p => if (p.2 : ℕ) = 0 then (if p.1 = c then 1 else a) else 0

/-- Ring maps act on the coordinate. -/
theorem comp_lineVector (f : A →+* B) (c : Fin 2) (a : A) :
    f ∘ lineVector (N := N) c a = lineVector c (f a) := by
  funext p
  simp only [Function.comp_apply, lineVector]
  split_ifs <;> simp

/-- Base change of a line through a vector. -/
theorem coordMap_span_lineVector (f : A →+* B) (c : Fin 2) (a : A) :
    coordMap f (span A {lineVector (N := N) c a}) = span B {lineVector c (f a)} := by
  refine le_antisymm (span_le.2 ?_) ((span_singleton_le_iff_mem _ _).2 ?_)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hv
    rw [← comp_lineVector]
    exact mem_span_singleton.2 ⟨f r, funext fun p => (map_mul f r _).symm⟩
  · rw [← comp_lineVector]
    exact comp_mem_coordMap (mem_span_singleton_self _)

/-- The frame of the letter `c`. -/
abbrev lineFrame (hn : 1 ≤ N) (c : Fin 2) : Chain.Frame N 1 := wordFrame hn fun _ => c

variable (hn : 1 ≤ N)

/-- It marks the bottom of the block `c`. -/
theorem lineFrame_apply (c : Fin 2) (r : Fin ((1 : Fin 2) : ℕ)) :
    lineFrame hn c 1 r = (c, ⟨0, hn⟩) := by
  obtain rfl : r = ⟨0, Nat.one_pos⟩ := Fin.ext (by
    have : (r : ℕ) < 1 := r.2
    show (r : ℕ) = 0
    omega)
  refine Prod.ext ?_ (Fin.ext ?_)
  · simp [lineFrame, wordFrame, stackFrame, stack]
  · simp [lineFrame, wordFrame, stackFrame, stack, height]

/-- The first member is the member of index one. -/
theorem member_one_eq_space (L : Chain A N 1) : L.member 1 = L.space 1 :=
  (L.member_eq_space (k := 1) (by omega)).trans rfl

/-- A chain of length one is its member of index one. -/
theorem eq_of_member_one_eq {L L' : Chain A N 1} (h : L.member 1 = L'.member 1) : L = L' :=
  ext_member fun k hk => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · rw [member_zero, member_zero]
    · exact h

variable {hn}

/-- The frame matrix of a line through a vector with coordinate one at the frame. -/
theorem isFrameMatrix_span_lineVector (c : Fin 2) (a : A) :
    (span A {lineVector (N := N) c a}).IsFrameMatrix (lineFrame hn c 1)
      (Matrix.of fun p (_ : Fin ((1 : Fin 2) : ℕ)) => lineVector c a p) := by
  refine ⟨?_, ?_⟩
  · ext r r'
    obtain rfl : r = r' := Fin.ext (by
      have h1 : (r : ℕ) < 1 := r.2
      have h2 : (r' : ℕ) < 1 := r'.2
      omega)
    simp [lineFrame_apply, lineVector]
  · rw [Matrix.range_mulVecLin]
    refine congrArg (span A) (Set.Subset.antisymm ?_ ?_)
    · rintro _ rfl
      exact ⟨⟨0, Nat.one_pos⟩, rfl⟩
    · rintro _ ⟨r, rfl⟩
      rfl

/-- **A line in the chart of `c` has a coordinate.** -/
theorem exists_member_one_eq {c : Fin 2} {L : Chain A N 1} (hL : L.IsFramedBy (lineFrame hn c)) :
    ∃ a : A, L.member 1 = span A {lineVector c a} := by
  obtain ⟨M, hM⟩ := hL 1
  let r₀ : Fin ((1 : Fin 2) : ℕ) := ⟨0, Nat.one_pos⟩
  let v : Fin 2 × Fin N → A := fun p => M p r₀
  have h1 : v (c, ⟨0, hn⟩) = 1 := by
    have := congrFun (congrFun hM.1 r₀) r₀
    rwa [one_apply_eq, submatrix_apply, lineFrame_apply] at this
  have hker := mem_ker_shift_pow.1 (L.space_le_ker_shift_pow 1 (hM.col_mem r₀))
  refine ⟨v (1 - c, ⟨0, hn⟩), ?_⟩
  have hv : v = lineVector c (v (1 - c, ⟨0, hn⟩)) := by
    funext ⟨b, j⟩
    simp only [lineVector]
    split_ifs with hj hb
    · obtain rfl : j = ⟨0, hn⟩ := Fin.ext hj
      exact hb ▸ h1
    · obtain rfl : j = ⟨0, hn⟩ := Fin.ext hj
      rw [show 1 - c = b by omega]
    · exact hker b j (show 1 ≤ (j : ℕ) by omega)
  rw [member_one_eq_space, ← hv, hM.2, Matrix.range_mulVecLin]
  refine congrArg (span A) (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨r, rfl⟩
    obtain rfl : r = r₀ := Fin.ext (by
      have h1 : (r : ℕ) < 1 := r.2
      show (r : ℕ) = 0
      omega)
    rfl
  · rintro _ rfl
    exact ⟨r₀, rfl⟩

/-- The coordinate is determined by the line. -/
theorem lineVector_injective (hn : 1 ≤ N) {c : Fin 2} {a a' : A}
    (h : span A {lineVector (N := N) c a} = span A {lineVector c a'}) : a = a' := by
  have hM := (isFrameMatrix_span_lineVector (hn := hn) c a).unique
    (h ▸ isFrameMatrix_span_lineVector (hn := hn) c a')
  have := congrFun (congrFun hM (1 - c, ⟨0, hn⟩)) ⟨0, Nat.one_pos⟩
  simpa [lineVector, show ¬(1 - c = c) by omega] using this

variable (hn) in
/-- **Every coordinate occurs.** -/
theorem exists_lineChain (c : Fin 2) (a : A) :
    ∃ L : Chain A N 1, L.member 1 = span A {lineVector c a} ∧ L.IsFramedBy (lineFrame hn c) := by
  let M : ∀ i : Fin 2, Matrix (Fin 2 × Fin N) (Fin (i : ℕ)) A :=
    fun _ => Matrix.of fun p _ => lineVector c a p
  have hdata : Chain.IsChartData (lineFrame hn c) M := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · ext r r'
      obtain rfl : i = 1 := Fin.ext (by
        have h1 := r.2
        have h2 := i.2
        show (i : ℕ) = 1
        omega)
      exact congrFun (congrFun (isFrameMatrix_span_lineVector (hn := hn) c a).1 r) r'
    · obtain rfl := Fin.fin_one_eq_zero i
      exact Matrix.ext fun _ r => r.elim0
    · obtain rfl := Fin.fin_one_eq_zero i
      have hs : shift A N (lineVector c a) = 0 := by
        funext ⟨b, j⟩
        by_cases h : (j : ℕ) + 1 < N
        · rw [shift_apply_of_lt _ _ _ h, Pi.zero_apply, lineVector, if_neg (Nat.succ_ne_zero j)]
        · rw [shift_apply_of_le _ _ _ (Nat.le_of_not_lt h), Pi.zero_apply]
      ext x r
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun k _ => k.elim0]
      exact (congrFun hs x).symm
  refine ⟨Chain.ofData hdata, ?_, fun i => ⟨_, Chain.isFrameMatrix_ofData hdata i⟩⟩
  rw [member_one_eq_space, (Chain.isFrameMatrix_ofData hdata 1).2,
    (isFrameMatrix_span_lineVector (hn := hn) c a).2]

/-- A line with invertible coordinate is the line of the inverse coordinate in the other chart. -/
theorem span_lineVector_eq_of_mul_eq_one (c : Fin 2) {a b : A} (h : a * b = 1) :
    span A {lineVector (N := N) c a} = span A {lineVector (1 - c) b} := by
  have he : lineVector (N := N) (1 - c) b = b • lineVector c a := by
    funext ⟨e, j⟩
    simp only [lineVector, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> first | omega | simp [mul_comm b a, h]
  rw [he, span_singleton_smul_eq (IsUnit.of_mul_eq_one_right a h)]

/-- A chain with invertible coordinate lies in both charts. -/
theorem isFramedBy_of_mul_eq_one {c : Fin 2} {a b : A} {L : Chain A N 1}
    (hL : L.member 1 = span A {lineVector c a}) (h : a * b = 1) (e : Fin 2) :
    L.IsFramedBy (lineFrame hn e) := by
  obtain ⟨x, y, hxy, hLx⟩ : ∃ x y : A, x * y = 1 ∧ L.member 1 = span A {lineVector e x} := by
    rcases eq_or_ne e c with rfl | he
    · exact ⟨a, b, h, hL⟩
    · obtain rfl : e = 1 - c := by omega
      exact ⟨b, a, (mul_comm b a).trans h, hL.trans (span_lineVector_eq_of_mul_eq_one c h)⟩
  obtain ⟨L', hL', hL'f⟩ := exists_lineChain hn e x
  rwa [eq_of_member_one_eq (hLx.trans hL'.symm)]

/-- In both charts the two coordinates are inverse to each other. -/
theorem mul_eq_one_of_span_eq (hn : 1 ≤ N) {a b : A}
    (h : span A {lineVector (N := N) 0 a} = span A {lineVector 1 b}) : a * b = 1 := by
  obtain ⟨r, hr⟩ := mem_span_singleton.1
    (h.symm ▸ mem_span_singleton_self (lineVector 1 b) : lineVector (N := N) 1 b ∈
      span A {lineVector 0 a})
  have h0 := congrFun hr (0, ⟨0, hn⟩)
  have h1 := congrFun hr (1, ⟨0, hn⟩)
  simp [lineVector] at h0 h1
  rw [← h0, mul_comm, h1]

end CautisKamnitzer

end

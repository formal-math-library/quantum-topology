/-
The coordinate rings of the standard charts of the varieties of chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Chains
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Chart rings

For a tuple `s` of frames the chains framed by `s` are the algebra maps out of a finitely
generated algebra, the chart ring, given by the entries of the frame matrices subject to the
three conditions on a chain.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule Matrix

variable {A B : Type} [CommRing A] [CommRing B] {N n : ℕ}

/-- `z` applied to every column of a matrix. -/
def shiftCols {κ : Type*} (M : Matrix (Fin 2 × Fin N) κ A) : Matrix (Fin 2 × Fin N) κ A :=
  Matrix.of fun c b => shift A N (fun c' => M c' b) c

theorem shiftCols_map {κ : Type*} (f : A →+* B) (M : Matrix (Fin 2 × Fin N) κ A) :
    shiftCols (M.map f) = (shiftCols M).map f := by
  ext c b
  exact (congrFun (shift_comp f fun c' => M c' b) c).symm

namespace Chain

/-- The conditions on the frame matrices of a chain framed by `s`. -/
def IsChartData (s : Frame N n) (M : ∀ i : Fin (n + 1), Matrix (Fin 2 × Fin N) (Fin (i : ℕ)) A) :
    Prop :=
  (∀ i, (M i).submatrix (s i) id = 1) ∧
    (∀ i : Fin n, M i.succ * (M i.castSucc).submatrix (s i.succ) id = M i.castSucc) ∧
      ∀ i : Fin n, M i.castSucc * (shiftCols (M i.succ)).submatrix (s i.castSucc) id =
        shiftCols (M i.succ)

variable {s : Frame N n} {M : ∀ i : Fin (n + 1), Matrix (Fin 2 × Fin N) (Fin (i : ℕ)) A}

theorem isFrameMatrix_range (h : IsChartData s M) (i : Fin (n + 1)) :
    (LinearMap.range (M i).mulVecLin).IsFrameMatrix (s i) (M i) :=
  ⟨h.1 i, rfl⟩

/-- The chain with given frame matrices. -/
def ofData (h : IsChartData s M) : Chain A N n where
  space i := LinearMap.range (M i).mulVecLin
  space_zero := by
    rw [eq_bot_iff]
    rintro _ ⟨a, rfl⟩
    rw [Submodule.mem_bot, show a = 0 from funext fun b => b.elim0, map_zero]
  le_succ i := by
    rw [← h.2.1 i, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  map_shift_le i := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    have hlin : shift A N ((M i.succ).mulVecLin a) = shiftCols (M i.succ) *ᵥ a := by
      have h1 : (M i.succ).mulVecLin a = ∑ b, a b • fun c => M i.succ c b := by
        funext c
        simp [mulVec, dotProduct, mul_comm]
      rw [h1, map_sum]
      funext c
      simp [shiftCols, mulVec, dotProduct, mul_comm]
    rw [hlin, ← h.2.2 i, ← mulVec_mulVec]
    exact ⟨_, rfl⟩
  finite_quotient i := IsFramed.finite_quotient ⟨_, isFrameMatrix_range h i⟩
  projective_quotient i := IsFramed.projective_quotient ⟨_, isFrameMatrix_range h i⟩
  rankAtStalk_quotient i q := by
    have := IsFramed.rankAtStalk_quotient ⟨_, isFrameMatrix_range h i⟩ q
    rwa [Fintype.card_fin, card_index] at this

theorem isFrameMatrix_ofData (h : IsChartData s M) (i : Fin (n + 1)) :
    ((ofData h).space i).IsFrameMatrix (s i) (M i) :=
  isFrameMatrix_range h i

theorem isChartData_of_isFrameMatrix {L : Chain A N n}
    (hM : ∀ i, (L.space i).IsFrameMatrix (s i) (M i)) : IsChartData s M := by
  refine ⟨fun i => (hM i).1, fun i => ?_, fun i => ?_⟩
  · exact (hM i.succ).eq_mul_submatrix fun b => L.le_succ i ((hM i.castSucc).col_mem b)
  · exact (hM i.castSucc).eq_mul_submatrix fun b => L.shift_mem i ((hM i.succ).col_mem b)

end Chain

open Chain MvPolynomial

/-- The coordinates on a chart: the entries of the frame matrices. -/
abbrev ChartVar (N n : ℕ) : Type := Σ i : Fin (n + 1), (Fin 2 × Fin N) × Fin (i : ℕ)

/-- The matrices of coordinates. -/
def genericMatrix (N n : ℕ) (i : Fin (n + 1)) :
    Matrix (Fin 2 × Fin N) (Fin (i : ℕ)) (MvPolynomial (ChartVar N n) ℂ) :=
  Matrix.of fun c b => X ⟨i, c, b⟩

/-- The equations of the chart of `s`. -/
def chartIdeal (s : Frame N n) : Ideal (MvPolynomial (ChartVar N n) ℂ) :=
  Ideal.span
    ((⋃ i, Set.range fun p : _ × _ =>
        ((genericMatrix N n i).submatrix (s i) id - 1) p.1 p.2) ∪
      (⋃ i : Fin n, Set.range fun p : _ × _ =>
        (genericMatrix N n i.succ * (genericMatrix N n i.castSucc).submatrix (s i.succ) id -
          genericMatrix N n i.castSucc) p.1 p.2) ∪
      (⋃ i : Fin n, Set.range fun p : _ × _ =>
        (genericMatrix N n i.castSucc *
            (shiftCols (genericMatrix N n i.succ)).submatrix (s i.castSucc) id -
          shiftCols (genericMatrix N n i.succ)) p.1 p.2))

/-- The ring of the chart of `s`. -/
abbrev ChartRing (s : Frame N n) : Type := MvPolynomial (ChartVar N n) ℂ ⧸ chartIdeal s

/-- The universal frame matrices. -/
def chartMatrix (s : Frame N n) (i : Fin (n + 1)) :
    Matrix (Fin 2 × Fin N) (Fin (i : ℕ)) (ChartRing s) :=
  (genericMatrix N n i).map (Ideal.Quotient.mk (chartIdeal s))

theorem map_eq_of_forall_sub_mem {μ ν R : Type*} [CommRing R] {I : Ideal R} {M K : Matrix μ ν R}
    (h : ∀ a b, (M - K) a b ∈ I) :
    M.map (Ideal.Quotient.mk I) = K.map (Ideal.Quotient.mk I) := by
  ext a b
  exact Ideal.Quotient.eq.2 (h a b)

theorem isChartData_chartMatrix (s : Frame N n) : IsChartData s (chartMatrix s) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [chartMatrix, submatrix_map, map_eq_of_forall_sub_mem (K := 1) fun a b => ?_,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact Ideal.subset_span (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨i, (a, b), rfl⟩)))
  · rw [chartMatrix, chartMatrix, submatrix_map, ← Matrix.map_mul]
    exact map_eq_of_forall_sub_mem fun a b =>
      Ideal.subset_span (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, (a, b), rfl⟩)))
  · rw [chartMatrix, chartMatrix, shiftCols_map, submatrix_map, ← Matrix.map_mul]
    exact map_eq_of_forall_sub_mem fun a b =>
      Ideal.subset_span (Or.inr (Set.mem_iUnion.2 ⟨i, (a, b), rfl⟩))

/-- The universal chain on the chart of `s`. -/
def universalChain (s : Frame N n) : Chain (ChartRing s) N n := ofData (isChartData_chartMatrix s)

theorem isFrameMatrix_universalChain (s : Frame N n) (i : Fin (n + 1)) :
    ((universalChain s).space i).IsFrameMatrix (s i) (chartMatrix s i) :=
  isFrameMatrix_ofData _ i

theorem isFramedBy_universalChain (s : Frame N n) : (universalChain s).IsFramedBy s :=
  fun i => ⟨_, isFrameMatrix_universalChain s i⟩

variable [Algebra ℂ A]

/-- The chains framed by `s` are the points of the chart. -/
theorem exists_map_universalChain_eq {s : Frame N n} {L : Chain A N n} (h : L.IsFramedBy s) :
    ∃ φ : ChartRing s →ₐ[ℂ] A, (universalChain s).map φ.toRingHom = L := by
  choose M hM using h
  let ev : MvPolynomial (ChartVar N n) ℂ →ₐ[ℂ] A := aeval fun v => M v.1 v.2.1 v.2.2
  have hev (i : Fin (n + 1)) : (genericMatrix N n i).map ev = M i := by
    ext c b
    simp [genericMatrix, ev]
  have hd := isChartData_of_isFrameMatrix hM
  have hker : chartIdeal s ≤ RingHom.ker ev := by
    refine Ideal.span_le.2 ?_
    rintro p ((hp | hp) | hp) <;> obtain ⟨i, ⟨a, b⟩, rfl⟩ := Set.mem_iUnion.1 hp <;>
      simp only [SetLike.mem_coe, RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
    · rw [← Matrix.map_apply (f := ev) (M := (genericMatrix N n i).submatrix (s i) id),
        ← submatrix_map, hev, hd.1, one_apply, one_apply]
      split_ifs <;> simp
    · rw [← Matrix.map_apply (f := ev) (M := genericMatrix N n i.castSucc), hev,
        ← Matrix.map_apply (f := ev) (M := _ * _), Matrix.map_mul, ← submatrix_map, hev, hev,
        hd.2.1]
    · rw [← Matrix.map_apply (f := ev) (M := shiftCols (genericMatrix N n i.succ)),
        ← Matrix.map_apply (f := ev) (M := _ * _), Matrix.map_mul, ← submatrix_map, hev,
        show (shiftCols (genericMatrix N n i.succ)).map ev = shiftCols (M i.succ) by
          rw [← hev]; exact (shiftCols_map ev.toRingHom _).symm, hd.2.2]
  refine ⟨Ideal.Quotient.liftₐ _ ev hker, Chain.ext (funext fun i => ?_)⟩
  have h1 := (isFrameMatrix_universalChain s i).coordMap
    (Ideal.Quotient.liftₐ _ ev hker).toRingHom
  have h2 : (chartMatrix s i).map (Ideal.Quotient.liftₐ _ ev hker).toRingHom = M i := by
    rw [← hev i, chartMatrix, Matrix.map_map]
    rfl
  rw [h2] at h1
  exact h1.2.trans (hM i).2.symm

/-- A point of the chart is determined by its chain. -/
theorem algHom_ext_of_map_universalChain {s : Frame N n} {φ ψ : ChartRing s →ₐ[ℂ] A}
    (h : (universalChain s).map φ.toRingHom = (universalChain s).map ψ.toRingHom) : φ = ψ := by
  refine Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun v => ?_)
  have h1 := (isFrameMatrix_universalChain s v.1).coordMap φ.toRingHom
  have h2 := (isFrameMatrix_universalChain s v.1).coordMap ψ.toRingHom
  rw [show coordMap φ.toRingHom ((universalChain s).space v.1) =
      coordMap ψ.toRingHom ((universalChain s).space v.1) from
    congrArg (fun K : Chain A N n => K.space v.1) h] at h1
  exact congrFun (congrFun (h1.unique h2) v.2.1) v.2.2

end CautisKamnitzer

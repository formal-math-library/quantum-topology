import Canon.AlgebraicTopology.Bordism.MadsenTillmann.Stable
import Mathlib.Algebra.Module.PUnit
import Canon.AlgebraicTopology.Spectrum.SpaceAction
import Canon.Lemmas.Topology.CubeBall
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Rank

open CategoryTheory unitInterval Matrix

noncomputable section

section Tests

/-- A symmetric idempotent `P` has `tr P = ∑ᵢⱼ Pᵢⱼ²`. -/
theorem Matrix.trace_eq_sum_sq {ι : Type} [Fintype ι] {P : Matrix ι ι ℝ} (h1 : Pᵀ = P)
    (h2 : IsIdempotentElem P) : P.trace = ∑ i, ∑ j, P i j * P i j := by
  have h2' : P * P = P := h2
  conv_lhs => rw [← h2']
  simp only [Matrix.trace, diag, mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show P j i = P i j by rw [← transpose_apply P i j, h1]]

/-- A symmetric idempotent with `tr P = 0` is zero. -/
theorem Matrix.eq_zero_of_trace_eq_zero {ι : Type} [Fintype ι] {P : Matrix ι ι ℝ} (h1 : Pᵀ = P)
    (h2 : IsIdempotentElem P) (h3 : P.trace = 0) : P = 0 := by
  have hs := (trace_eq_sum_sq h1 h2).symm.trans h3
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    mul_self_nonneg (P i j))).1 hs i (Finset.mem_univ _)
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_self_nonneg (P i j))).1 hi j (Finset.mem_univ _))

/-- Degenerate case: `Gr_0(ℝ^ι) = {0}`. -/
theorem Matrix.grassmannian_zero (ι : Type) [Fintype ι] : grassmannian ι 0 = {0} := by
  ext P
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact eq_zero_of_trace_eq_zero h1 h2 (by simpa using h3)
  · rintro rfl
    exact ⟨transpose_zero, zero_mul 0, by simp⟩

/-- Non-instance: the idempotent `[[1, 1], [0, 0]]` with `tr = 1` (the oblique projection onto the
first axis along the antidiagonal) is not in `Gr_1(ℝ²)`, which holds orthogonal projections only. -/
theorem Matrix.oblique_not_mem_grassmannian :
    IsIdempotentElem !![(1 : ℝ), 1; 0, 0] ∧ (!![(1 : ℝ), 1; 0, 0]).trace = 1 ∧
      !![(1 : ℝ), 1; 0, 0] ∉ grassmannian (Fin 2) 1 := by
  refine ⟨?_, by simp [Matrix.trace, Fin.sum_univ_two], fun h => ?_⟩
  · show _ * _ = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  · have := congrFun (congrFun h.1 0) 1
    simp at this

/-- Degenerate case: over an empty base the Thom space is a point. -/
theorem ThomSpace.subsingleton_of_isEmpty {X : Type} [TopologicalSpace X] [IsEmpty X] {ι : Type}
    [Fintype ι] (P : X → Matrix ι ι ℝ) : Subsingleton (ThomSpace P) :=
  ⟨fun a b => by
    induction a using Quot.ind with
    | mk a =>
      induction b using Quot.ind with
      | mk b =>
        rcases a with q | ⟨⟩
        · exact isEmptyElim q.1.1
        rcases b with q | ⟨⟩
        · exact isEmptyElim q.1.1
        rfl⟩

/-- Interior points `[x, v]`, `‖v‖ < 1`, of a Thom space are not the basepoint `∞`. -/
theorem ThomSpace.mk_ne_basepoint {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
    (P : X → Matrix ι ι ℝ) (q : ThomSpace.disc P) (hq : ‖q.1.2‖ < 1) :
    (Quot.mk _ (.inl q) : ThomSpace P) ≠ Quot.mk _ (.inr ()) := by
  intro h
  have := congrArg (Quot.lift (Sum.elim (fun q : ThomSpace.disc P => ‖q.1.2‖ < 1) fun _ => False)
    (by rintro _ _ ⟨q, rfl, rfl, hq⟩; simp only [Sum.elim_inl, hq, lt_self_iff_false,
      Sum.elim_inr])) h
  exact this.mp hq

/-- Rank zero: when `P = 0`, `Thom(X; P) = X₊`, every point being `∞` or some `[x, 0]`. -/
theorem ThomSpace.eq_base_or_zero {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
    (P : X → Matrix ι ι ℝ) (hP : ∀ x, P x = 0) (y : ThomSpace P) :
    y = Quot.mk _ (.inr ()) ∨ ∃ x, y = Quot.mk _ (.inl ⟨(x, 0), by simp [ThomSpace.disc]⟩) := by
  induction y using Quot.ind with
  | mk a =>
    rcases a with ⟨⟨x, w⟩, hw, -⟩ | ⟨⟩
    · right
      have : w = 0 := by rw [hP x, zero_mulVec] at hw; exact hw.symm
      subst this
      exact ⟨x, rfl⟩
    · left; rfl

/-- The projection onto the first summand of `ℝ^{m ⊕ m}`. -/
def diagFst (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := diagonal (Sum.elim 1 0)

/-- The trivial tower, `X_m = *`, `V_m` the first summand `ℝ^m ⊂ ℝ^{m ⊕ m}`. -/
def trivialTower : VirtualBundleTower.{0} 0 where
  X _ := PUnit
  V m := ContinuousMap.const _ (diagFst m)
  mem m _ := ⟨diagonal_transpose _, by
      show diagonal _ * diagonal _ = diagonal _
      rw [diagonal_mul_diagonal]; congr 1; funext i; rcases i with i | i <;> simp,
    by simp [diagFst, Matrix.trace, Fintype.sum_sum_type]⟩
  f _ := ContinuousMap.const _ PUnit.unit
  compat m _ v s t := by
    funext i
    rcases i with i | i <;> cases i using Fin.lastCases <;> simp [diagFst, snocSum, mulVec_diagonal]

/-- The origin of the level-0 disc of `trivialTower`. -/
def trivialOrigin : ThomSpace.disc (trivialTower.V 0) := ⟨(PUnit.unit, 0), by simp [ThomSpace.disc]⟩

/-- Test (`X = *`, `V` trivial, level `0`): `Thom(*; ℝ⁰) = S⁰` has exactly two points. -/
theorem trivialTower_space_zero :
    ∃ a b : (trivialTower.space 0).right, a ≠ b ∧ ∀ c, c = a ∨ c = b := by
  refine ⟨Quot.mk _ (.inl trivialOrigin), Quot.mk _ (.inr ()),
    ThomSpace.mk_ne_basepoint _ trivialOrigin (by simp [trivialOrigin]), fun c => ?_⟩
  induction c using Quot.ind with
  | mk a =>
    rcases a with ⟨⟨x, v⟩, hq⟩ | ⟨⟩
    · left
      obtain rfl : v = 0 := Subsingleton.elim _ _
      rfl
    · right; rfl

/-- The level-1 Thom space of the trivial tower collapses the unit sphere: `[*, e₁] = ∞`, while
`[*, e₁/2] ≠ ∞`. -/
theorem trivialTower_space_one_collapse :
    ∃ h h', (Quot.mk _ (.inl ⟨(PUnit.unit, Pi.single (Sum.inl 0) 1), h⟩) :
        ThomSpace (trivialTower.V 1)) = Quot.mk _ (.inr ()) ∧
      (Quot.mk _ (.inl ⟨(PUnit.unit, Pi.single (Sum.inl 0) (1 / 2)), h'⟩) :
        ThomSpace (trivialTower.V 1)) ≠ Quot.mk _ (.inr ()) := by
  have hv : ∀ a : ℝ, |a| ≤ 1 → (PUnit.unit, (Pi.single (Sum.inl 0) a : Fin 1 ⊕ Fin 1 → ℝ)) ∈
      ThomSpace.disc (trivialTower.V 1) := fun a ha => by
    refine ⟨?_, by simpa [Pi.norm_single, Real.norm_eq_abs] using ha⟩
    show diagFst 1 *ᵥ _ = _
    funext i; rcases i with i | i <;> fin_cases i <;> simp [diagFst, mulVec_diagonal]
  refine ⟨hv 1 (by norm_num), hv (1 / 2) (by norm_num [abs_of_pos]),
    Quot.sound ⟨_, rfl, rfl, by simp [Pi.norm_single]⟩, ThomSpace.mk_ne_basepoint _ _ ?_⟩
  simp only [Pi.norm_single]; norm_num

/-- The structure map of `Thom(*; trivial)` at level `0` sends `[[*, 0], ¾]` to `[*, (½, 0)]`:
the suspension coordinate `s` becomes the new direction `2s - 1` of `V`. -/
theorem trivialTower_structureMap_apply :
    ∃ h, (trivialTower.structureMap 0).right.hom (Quot.mk _ ((Quot.mk _ (.inl trivialOrigin) :
      ThomSpace (trivialTower.V 0)), (⟨3 / 4, by norm_num, by norm_num⟩ : I))) =
      (Quot.mk _ (.inl ⟨(PUnit.unit, snocSum 0 (1 / 2) 0), h⟩) : ThomSpace (trivialTower.V 1)) := by
  obtain ⟨h, e⟩ : ∃ h, (trivialTower.structureMap 0).right.hom (Quot.mk _ ((Quot.mk _
      (.inl trivialOrigin) : ThomSpace (trivialTower.V 0)),
        (⟨3 / 4, by norm_num, by norm_num⟩ : I))) =
      (Quot.mk _ (.inl ⟨(PUnit.unit, snocSum 0 (2 * (3 / 4 : ℝ) - 1) 0), h⟩) :
        ThomSpace (trivialTower.V 1)) := ⟨_, rfl⟩
  generalize hx : 2 * (3 / 4 : ℝ) - 1 = a at h e
  obtain rfl : a = 1 / 2 := by rw [← hx]; norm_num
  exact ⟨h, e⟩

/-- `-(-V) = V`: for every tower, negating twice recovers the bundles (the complement and the
exchange of summands are commuting involutions). -/
theorem VirtualBundleTower.neg_neg_V {d : ℤ} (T : VirtualBundleTower.{0} d) (m : ℕ) (x : T.X m) :
    T.neg.neg.V m x = T.V m x := by
  show (1 - (1 - T.V m x).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _)).submatrix
    (Equiv.sumComm _ _) (Equiv.sumComm _ _) = _
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [one_apply]

/-- The trivial bundle is its own negative: `-(V_m) = V_m` when `V_m` is the first summand. -/
theorem VirtualBundleTower.neg_V_of_eq_diagFst {d : ℤ} (T : VirtualBundleTower.{0} d) (m : ℕ)
    (x : T.X m) (h : T.V m x = diagFst m) : T.neg.V m x = diagFst m := by
  show (1 - T.V m x).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) = _
  rw [h]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [diagFst, one_apply, diagonal_apply]

/-- The line of slope `1` in `ℝ^{1 ⊕ 1}`. -/
def line45 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun _ _ => 1 / 2

/-- The line of slope `-1` in `ℝ^{1 ⊕ 1}`. -/
def lineNeg45 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fun i j => if i = j then 1 / 2 else -1 / 2

/-- On `Gr_1(ℝ^{1 ⊕ 1})`, `-1` sends the line of slope `1` to the line of slope `-1` (its
orthogonal complement), not to itself. -/
theorem VirtualBundleTower.neg_V_line45 {d : ℤ} (T : VirtualBundleTower.{0} d) (x : T.X 1)
    (h : T.V 1 x = line45) : T.neg.V 1 x = lineNeg45 := by
  show (1 - T.V 1 x).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) = _
  rw [h]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [line45, lineNeg45, one_apply, Sum.inl_ne_inr, Sum.inr_ne_inl]

namespace Matrix

/-- The trivial representation of the trivial group on `ℝ¹`. -/
def trivialRep : Unit →* orthogonalGroup (Fin 1) ℝ := 1

/-- On `St_1(ℝ¹) = {±1}` the frame projection is the identity. -/
theorem StiefelBorel.proj_fin_one (x : StiefelBorel (Fin 1) trivialRep PUnit.{1}) :
    StiefelBorel.proj (Fin 1) trivialRep PUnit x = 1 := by
  induction x using Quot.ind with
  | mk a =>
    obtain ⟨⟨A, hA⟩, e⟩ := a
    have hA : Aᵀ * A = 1 := hA
    show A * Aᵀ = 1
    ext i j
    fin_cases i; fin_cases j
    simpa [mul_apply] using congrFun (congrFun hA 0) 0

/-- The quotient bundle `Q_q` over `X_{n,n+q}` has rank `q`. -/
theorem StiefelBorel.trace_one_sub_proj {n q : ℕ} {H : Type} [Group H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) (E : Type) [TopologicalSpace E] [MulAction H E]
    (x : StiefelBorel (Fin (n + q)) ρ E) :
    (1 - StiefelBorel.proj (Fin (n + q)) ρ E x).trace = q := by
  induction x using Quot.ind with
  | mk a =>
    obtain ⟨⟨A, hA⟩, e⟩ := a
    have hA : Aᵀ * A = 1 := hA
    show (1 - A * Aᵀ).trace = (q : ℝ)
    rw [trace_sub, trace_one, trace_mul_comm, hA, trace_one, Fintype.card_fin, Fintype.card_fin]
    push_cast; ring

end Matrix

/-- The frame `e₁ ∈ St_1(ℝ^{1 ⊕ 1})`. -/
def frameFst : stiefel (Fin 1 ⊕ Fin 1) 1 :=
  ⟨of fun i _ => if i = .inl 0 then 1 else 0, by
    show (of _)ᵀ * of _ = 1
    ext i j
    fin_cases i; fin_cases j
    simp [mul_apply]⟩

namespace Matrix

/-- `P ⊕ ℝ`: the projection `P` of `ℝ^{m ⊕ m}` extended to `ℝ^{(m+1) ⊕ (m+1)}` by the new
first-summand direction: `stabProj P (v, s, t) = (P v, s, 0)` in the coordinates of `snocSum`. -/
def stabProj {m : ℕ} (P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℝ :=
  of fun i j =>
    snocSum (fun k => snocSum (P k) 0 0 j) (if j = .inl (Fin.last m) then 1 else 0) 0 i

/-- Every vector of `ℝ^{(m+1) ⊕ (m+1)}` is `snocSum` of its initial parts and its two last
coordinates. -/
theorem snocSum_init {m : ℕ} (x : Fin (m + 1) ⊕ Fin (m + 1) → ℝ) :
    x = snocSum (Sum.elim (fun k => x (.inl k.castSucc)) fun k => x (.inr k.castSucc))
      (x (.inl (Fin.last m))) (x (.inr (Fin.last m))) := by
  funext i
  rcases i with i | i <;> induction i using Fin.lastCases <;>
    simp only [snocSum, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
      Function.comp_apply]

/-- `stabProj P (v, s, t) = (P v, s, 0)`. -/
theorem stabProj_mulVec {m : ℕ} (P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (v : Fin m ⊕ Fin m → ℝ) (s t : ℝ) :
    stabProj P *ᵥ snocSum v s t = snocSum (P *ᵥ v) s 0 := by
  funext i
  rcases i with i | i <;> induction i using Fin.lastCases <;>
    simp only [mulVec, dotProduct, stabProj, snocSum, of_apply, Sum.elim_inl, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply, Fintype.sum_sum_type,
      Fin.sum_univ_castSucc, Sum.inl.injEq, Fin.castSucc_ne_last, reduceCtorEq, ↓reduceIte,
      ite_mul, one_mul, zero_mul, Finset.sum_const_zero, zero_add, add_zero]

/-- `(stabProj P)ᵀ (v, s, t) = (Pᵀ v, s, 0)`. -/
theorem transpose_stabProj_mulVec {m : ℕ} (P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (v : Fin m ⊕ Fin m → ℝ) (s t : ℝ) :
    (stabProj P)ᵀ *ᵥ snocSum v s t = snocSum (Pᵀ *ᵥ v) s 0 := by
  funext j
  rcases j with j | j <;> induction j using Fin.lastCases <;>
    simp only [mulVec, dotProduct, stabProj, snocSum, transpose_apply, of_apply, Sum.elim_inl,
      Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply, Fintype.sum_sum_type,
      Fin.sum_univ_castSucc, Sum.inl.injEq, Fin.castSucc_ne_last, reduceCtorEq, ↓reduceIte,
      one_mul, zero_mul, Finset.sum_const_zero, zero_add, add_zero]

/-- `stabProj` sends `Gr_{m+d}(ℝ^{m ⊕ m})` to `Gr_{m+1+d}(ℝ^{(m+1) ⊕ (m+1)})`. -/
theorem stabProj_mem {m : ℕ} {d : ℤ} {P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ}
    (hP : P ∈ grassmannian (Fin m ⊕ Fin m) (m + d)) :
    stabProj P ∈ grassmannian (Fin (m + 1) ⊕ Fin (m + 1)) (((m + 1 : ℕ) : ℤ) + d) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨ext_iff_mulVec.2 fun x => ?_, ext_iff_mulVec.2 fun x => ?_, ?_⟩
  · rw [snocSum_init x, transpose_stabProj_mulVec, stabProj_mulVec, h1]
  · rw [snocSum_init x, ← mulVec_mulVec]
    simp only [stabProj_mulVec, mulVec_mulVec, h2.eq]
  · have h3' : ∑ a, P (.inl a) (.inl a) + ∑ b, P (.inr b) (.inr b) = ((m : ℤ) + d : ℤ) := by
      rw [← h3]
      simp only [Matrix.trace, diag, Fintype.sum_sum_type]
    simp only [Matrix.trace, diag, stabProj, of_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
      snocSum, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last,
      Function.comp_apply, if_true, add_zero]
    push_cast at h3' ⊢
    linarith

/-- `stabProj` is continuous. -/
theorem continuous_stabProj {m : ℕ} :
    Continuous fun P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ => stabProj P :=
  continuous_pi fun i => continuous_pi fun j => by
    rcases i with i | i <;> rcases j with j | j <;> induction i using Fin.lastCases <;>
      induction j using Fin.lastCases <;>
      simp only [stabProj, of_apply, snocSum, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last,
        Fin.snoc_castSucc, Function.comp_apply, Sum.inl.injEq, Fin.castSucc_ne_last,
        reduceCtorEq, ↓reduceIte] <;>
      first
      | exact continuous_const
      | exact (continuous_apply _).comp (continuous_apply _)

end Matrix

namespace VirtualBundleTower

/-- The universal Grassmannian tower of virtual dimension `d`: `X_m = Gr_{m+d}(ℝ^{m ⊕ m})` with
its tautological projection `V_m P = P` and `f_m = stabProj`, `P ↦ P ⊕ ℝ` (§6.1.4 with
`V = id : BO → BO`, `Thom(BO; V ⊕ ℝ^d)`); `X_1 = Gr_{1+d}(ℝ^{1 ⊕ 1})` is `ℝP¹` for `d = 0`. -/
def universal (d : ℤ) : VirtualBundleTower.{0} d where
  X m := ↥(grassmannian (Fin m ⊕ Fin m) (m + d))
  V _ := ⟨Subtype.val, continuous_subtype_val⟩
  mem _ x := x.2
  f _ := ⟨fun x => ⟨stabProj x.1, stabProj_mem x.2⟩,
    (continuous_stabProj.comp continuous_subtype_val).subtype_mk _⟩
  compat _ x v s t := stabProj_mulVec x.1 v s t

/-- Model: the universal Grassmannian tower of virtual dimension `1`, `X_m = Gr_{m+1}(ℝ^{m ⊕ m})`
— `X_0 = ∅`, `X_1 = Gr_2(ℝ²)` a point, `X_2 = Gr_3(ℝ⁴) ≅ ℝP³` with its tautological 3-plane
bundle —, whose Thom spectrum is `Thom(BO; V ⊕ ℝ) = Σ MO` in the presentation of §6.1.4. -/
def universalOne : VirtualBundleTower.{0} 1 := universal 1

/-- The 3-plane `ℝ² ⊕ (ℝ ⊕ 0) ⊂ ℝ^{2 ⊕ 2}`. -/
def plane3a : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := diagonal (Sum.elim 1 ![1, 0])

/-- The 3-plane `ℝ² ⊕ (0 ⊕ ℝ) ⊂ ℝ^{2 ⊕ 2}`. -/
def plane3b : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := diagonal (Sum.elim 1 ![0, 1])

/-- `plane3a ∈ Gr_3(ℝ^{2 ⊕ 2})`. -/
theorem plane3a_mem : plane3a ∈ grassmannian (Fin 2 ⊕ Fin 2) (((2 : ℕ) : ℤ) + 1) :=
  ⟨diagonal_transpose _, by
    show diagonal _ * diagonal _ = diagonal _
    rw [diagonal_mul_diagonal]; congr 1; funext i; rcases i with i | i <;> fin_cases i <;> simp,
  by norm_num [plane3a, Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_two]⟩

/-- `plane3b ∈ Gr_3(ℝ^{2 ⊕ 2})`. -/
theorem plane3b_mem : plane3b ∈ grassmannian (Fin 2 ⊕ Fin 2) (((2 : ℕ) : ℤ) + 1) :=
  ⟨diagonal_transpose _, by
    show diagonal _ * diagonal _ = diagonal _
    rw [diagonal_mul_diagonal]; congr 1; funext i; rcases i with i | i <;> fin_cases i <;> simp,
  by norm_num [plane3b, Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_two]⟩

/-- Non-degeneracy: the level-`2` space `X_2 = Gr_3(ℝ^{2 ⊕ 2})` of `universalOne` has two
distinct points (the 3-planes `plane3a ≠ plane3b`), so the carrier is not a point. -/
theorem universalOne_X_two_nontrivial : ∃ a b : universalOne.X 2, a ≠ b :=
  ⟨⟨plane3a, plane3a_mem⟩, ⟨plane3b, plane3b_mem⟩, fun h => by
    have := congrFun (congrFun (congrArg Subtype.val h) (.inr 0)) (.inr 0)
    simp [plane3a, plane3b] at this⟩

/-- The tautological bundle of `universalOne` at level `2` is not constant: `V_2` takes the two
distinct values `plane3a`, `plane3b`. -/
theorem universalOne_V_two_ne :
    universalOne.V 2 ⟨plane3a, plane3a_mem⟩ ≠ universalOne.V 2 ⟨plane3b, plane3b_mem⟩ := by
  intro h
  have := congrFun (congrFun h (.inr 0)) (.inr 0)
  change plane3a (.inr 0) (.inr 0) = plane3b (.inr 0) (.inr 0) at this
  simp [plane3a, plane3b] at this

end VirtualBundleTower

namespace VirtualBundleTower

/-- `-V` is fibrewise the orthogonal complement of `V` (summands exchanged back):
`(-V)_m · σ V_m σ = 0` for every tower. Catches a `(-1) : BO → BO` exchanging the summands by
the rotation `(a, b) ↦ (-b, a)` instead of the swap: that sends the line of slope `1` in
`ℝ^{1 ⊕ 1}` to itself, not to its complement.
Catalogue: qt-def-thom-spectrum-of-a-virtual-bundle. -/
theorem neg_V_mul_swap {d : ℤ} (T : VirtualBundleTower.{0} d) (m : ℕ) (x : T.X m) :
    T.neg.V m x * (T.V m x).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) = 0 := by
  show (1 - T.V m x).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) * _ = 0
  rw [submatrix_mul_equiv, (T.mem m x).2.1.one_sub_mul_self]; rfl

end VirtualBundleTower

section SmashAgreement

universe u₁ v₁ w₁ w₂

/-- Agreement (`CoordinateFree.SpacePairingHom`): for a prespectrum `E` and a based
space `(X, x₀)`, a family `g_V : E_V × X → Y_V` is a map out of `(E ∧ X)_pre`,
`(E ∧ X)_V = E_V ∧ X`, exactly when each `g_V` sends the wedge `{*} × X ∪ E_V × {x₀}` to the
basepoint (so factors through the smash `E_V ∧ X`) and the `g_V` commute with the structure maps
`(e, a) ∧ x ↦ i_{V,W}(e, a) ∧ x` derived from those of `E`.
Catalogue: qt-con-smash-product-of-a-spectrum-with-a-space. -/
theorem spaceSmashHom_agreement {U : Type u₁} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {A : CoordinateFree.IndexingSet U} (E : CoordinateFree.Prespectrum.{u₁, w₁} A) {X : Type v₁}
    [TopologicalSpace X] (x₀ : X) (Y : CoordinateFree.Prespectrum.{u₁, w₂} A)
    (g : ∀ V : A, C(E.space V × X, Y.space V)) :
    (∃ φ : CoordinateFree.SpacePairingHom E x₀ Y, φ.map = g) ↔
      (∀ V (p : E.space V × X), (p.1 = E.base V ∨ p.2 = x₀) → g V p = Y.base V) ∧
      ∀ (V W : A) (h : V.1 ≤ W.1) (p : E.space V × OnePoint ↥(W.1 ⊓ V.1ᗮ)) (x : X),
        g W (E.structureMap V W h p, x) = Y.structureMap V W h (g V (p.1, x), p.2) := by
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨fun V p hp => ?_, φ.map_structureMap⟩
    obtain ⟨e, x⟩ := p
    rcases hp with h | h <;> dsimp only at h <;> subst h
    exacts [φ.map_base_left V x, φ.map_base_right V e]
  · rintro ⟨h1, h2⟩
    exact ⟨⟨g, fun V x => h1 V _ (.inl rfl), fun V e => h1 V _ (.inr rfl), h2⟩, rfl⟩

end SmashAgreement

namespace StableWitness

open InnerProductSpace Topology SymmetryType

/-- `ℓ²(ℕ)`, the model of `ℝ^∞`. -/
abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

/-- `(T x)_{2i+1} = x_i`, `(T x)_{2i} = 0`. -/
def oddFun (x : ℕ → ℝ) : ℕ → ℝ := fun k => if k % 2 = 1 then x (k / 2) else 0

theorem oddFun_odd (x : ℕ → ℝ) (i : ℕ) : oddFun x (2 * i + 1) = x i := by
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp only [oddFun, h1, h2, ↓reduceIte]

theorem oddFun_even (x : ℕ → ℝ) (i : ℕ) : oddFun x (2 * i) = 0 := by
  have h1 : (2 * i) % 2 ≠ 1 := by omega
  simp only [oddFun, h1, ↓reduceIte]

theorem odd_injective : Function.Injective fun i : ℕ => 2 * i + 1 := fun a b h => by
  simp only at h; omega

theorem oddFun_eq_zero (x : ℕ → ℝ) {k : ℕ} (hk : k ∉ Set.range fun i : ℕ => 2 * i + 1) :
    oddFun x k = 0 := by
  have : k % 2 ≠ 1 := fun h => hk ⟨k / 2, show 2 * (k / 2) + 1 = k by omega⟩
  simp only [oddFun, this, ↓reduceIte]

theorem memℓp_oddFun (x : L2) : Memℓp (oddFun x) 2 := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  refine (memℓp_gen_iff h2).2 ((odd_injective.summable_iff fun k hk => ?_).1 ?_)
  · simp only [oddFun_eq_zero x hk, norm_zero, ENNReal.toReal_ofNat]; norm_num
  · have := (memℓp_gen_iff h2).1 x.2
    refine this.congr fun i => ?_
    simp only [Function.comp_apply, oddFun_odd]

/-- The odd placement as a map `ℓ² → ℓ²`. -/
def oddVec (x : L2) : L2 := ⟨oddFun x, memℓp_oddFun x⟩

theorem oddVec_apply (x : L2) (k : ℕ) : (oddVec x : ℕ → ℝ) k = oddFun x k := rfl

theorem inner_oddVec (x y : L2) : inner ℝ (oddVec x) (oddVec y) = inner ℝ x y := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine ((odd_injective.tsum_eq fun k hk => ?_).symm.trans ?_)
  · exact by_contra fun hr => hk (by
      change inner ℝ (oddFun x k) (oddFun y k) = 0
      rw [oddFun_eq_zero x hr, inner_zero_left])
  · refine tsum_congr fun i => ?_
    change inner ℝ (oddFun x (2 * i + 1)) (oddFun y (2 * i + 1)) = _
    rw [oddFun_odd, oddFun_odd]

/-- `T` as a linear map. -/
def oddLin : L2 →ₗ[ℝ] L2 where
  toFun := oddVec
  map_add' x y := lp.ext <| funext fun k => by
    simp only [oddVec_apply, lp.coeFn_add, Pi.add_apply, oddFun]; split_ifs <;> simp
  map_smul' c x := lp.ext <| funext fun k => by
    simp only [oddVec_apply, lp.coeFn_smul, Pi.smul_apply, oddFun, smul_eq_mul,
      RingHom.id_apply]; split_ifs <;> simp

/-- `T` as a linear isometry. -/
def oddIso : L2 →ₗᵢ[ℝ] L2 := oddLin.isometryOfInner inner_oddVec

theorem oddIso_apply (x : L2) (k : ℕ) : (oddIso x : ℕ → ℝ) k = oddFun x k := rfl

/-- The standard basis vector `e_k`. -/
def ev (k : ℕ) : L2 := lp.single 2 k (1 : ℝ)

theorem inner_ev_right (x : L2) (k : ℕ) : inner ℝ x (ev k) = (x : ℕ → ℝ) k := by
  rw [ev, lp.inner_single_right]; simp

theorem orthonormal_ev : Orthonormal ℝ ev := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_ev_right, ev, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem inner_oddIso_ev_even (x : L2) (i : ℕ) : inner ℝ (oddIso x) (ev (2 * i)) = 0 := by
  rw [inner_ev_right, oddIso_apply, oddFun_even]

theorem continuousOn_gramSchmidt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (n : Fin m) :
    ContinuousOn (fun f : Fin m → E => gramSchmidt ℝ f n) {f | LinearIndependent ℝ f} := by
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    have heq : (fun f : Fin m → E => gramSchmidt ℝ f n) = fun f => f n - ∑ i ∈ Finset.Iio n,
        (inner ℝ (gramSchmidt ℝ f i) (f n) / ‖gramSchmidt ℝ f i‖ ^ 2) • gramSchmidt ℝ f i := by
      funext f
      have := gramSchmidt_def'' ℝ f n
      simp only [RCLike.ofReal_real_eq_id, id] at this
      exact eq_sub_of_add_eq this.symm
    rw [heq]
    refine (continuous_apply n).continuousOn.sub (continuousOn_finsetSum _ fun i hi => ?_)
    have hi' := ih i (Finset.mem_Iio.1 hi)
    exact ((hi'.inner (continuous_apply n).continuousOn).div (hi'.norm.pow 2)
      fun f hf => pow_ne_zero 2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero i hf))).smul hi'

theorem continuousOn_gramSchmidtNormed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} :
    ContinuousOn (fun f : Fin m → E => gramSchmidtNormed ℝ f) {f | LinearIndependent ℝ f} := by
  refine continuousOn_pi.2 fun n => ?_
  have h := continuousOn_gramSchmidt (E := E) n
  have heq : (fun f : Fin m → E => gramSchmidtNormed ℝ f n) =
      fun f => ‖gramSchmidt ℝ f n‖⁻¹ • gramSchmidt ℝ f n := by
    funext f; simp only [gramSchmidtNormed, RCLike.ofReal_real_eq_id, id]
  rw [heq]
  exact (h.norm.inv₀ fun f hf => norm_ne_zero_iff.2 (gramSchmidt_ne_zero n hf)).smul h

theorem gramSchmidtNormed_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {f : Fin m → E} (hf : Orthonormal ℝ f) :
    gramSchmidtNormed ℝ f = f := by
  funext n
  rw [gramSchmidtNormed, gramSchmidt_of_orthogonal ℝ hf.2, hf.1 n]
  simp

/-- `V_m(ℝ^∞)`: orthonormal `m`-frames in `ℓ²`, with the subspace topology of `(ℓ²)^m`. -/
abbrev Frame (m : ℕ) : Type := {B : Fin m → L2 // Orthonormal ℝ B}

/-- `(G • B)_j = ∑ᵢ G_{ji} Bᵢ`: a matrix acting on `m`-tuples of vectors. -/
def mix {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (B : Fin m → L2) : Fin m → L2 :=
  fun j => ∑ i, G j i • B i

theorem mix_one {m : ℕ} (B : Fin m → L2) : mix 1 B = B := by
  funext j
  simp only [mix, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

theorem mix_mix {m : ℕ} (G K : Matrix (Fin m) (Fin m) ℝ) (B : Fin m → L2) :
    mix G (mix K B) = mix (G * K) B := by
  funext j
  simp only [mix, mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem inner_mix_left {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (B : Fin m → L2) (j : Fin m)
    (v : L2) : inner ℝ (mix G B j) v = ∑ i, G j i * inner ℝ (B i) v := by
  simp only [mix, sum_inner, real_inner_smul_left]

theorem orthonormal_mix {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G * Gᵀ = 1)
    {B : Fin m → L2} (hB : Orthonormal ℝ B) : Orthonormal ℝ (mix G B) := by
  classical
  rw [orthonormal_iff_ite] at hB ⊢
  intro j k
  have : inner ℝ (mix G B j) (mix G B k) = (G * Gᵀ) j k := by
    rw [inner_mix_left]
    simp only [mix, inner_sum, real_inner_smul_right, hB, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_apply, transpose_apply]
  rw [this, hG, one_apply]

theorem continuous_mix {m : ℕ} {X : Type*} [TopologicalSpace X]
    {G : X → Matrix (Fin m) (Fin m) ℝ} {B : X → Fin m → L2} (hG : Continuous G)
    (hB : Continuous B) : Continuous fun x => mix (G x) (B x) :=
  continuous_pi fun j => continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp ((continuous_apply j).comp hG)).smul
      ((continuous_apply i).comp hB)

/-- The even frame `(e₀, e₂, …, e_{2m-2})`. -/
def evenFrame (m : ℕ) : Frame m :=
  ⟨fun j => ev (2 * j), orthonormal_ev.comp _ fun a b h => Fin.ext (by omega)⟩

/-- The odd placement of frames, `B ↦ T B`. -/
def oddFrame (m : ℕ) : C(Frame m, Frame m) :=
  ⟨fun B => ⟨oddIso ∘ B.1, B.2.comp_linearIsometry oddIso⟩,
    (continuous_pi fun j => oddIso.continuous.comp ((continuous_apply j).comp
      continuous_subtype_val)).subtype_mk _⟩

theorem eq_zero_of_line_odd {t : ℝ} (ht : t ≤ 1) {y : L2}
    (h : (1 - t) • y + t • oddIso y = 0) : y = 0 := by
  have hk : ∀ k, (1 - t) * (y : ℕ → ℝ) k + t * oddFun y k = 0 := fun k => by
    have := congrArg (fun z : L2 => (z : ℕ → ℝ) k) h
    simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      oddIso_apply, lp.coeFn_zero, Pi.zero_apply] using this
  refine lp.ext (funext fun k => ?_)
  rw [lp.coeFn_zero, Pi.zero_apply]
  rcases eq_or_lt_of_le ht with rfl | ht
  · simpa only [sub_self, zero_mul, one_mul, zero_add, oddFun_odd] using hk (2 * k + 1)
  · have hpos : 0 < 1 - t := by linarith
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have : oddFun y k = 0 := by
        unfold oddFun
        split_ifs with h1
        · exact ih _ (by omega)
        · rfl
      have := hk k
      rw [‹oddFun y k = 0›, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'

theorem linearIndependent_line_odd {m : ℕ} (B : Frame m) (t : I) :
    LinearIndependent ℝ fun j => (1 - (t : ℝ)) • B.1 j + (t : ℝ) • oddIso (B.1 j) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have hy : (1 - (t : ℝ)) • (∑ j, g j • B.1 j) + (t : ℝ) • oddIso (∑ j, g j • B.1 j) = 0 := by
    rw [← hg, map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_add, smul_comm _ (g j), smul_comm _ (g j)]
  exact Fintype.linearIndependent_iff.1 B.2.linearIndependent g (eq_zero_of_line_odd t.2.2 hy)

theorem linearIndependent_line_even {m : ℕ} (B : Frame m) (t : I) :
    LinearIndependent ℝ fun j => (1 - (t : ℝ)) • oddIso (B.1 j) + (t : ℝ) • (evenFrame m).1 j := by
  refine Fintype.linearIndependent_iff.2 fun g hg j => ?_
  have hin := congrArg (fun z => inner ℝ z (ev (2 * j))) hg
  simp only [sum_inner, inner_add_left, real_inner_smul_left, inner_oddIso_ev_even, mul_zero,
    zero_add, inner_zero_left] at hin
  have he : ∀ i, inner ℝ ((evenFrame m).1 i) (ev (2 * j)) = if i = j then 1 else 0 := fun i => by
    classical
    have := (orthonormal_iff_ite.1 (evenFrame m).2) i j
    exact this
  simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hin
  rcases eq_or_ne (t : ℝ) 0 with h0 | h0
  · have hg' : ∑ i, g i • B.1 i = 0 := by
      have : oddIso (∑ i, g i • B.1 i) = 0 := by
        rw [← hg, h0, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, sub_zero, one_smul, zero_smul, add_zero]
      exact (map_eq_zero_iff oddIso oddIso.injective).1 this
    exact Fintype.linearIndependent_iff.1 B.2.linearIndependent g hg' j
  · have h2 : (t : ℝ) * g j = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left h0

/-- Gram–Schmidt of a linearly independent `m`-tuple, as a frame. -/
def gsFrame {m : ℕ} (f : Fin m → L2) (hf : LinearIndependent ℝ f) : Frame m :=
  ⟨gramSchmidtNormed ℝ f, gramSchmidtNormed_orthonormal hf⟩

/-- The straight line `(1 - t) B + t T B`. -/
def lineOdd {m : ℕ} (p : I × Frame m) : Fin m → L2 :=
  fun j => (1 - (p.1 : ℝ)) • p.2.1 j + (p.1 : ℝ) • oddIso (p.2.1 j)

/-- The straight line `(1 - t) T B + t e_{2•}`. -/
def lineEven {m : ℕ} (p : I × Frame m) : Fin m → L2 :=
  fun j => (1 - (p.1 : ℝ)) • oddIso (p.2.1 j) + (p.1 : ℝ) • (evenFrame m).1 j

theorem continuous_lineOdd (m : ℕ) : Continuous (lineOdd (m := m)) := by
  refine continuous_pi fun j => ?_
  have hB : Continuous fun p : I × Frame m => p.2.1 j :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous fun p : I × Frame m => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).smul hB).add (ht.smul (oddIso.continuous.comp hB))

theorem continuous_lineEven (m : ℕ) : Continuous (lineEven (m := m)) := by
  refine continuous_pi fun j => ?_
  have hB : Continuous fun p : I × Frame m => p.2.1 j :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous fun p : I × Frame m => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).smul (oddIso.continuous.comp hB)).add
    (ht.smul continuous_const)

theorem continuous_gsFrame {m : ℕ} {X : Type*} [TopologicalSpace X] {f : X → Fin m → L2}
    (hf : Continuous f) (hli : ∀ x, LinearIndependent ℝ (f x)) :
    Continuous fun x => gsFrame (f x) (hli x) :=
  (continuousOn_gramSchmidtNormed.comp_continuous hf hli).subtype_mk _

theorem gsFrame_of_orthonormal {m : ℕ} (B : Frame m) (f : Fin m → L2) (hf : f = B.1)
    (hli : LinearIndependent ℝ f) : gsFrame f hli = B := by
  subst hf; exact Subtype.ext (gramSchmidtNormed_of_orthonormal B.2)

/-- The homotopy `B ≃ T B`: Gram–Schmidt of `(1 - t) B + t T B`. -/
def homotopyOdd (m : ℕ) : ContinuousMap.Homotopy (ContinuousMap.id (Frame m)) (oddFrame m) where
  toFun p := gsFrame (lineOdd p) (linearIndependent_line_odd p.2 p.1)
  continuous_toFun := continuous_gsFrame (continuous_lineOdd m) _
  map_zero_left B := gsFrame_of_orthonormal B _ (funext fun j => by
    simp only [lineOdd, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]) _
  map_one_left B := gsFrame_of_orthonormal (oddFrame m B) _ (funext fun j => by
    simp only [lineOdd, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]; rfl) _

/-- The homotopy `T B ≃ (e₀, e₂, …)`: Gram–Schmidt of `(1 - t) T B + t e_{2•}`. -/
def homotopyEven (m : ℕ) :
    ContinuousMap.Homotopy (oddFrame m) (ContinuousMap.const _ (evenFrame m)) where
  toFun p := gsFrame (lineEven p) (linearIndependent_line_even p.2 p.1)
  continuous_toFun := continuous_gsFrame (continuous_lineEven m) _
  map_zero_left B := gsFrame_of_orthonormal (oddFrame m B) _ (funext fun j => by
    simp only [lineEven, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]; rfl) _
  map_one_left B := gsFrame_of_orthonormal (evenFrame m) _ (funext fun j => by
    simp only [lineEven, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]) _

/-- `V_m(ℓ²)` is contractible. -/
theorem contractibleSpace_frame (m : ℕ) : ContractibleSpace (Frame m) :=
  (contractible_iff_id_nullhomotopic _).2
    ⟨evenFrame m, (ContinuousMap.Homotopic.trans ⟨homotopyOdd m⟩ ⟨homotopyEven m⟩)⟩

/-- If an open invariant `W ⊆ E` carries a continuous `G`-equivariant map `σ : W → G`, then over
the image of `W` the orbit map `E → E / G` is trivial: `s [x] = σ(x)⁻¹ • x` is a section and
`(u, g) ↦ g • s u` is an open embedding onto `W`. -/
theorem locallyTrivial_of_slice {G E : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
    (W : Set E) (hW : IsOpen W) (hWs : ∀ (g : G) {x : E}, x ∈ W → g • x ∈ W)
    (sl : W → G) (hsl : Continuous sl)
    (hslg : ∀ (g : G) (w : W), sl ⟨g • w.1, hWs g w.2⟩ = g * sl w) {x : E} (hx : x ∈ W) :
    ∃ U : Set (Quotient (MulAction.orbitRel G E)), IsOpen U ∧ Quotient.mk _ x ∈ U ∧
    ∃ s : C(U, E), (∀ u, Quotient.mk _ (s u) = u.1) ∧
      IsOpenEmbedding fun p : U × G => p.2 • s p.1 := by
  let π : E → Quotient (MulAction.orbitRel G E) := Quotient.mk _
  have hπo : IsOpenQuotientMap π := MulAction.isOpenQuotientMap_quotientMk
  have hπ : ∀ (g : G) (y : E), π (g • y) = π y := fun g y => Quotient.sound ⟨g, rfl⟩
  let U := π '' W
  have hpre : π ⁻¹' U = W := by
    ext y
    refine ⟨fun ⟨w, hw, hwy⟩ => ?_, fun hy => ⟨y, hy, rfl⟩⟩
    obtain ⟨g, hg⟩ : w ∈ MulAction.orbit G y := Quotient.exact hwy
    have : y = g⁻¹ • w := by rw [← hg, inv_smul_smul]
    exact this ▸ hWs _ hw
  have hUo : IsOpen U := hπo.isOpenMap W hW
  let q : π ⁻¹' U → U := U.restrictPreimage π
  let qc : C(π ⁻¹' U, U) := ⟨q, (hπo.isQuotientMap.restrictPreimage_isOpen hUo).continuous⟩
  have hq : IsQuotientMap qc := hπo.isQuotientMap.restrictPreimage_isOpen hUo
  let sl' : π ⁻¹' U → G := fun y => sl ⟨y.1, hpre ▸ y.2⟩
  have hsl' : Continuous sl' := hsl.comp (continuous_inclusion hpre.le)
  have hsl'g : ∀ (g : G) (y : π ⁻¹' U) (h), sl' ⟨g • y.1, h⟩ = g * sl' y :=
    fun g y _ => hslg g ⟨y.1, hpre ▸ y.2⟩
  let r : C(π ⁻¹' U, E) := ⟨fun y => (sl' y)⁻¹ • y.1, hsl'.inv.smul continuous_subtype_val⟩
  have hr : Function.FactorsThrough r qc := fun a b hab => by
    have hab' : π a.1 = π b.1 := congrArg Subtype.val hab
    obtain ⟨g, hg⟩ : a.1 ∈ MulAction.orbit G b.1 := Quotient.exact hab'
    have ha : a = ⟨g • b.1, by rw [show g • b.1 = a.1 from hg]; exact a.2⟩ := Subtype.ext hg.symm
    change (sl' a)⁻¹ • a.1 = (sl' b)⁻¹ • b.1
    rw [ha, hsl'g, _root_.mul_inv_rev, mul_smul, inv_smul_smul]
  let s : C(U, E) := hq.lift r hr
  have hs : ∀ y, s (qc y) = (sl' y)⁻¹ • y.1 := fun y =>
    DFunLike.congr_fun (hq.lift_comp r hr) y
  have hsU : ∀ u : U, π (s u) = u.1 := fun u => by
    obtain ⟨y, rfl⟩ := hq.surjective u
    rw [hs, hπ]; rfl
  have hmem : ∀ p : U × G, p.2 • s p.1 ∈ π ⁻¹' U := fun p => by
    change π (p.2 • s p.1) ∈ U
    rw [hπ, hsU]; exact p.1.2
  have hsls : ∀ u : U, sl' ⟨s u, by rw [Set.mem_preimage, hsU]; exact u.2⟩ = 1 := fun u => by
    obtain ⟨y, rfl⟩ := hq.surjective u
    have h1 : (⟨s (qc y), by rw [Set.mem_preimage, hsU]; exact (qc y).2⟩ : π ⁻¹' U) =
        ⟨(sl' y)⁻¹ • y.1, by rw [← hs, Set.mem_preimage, hsU]; exact (qc y).2⟩ :=
      Subtype.ext (hs y)
    rw [h1, hsl'g, inv_mul_cancel]
  let Ψ : U × G ≃ₜ π ⁻¹' U :=
    { toFun := fun p => ⟨p.2 • s p.1, hmem p⟩
      invFun := fun y => (qc y, sl' y)
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · change π (p.2 • s p.1) = p.1.1
          rw [hπ, hsU]
        · change sl' ⟨p.2 • s p.1, hmem p⟩ = p.2
          have := hsl'g p.2 ⟨s p.1, by rw [Set.mem_preimage, hsU]; exact p.1.2⟩ (hmem p)
          rw [this, hsls, mul_one]
      right_inv := fun y => Subtype.ext (by
        change sl' y • s (qc y) = y.1
        rw [hs, smul_inv_smul])
      continuous_toFun := (continuous_snd.smul (s.continuous.comp continuous_fst)).subtype_mk _
      continuous_invFun := hq.continuous.prodMk hsl' }
  refine ⟨U, hUo, ⟨x, hx, rfl⟩, s, hsU, ?_⟩
  exact (hUo.preimage hπo.continuous).isOpenEmbedding_subtypeVal.comp Ψ.isOpenEmbedding

/-- `Oₘ ⊂ Mₘ(ℝ)` is a topological group (`h⁻¹ = hᵀ`). -/
instance orthogonalGroup.isTopologicalGroup (m : ℕ) :
    IsTopologicalGroup (orthogonalGroup (Fin m) ℝ) where
  continuous_mul := continuous_induced_rng.2
    ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd))
  continuous_inv := continuous_induced_rng.2 continuous_subtype_val.matrix_conjTranspose

/-- `Oₘ` is compact: it is closed (`Aᵀ A = 1`) and its entries lie in `[-1, 1]`. -/
instance orthogonalGroup.compactSpace (m : ℕ) : CompactSpace (orthogonalGroup (Fin m) ℝ) := by
  have hc : IsClosed (orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) := by
    have e : (orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) =
        (fun A : Matrix (Fin m) (Fin m) ℝ => Aᵀ * A) ⁻¹' {1} :=
      Set.ext fun _ => mem_orthogonalGroup_iff' (Fin m) ℝ
    rw [e]
    exact isClosed_singleton.preimage (by fun_prop)
  have hb : (orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) ⊆
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
    intro A hA i _ j _
    have h := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin m) ℝ).1 hA) j) j
    simp only [mul_apply, transpose_apply, one_apply_eq] at h
    have hle : A i j * A i j ≤ 1 := h ▸ Finset.single_le_sum
      (f := fun k => A k j * A k j) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 hle)
  exact isCompact_iff_compactSpace.1 ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc).of_isClosed_subset hc hb)

theorem orthogonal_mul_transpose {m : ℕ} (h : orthogonalGroup (Fin m) ℝ) :
    (h : Matrix (Fin m) (Fin m) ℝ) * (h : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).1 h.2

theorem isUnit_det_orthogonal {m : ℕ} (h : orthogonalGroup (Fin m) ℝ) :
    IsUnit (h : Matrix (Fin m) (Fin m) ℝ).det := by
  have := congrArg det (orthogonal_mul_transpose h)
  rw [det_mul, det_transpose, det_one] at this
  exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, zero_mul] at this; exact zero_ne_one this

/-- `Oₘ` acts on `V_m(ℓ²)` by `(h • B)_j = ∑ᵢ h_{ji} Bᵢ` (that is, `B ↦ B h⁻¹`). -/
instance frameAction (m : ℕ) : MulAction (orthogonalGroup (Fin m) ℝ) (Frame m) where
  smul h B := ⟨mix h B.1, orthonormal_mix (orthogonal_mul_transpose h) B.2⟩
  one_smul B := Subtype.ext (mix_one B.1)
  mul_smul _ _ B := Subtype.ext (mix_mix _ _ B.1).symm

theorem frame_smul_val {m : ℕ} (h : orthogonalGroup (Fin m) ℝ) (B : Frame m) :
    (h • B).1 = mix h B.1 := rfl

instance frameContinuousSMul (m : ℕ) : ContinuousSMul (orthogonalGroup (Fin m) ℝ) (Frame m) :=
  ⟨(continuous_mix (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

theorem inner_mix_frame {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (B : Frame m) (j k : Fin m) :
    inner ℝ (mix G B.1 j) (B.1 k) = G j k := by
  classical
  rw [inner_mix_left]
  simp only [orthonormal_iff_ite.1 B.2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

theorem frame_free {m : ℕ} (h : orthogonalGroup (Fin m) ℝ) (B : Frame m) (hB : h • B = B) :
    h = 1 := by
  classical
  refine Subtype.ext (Matrix.ext fun j k => ?_)
  have h1 := inner_mix_frame (h : Matrix (Fin m) (Fin m) ℝ) B j k
  rw [← frame_smul_val, hB, orthonormal_iff_ite.1 B.2] at h1
  rw [← h1]; rfl

/-- The Gram matrix `M_{ji} = ⟪B_j, A_i⟫`. -/
def gram {m : ℕ} (A : Frame m) (B : Fin m → L2) : Matrix (Fin m) (Fin m) ℝ :=
  of fun j i => inner ℝ (B j) (A.1 i)

theorem gram_mix {m : ℕ} (A : Frame m) (G : Matrix (Fin m) (Fin m) ℝ) (B : Fin m → L2) :
    gram A (mix G B) = G * gram A B := by
  ext j i
  simp only [gram, of_apply, inner_mix_left, mul_apply]

theorem continuous_gram {m : ℕ} (A : Frame m) : Continuous (gram A) :=
  continuous_pi fun j => continuous_pi fun i => by
    simp only [gram, of_apply]; exact (continuous_apply j).inner continuous_const

theorem linearIndependent_mix {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} (hK : IsUnit K.det)
    {B : Fin m → L2} (hB : LinearIndependent ℝ B) : LinearIndependent ℝ (mix K B) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have h1 : ∑ i, (g ᵥ* K) i • B i = 0 := by
    rw [← hg]
    simp only [mix, vecMul, dotProduct, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have h2 : g ᵥ* K = 0 := funext (Fintype.linearIndependent_iff.1 hB _ h1)
  have h3 : g = (g ᵥ* K) ᵥ* K⁻¹ := by
    rw [vecMul_vecMul, mul_nonsing_inv _ hK, vecMul_one]
  intro i
  rw [h3, h2, zero_vecMul]; rfl

/-- If `u`, `w` are orthonormal and every `w_j` lies in `span u`, then `G_{ji} = ⟪w_j, u_i⟫` is
orthogonal. -/
theorem mul_transpose_coeff {m : ℕ} {u w : Fin m → L2} (hu : Orthonormal ℝ u)
    (hw : Orthonormal ℝ w) (hspan : ∀ j, w j ∈ Submodule.span ℝ (Set.range u)) :
    (of fun j i => inner ℝ (w j) (u i)) * (of fun j i => inner ℝ (w j) (u i))ᵀ = 1 := by
  classical
  have hexp : ∀ j, w j = ∑ i, inner ℝ (w j) (u i) • u i := fun j => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan j)
    have hci : ∀ i, inner ℝ (w j) (u i) = c i := fun i => by
      rw [← hc, hu.inner_left_fintype]; simp
    calc w j = ∑ i, c i • u i := hc.symm
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [hci]
  ext j k
  have := (orthonormal_iff_ite.1 hw) j k
  rw [hexp j, sum_inner] at this
  simp only [real_inner_smul_left] at this
  rw [mul_apply, one_apply, ← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [of_apply, transpose_apply, real_inner_comm (u i) (w k)]

/-- The open invariant set `W_A = {B | M_A(B) invertible}` around the orbit of `A`. -/
def nearFrames {m : ℕ} (A : Frame m) : Set (Frame m) := {B | IsUnit (gram A B.1).det}

theorem isOpen_nearFrames {m : ℕ} (A : Frame m) : IsOpen (nearFrames A) := by
  have : nearFrames A = (fun B : Frame m => (gram A B.1).det) ⁻¹' {0}ᶜ := by
    ext B; simp [nearFrames, isUnit_iff_ne_zero]
  rw [this]
  exact isOpen_compl_singleton.preimage
    ((continuous_gram A).comp continuous_subtype_val).matrix_det

theorem nearFrames_smul {m : ℕ} (A : Frame m) (h : orthogonalGroup (Fin m) ℝ) {B : Frame m}
    (hB : B ∈ nearFrames A) : h • B ∈ nearFrames A := by
  change IsUnit (gram A (mix h B.1)).det
  rw [gram_mix, det_mul]
  exact (isUnit_det_orthogonal h).mul hB

theorem self_mem_nearFrames {m : ℕ} (A : Frame m) : A ∈ nearFrames A := by
  classical
  have : gram A A.1 = 1 := by
    ext j i; simp only [gram, of_apply, orthonormal_iff_ite.1 A.2, one_apply]
  change IsUnit (gram A A.1).det
  rw [this, det_one]; exact isUnit_one

theorem li_invMix {m : ℕ} (A : Frame m) (B : nearFrames A) :
    LinearIndependent ℝ (mix (gram A B.1.1)⁻¹ B.1.1) :=
  linearIndependent_mix (isUnit_nonsing_inv_det _ B.2) B.1.2.linearIndependent

/-- The invariant frame `GS(M⁻¹ • B)` of `span B`. -/
def slFrame {m : ℕ} (A : Frame m) (B : nearFrames A) : Fin m → L2 :=
  gramSchmidtNormed ℝ (mix (gram A B.1.1)⁻¹ B.1.1)

theorem mem_span_slFrame {m : ℕ} (A : Frame m) (B : nearFrames A) (j : Fin m) :
    B.1.1 j ∈ Submodule.span ℝ (Set.range (slFrame A B)) := by
  rw [slFrame, span_gramSchmidtNormed_range, span_gramSchmidt]
  have hB : B.1.1 = mix (gram A B.1.1) (mix (gram A B.1.1)⁻¹ B.1.1) := by
    rw [mix_mix, mul_nonsing_inv _ B.2, mix_one]
  rw [show B.1.1 j = mix (gram A B.1.1) (mix (gram A B.1.1)⁻¹ B.1.1) j from congrFun hB j]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The coefficients `⟪B_j, GS(M⁻¹ • B)_i⟫`, an orthogonal matrix. -/
def slMat {m : ℕ} (A : Frame m) (B : nearFrames A) : Matrix (Fin m) (Fin m) ℝ :=
  of fun j i => inner ℝ (B.1.1 j) (slFrame A B i)

/-- The equivariant map `W_A → Oₘ`. -/
def slO {m : ℕ} (A : Frame m) (B : nearFrames A) : orthogonalGroup (Fin m) ℝ :=
  ⟨slMat A B, (mem_orthogonalGroup_iff _ _).2 (mul_transpose_coeff
    (gramSchmidtNormed_orthonormal (li_invMix A B)) B.1.2 (mem_span_slFrame A B))⟩

theorem continuous_slO {m : ℕ} (A : Frame m) : Continuous (slO A) := by
  have hg : Continuous fun B : nearFrames A => gram A B.1.1 :=
    (continuous_gram A).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hB : Continuous fun B : nearFrames A => B.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have hinv : Continuous fun B : nearFrames A => (gram A B.1.1)⁻¹ :=
    continuous_iff_continuousAt.2 fun B => by
      have h : ContinuousAt Ring.inverse (gram A B.1.1).det :=
        NormedRing.inverse_continuousAt B.2.unit
      exact ContinuousAt.comp (f := fun B : nearFrames A => gram A B.1.1)
        (continuousAt_matrix_inv _ h) hg.continuousAt
  have hF : Continuous (slFrame A) :=
    continuousOn_gramSchmidtNormed.comp_continuous (continuous_mix hinv hB) (li_invMix A)
  refine continuous_induced_rng.2 (continuous_pi fun j => continuous_pi fun i => ?_)
  exact ((continuous_apply j).comp hB).inner ((continuous_apply i).comp hF)

theorem slO_smul {m : ℕ} (A : Frame m) (h : orthogonalGroup (Fin m) ℝ) (B : nearFrames A) :
    slO A ⟨h • B.1, nearFrames_smul A h B.2⟩ = h * slO A B := by
  have hF : slFrame A ⟨h • B.1, nearFrames_smul A h B.2⟩ = slFrame A B := by
    unfold slFrame
    congr 1
    change mix (gram A (mix h B.1.1))⁻¹ (mix h B.1.1) = _
    rw [gram_mix, Matrix.mul_inv_rev, mix_mix, Matrix.mul_assoc,
      nonsing_inv_mul _ (isUnit_det_orthogonal h), Matrix.mul_one]
  refine Subtype.ext (Matrix.ext fun j i => ?_)
  change inner ℝ (mix h B.1.1 j) (slFrame A ⟨h • B.1, _⟩ i) =
    ((h : Matrix (Fin m) (Fin m) ℝ) * slMat A B) j i
  rw [hF, inner_mix_left, mul_apply]
  rfl

theorem stabilize_apply_castSucc_last {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    Matrix.stabilize 1 A i.castSucc (Fin.last k) = 0 := by
  simp [Matrix.stabilize]

theorem stabilize_apply_last_castSucc {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    Matrix.stabilize 1 A (Fin.last k) j.castSucc = 0 := by
  simp [Matrix.stabilize]

theorem stabilize_apply_castSucc {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    Matrix.stabilize 1 A i.castSucc j.castSucc = A i j := by
  simp [Matrix.stabilize]

theorem stabilize_apply_last {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    Matrix.stabilize 1 A (Fin.last k) (Fin.last k) = 1 := by
  simp [Matrix.stabilize]

theorem inner_oddIso_ev_zero (x : L2) : inner ℝ (oddIso x) (ev 0) = 0 := by
  simpa only [mul_zero] using inner_oddIso_ev_even x 0

theorem orthonormal_next {m : ℕ} (B : Frame m) :
    Orthonormal ℝ (Fin.snoc (α := fun _ => L2) (oddIso ∘ B.1) (ev 0)) := by
  classical
  have hB := orthonormal_iff_ite.1 (B.2.comp_linearIsometry oddIso)
  have he := orthonormal_iff_ite.1 orthonormal_ev
  rw [orthonormal_iff_ite]
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, if_true] using he 0 0
    | cast j =>
      rw [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply, real_inner_comm,
        inner_oddIso_ev_zero,
        if_neg (Fin.castSucc_ne_last j).symm]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply, inner_oddIso_ev_zero,
        if_neg (Fin.castSucc_ne_last i)]
    | cast j =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hB i j]
      simp only [Fin.castSucc_inj]

/-- `g_m : V_m(ℓ²) → V_{m+1}(ℓ²)`, `B ↦ (T B, e₀)`. -/
def nextFrame (m : ℕ) : C(Frame m, Frame (m + 1)) :=
  ⟨fun B => ⟨Fin.snoc (α := fun _ => L2) (oddIso ∘ B.1) (ev 0), orthonormal_next B⟩,
    (Continuous.finSnoc (A := fun _ => L2) (continuous_pi fun j =>
      oddIso.continuous.comp ((continuous_apply j).comp continuous_subtype_val))
      continuous_const).subtype_mk _⟩

theorem nextFrame_smul (m : ℕ) (h : orthogonalGroup (Fin m) ℝ) (B : Frame m) :
    nextFrame m (h • B) = orthogonalGroup.stabilize m h • nextFrame m B := by
  refine Subtype.ext (funext fun j => ?_)
  change Fin.snoc (α := fun _ => L2) (oddIso ∘ mix h B.1) (ev 0) j =
    mix (Matrix.stabilize 1 (h : Matrix (Fin m) (Fin m) ℝ))
      (Fin.snoc (α := fun _ => L2) (oddIso ∘ B.1) (ev 0)) j
  induction j using Fin.lastCases with
  | last =>
    simp only [mix, Fin.sum_univ_castSucc, stabilize_apply_last_castSucc, stabilize_apply_last,
      Fin.snoc_last, zero_smul, Finset.sum_const_zero, one_smul, zero_add]
  | cast j =>
    simp only [mix, Fin.sum_univ_castSucc, stabilize_apply_castSucc,
      stabilize_apply_castSucc_last, Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero,
      Function.comp_apply, map_sum, map_smul]

/-- `2` is invertible in `ℝ` (for `equivExterior`). -/
abbrev invTwo : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

attribute [local instance] invTwo

open CliffordAlgebra

/-- The form `∑ xᵢ²` of `Cliff⁺ₙ`. -/
abbrev Qn (n : ℕ) := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)

theorem ιInv_ι {n : ℕ} (w : Fin n → ℝ) :
    ExteriorAlgebra.ιInv (CliffordAlgebra.equivExterior (Qn n) (CliffordAlgebra.ι (Qn n) w)) =
      w := by
  show ExteriorAlgebra.ιInv (CliffordAlgebra.changeForm
    CliffordAlgebra.changeForm.associated_neg_proof (CliffordAlgebra.ι (Qn n) w)) = w
  rw [CliffordAlgebra.changeForm_ι]; exact ExteriorAlgebra.ι_leftInverse w

/-- `-1 ∈ Pin⁺ₙ`. -/
def minusOneN (n : ℕ) : pinPlus n := ⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩

theorem minusOneN_mem_spinOfPinPlus (n : ℕ) : minusOneN n ∈ spinOfPinPlus n :=
  Units.ext (show CliffordAlgebra.involute (-1 : CliffordAlgebra (Qn n)) = -1 by
    rw [map_neg, map_one])

/-- Every `x ∈ Pin⁺ₙ` is even or odd: `α(x) = ±x`. -/
theorem involute_eq_or_of_mem_pinPlus {n : ℕ} (x : (CliffordAlgebra (Qn n))ˣ)
    (hx : x ∈ pinPlus n) :
    CliffordAlgebra.involute (x : CliffordAlgebra (Qn n)) = x ∨
      CliffordAlgebra.involute (x : CliffordAlgebra (Qn n)) = -x :=
  (Subgroup.closure_le (signedUnits (Qn n))).mpr (by
    rintro u (rfl | ⟨v, hv, -⟩)
    · exact Or.inl (by rw [Units.val_neg, Units.val_one, map_neg, map_one])
    · exact Or.inr (by rw [hv, CliffordAlgebra.involute_ι])) hx

/-- `Cliff⁺₁` is commutative: everything commutes with `ℝ¹ ⊂ Cliff⁺₁`. -/
theorem clifford_one_comm (w : Fin 1 → ℝ) (a : CliffordAlgebra (Qn 1)) :
    a * CliffordAlgebra.ι (Qn 1) w = CliffordAlgebra.ι (Qn 1) w * a := by
  have key : ∀ v : Fin 1 → ℝ, CliffordAlgebra.ι (Qn 1) v =
      v 0 • CliffordAlgebra.ι (Qn 1) (Pi.single 0 1) := fun v => by
    rw [← map_smul]; congr 1; ext i; fin_cases i; simp
  induction a using CliffordAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r _
  | ι v => rw [key v, key w, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v 0)]
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

/-- `Spin₁ → O₁` is trivial (`SO₁ = 1`). -/
theorem pinPlusCover_spin_one (z : spinOfPinPlus 1) : pinPlusCover 1 z = 1 := by
  refine Subtype.ext ?_
  ext i j
  have hz : CliffordAlgebra.involute (((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) :
      CliffordAlgebra (Qn 1)) = (((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) :
      CliffordAlgebra (Qn 1)) := congrArg Units.val z.2
  change ExteriorAlgebra.ιInv (CliffordAlgebra.equivExterior (Qn 1)
    (CliffordAlgebra.involute (((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) :
      CliffordAlgebra (Qn 1)) * CliffordAlgebra.ι (Qn 1) (Pi.single j 1) *
      ((((z : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ)⁻¹ : (CliffordAlgebra (Qn 1))ˣ) :
        CliffordAlgebra (Qn 1)))) i = _
  rw [hz, clifford_one_comm, mul_assoc, Units.mul_inv, mul_one, ιInv_ι]
  obtain rfl : i = j := Subsingleton.elim i j
  simp

theorem int_unit_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- `{±1} ≅ O₁`, `u ↦ u · 1`. -/
def sgnO : ℤˣ →* orthogonalGroup (Fin 1) ℝ where
  toFun u := ⟨((u : ℤ) : ℝ) • 1, (mem_orthogonalGroup_iff _ _).2 (by
    rw [transpose_smul, transpose_one, smul_mul_smul_comm, Matrix.one_mul, int_unit_mul_self,
      one_smul])⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by
    change (((u * v : ℤˣ) : ℤ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ((((u : ℤ) : ℝ) • 1) * (((v : ℤ) : ℝ) • 1) : Matrix (Fin 1) (Fin 1) ℝ)
    rw [smul_mul_smul_comm, Matrix.one_mul, Units.val_mul, Int.cast_mul])

theorem sgnO_injective : Function.Injective sgnO := fun u v h => by
  have h1 := congrArg (fun g : orthogonalGroup (Fin 1) ℝ => (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
  change (((u : ℤ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 =
    (((v : ℤ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 at h1
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Int.cast_inj] at h1
  exact Units.ext h1

/-- The antipodal action of `{±1}` on `S^∞ = V_1(ℓ²)`, through `{±1} ≅ O₁`. -/
instance signAction : MulAction ℤˣ (Frame 1) := MulAction.compHom _ sgnO

theorem sign_smul_def (u : ℤˣ) (B : Frame 1) : u • B = sgnO u • B := rfl

instance signContinuousSMul : ContinuousSMul ℤˣ (Frame 1) where
  continuous_smul := by
    have h : Continuous fun p : ℤˣ × Frame 1 => sgnO p.1 • p.2 :=
      (continuous_smul (M := orthogonalGroup (Fin 1) ℝ) (X := Frame 1)).comp
        ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd)
    exact h

theorem sign_free (u : ℤˣ) (B : Frame 1) (hB : u • B = B) : u = 1 :=
  sgnO_injective ((frame_free _ B hB).trans sgnO.map_one.symm)

theorem inner_sign_smul (u : ℤˣ) (B : Frame 1) (v : L2) :
    inner ℝ ((u • B).1 0) v = ((u : ℤ) : ℝ) * inner ℝ (B.1 0) v := by
  rw [sign_smul_def, frame_smul_val, inner_mix_left, Fin.sum_univ_one]
  change (((u : ℤ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 * _ = _
  simp

/-- The open invariant set `{B | ⟪B₀, A₀⟫ ≠ 0}` around the orbit `±A`. -/
def nearSphere (A : Frame 1) : Set (Frame 1) := {B | inner ℝ (B.1 0) (A.1 0) ≠ 0}

theorem continuous_innerA (A : Frame 1) : Continuous fun B : Frame 1 => inner ℝ (B.1 0) (A.1 0) :=
  ((continuous_apply 0).comp continuous_subtype_val).inner continuous_const

theorem nearSphere_smul (A : Frame 1) (u : ℤˣ) {B : Frame 1} (hB : B ∈ nearSphere A) :
    u • B ∈ nearSphere A := by
  change inner ℝ ((u • B).1 0) (A.1 0) ≠ 0
  rw [inner_sign_smul]
  exact mul_ne_zero (fun h => by simpa [h] using int_unit_mul_self u) hB

/-- The sign of `⟪B₀, A₀⟫`, an equivariant map `nearSphere A → {±1}`. -/
def signNear (A : Frame 1) (B : nearSphere A) : ℤˣ :=
  if 0 < inner ℝ (B.1.1 0) (A.1 0) then 1 else -1

theorem continuous_signNear (A : Frame 1) : Continuous (signNear A) := by
  have hc : Continuous fun B : nearSphere A => inner ℝ (B.1.1 0) (A.1 0) :=
    (continuous_innerA A).comp continuous_subtype_val
  refine continuous_discrete_rng.2 fun y => ?_
  rcases Int.units_eq_one_or y with rfl | rfl
  · convert isOpen_lt (continuous_const : Continuous fun _ : nearSphere A => (0 : ℝ)) hc using 1
    ext B
    simp only [signNear, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    split_ifs with h <;> simp [h]
  · convert isOpen_lt hc (continuous_const : Continuous fun _ : nearSphere A => (0 : ℝ)) using 1
    ext B
    simp only [signNear, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    have hne : inner ℝ (B.1.1 0) (A.1 0) ≠ 0 := B.2
    split_ifs with h
    · simp only [(by decide : (1 : ℤˣ) ≠ -1), false_iff, not_lt]; exact h.le
    · simp only [true_iff]; exact lt_of_le_of_ne (not_lt.1 h) hne

theorem signNear_smul (A : Frame 1) (u : ℤˣ) (B : nearSphere A) :
    signNear A ⟨u • B.1, nearSphere_smul A u B.2⟩ = u * signNear A B := by
  have hne : inner ℝ (B.1.1 0) (A.1 0) ≠ 0 := B.2
  unfold signNear
  change (if 0 < inner ℝ ((u • B.1).1 0) (A.1 0) then (1 : ℤˣ) else -1) = _
  rw [inner_sign_smul]
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Left.neg_pos_iff]
    split_ifs with h1 h2 h2
    · exact absurd h2 (not_lt.2 h1.le)
    · simp
    · simp
    · exact absurd (lt_of_le_of_ne (not_lt.1 h1) hne.symm) h2

theorem self_mem_nearSphere (A : Frame 1) : A ∈ nearSphere A := by
  change inner ℝ (A.1 0) (A.1 0) ≠ 0
  rw [real_inner_self_eq_norm_sq, A.2.1 0]; norm_num

/-- `Ĥ₁ = {±1}` over `H₁ = 1` (`ρ = 1`): `ρ̂(u) = (u, u · 1)`, `γ = -1` with
`ρ̂(γ) = (-1, -1)`, the reflection of `ℝ¹` in `e₀`; `s = 1` (`Spin₁ → SO₁ = 1`). -/
def signExtended : ExtendedSymmetryGroup (1 : Unit →* orthogonalGroup (Fin 1) ℝ) ℤˣ where
  isTopologicalGroup := inferInstance
  j := 1
  isEmbedding_j := IsEmbedding.of_subsingleton _
  ρhat := (MonoidHom.id ℤˣ).prod sgnO
  continuous_ρhat := continuous_of_discreteTopology
  ρhat_j _ := by simp
  mem_range_j_iff x := ⟨by rintro ⟨_, rfl⟩; rfl, fun hx => ⟨(), hx.symm⟩⟩
  γ := -1
  γ_mul_self := Int.units_mul_self _
  ρhat_γ := ⟨Pi.single 0 1, by simp, rfl, by
    change (((-1 : ℤˣ) : ℤ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = _
    ext i j; fin_cases i; fin_cases j; simp [vecMulVec]; norm_num⟩
  conj_ker _ _ := by simp
  spinLift := 1
  ρ_spinLift z := (pinPlusCover_spin_one z).symm
  conj_pinPullback ξ _ h x _ := by
    let f := Units.map (CliffordAlgebra.involute : CliffordAlgebra (Qn 1) →ₐ[ℝ] _).toMonoidHom
    have hs (u : pinPlus 1) : f u = u ∨ f u = -u :=
      (involute_eq_or_of_mem_pinPlus _ u.2).imp Units.ext
        (fun h => Units.ext (by rw [Units.val_neg]; exact h))
    let c : pinPlus 1 := ξ * x * ξ⁻¹ * x⁻¹
    have hc : c ∈ spinOfPinPlus 1 := by
      change f ((ξ * x * ξ⁻¹ * x⁻¹ : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) = _
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      rcases hs ξ with h1 | h1 <;> rcases hs x with h2 | h2 <;>
        simp only [h1, h2, neg_mul, mul_neg, inv_neg, neg_neg, Subgroup.coe_subtype, c,
          Subgroup.coe_mul, Subgroup.coe_inv]
    rcases involute_eq_or_of_mem_pinPlus _ x.2 with hx | hx
    · exact ⟨⟨c, hc⟩, by simp only [c, Subgroup.coe_mul, Units.val_mul, hx], by simp⟩
    · refine ⟨⟨minusOneN 1 * c, mul_mem (minusOneN_mem_spinOfPinPlus _) hc⟩, ?_, by simp⟩
      simp only [c, minusOneN, Subgroup.coe_mul, Units.val_mul, Units.val_neg, hx, neg_mul,
        mul_neg, one_mul]

end StableWitness

/-- `-V` and `V` are complementary: `(-V)_m`, its summands exchanged back, plus `V_m` is the
identity of `ℝ^{m ⊕ m}`, so `V_m ⊕ V_m^⊥` is the trivial bundle at every level of every tower.
Catalogue: qt-def-thom-spectrum-of-a-virtual-bundle. -/
theorem VirtualBundleTower.neg_V_swap_add {d : ℤ} (T : VirtualBundleTower.{0} d) (m : ℕ)
    (x : T.X m) :
    (T.neg.V m x).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) + T.V m x = 1 := by
  show ((1 - T.V m x).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _)).submatrix
    (Equiv.sumComm _ _) (Equiv.sumComm _ _) + T.V m x = 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.add_apply, submatrix_apply, Equiv.sumComm_apply, Sum.swap_inl,
      Sum.swap_inr, Matrix.sub_apply, sub_add_cancel]

/-!
## Adjoining a zero row

The matrix `(A, 0)`: its rows, a worked `2 × 2` case, the vector `e₁` of `ℝ¹` as the vector `e₁`
of `ℝ²` (and not `e₂`), and the properties that make it carry a frame of `ℝ^m` to a frame of
`ℝ^m ⊂ ℝ^{m+1}`: the Gram matrix is kept, products and scalar multiples pass through, and no
two matrices are identified.
-/

namespace Matrix.PadRowSanity

end Matrix.PadRowSanity

/-!
## Models of `EĤₙ`: what the free action forces

The orbit maps of a model are injective, and for the group `{±1}` of `signExtended` the space
of a model is never a point.
-/

namespace SymmetryType.SigmaTwistedSanity

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {ρ : H →* orthogonalGroup (Fin n) ℝ}
  {Ĥ : Type} [Group Ĥ] [TopologicalSpace Ĥ] [IsTopologicalGroup Ĥ] [CompactSpace Ĥ]
  {e : ExtendedSymmetryGroup ρ Ĥ}

/-!
Contractibility and the local trivialisations: the maps of a space into the space of a model are
all homotopic, and each orbit is a copy of the group.
-/

end SymmetryType.SigmaTwistedSanity

/-!
## Thom spaces and the Thom spectrum on representatives

The disc bundle in its basic cases (the zero section, rank zero, full rank, a line in the plane),
the identifications made by collapsing the sphere bundle and no others, the Thom space of a line
over a point as a circle, `X₊` in rank zero, and the spaces, base points and structure maps of
the Thom spectrum of a tower on representatives.
-/

namespace ThomSpace

variable {X : Type} {ι : Type} [Fintype ι]

/-- The zero section lies in the disc bundle of every family `P`. -/
theorem zero_mem_disc (P : X → Matrix ι ι ℝ) (x : X) : (x, (0 : ι → ℝ)) ∈ ThomSpace.disc P := by
  simp [ThomSpace.disc]

/-- Rank zero: the disc bundle of `P = 0` is the zero section. -/
theorem mem_disc_zero_iff (x : X) (v : ι → ℝ) :
    (x, v) ∈ ThomSpace.disc (fun _ : X => (0 : Matrix ι ι ℝ)) ↔ v = 0 := by
  constructor
  · rintro ⟨h, -⟩
    rw [zero_mulVec] at h
    exact h.symm
  · rintro rfl
    exact zero_mem_disc _ x

/-- Full rank: the disc bundle of `P = 1` is `X × D`, the product with the closed unit ball. -/
theorem mem_disc_one_iff [DecidableEq ι] (x : X) (v : ι → ℝ) :
    (x, v) ∈ ThomSpace.disc (fun _ : X => (1 : Matrix ι ι ℝ)) ↔ ‖v‖ ≤ 1 := by
  simp [ThomSpace.disc]

/-- Value: for the projection of `ℝ²` onto its first axis the fibre of the disc bundle is the
segment `[-1, 1]` of the first axis (the image of `P`), not the second axis (its kernel). -/
theorem mem_disc_diagonal_iff (x : X) (v : Fin 2 → ℝ) :
    (x, v) ∈ ThomSpace.disc (fun _ : X => (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ)) ↔
      v 1 = 0 ∧ |v 0| ≤ 1 := by
  have hP : (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = ![v 0, 0] := by
    funext i; fin_cases i <;> simp [mulVec_diagonal]
  have hn : ∀ w : Fin 2 → ℝ, w 1 = 0 → ‖w‖ = |w 0| := fun w hw => by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_)
      (by simpa using norm_le_pi_norm w 0)
    fin_cases i
    · simp
    · simp [hw]
  constructor
  · rintro ⟨h, h'⟩
    change (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = v at h
    rw [hP] at h
    have h1 : v 1 = 0 := by simpa using (congrFun h 1).symm
    exact ⟨h1, by rw [← hn v h1]; exact h'⟩
  · rintro ⟨h1, h0⟩
    refine ⟨?_, by change ‖v‖ ≤ 1; rw [hn v h1]; exact h0⟩
    change (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = v
    rw [hP]
    funext i; fin_cases i <;> simp [h1]

/-- The fibres of the disc bundle are balanced: with `(x, v)` it holds `(x, t v)`, `|t| ≤ 1`. -/
theorem smul_mem_disc (P : X → Matrix ι ι ℝ) {x : X} {v : ι → ℝ} (h : (x, v) ∈ ThomSpace.disc P)
    {t : ℝ} (ht : |t| ≤ 1) : (x, t • v) ∈ ThomSpace.disc P := by
  refine ⟨?_, ?_⟩
  · change P x *ᵥ (t • v) = t • v
    rw [mulVec_smul, show P x *ᵥ v = v from h.1]
  · change ‖t • v‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_one₀ ht (norm_nonneg _) h.2

/-- The disc bundle of a continuous family is closed in `X × ℝ^ι`. -/
theorem isClosed_disc [TopologicalSpace X] {P : X → Matrix ι ι ℝ} (hP : Continuous P) :
    IsClosed (ThomSpace.disc P) := by
  have h1 : IsClosed {q : X × (ι → ℝ) | P q.1 *ᵥ q.2 = q.2} :=
    isClosed_eq (Continuous.matrix_mulVec (hP.comp continuous_fst) continuous_snd) continuous_snd
  have h2 : IsClosed {q : X × (ι → ℝ) | ‖q.2‖ ≤ 1} :=
    isClosed_le continuous_snd.norm continuous_const
  exact h1.inter h2

/-- Over a compact base the disc bundle of a continuous family is compact. -/
theorem isCompact_disc [TopologicalSpace X] [CompactSpace X] {P : X → Matrix ι ι ℝ}
    (hP : Continuous P) : IsCompact (ThomSpace.disc P) := by
  refine IsCompact.of_isClosed_subset (isCompact_univ.prod (isCompact_closedBall (0 : ι → ℝ) 1))
    (isClosed_disc hP) fun q hq => ⟨Set.mem_univ _, ?_⟩
  rw [mem_closedBall_zero_iff]
  exact hq.2

/-- The part of a point of the Thom space inside the open disc bundle, `none` for `∞`. -/
def interiorPart (P : X → Matrix ι ι ℝ) : ThomSpace P → Option (X × (ι → ℝ)) := by
  classical
  exact Quot.lift (Sum.elim (fun q : ThomSpace.disc P => if ‖q.1.2‖ < 1 then some q.1 else none)
    fun _ => none) (by
      rintro _ _ ⟨q, rfl, rfl, hq⟩
      simp only [Sum.elim_inl, Sum.elim_inr, hq, lt_self_iff_false, if_false])

/-- The Thom space is the disc bundle with its sphere bundle collapsed, and nothing else: two
points `[q]`, `[q']` agree exactly when `q = q'` or both lie on the sphere bundle. -/
theorem mk_eq_mk_iff (P : X → Matrix ι ι ℝ) (q q' : ThomSpace.disc P) :
    (Quot.mk _ (.inl q) : ThomSpace P) = Quot.mk _ (.inl q') ↔
      q = q' ∨ ‖q.1.2‖ = 1 ∧ ‖q'.1.2‖ = 1 := by
  classical
  constructor
  · intro h
    have h' := congrArg (interiorPart P) h
    simp only [interiorPart, Sum.elim_inl] at h'
    by_cases h1 : ‖q.1.2‖ < 1
    · by_cases h2 : ‖q'.1.2‖ < 1
      · rw [if_pos h1, if_pos h2] at h'
        exact .inl (Subtype.ext (Option.some.inj h'))
      · rw [if_pos h1, if_neg h2] at h'
        exact absurd h' (by simp)
    · by_cases h2 : ‖q'.1.2‖ < 1
      · rw [if_neg h1, if_pos h2] at h'
        exact absurd h' (by simp)
      · exact .inr ⟨le_antisymm q.2.2 (not_lt.1 h1), le_antisymm q'.2.2 (not_lt.1 h2)⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · rfl
    · exact (Quot.sound ⟨q, rfl, rfl, h1⟩ : (Quot.mk _ (.inl q) : ThomSpace P) =
        Quot.mk _ (.inr ())).trans (Quot.sound ⟨q', rfl, rfl, h2⟩).symm

/-- The collapsed locus is exactly the sphere bundle: `[x, v] = ∞` if and only if `‖v‖ = 1`. -/
theorem mk_eq_basepoint_iff (P : X → Matrix ι ι ℝ) (q : ThomSpace.disc P) :
    (Quot.mk _ (.inl q) : ThomSpace P) = Quot.mk _ (.inr ()) ↔ ‖q.1.2‖ = 1 := by
  classical
  constructor
  · intro h
    have h' := congrArg (interiorPart P) h
    simp only [interiorPart, Sum.elim_inl, Sum.elim_inr] at h'
    by_cases h1 : ‖q.1.2‖ < 1
    · rw [if_pos h1] at h'
      exact absurd h' (by simp)
    · exact le_antisymm q.2.2 (not_lt.1 h1)
  · exact fun h => Quot.sound ⟨q, rfl, rfl, h⟩

/-- The base embeds in its Thom space as the zero section: `x ↦ [x, 0]` is injective, and no
`[x, 0]` is the point `∞`. In rank zero this is `Thom(X; 0) = X₊`. -/
theorem mk_zero_injective (P : X → Matrix ι ι ℝ) (h0 : ∀ x, (x, (0 : ι → ℝ)) ∈ ThomSpace.disc P) :
    Function.Injective (fun x : X => (Quot.mk _ (.inl ⟨(x, 0), h0 x⟩) : ThomSpace P)) ∧
      ∀ x : X, (Quot.mk _ (.inl ⟨(x, 0), h0 x⟩) : ThomSpace P) ≠ Quot.mk _ (.inr ()) := by
  refine ⟨fun x y h => ?_, fun x h => ?_⟩
  · rcases (mk_eq_mk_iff P _ _).1 h with h | ⟨h, -⟩
    · exact congrArg (fun q : ThomSpace.disc P => q.1.1) h
    · simp at h
  · have := (mk_eq_basepoint_iff P _).1 h
    simp at this

/-- Over a compact base the Thom space of a continuous family is compact. -/
theorem compactSpace [TopologicalSpace X] [CompactSpace X] {P : X → Matrix ι ι ℝ}
    (hP : Continuous P) : CompactSpace (ThomSpace P) := by
  have : CompactSpace (ThomSpace.disc P) := isCompact_iff_compactSpace.1 (isCompact_disc hP)
  exact Quot.compactSpace

/-- On `ℝ¹` the norm is the absolute value of the coordinate. -/
theorem norm_fin_one (v : Fin 1 → ℝ) : ‖v‖ = |v 0| := by
  have hv : v = fun _ => v 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hv, pi_norm_const, Real.norm_eq_abs]

/-- The trivial line over a point, as a projection family. -/
def pointLine : PUnit.{1} → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1

/-- The map `[-1, 1] / {±1} → S¹`, `[v] ↦ e^{iπv}`, `∞ ↦ -1`. -/
def lineToCircle : ThomSpace pointLine → Circle :=
  Quot.lift (Sum.elim (fun q : ThomSpace.disc pointLine => Circle.exp (Real.pi * q.1.2 0))
    fun _ => Circle.exp Real.pi) (by
      rintro _ _ ⟨q, rfl, rfl, hq⟩
      rw [norm_fin_one] at hq
      simp only [Sum.elim_inl, Sum.elim_inr]
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hq with h | h
      · rw [h, mul_one]
      · rw [h, Circle.exp_eq_exp]
        exact ⟨-1, by push_cast; ring⟩)

/-- Value: the Thom space of the trivial line over a point is the circle,
`Thom(*; ℝ) = [-1, 1] / {±1} ≅ S¹`. -/
theorem nonempty_homeomorph_circle : Nonempty (ThomSpace pointLine ≃ₜ Circle) := by
  have hc : Continuous pointLine := continuous_const
  have := compactSpace hc
  have hcont : Continuous lineToCircle := continuous_quot_lift _ (continuous_sum_dom.2
    ⟨Circle.exp.continuous.comp (continuous_const.mul ((continuous_apply 0).comp
      (continuous_snd.comp continuous_subtype_val))), continuous_const⟩)
  have hmem : ∀ a : ℝ, |a| ≤ 1 →
      (PUnit.unit, (fun _ => a : Fin 1 → ℝ)) ∈ ThomSpace.disc pointLine := fun a ha =>
    ⟨one_mulVec _, by change ‖(fun _ => a : Fin 1 → ℝ)‖ ≤ 1; rw [norm_fin_one]; exact ha⟩
  have hb : ∀ q : ThomSpace.disc pointLine, |q.1.2 0| ≤ 1 := fun q => by
    rw [← norm_fin_one]; exact q.2.2
  have key : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → Circle.exp (Real.pi * a) = Circle.exp (Real.pi * b) →
      a = b ∨ |a| = 1 ∧ |b| = 1 := fun a b ha hb h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hab : a - b = 2 * m := by
      have hpi := Real.pi_pos
      have : Real.pi * (a - b) = Real.pi * (2 * m) := by linarith
      exact mul_left_cancel₀ hpi.ne' this
    have ha' := abs_le.1 ha
    have hb' := abs_le.1 hb
    have hm1 : (-1 : ℝ) ≤ m ∧ (m : ℝ) ≤ 1 := ⟨by linarith, by linarith⟩
    have hm2 : -1 ≤ m ∧ m ≤ 1 := ⟨by exact_mod_cast hm1.1, by exact_mod_cast hm1.2⟩
    obtain ⟨h1, h2⟩ := hm2
    interval_cases m
    · right
      have e1 : a = -1 := by push_cast at hab; linarith
      have e2 : b = 1 := by push_cast at hab; linarith
      rw [e1, e2]; norm_num
    · left; push_cast at hab; linarith
    · right
      have e1 : a = 1 := by push_cast at hab; linarith
      have e2 : b = -1 := by push_cast at hab; linarith
      rw [e1, e2]; norm_num
  have hinj : Function.Injective lineToCircle := by
    intro y y' h
    induction y using Quot.ind with
    | mk a =>
      induction y' using Quot.ind with
      | mk b =>
        rcases a with q | ⟨⟩ <;> rcases b with q' | ⟨⟩
        · refine (mk_eq_mk_iff pointLine q q').2 ?_
          rcases key _ _ (hb q) (hb q') h with h0 | ⟨h1, h2⟩
          · left
            refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
            rw [Subsingleton.elim i 0]; exact h0
          · right
            rw [norm_fin_one, norm_fin_one]; exact ⟨h1, h2⟩
        · refine (mk_eq_basepoint_iff pointLine q).2 ?_
          have h' : Circle.exp (Real.pi * q.1.2 0) = Circle.exp (Real.pi * 1) := by
            rw [mul_one]; exact h
          rcases key _ 1 (hb q) (by norm_num) h' with h0 | ⟨h1, -⟩
          · rw [norm_fin_one, h0]; norm_num
          · rw [norm_fin_one]; exact h1
        · refine ((mk_eq_basepoint_iff pointLine q').2 ?_).symm
          have h' : Circle.exp (Real.pi * 1) = Circle.exp (Real.pi * q'.1.2 0) := by
            rw [mul_one]; exact h
          rcases key 1 _ (by norm_num) (hb q') h' with h0 | ⟨-, h1⟩
          · rw [norm_fin_one, ← h0]; norm_num
          · rw [norm_fin_one]; exact h1
        · rfl
  have hsurj : Function.Surjective lineToCircle := by
    intro z
    have hz := Complex.arg_mem_Ioc (z : ℂ)
    have hpi := Real.pi_pos
    have ha : |Complex.arg (z : ℂ) / Real.pi| ≤ 1 := by
      rw [abs_div, abs_of_pos hpi, div_le_one hpi, abs_le]
      exact ⟨hz.1.le, hz.2⟩
    refine ⟨Quot.mk _ (.inl ⟨_, hmem _ ha⟩), ?_⟩
    change Circle.exp (Real.pi * (Complex.arg (z : ℂ) / Real.pi)) = z
    rw [mul_div_cancel₀ _ hpi.ne']
    exact Circle.exp_arg z
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective lineToCircle ⟨hinj, hsurj⟩)⟩

end ThomSpace

namespace ThomSpace

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- The base point of the pointed Thom space is `∞`, the image of the sphere bundle: `[x, v]` is
the base point exactly when `‖v‖ = 1`. -/
theorem mk_eq_pointed_pt_iff (P : X → Matrix ι ι ℝ) (q : ThomSpace.disc P) :
    (Quot.mk _ (.inl q) : (ThomSpace.pointed P).right) = (ThomSpace.pointed P).pt ↔
      ‖q.1.2‖ = 1 :=
  mk_eq_basepoint_iff P q

/-- Value: the pointed Thom space of the rank-zero bundle over a point is `S⁰`: it has the base
point and exactly one more point. -/
theorem pointed_zero_punit (ι : Type) [Fintype ι] :
    ∃ a : (ThomSpace.pointed (fun _ : PUnit.{1} => (0 : Matrix ι ι ℝ))).right,
      a ≠ (ThomSpace.pointed (fun _ : PUnit.{1} => (0 : Matrix ι ι ℝ))).pt ∧
        ∀ c, c = a ∨ c = (ThomSpace.pointed (fun _ : PUnit.{1} => (0 : Matrix ι ι ℝ))).pt := by
  refine ⟨Quot.mk _ (.inl ⟨(PUnit.unit, 0), zero_mem_disc _ _⟩),
    (mk_zero_injective _ (zero_mem_disc _)).2 PUnit.unit, fun c => ?_⟩
  rcases eq_base_or_zero (fun _ : PUnit.{1} => (0 : Matrix ι ι ℝ)) (fun _ => rfl) c with h | ⟨x, h⟩
  · exact .inr h
  · exact .inl h

/-- Rank zero: the Thom space of the zero bundle over `X` is `X₊`, the base with a disjoint
base point: a homeomorphism with `X ⊕ Unit` carrying the base point to the added point and
`[x, 0]` to `x`. -/
theorem pointed_zero_homeomorph (h0 : ∀ x : X, (x, (0 : ι → ℝ)) ∈
      ThomSpace.disc (fun _ : X => (0 : Matrix ι ι ℝ))) :
    ∃ e : (ThomSpace.pointed (fun _ : X => (0 : Matrix ι ι ℝ))).right ≃ₜ X ⊕ Unit,
      e (ThomSpace.pointed (fun _ : X => (0 : Matrix ι ι ℝ))).pt = .inr () ∧
        ∀ x, e (Quot.mk _ (.inl ⟨(x, 0), h0 x⟩)) = .inl x := by
  let P : X → Matrix ι ι ℝ := fun _ => 0
  let f : ThomSpace P → X ⊕ Unit :=
    Quot.lift (Sum.map (fun q : ThomSpace.disc P => q.1.1) id) (by
      rintro _ _ ⟨q, rfl, rfl, hq⟩
      have hv : q.1.2 = 0 := (mem_disc_zero_iff q.1.1 q.1.2).1 q.2
      rw [hv, norm_zero] at hq
      exact absurd hq zero_ne_one)
  let g : X ⊕ Unit → ThomSpace P :=
    Sum.elim (fun x => Quot.mk _ (.inl ⟨(x, 0), h0 x⟩)) fun _ => Quot.mk _ (.inr ())
  have hf : Continuous f := continuous_quot_lift _
    ((continuous_fst.comp continuous_subtype_val).sumMap continuous_id)
  have hg : Continuous g := continuous_sum_dom.2 ⟨continuous_quot_mk.comp (continuous_inl.comp
    ((continuous_id.prodMk continuous_const).subtype_mk _)), continuous_const⟩
  have hgf : ∀ y, g (f y) = y := fun y => by
    induction y using Quot.ind with
    | mk a =>
      rcases a with ⟨⟨x, v⟩, hv⟩ | ⟨⟩
      · obtain rfl : v = 0 := (mem_disc_zero_iff x v).1 hv
        rfl
      · rfl
  have hfg : ∀ z, f (g z) = z := by rintro (x | ⟨⟩) <;> rfl
  exact ⟨⟨⟨f, g, hgf, hfg⟩, hf, hg⟩, rfl, fun x => rfl⟩

end ThomSpace

namespace VirtualBundleTower

variable {d : ℤ} (T : VirtualBundleTower.{0} d)

/-- The `m`-th space of the Thom spectrum is `Thom(X_m; V_m)` and its base point is `∞`: the
point `[x, v]` is the base point exactly when `‖v‖ = 1`. -/
theorem mk_eq_thomSpectrum_base_iff (m : ℕ) (q : ThomSpace.disc (T.V m)) :
    (Quot.mk _ (.inl q) : T.thomSpectrum.space m) = T.thomSpectrum.base m ↔ ‖q.1.2‖ = 1 :=
  ThomSpace.mk_eq_basepoint_iff (T.V m) q

/-- The structure maps of the Thom spectrum on representatives:
`(s, [x, v]) ↦ [f x, (v, 2s - 1, 0)]`, the suspension coordinate `s` becoming the new direction
of `V_{m+1} = V_m ⊕ ℝ`. -/
theorem thomSpectrum_structMap_mk (m : ℕ) (q : ThomSpace.disc (T.V m)) (s : I) :
    ∃ h, T.thomSpectrum.structMap m (s, (Quot.mk _ (.inl q) : ThomSpace (T.V m))) =
      (Quot.mk _ (.inl ⟨(T.f m q.1.1, snocSum q.1.2 (2 * (s : ℝ) - 1) 0), h⟩) :
        ThomSpace (T.V (m + 1))) :=
  ⟨_, rfl⟩

/-- `snocSum` is injective in its three arguments. -/
theorem snocSum_injective {m : ℕ} {v v' : Fin m ⊕ Fin m → ℝ} {a a' b b' : ℝ}
    (h : snocSum v a b = snocSum v' a' b') : v = v' ∧ a = a' ∧ b = b' := by
  refine ⟨funext fun i => ?_, ?_, ?_⟩
  · rcases i with i | i
    · simpa [snocSum] using congrFun h (Sum.inl i.castSucc)
    · simpa [snocSum] using congrFun h (Sum.inr i.castSucc)
  · simpa [snocSum] using congrFun h (Sum.inl (Fin.last m))
  · simpa [snocSum] using congrFun h (Sum.inr (Fin.last m))

/-- At the middle `s = 1/2` of the suspension coordinate the structure map carries the zero
section to the zero section, `(1/2, [x, 0]) ↦ [f x, 0]`; in particular it is not constant. -/
theorem thomSpectrum_structMap_half_zero (m : ℕ) (x : T.X m)
    (h : (x, (0 : Fin m ⊕ Fin m → ℝ)) ∈ ThomSpace.disc (T.V m))
    (h' : (T.f m x, (0 : Fin (m + 1) ⊕ Fin (m + 1) → ℝ)) ∈ ThomSpace.disc (T.V (m + 1))) :
    T.thomSpectrum.structMap m ((⟨1 / 2, by norm_num, by norm_num⟩ : I),
        (Quot.mk _ (.inl ⟨(x, 0), h⟩) : ThomSpace (T.V m))) =
      (Quot.mk _ (.inl ⟨(T.f m x, 0), h'⟩) : ThomSpace (T.V (m + 1))) ∧
    (Quot.mk _ (.inl ⟨(T.f m x, 0), h'⟩) : ThomSpace (T.V (m + 1))) ≠
      T.thomSpectrum.base (m + 1) := by
  refine ⟨?_, fun e => ?_⟩
  · obtain ⟨h1, e⟩ := T.thomSpectrum_structMap_mk m ⟨(x, 0), h⟩ ⟨1 / 2, by norm_num, by norm_num⟩
    rw [e]
    refine (ThomSpace.mk_eq_mk_iff _ _ _).2 (.inl (Subtype.ext (Prod.ext rfl ?_)))
    funext i
    rcases i with i | i <;> cases i using Fin.lastCases <;> simp [snocSum]
  · have := (ThomSpace.mk_eq_basepoint_iff _ _).1 e
    simp at this

/-- Off the base point the structure map `Σ Thom(X_m; V_m) → Thom(X_{m+1}; V_{m+1})` is
injective when `f_m` is: two points `(s, y)`, `(s', y')` with the same image other than `∞`
agree. (`Σ Thom(X_m; V_m) = Thom(X_m; V_m ⊕ ℝ)` sits inside `Thom(X_{m+1}; V_{m+1})`.) -/
theorem thomSpectrum_structMap_injOn (m : ℕ) (hf : Function.Injective (T.f m))
    {p p' : I × T.thomSpectrum.space m}
    (hp : T.thomSpectrum.structMap m p ≠ T.thomSpectrum.base (m + 1))
    (h : T.thomSpectrum.structMap m p = T.thomSpectrum.structMap m p') : p = p' := by
  obtain ⟨s, y⟩ := p
  obtain ⟨s', y'⟩ := p'
  have hp' : T.thomSpectrum.structMap m (s', y') ≠ T.thomSpectrum.base (m + 1) := h ▸ hp
  induction y using Quot.ind with
  | mk a =>
    induction y' using Quot.ind with
    | mk a' =>
      rcases a with q | ⟨⟩
      swap
      · exact absurd (T.thomSpectrum.structMap_base m s) hp
      rcases a' with q' | ⟨⟩
      swap
      · exact absurd (T.thomSpectrum.structMap_base m s') hp'
      obtain ⟨h1, e1⟩ := T.thomSpectrum_structMap_mk m q s
      obtain ⟨h2, e2⟩ := T.thomSpectrum_structMap_mk m q' s'
      rw [e1] at hp h
      rw [e2] at h
      rcases (ThomSpace.mk_eq_mk_iff _ _ _).1 h with e | ⟨e, -⟩
      · have e' := congrArg Subtype.val e
        obtain ⟨ev, es, -⟩ := snocSum_injective (congrArg Prod.snd e')
        have ex : q.1.1 = q'.1.1 := hf (congrArg Prod.fst e')
        have hq : q = q' := Subtype.ext (Prod.ext ex ev)
        have hs : s = s' := Subtype.ext (by linarith)
        rw [hq, hs]
      · exact absurd ((ThomSpace.mk_eq_basepoint_iff _ _).2 e) hp

end VirtualBundleTower

section TrivialTower

/-- Value: the structure map of the Thom spectrum of the trivial tower at level `0` sends
`(¾, [*, 0])` to `[*, (½, 0)]`, on the positive half of the new line. -/
theorem trivialTower_thomSpectrum_structMap :
    ∃ h, trivialTower.thomSpectrum.structMap 0 ((⟨3 / 4, by norm_num, by norm_num⟩ : I),
        (Quot.mk _ (.inl trivialOrigin) : ThomSpace (trivialTower.V 0))) =
      (Quot.mk _ (.inl ⟨(PUnit.unit, snocSum 0 (1 / 2) 0), h⟩) : ThomSpace (trivialTower.V 1)) :=
  trivialTower_structureMap_apply

/-- Value: the Thom spectrum of the trivial tower (`X = *`, `V_m = ℝ^m`) has `S⁰` at level `0`:
two points, the base point and one more. -/
theorem trivialTower_thomSpectrum_space_zero :
    ∃ a : trivialTower.thomSpectrum.space 0, a ≠ trivialTower.thomSpectrum.base 0 ∧
      ∀ c, c = a ∨ c = trivialTower.thomSpectrum.base 0 := by
  refine ⟨Quot.mk _ (.inl trivialOrigin),
    ThomSpace.mk_ne_basepoint _ trivialOrigin (by simp [trivialOrigin]), fun c => ?_⟩
  induction c using Quot.ind with
  | mk a =>
    rcases a with ⟨⟨x, v⟩, hq⟩ | ⟨⟩
    · left
      obtain rfl : v = 0 := Subsingleton.elim _ _
      rfl
    · right; rfl

/-- Value: the Thom spectrum of the trivial tower is a sphere spectrum: its structure maps
`Σ Sᵐ → Sᵐ⁺¹` are surjective (with `thomSpectrum_structMap_injOn`, bijective off the base
point). -/
theorem trivialTower_thomSpectrum_structMap_surjective (m : ℕ) :
    Function.Surjective (trivialTower.thomSpectrum.structMap m) := by
  intro y
  induction y using Quot.ind with
  | mk a =>
    rcases a with ⟨⟨x, w⟩, hw⟩ | ⟨⟩
    swap
    · exact ⟨(0, trivialTower.thomSpectrum.base m), trivialTower.thomSpectrum.structMap_zero m _⟩
    have hw1 : ∀ i, Sum.elim (1 : Fin (m + 1) → ℝ) 0 i * w i = w i := fun i => by
      have := congrFun hw.1 i
      change (diagFst (m + 1) *ᵥ w) i = w i at this
      rwa [diagFst, mulVec_diagonal] at this
    have hr : ∀ j, w (.inr j) = 0 := fun j => by simpa using (hw1 (.inr j)).symm
    have hn : ∀ i, |w i| ≤ 1 := fun i => by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm w i).trans hw.2
    have hmem : (PUnit.unit, (Sum.elim (fun k => w (.inl k.castSucc))
        fun k => w (.inr k.castSucc) : Fin m ⊕ Fin m → ℝ)) ∈ ThomSpace.disc (trivialTower.V m) := by
      refine ⟨?_, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_⟩
      · change diagFst m *ᵥ _ = _
        funext i
        rw [diagFst, mulVec_diagonal]
        rcases i with i | i <;> simp [hr]
      · rcases i with i | i <;>
          simpa only [Real.norm_eq_abs, Sum.elim_inl, Sum.elim_inr] using hn _
    have ha := abs_le.1 (hn (.inl (Fin.last m)))
    obtain ⟨h1, e⟩ := trivialTower.thomSpectrum_structMap_mk m ⟨_, hmem⟩
      ⟨(w (.inl (Fin.last m)) + 1) / 2, by linarith, by linarith⟩
    refine ⟨_, e.trans ((ThomSpace.mk_eq_mk_iff _ _ _).2 (.inl (Subtype.ext (Prod.ext rfl ?_))))⟩
    change snocSum _ (2 * ((w (.inl (Fin.last m)) + 1) / 2) - 1) 0 = w
    conv_rhs => rw [snocSum_init w, hr]
    congr 1
    ring

end TrivialTower

/-!
## The regime, the norm on the fibres, and a twisted family

Outside the source's regime the disc bundle is that of the family of fixed subspaces. The disc
bundle is cut out by the sup norm of `ℝ^ι`; rescaling the rays of each fibre identifies the Thom
space with the one built from the round unit discs, so the choice of the norm does not matter
(`ThomSpace.exists_homeomorph_euclidean`). The Möbius family over the circle is a family of
lines whose disc bundle is not a product: every continuous section of it has a zero, unlike the
sections of a constant family of lines.
-/

namespace ThomSpace

section Regime

variable {X : Type} {ι : Type} [Fintype ι]

/-- Outside the regime of the source, where `P` is a family of orthogonal projections, the disc
bundle is that of the family of fixed subspaces: it depends on `P` only through the fixed
vectors of each `P x`. -/
theorem disc_congr {P Q : X → Matrix ι ι ℝ} (h : ∀ x v, P x *ᵥ v = v ↔ Q x *ᵥ v = v) :
    ThomSpace.disc P = ThomSpace.disc Q := by
  ext q
  exact and_congr_left' (h q.1 q.2)

/-- A family of matrices without fixed vectors other than zero, such as the constant family
`2`, has the zero section as its disc bundle, like the zero family. -/
theorem mem_disc_two_iff [DecidableEq ι] (x : X) (v : ι → ℝ) :
    (x, v) ∈ ThomSpace.disc (fun _ : X => (2 : Matrix ι ι ℝ)) ↔ v = 0 := by
  constructor
  · rintro ⟨h, -⟩
    change (2 : Matrix ι ι ℝ) *ᵥ v = v at h
    rw [Matrix.ofNat_mulVec] at h
    funext i
    have hi := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    change v i = 0
    linarith
  · rintro rfl
    exact ⟨mulVec_zero _, by simp⟩

end Regime

section Euclidean

open Canon.CubeBall

variable {X : Type} {ι : Type} [Fintype ι]

/-- The round unit disc bundle `{(x, v) | P(x) v = v, |v| ≤ 1}` of the image bundle of
`P`, with `|v|` the Euclidean length of `v`. -/
def euclideanDisc (P : X → Matrix ι ι ℝ) : Set (X × (ι → ℝ)) :=
  {q | P q.1 *ᵥ q.2 = q.2 ∧ ‖WithLp.toLp 2 q.2‖ ≤ 1}

/-- The relation collapsing the round unit sphere bundle `|v| = 1` to the added point. -/
def euclideanRel (P : X → Matrix ι ι ℝ) (a b : euclideanDisc P ⊕ Unit) : Prop :=
  ∃ q : euclideanDisc P, a = .inl q ∧ b = .inr () ∧ ‖WithLp.toLp 2 q.1.2‖ = 1

/-- Rescaling the rays of each fibre carries the disc bundle onto the round one. -/
theorem cubeToBall_mem_euclideanDisc (P : X → Matrix ι ι ℝ) (q : ThomSpace.disc P) :
    (q.1.1, cubeToBall q.1.2) ∈ euclideanDisc P :=
  ⟨mulVec_cubeToBall _ q.2.1, (norm_toLp_cubeToBall _).le.trans q.2.2⟩

/-- Rescaling the rays of each fibre carries the round disc bundle onto the disc
bundle. -/
theorem ballToCube_mem_disc (P : X → Matrix ι ι ℝ) (q : euclideanDisc P) :
    (q.1.1, ballToCube q.1.2) ∈ ThomSpace.disc P :=
  ⟨mulVec_ballToCube _ q.2.1, (norm_ballToCube _).le.trans q.2.2⟩

variable [TopologicalSpace X]

/-- The norm on the fibres is immaterial: the Thom space, built from the unit discs of the sup
norm of `ℝ^ι`, is homeomorphic to the space built in the same way from the round unit discs
`|v| ≤ 1` with the round unit spheres `|v| = 1` collapsed, by a homeomorphism that carries the
base point to the added point, covers the identity of `X`, and rescales each ray of each fibre,
`[x, v] ↦ [x, (‖v‖ / |v|) v]`. -/
theorem exists_homeomorph_euclidean (P : X → Matrix ι ι ℝ) :
    ∃ e : (ThomSpace.pointed P).right ≃ₜ Quot (euclideanRel P),
      e (ThomSpace.pointed P).pt = Quot.mk _ (.inr ()) ∧
        ∀ q : ThomSpace.disc P, ∃ h, e (Quot.mk _ (.inl q)) =
          Quot.mk _ (.inl ⟨(q.1.1, (‖q.1.2‖ / ‖WithLp.toLp 2 q.1.2‖) • q.1.2), h⟩) := by
  let f : ThomSpace.disc P ⊕ Unit → euclideanDisc P ⊕ Unit :=
    Sum.map (fun q => ⟨(q.1.1, cubeToBall q.1.2), cubeToBall_mem_euclideanDisc P q⟩) id
  let g : euclideanDisc P ⊕ Unit → ThomSpace.disc P ⊕ Unit :=
    Sum.map (fun q => ⟨(q.1.1, ballToCube q.1.2), ballToCube_mem_disc P q⟩) id
  have hf : Continuous f := Continuous.sumMap
    (Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_cubeToBall.comp (continuous_snd.comp continuous_subtype_val))) _) continuous_id
  have hg : Continuous g := Continuous.sumMap
    (Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_ballToCube.comp (continuous_snd.comp continuous_subtype_val))) _) continuous_id
  have hgf : ∀ a, g (f a) = a := by
    rintro (q | u)
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext rfl (ballToCube_cubeToBall _)))
    · rfl
  have hfg : ∀ b, f (g b) = b := by
    rintro (q | u)
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext rfl (cubeToBall_ballToCube _)))
    · rfl
  refine ⟨
    { toFun := Quot.map f (by
        rintro _ _ ⟨q, rfl, rfl, hq⟩
        exact ⟨_, rfl, rfl, (norm_toLp_cubeToBall _).trans hq⟩)
      invFun := Quot.map g (by
        rintro _ _ ⟨q, rfl, rfl, hq⟩
        exact ⟨_, rfl, rfl, (norm_ballToCube _).trans hq⟩)
      left_inv := fun y => Quot.inductionOn y fun a => congrArg (Quot.mk _) (hgf a)
      right_inv := fun y => Quot.inductionOn y fun b => congrArg (Quot.mk _) (hfg b)
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp hf)
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp hg) }, rfl,
    fun q => ⟨cubeToBall_mem_euclideanDisc P q, rfl⟩⟩

end Euclidean

section Moebius

/-- The Möbius family over the circle: at `z = e^{2it}` the orthogonal projection of `ℝ²`
onto the line spanned by `(cos t, sin t)`, written in the coordinates of `z`. -/
def moebius : Circle → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
  (1 / 2 : ℝ) • !![1 + (z : ℂ).re, (z : ℂ).im; (z : ℂ).im, 1 - (z : ℂ).re]

/-- The Möbius family is a continuous family of orthogonal projections of rank one. -/
theorem moebius_mem_grassmannian (z : Circle) : moebius z ∈ grassmannian (Fin 2) 1 := by
  have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    have := Complex.normSq_apply (z : ℂ)
    rw [Circle.normSq_coe] at this
    exact this.symm
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [moebius]
  · change moebius z * moebius z = moebius z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [moebius, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [hz]
  · simp [moebius, Matrix.trace, Fin.sum_univ_two]
    ring

/-- The Möbius family is continuous. -/
theorem continuous_moebius : Continuous moebius := by
  have hre : Continuous fun z : Circle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun z : Circle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [moebius] <;> fun_prop

/-- Value: the Thom space of the Möbius family is compact. -/
theorem compactSpace_moebius : CompactSpace (ThomSpace moebius) :=
  compactSpace continuous_moebius

/-- The Möbius projection in coordinates. -/
theorem moebius_mulVec (z : Circle) (v : Fin 2 → ℝ) :
    moebius z *ᵥ v = ![(1 / 2) * ((1 + (z : ℂ).re) * v 0 + (z : ℂ).im * v 1),
      (1 / 2) * ((z : ℂ).im * v 0 + (1 - (z : ℂ).re) * v 1)] := by
  funext i
  fin_cases i <;> simp [moebius, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- A fixed vector of the Möbius projection at `e^{2it}` is a multiple of
`(cos t, sin t)`. -/
theorem eq_smul_of_moebius_mulVec {t : ℝ} {v : Fin 2 → ℝ}
    (h : moebius (Circle.exp (2 * t)) *ᵥ v = v) :
    v = (Real.cos t * v 0 + Real.sin t * v 1) • ![Real.cos t, Real.sin t] := by
  have hre : ((Circle.exp (2 * t) : Circle) : ℂ).re = 2 * Real.cos t ^ 2 - 1 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]
  have him : ((Circle.exp (2 * t) : Circle) : ℂ).im = 2 * Real.sin t * Real.cos t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_two_mul]
  rw [moebius_mulVec, hre, him] at h
  have h0 : (1 / 2) * ((1 + (2 * Real.cos t ^ 2 - 1)) * v 0 +
      2 * Real.sin t * Real.cos t * v 1) = v 0 := congrFun h 0
  have h1 : (1 / 2) * (2 * Real.sin t * Real.cos t * v 0 +
      (1 - (2 * Real.cos t ^ 2 - 1)) * v 1) = v 1 := congrFun h 1
  have hcs := Real.sin_sq_add_cos_sq t
  funext i
  fin_cases i
  · change v 0 = (Real.cos t * v 0 + Real.sin t * v 1) * Real.cos t
    linear_combination (-1 : ℝ) * h0
  · change v 1 = (Real.cos t * v 0 + Real.sin t * v 1) * Real.sin t
    linear_combination (-1 : ℝ) * h1 - v 1 * hcs

/-- The disc bundle of the Möbius family is a twisted band, not a product: every continuous
section of it vanishes somewhere. -/
theorem exists_eq_zero_of_mem_disc_moebius (s : C(Circle, Fin 2 → ℝ))
    (hs : ∀ z, (z, s z) ∈ ThomSpace.disc moebius) : ∃ z, s z = 0 := by
  let g : ℝ → ℝ := fun t => Real.cos t * s (Circle.exp (2 * t)) 0 +
    Real.sin t * s (Circle.exp (2 * t)) 1
  have hsc : Continuous fun t : ℝ => s (Circle.exp (2 * t)) :=
    s.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have hg : Continuous g :=
    (Real.continuous_cos.mul ((continuous_apply 0).comp hsc)).add
      (Real.continuous_sin.mul ((continuous_apply 1).comp hsc))
  have hkey : ∀ t, s (Circle.exp (2 * t)) = g t • ![Real.cos t, Real.sin t] := fun t =>
    eq_smul_of_moebius_mulVec (hs (Circle.exp (2 * t))).1
  have hπ : g Real.pi = -g 0 := by
    simp only [g, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, mul_zero,
      Circle.exp_two_pi, Circle.exp_zero]
    ring
  have hmem : (0 : ℝ) ∈ Set.uIcc (g 0) (g Real.pi) := by
    rw [hπ, Set.mem_uIcc]
    rcases le_total (g 0) 0 with h | h
    · exact .inl ⟨h, by linarith⟩
    · exact .inr ⟨by linarith, h⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hg.continuousOn hmem
  exact ⟨Circle.exp (2 * t), by rw [hkey t, ht, zero_smul]⟩

/-- The disc bundle of a constant family of lines has a continuous section without zeros. -/
theorem exists_ne_zero_of_mem_disc_const :
    ∃ s : C(Circle, Fin 2 → ℝ), (∀ z, (z, s z) ∈
      ThomSpace.disc fun _ : Circle => (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ)) ∧
        ∀ z, s z ≠ 0 := by
  refine ⟨ContinuousMap.const _ ![1, 0], fun z => ⟨?_, ?_⟩, fun z h => ?_⟩
  · change (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![1, 0]
    funext i; fin_cases i <;> simp [mulVec_diagonal]
  · change ‖(![1, 0] : Fin 2 → ℝ)‖ ≤ 1
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    fin_cases i <;> simp
  · simpa using congrFun h 0

end Moebius

end ThomSpace

/-!
## The suspension of a Thom space

`Σ Thom(X; V) = Thom(X; V ⊕ ℝ)`: adding a trivial line to the bundle suspends its Thom space,
the suspension coordinate `s` becoming the coordinate `2s - 1` of the new line. The structure
maps of the Thom spectrum of a tower are this identification followed by the map of Thom spaces
over `f_m` given by `V_m ⊕ ℝ = f_m^* V_{m+1}`.
-/

namespace ThomSpace

section Suspension

variable {X : Type} {ι : Type} [Fintype ι]

/-- The family `P ⊕ 1` of the sum `V ⊕ ℝ` of the image bundle of `P` with the trivial
line: on `ℝ^ι ⊕ ℝ` the block matrix of `P x` and `1`. -/
def addLine (P : X → Matrix ι ι ℝ) : X → Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  fun x => fromBlocks (P x) 0 0 1

/-- `P ⊕ 1` acts by `P` on `ℝ^ι` and by the identity on the new line. -/
theorem addLine_mulVec (P : X → Matrix ι ι ℝ) (x : X) (w : ι ⊕ Unit → ℝ) :
    addLine P x *ᵥ w = Sum.elim (P x *ᵥ (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
  simp [addLine, fromBlocks_mulVec]

/-- The sup norm of `ℝ^ι ⊕ ℝ` is at most one when both parts are. -/
theorem norm_sum_le_one_iff (w : ι ⊕ Unit → ℝ) :
    ‖w‖ ≤ 1 ↔ ‖w ∘ Sum.inl‖ ≤ 1 ∧ |w (Sum.inr ())| ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one, Sum.forall, Function.comp_apply,
    Real.norm_eq_abs]
  exact and_congr_right' ⟨fun h => h (), fun h _ => h⟩

/-- The sup norm of `ℝ^ι ⊕ ℝ` is less than one when both parts are. -/
theorem norm_sum_lt_one_iff (w : ι ⊕ Unit → ℝ) :
    ‖w‖ < 1 ↔ ‖w ∘ Sum.inl‖ < 1 ∧ |w (Sum.inr ())| < 1 := by
  simp only [pi_norm_lt_iff zero_lt_one, Sum.forall, Function.comp_apply,
    Real.norm_eq_abs]
  exact and_congr_right' ⟨fun h => h (), fun h _ => h⟩

/-- A point of the unit cube of `ℝ^ι ⊕ ℝ` is on its boundary when one part is. -/
theorem norm_sum_eq_one_iff {w : ι ⊕ Unit → ℝ} (hw : ‖w‖ ≤ 1) :
    ‖w‖ = 1 ↔ ‖w ∘ Sum.inl‖ = 1 ∨ |w (Sum.inr ())| = 1 := by
  obtain ⟨h1, h2⟩ := (norm_sum_le_one_iff w).1 hw
  have h := norm_sum_lt_one_iff w
  constructor
  · intro h'
    by_contra hc
    rw [not_or] at hc
    exact (h.2 ⟨lt_of_le_of_ne h1 hc.1, lt_of_le_of_ne h2 hc.2⟩).ne h'
  · intro h'
    refine le_antisymm hw (not_lt.1 fun hlt => ?_)
    obtain ⟨a, b⟩ := h.1 hlt
    rcases h' with h' | h'
    · exact a.ne h'
    · exact b.ne h'

/-- The disc bundle of `V ⊕ ℝ` is the fibrewise product of the disc bundle of `V` with the
segment `[-1, 1]` of the new line. -/
theorem mem_disc_addLine_iff (P : X → Matrix ι ι ℝ) (x : X) (w : ι ⊕ Unit → ℝ) :
    (x, w) ∈ ThomSpace.disc (addLine P) ↔
      (x, w ∘ Sum.inl) ∈ ThomSpace.disc P ∧ |w (Sum.inr ())| ≤ 1 := by
  change addLine P x *ᵥ w = w ∧ ‖w‖ ≤ 1 ↔
    (P x *ᵥ (w ∘ Sum.inl) = w ∘ Sum.inl ∧ ‖w ∘ Sum.inl‖ ≤ 1) ∧ _
  rw [addLine_mulVec, norm_sum_le_one_iff, and_assoc]
  refine and_congr_left' ⟨fun h => ?_, fun h => ?_⟩
  · simpa using congrArg (· ∘ Sum.inl) h
  · rw [h, Sum.elim_comp_inl_inr]

/-- `((x, v), s) ↦ (x, (v, 2s - 1))` on the disc bundles. -/
def suspLift (P : X → Matrix ι ι ℝ) (q : ThomSpace.disc P) (s : I) :
    ThomSpace.disc (addLine P) :=
  ⟨(q.1.1, Sum.elim q.1.2 fun _ => 2 * (s : ℝ) - 1), (mem_disc_addLine_iff P _ _).2
    ⟨q.2, abs_le.2 ⟨by simp only [Sum.elim_inr]; linarith [s.2.1],
      by simp only [Sum.elim_inr]; linarith [s.2.2]⟩⟩⟩

/-- `(x, (v, 2s - 1))` lies on the sphere bundle of `V ⊕ ℝ` exactly when `(x, v)` lies
on that of `V` or `s` is an end of the interval. -/
theorem norm_suspLift_eq_one_iff (P : X → Matrix ι ι ℝ) (q : ThomSpace.disc P) (s : I) :
    ‖(suspLift P q s).1.2‖ = 1 ↔ ‖q.1.2‖ = 1 ∨ s = 0 ∨ s = 1 := by
  rw [norm_sum_eq_one_iff (suspLift P q s).2.2]
  refine or_congr Iff.rfl ?_
  change |2 * (s : ℝ) - 1| = 1 ↔ _
  rw [abs_eq zero_le_one, or_comm, ← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_one]
  exact or_congr ⟨fun h => by linarith, fun h => by linarith⟩
    ⟨fun h => by linarith, fun h => by linarith⟩

/-- `([x, v], s) ↦ [x, (v, 2s - 1)]` and `(∞, s) ↦ ∞`. -/
def suspMap (P : X → Matrix ι ι ℝ) (ts : ThomSpace P × I) : ThomSpace (addLine P) :=
  Quot.lift (Sum.elim (fun q => Quot.mk _ (.inl (suspLift P q ts.2))) fun _ => Quot.mk _ (.inr ()))
    (by
      rintro _ _ ⟨q, rfl, rfl, hq⟩
      exact Quot.sound ⟨_, rfl, rfl, (norm_suspLift_eq_one_iff P q ts.2).2 (.inl hq)⟩) ts.1

/-- `(x, (v, t)) ↦ ([x, v], (t + 1) / 2)` on the disc bundle of `V ⊕ ℝ`. -/
def unsuspLift (P : X → Matrix ι ι ℝ) (q : ThomSpace.disc (addLine P)) : ThomSpace P × I :=
  (Quot.mk _ (.inl ⟨(q.1.1, q.1.2 ∘ Sum.inl), ((mem_disc_addLine_iff P _ _).1 q.2).1⟩),
    ⟨(q.1.2 (Sum.inr ()) + 1) / 2, by
      have h := abs_le.1 ((mem_disc_addLine_iff P _ _).1 q.2).2
      constructor <;> linarith⟩)

variable [TopologicalSpace X]

/-- The points of the sphere bundle of `V ⊕ ℝ` go to the collapsed locus of the
suspension. -/
theorem collapsed_unsuspLift (P : X → Matrix ι ι ℝ) (q : ThomSpace.disc (addLine P))
    (hq : ‖q.1.2‖ = 1) :
    PointedTopCat.SuspensionCollapsed (ThomSpace.pointed P).pt (unsuspLift P q) := by
  rcases (norm_sum_eq_one_iff q.2.2).1 hq with h | h
  · exact .inl (Quot.sound ⟨_, rfl, rfl, h⟩)
  · rcases (abs_eq zero_le_one).1 h with h | h
    · exact .inr (.inr (Subtype.ext (by simp [unsuspLift, h])))
    · exact .inr (.inl (Subtype.ext (by simp [unsuspLift, h])))

/-- `[x, (v, t)] ↦ [[x, v], (t + 1) / 2]`, and `∞` to the base point. -/
def unsuspMap (P : X → Matrix ι ι ℝ) :
    ThomSpace (addLine P) → (PointedTopCat.suspension.obj (ThomSpace.pointed P)).right :=
  Quot.lift (Sum.elim (fun q => Quot.mk _ (unsuspLift P q))
      fun _ => (PointedTopCat.suspension.obj (ThomSpace.pointed P)).pt) (by
    rintro _ _ ⟨q, rfl, rfl, hq⟩
    exact Quot.sound ⟨collapsed_unsuspLift P q hq, .inr (.inl rfl)⟩)

/-- `([x, v], s) ↦ [x, (v, 2s - 1)]` is continuous on `Thom(X; V) × I`. -/
theorem continuous_suspMap (P : X → Matrix ι ι ℝ) : Continuous (suspMap P) :=
  isQuotientMap_quot_mk.continuous_lift_prod_left <| by
    have hv : Continuous fun qs : ThomSpace.disc P × I => qs.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have hj : Continuous fun qs : ThomSpace.disc P × I => suspLift P qs.1 qs.2 :=
      Continuous.subtype_mk (hv.fst.prodMk (continuous_pi fun k => by
        rcases k with k | k
        · exact (continuous_apply k).comp hv.snd
        · exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
            continuous_const)) _
    have hc : Continuous fun x : (ThomSpace.disc P × I) ⊕ (Unit × I) => Sum.elim
        (fun qs => (Quot.mk _ (.inl (suspLift P qs.1 qs.2)) : ThomSpace (addLine P)))
        (fun _ => Quot.mk _ (.inr ())) x :=
      continuous_sum_dom.2 ⟨continuous_quot_mk.comp (continuous_inl.comp hj), continuous_const⟩
    refine (hc.comp (Homeomorph.sumProdDistrib).continuous).congr ?_
    rintro ⟨a | a, s⟩ <;> rfl

/-- The collapsed locus of the suspension goes to `∞`. -/
theorem suspMap_of_collapsed (P : X → Matrix ι ι ℝ) (ts : ThomSpace P × I)
    (h : PointedTopCat.SuspensionCollapsed (ThomSpace.pointed P).pt ts) :
    suspMap P ts = Quot.mk _ (.inr ()) := by
  obtain ⟨t, s⟩ := ts
  rcases h with h | h
  · change t = Quot.mk _ (.inr ()) at h
    subst h
    rfl
  · induction t using Quot.ind with
    | mk a =>
      rcases a with q | _
      · exact Quot.sound ⟨_, rfl, rfl, (norm_suspLift_eq_one_iff P q s).2 (.inr h)⟩
      · rfl

/-- `(x, (v, t)) ↦ ([x, v], (t + 1) / 2)` is continuous on the disc bundle. -/
theorem continuous_unsuspLift (P : X → Matrix ι ι ℝ) : Continuous (unsuspLift P) := by
  have hv : Continuous fun q : ThomSpace.disc (addLine P) => q.1 := continuous_subtype_val
  refine (continuous_quot_mk.comp (continuous_inl.comp (Continuous.subtype_mk
    (hv.fst.prodMk (continuous_pi fun k => (continuous_apply (Sum.inl k)).comp hv.snd)) _))).prodMk
    (Continuous.subtype_mk ((((continuous_apply (Sum.inr ())).comp hv.snd).add
      continuous_const).div_const 2) _)

/-- `Σ Thom(X; V) = Thom(X; V ⊕ ℝ)`: the reduced suspension of the Thom space of `V` is
homeomorphic to the Thom space of `V ⊕ ℝ`, by a homeomorphism that carries the base point to
`∞`, covers the identity of `X`, and sends the suspension coordinate `s` to the coordinate
`2s - 1` of the new line, `[[x, v], s] ↦ [x, (v, 2s - 1)]`. -/
theorem exists_homeomorph_suspension (P : X → Matrix ι ι ℝ) :
    ∃ e : (PointedTopCat.suspension.obj (ThomSpace.pointed P)).right ≃ₜ ThomSpace (addLine P),
      e (PointedTopCat.suspension.obj (ThomSpace.pointed P)).pt = Quot.mk _ (.inr ()) ∧
        ∀ (q : ThomSpace.disc P) (s : I), ∃ h, e (Quot.mk _ (Quot.mk _ (.inl q), s)) =
          Quot.mk _ (.inl ⟨(q.1.1, Sum.elim q.1.2 fun _ => 2 * (s : ℝ) - 1), h⟩) := by
  refine ⟨
    { toFun := Quot.lift (suspMap P) fun a b h =>
        (suspMap_of_collapsed P a h.1).trans (suspMap_of_collapsed P b h.2).symm
      invFun := unsuspMap P
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := continuous_quot_lift _ (continuous_suspMap P)
      continuous_invFun := continuous_quot_lift _ (continuous_sum_dom.2
        ⟨continuous_quot_mk.comp (continuous_unsuspLift P), continuous_const⟩) }, rfl,
    fun q s => ⟨(suspLift P q s).2, rfl⟩⟩
  · rintro ⟨⟨a⟩, s⟩
    rcases a with q | u
    · refine congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext ?_))
      change (2 * (s : ℝ) - 1 + 1) / 2 = s
      ring
    · exact Quot.sound ⟨.inr (.inl rfl), .inl rfl⟩
  · rintro ⟨q | u⟩
    · refine congrArg (fun z => Quot.mk _ (Sum.inl z)) (Subtype.ext (Prod.ext rfl (funext ?_)))
      rintro (k | u)
      · rfl
      · change 2 * ((q.1.2 (Sum.inr ()) + 1) / 2) - 1 = q.1.2 (Sum.inr ())
        ring
    · rfl

end Suspension

end ThomSpace

namespace VirtualBundleTower

variable {d : ℤ} (T : VirtualBundleTower.{0} d)

/-- The structure map of the Thom spectrum of a tower is a homeomorphism
`Σ Thom(X_m; V_m) ≃ Thom(X_m; V_m ⊕ ℝ)` (in the proof, that of
`ThomSpace.exists_homeomorph_suspension`) followed by the map of Thom spaces over `f_m` that the
identification of `V_m ⊕ ℝ` with the pullback of `V_{m+1}` induces,
`[x, (v, t)] ↦ [f_m x, (v, t, 0)]`. -/
theorem exists_structureMap_eq_comp (m : ℕ) :
    ∃ (e : (PointedTopCat.suspension.obj (T.space m)).right ≃ₜ
        ThomSpace (ThomSpace.addLine (T.V m)))
      (g : C(ThomSpace (ThomSpace.addLine (T.V m)), ThomSpace (T.V (m + 1)))),
      (∀ q : ThomSpace.disc (ThomSpace.addLine (T.V m)), ∃ h, g (Quot.mk _ (.inl q)) =
        Quot.mk _ (.inl ⟨(T.f m q.1.1, snocSum (q.1.2 ∘ Sum.inl) (q.1.2 (Sum.inr ())) 0), h⟩)) ∧
      ∀ y, (T.structureMap m).right.hom y = g (e y) := by
  obtain ⟨e, -, he⟩ := ThomSpace.exists_homeomorph_suspension (T.V m)
  refine ⟨e, ⟨fun z => (T.structureMap m).right.hom (e.symm z),
    (T.structureMap m).right.hom.continuous.comp e.symm.continuous⟩, fun q => ?_,
    fun y => congrArg _ (e.symm_apply_apply y).symm⟩
  · have hq := (ThomSpace.mem_disc_addLine_iff (T.V m) _ _).1 q.2
    let q0 : ThomSpace.disc (T.V m) := ⟨(q.1.1, q.1.2 ∘ Sum.inl), hq.1⟩
    let s0 : I := ⟨(q.1.2 (Sum.inr ()) + 1) / 2, by
      have h := abs_le.1 hq.2
      constructor <;> linarith⟩
    have ht : 2 * (s0 : ℝ) - 1 = q.1.2 (Sum.inr ()) := by
      change 2 * ((q.1.2 (Sum.inr ()) + 1) / 2) - 1 = _
      ring
    obtain ⟨h, eq⟩ := he q0 s0
    have key : (Quot.mk _ (.inl q) : ThomSpace (ThomSpace.addLine (T.V m))) =
        e (Quot.mk _ (Quot.mk _ (.inl q0), s0)) := by
      refine Eq.trans ?_ eq.symm
      refine congrArg (fun z => Quot.mk _ (Sum.inl z)) (Subtype.ext (Prod.ext rfl (funext ?_)))
      rintro (k | u)
      · rfl
      · exact ht.symm
    have hsymm : e.symm (Quot.mk _ (.inl q)) = Quot.mk _ (Quot.mk _ (.inl q0), s0) :=
      (congrArg e.symm key).trans (e.symm_apply_apply _)
    obtain ⟨h', eq'⟩ : ∃ h', (T.structureMap m).right.hom (Quot.mk _ (Quot.mk _ (.inl q0), s0)) =
        (Quot.mk _ (.inl ⟨(T.f m q0.1.1, snocSum q0.1.2 (2 * (s0 : ℝ) - 1) 0), h'⟩) :
          ThomSpace (T.V (m + 1))) := ⟨_, rfl⟩
    generalize 2 * (s0 : ℝ) - 1 = a at ht h' eq'
    subst ht
    exact ⟨h', (congrArg (T.structureMap m).right.hom hsymm).trans eq'⟩

end VirtualBundleTower

/-!
## The Thom space of `ℝⁿ` over a point

`Thom(pt; ℝⁿ) = Sⁿ`: the cube `‖v‖ ≤ 1` with its boundary collapsed to a point is the unit sphere
of `ℝⁿ⁺¹`, for every `n` (two points for `n = 0`, the circle for `n = 1`).
-/

namespace ThomSpace

section Sphere

open Canon.CubeBall WithLp

variable {n : ℕ}

/-- The map `v ↦ (2 √(1 - ‖v‖²) u, 2 ‖v‖² - 1)` of `ℝⁿ` to `ℝⁿ⁺¹`, with `u` the radial
rescaling of `v` of Euclidean length `‖v‖`. It wraps the cube `‖v‖ ≤ 1` around the unit sphere:
the centre goes to the south pole and the whole boundary to the north pole. -/
def wrap (v : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  toLp 2 (Fin.snoc (α := fun _ => ℝ) ((2 * √(1 - ‖v‖ ^ 2)) • cubeToBall v) (2 * ‖v‖ ^ 2 - 1))

/-- The last coordinate of `wrap v`. -/
theorem wrap_last (v : Fin n → ℝ) : wrap v (Fin.last n) = 2 * ‖v‖ ^ 2 - 1 := by
  simp [wrap]

/-- The first coordinates of `wrap v`. -/
theorem wrap_castSucc (v : Fin n → ℝ) (i : Fin n) :
    wrap v i.castSucc = 2 * √(1 - ‖v‖ ^ 2) * cubeToBall v i := by
  simp [wrap]

/-- `wrap` carries the cube into the unit sphere. -/
theorem norm_wrap {v : Fin n → ℝ} (hv : ‖v‖ ≤ 1) : ‖wrap v‖ = 1 := by
  have h2 : ‖wrap v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [wrap_last, wrap_castSucc, mul_pow]
    have hs : ∑ i, cubeToBall v i ^ 2 = ‖v‖ ^ 2 := by
      rw [← norm_toLp_cubeToBall v, EuclideanSpace.real_norm_sq_eq]
    rw [← Finset.mul_sum, hs, Real.sq_sqrt (by nlinarith [norm_nonneg v])]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- The boundary of the cube goes to the north pole. -/
theorem wrap_of_norm_eq_one {v : Fin n → ℝ} (hv : ‖v‖ = 1) :
    wrap v = EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  ext i
  cases i using Fin.lastCases with
  | last => rw [wrap_last, hv]; simp; norm_num
  | cast j => rw [wrap_castSucc, hv]; simp

/-- Only the boundary of the cube goes to the north pole. -/
theorem norm_eq_one_of_wrap {v : Fin n → ℝ}
    (h : wrap v = EuclideanSpace.single (Fin.last n) (1 : ℝ)) : ‖v‖ = 1 := by
  have hl := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y (Fin.last n)) h
  simp only [wrap_last, PiLp.single_apply, if_true] at hl
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- `wrap` is injective on the open cube and identifies the points of its boundary. -/
theorem eq_or_norm_eq_one_of_wrap_eq {v v' : Fin n → ℝ} (hv : ‖v‖ ≤ 1) (h : wrap v = wrap v') :
    v = v' ∨ ‖v‖ = 1 ∧ ‖v'‖ = 1 := by
  have hl := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y (Fin.last n)) h
  simp only [wrap_last] at hl
  have hn : ‖v‖ = ‖v'‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  rcases hv.lt_or_eq with hlt | h1
  · left
    have hc : 0 < 2 * √(1 - ‖v‖ ^ 2) :=
      mul_pos two_pos (Real.sqrt_pos.2 (by nlinarith [norm_nonneg v]))
    have hu : cubeToBall v = cubeToBall v' := funext fun i => by
      have hi := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y i.castSucc) h
      simp only [wrap_castSucc, ← hn] at hi
      exact mul_left_cancel₀ hc.ne' hi
    rw [← ballToCube_cubeToBall v, hu, ballToCube_cubeToBall]
  · exact .inr ⟨h1, hn ▸ h1⟩

/-- `wrap` carries the cube onto the unit sphere. -/
theorem exists_wrap_eq {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : ‖y‖ = 1)
    (hne : y ≠ EuclideanSpace.single (Fin.last n) (1 : ℝ)) :
    ∃ v : Fin n → ℝ, ‖v‖ ≤ 1 ∧ wrap v = y := by
  have hsum : ∑ i : Fin n, y i.castSucc ^ 2 + y (Fin.last n) ^ 2 = 1 := by
    rw [← Fin.sum_univ_castSucc (fun i => y i ^ 2), ← EuclideanSpace.real_norm_sq_eq, hy, one_pow]
  have hnn : 0 ≤ ∑ i : Fin n, y i.castSucc ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  set t := y (Fin.last n) with ht
  have ht1 : t < 1 := by
    refine lt_of_le_of_ne (by nlinarith) fun h1 => hne ?_
    have h0 : ∑ i : Fin n, y i.castSucc ^ 2 = 0 := by rw [h1] at hsum; linarith
    have h0' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (y i.castSucc)).1 h0
    ext i
    cases i using Fin.lastCases with
    | last => rw [← ht, h1]; simp
    | cast j => simpa using h0' j (Finset.mem_univ j)
  have htm : -1 ≤ t := by nlinarith
  set a := (1 + t) / 2 with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have ha1 : a < 1 := by rw [ha]; linarith
  set c := 2 * √(1 - a) with hc
  have hcpos : 0 < c := mul_pos two_pos (Real.sqrt_pos.2 (by linarith))
  have hc2 : c ^ 2 = 4 * (1 - a) := by rw [hc, mul_pow, Real.sq_sqrt (by linarith)]; norm_num
  let u : Fin n → ℝ := fun i => y i.castSucc / c
  have hu : ‖toLp 2 u‖ ^ 2 = a := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [u, div_pow]
    rw [← Finset.sum_div, hc2, div_eq_iff (by linarith), ha]
    have : ∑ i : Fin n, y i.castSucc ^ 2 = 1 - t ^ 2 := by linarith
    rw [this]
    ring
  have hv : ‖ballToCube u‖ ^ 2 = a := by rw [norm_ballToCube, hu]
  refine ⟨ballToCube u, ?_, ?_⟩
  · exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [hv]; exact ha1.le)
  · ext i
    cases i using Fin.lastCases with
    | last => rw [wrap_last, hv, ha]; ring
    | cast j =>
      rw [wrap_castSucc, hv, cubeToBall_ballToCube, ← hc]
      exact mul_div_cancel₀ _ hcpos.ne'

/-- `wrap` is continuous. -/
theorem continuous_wrap : Continuous (wrap : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) :=
  (PiLp.continuous_toLp 2 _).comp (Continuous.finSnoc (A := fun _ => ℝ)
    ((continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_norm.pow 2)))).smul continuous_cubeToBall)
    ((continuous_const.mul (continuous_norm.pow 2)).sub continuous_const))

/-- `Thom(pt; ℝⁿ) → Sⁿ`, `[*, v] ↦ wrap v`, with `∞` going to the north pole. -/
def toSphere (n : ℕ) : ThomSpace (fun _ : PUnit.{1} => (1 : Matrix (Fin n) (Fin n) ℝ)) →
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  Quot.lift (Sum.elim (fun q => ⟨wrap q.1.2, mem_sphere_zero_iff_norm.2 (norm_wrap q.2.2)⟩)
    fun _ => ⟨EuclideanSpace.single (Fin.last n) (1 : ℝ), by simp⟩) (by
      rintro _ _ ⟨q, rfl, rfl, hq⟩
      exact Subtype.ext (wrap_of_norm_eq_one hq))

/-- `Thom(pt; ℝⁿ) = Sⁿ`: the Thom space of the trivial bundle `ℝⁿ` over a point is homeomorphic
to the unit sphere of `ℝⁿ⁺¹`, by a homeomorphism that carries `∞` to the north pole. -/
theorem exists_homeomorph_sphere (n : ℕ) :
    ∃ e : ThomSpace (fun _ : PUnit.{1} => (1 : Matrix (Fin n) (Fin n) ℝ)) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (e (Quot.mk _ (.inr ())) : EuclideanSpace ℝ (Fin (n + 1))) =
        EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  have hc : Continuous (toSphere n) := continuous_quot_lift _ (continuous_sum_dom.2
    ⟨Continuous.subtype_mk (continuous_wrap.comp (continuous_snd.comp continuous_subtype_val)) _,
      continuous_const⟩)
  have hinj : Function.Injective (toSphere n) := by
    rintro ⟨q | u⟩ ⟨q' | u'⟩ h
    · rcases eq_or_norm_eq_one_of_wrap_eq q.2.2 (congrArg Subtype.val h) with h1 | h1
      · exact (mk_eq_mk_iff _ q q').2 (.inl (Subtype.ext (Prod.ext rfl h1)))
      · exact (mk_eq_mk_iff _ q q').2 (.inr h1)
    · exact (mk_eq_basepoint_iff _ q).2 (norm_eq_one_of_wrap (congrArg Subtype.val h))
    · exact ((mk_eq_basepoint_iff _ q').2 (norm_eq_one_of_wrap (congrArg Subtype.val h.symm))).symm
    · rfl
  have hsurj : Function.Surjective (toSphere n) := by
    rintro ⟨y, hy⟩
    rw [mem_sphere_zero_iff_norm] at hy
    by_cases hne : y = EuclideanSpace.single (Fin.last n) (1 : ℝ)
    · exact ⟨Quot.mk _ (.inr ()), Subtype.ext hne.symm⟩
    · obtain ⟨v, hv, e⟩ := exists_wrap_eq hy hne
      exact ⟨Quot.mk _ (.inl ⟨(PUnit.unit, v), by simp [ThomSpace.disc, hv]⟩), Subtype.ext e⟩
  have : CompactSpace (ThomSpace (fun _ : PUnit.{1} => (1 : Matrix (Fin n) (Fin n) ℝ))) :=
    compactSpace continuous_const
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩) hc, rfl⟩

end Sphere

end ThomSpace

/-!
## The Stiefel space itself

Frames are orthonormal: of unit length and pairwise orthogonal, not only of full rank. The square
frames are the orthogonal matrices, there is one empty frame, and no frame has more vectors than
the dimension of the space.
-/

namespace Matrix.StiefelSanity

/-- A frame has orthonormal columns: `∑ᵢ Aᵢⱼ Aᵢₖ` is `1` for `j = k` and `0` otherwise. -/
theorem mem_stiefel_iff {ι : Type} [Fintype ι] {n : ℕ} (A : Matrix ι (Fin n) ℝ) :
    A ∈ stiefel ι n ↔ ∀ j k, ∑ i, A i j * A i k = if j = k then 1 else 0 := by
  refine ⟨fun h j k => ?_, fun h => ?_⟩
  · have := congrFun (congrFun (show Aᵀ * A = 1 from h) j) k
    simpa only [mul_apply, transpose_apply, one_apply] using this
  · show Aᵀ * A = 1
    ext j k
    simpa only [mul_apply, transpose_apply, one_apply] using h j k

/-- Link to Mathlib: `St_n(ℝⁿ)` is the orthogonal group `O_n`. -/
theorem mem_stiefel_self_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ stiefel (Fin n) n ↔ A ∈ orthogonalGroup (Fin n) ℝ :=
  (mem_orthogonalGroup_iff' _ _).symm

/-- Value: the standard frame of `ℝⁿ` is a point of `St_n(ℝⁿ)`. -/
theorem one_mem_stiefel (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ stiefel (Fin n) n := by
  show (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1 = 1
  rw [transpose_one, Matrix.one_mul]

/-- Value: the unit vector `(3/5, 4/5)` is a point of `St_1(ℝ²)`. -/
theorem mem_stiefel_three_four : !![(3 / 5 : ℝ); 4 / 5] ∈ stiefel (Fin 2) 1 := by
  refine (mem_stiefel_iff _).2 fun j k => ?_
  fin_cases j; fin_cases k
  norm_num [Fin.sum_univ_two]

/-- Non-instance: the unit vectors `(1, 0)` and `(3/5, 4/5)` of `ℝ²` are linearly independent
but not orthogonal, and they are not a point of `St_2(ℝ²)`: a frame is orthonormal, not only of
full rank with unit vectors. -/
theorem not_mem_stiefel_oblique :
    (!![(1 : ℝ), 3 / 5; 0, 4 / 5]).det ≠ 0 ∧
      (∀ j, ∑ i, !![(1 : ℝ), 3 / 5; 0, 4 / 5] i j * !![(1 : ℝ), 3 / 5; 0, 4 / 5] i j = 1) ∧
        !![(1 : ℝ), 3 / 5; 0, 4 / 5] ∉ stiefel (Fin 2) 2 := by
  refine ⟨by rw [det_fin_two_of]; norm_num, fun j => ?_, fun h => ?_⟩
  · fin_cases j <;> norm_num [Fin.sum_univ_two]
  · have := (mem_stiefel_iff _).1 h 0 1
    simp [Fin.sum_univ_two] at this

/-- Non-instance: the vector `2` of `ℝ¹` is not a point of `St_1(ℝ¹)`: the vectors of a frame
have length one. -/
theorem not_mem_stiefel_two : !![(2 : ℝ)] ∉ stiefel (Fin 1) 1 := fun h => by
  have := (mem_stiefel_iff _).1 h 0 0
  norm_num at this

/-- Degenerate case: `St_0(ℝ^ι)` is a point, the empty frame. -/
theorem stiefel_zero (ι : Type) [Fintype ι] : stiefel ι 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _

/-- A frame of `n` vectors of `ℝ^ι` exists only if `n ≤ |ι|`: in particular `St_2(ℝ¹)` is
empty. -/
theorem card_le_of_mem_stiefel {ι : Type} [Fintype ι] {n : ℕ} {A : Matrix ι (Fin n) ℝ}
    (hA : A ∈ stiefel ι n) : n ≤ Fintype.card ι := by
  have h1 : (Aᵀ * A).rank = n := by
    rw [show Aᵀ * A = 1 from hA, rank_one, Fintype.card_fin]
  calc n = (Aᵀ * A).rank := h1.symm
    _ ≤ A.rank := rank_mul_le_right _ _
    _ ≤ Fintype.card ι := rank_le_card_height A

/-- `St_2(ℝ¹)` is empty. -/
theorem stiefel_two_fin_one : stiefel (Fin 1) 2 = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => absurd (card_le_of_mem_stiefel h) (by simp)

/-- The frames of the Borel model are turned by orthogonal matrices: `A ρ` is a frame when `A`
is and `ρ` is orthogonal, with the same span (`(A ρ)(A ρ)ᵀ = A Aᵀ`). -/
theorem mul_mem_stiefel {ι : Type} [Fintype ι] {n : ℕ} {A : Matrix ι (Fin n) ℝ}
    (hA : A ∈ stiefel ι n) (R : orthogonalGroup (Fin n) ℝ) :
    A * (R : Matrix (Fin n) (Fin n) ℝ) ∈ stiefel ι n ∧
      A * (R : Matrix (Fin n) (Fin n) ℝ) * (A * (R : Matrix (Fin n) (Fin n) ℝ))ᵀ = A * Aᵀ := by
  have hA' : Aᵀ * A = 1 := hA
  refine ⟨?_, ?_⟩
  · show (A * (R : Matrix (Fin n) (Fin n) ℝ))ᵀ * (A * (R : Matrix (Fin n) (Fin n) ℝ)) = 1
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA', Matrix.one_mul,
      (mem_orthogonalGroup_iff' _ _).1 R.2]
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R : Matrix (Fin n) (Fin n) ℝ),
      (mem_orthogonalGroup_iff _ _).1 R.2, Matrix.one_mul]

end Matrix.StiefelSanity

/-!
## `-V` as `(-1) ∘ V`

The map `(-1) : BO → BO` at finite levels is `V ↦ V^⊥` with the two copies of `ℝ^m` exchanged,
`Gr_{m+d}(ℝ^{m ⊕ m}) → Gr_{m-d}(ℝ^{m ⊕ m})`: the negative of the universal tower.
-/

namespace VirtualBundleTower

/-- The negative of any tower is the negative of the universal one, composed with the tower's
classifying maps: `-V = (-1) ∘ V`. -/
theorem neg_V_eq_universal_neg {d : ℤ} (T : VirtualBundleTower.{0} d) (m : ℕ) (x : T.X m) :
    T.neg.V m x = (universal d).neg.V m ⟨T.V m x, T.mem m x⟩ := rfl

/-- On the universal tower `(-1)` is a homeomorphism of `Gr_{m+d}(ℝ^{m ⊕ m})` onto
`Gr_{m-d}(ℝ^{m ⊕ m})` at every level, commuting with stabilisation and pulling the tautological
bundle back to the negative bundle: so it is a map `BO → BO` interchanging the components of
dimensions `d` and `-d`. -/
theorem exists_universal_neg_homeomorph (d : ℤ) :
    ∃ e : ∀ m, (universal d).X m ≃ₜ (universal (-d)).X m,
      (∀ m x, (universal (-d)).V m (e m x) = (universal d).neg.V m x) ∧
        ∀ m x, e (m + 1) ((universal d).f m x) = (universal (-d)).f m (e m x) := by
  have hmem : ∀ m (y : (universal (-d)).X m),
      (universal (-d)).neg.V m y ∈ grassmannian (Fin m ⊕ Fin m) (m + d) := fun m y => by
    simpa only [neg_neg] using (universal (-d)).neg.mem m y
  let e : ∀ m, (universal d).X m ≃ₜ (universal (-d)).X m := fun m =>
    { toFun := fun x => ⟨(universal d).neg.V m x, (universal d).neg.mem m x⟩
      invFun := fun y => ⟨(universal (-d)).neg.V m y, hmem m y⟩
      left_inv := fun x => Subtype.ext (neg_neg_V (universal d) m x)
      right_inv := fun y => Subtype.ext (neg_neg_V (universal (-d)) m y)
      continuous_toFun := ((universal d).neg.V m).continuous.subtype_mk _
      continuous_invFun := ((universal (-d)).neg.V m).continuous.subtype_mk _ }
  refine ⟨e, fun m x => rfl, fun m x => ?_⟩
  apply Subtype.ext
  refine ext_iff_mulVec.2 fun w => ?_
  show (universal d).neg.V (m + 1) ((universal d).neg.f m x) *ᵥ w =
    stabProj ((universal d).neg.V m x) *ᵥ w
  rw [snocSum_init w, stabProj_mulVec]
  exact (universal d).neg.compat m x _ _ _

/-- On `Gr_1(ℝ^{1 ⊕ 1})`, the component of dimension `0` of `BO` at level `1`, the map `(-1)` is
not the identity: it exchanges the lines of slope `1` and `-1`. -/
theorem neg_universal_line45 : ∃ x : (universal 0).X 1,
    (universal 0).neg.V 1 x = lineNeg45 ∧ (universal 0).neg.V 1 x ≠ (universal 0).V 1 x := by
  have hm : line45 ∈ grassmannian (Fin 1 ⊕ Fin 1) (((1 : ℕ) : ℤ) + 0) := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j; rfl
    · show line45 * line45 = line45
      ext i j
      norm_num [line45, mul_apply, Fintype.sum_sum_type]
    · norm_num [line45, Matrix.trace, Fintype.sum_sum_type]
  refine ⟨⟨line45, hm⟩, neg_V_line45 (universal 0) ⟨line45, hm⟩ rfl, fun h => ?_⟩
  have h1 := (neg_V_line45 (universal 0) ⟨line45, hm⟩ rfl).symm.trans h
  have := congrFun (congrFun h1 (.inl 0)) (.inr 0)
  change lineNeg45 (.inl 0) (.inr 0) = line45 (.inl 0) (.inr 0) at this
  norm_num [line45, lineNeg45] at this
  exact Sum.inl_ne_inr this

end VirtualBundleTower

end Tests

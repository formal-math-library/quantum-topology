/-
Moves of an open Hopf link made inside one slab of the closure of three of them.
-/
import Canon.Lemmas.CGP.HopfRingMove
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Regularity
import Canon.Lemmas.RibbonGraph.LoopSystem

/-!
# Moves in the slabs of the closure of three open Hopf links

The closure of three stacked open Hopf links has, in each of three slabs of heights, a piece of
the loop which is a graph over the height, and one ring.  A move of one of the open Hopf links
carries over to a deformation of the closed diagram.

## Main definitions

* `RibbonDiagramB.HopfRing.piece j`: the cube of the `j`-th open Hopf link in the closure.
* `RibbonDiagramB.HopfRing.IsStage`: framed closed curves, each on the loop with given profiles
  in the slabs or on one of the rings.

## Main results

* `RibbonDiagramB.HopfRing.IsStage.exists_step`: one move in one slab.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.HopfRing

/-! ### The slabs -/

/-- The height of the `j`-th slab. -/
def slabHeight : Fin 3 → ℝ :=
  ![1 / 16, 1 / 32, 1 / 32]

/-- The bottom of the `j`-th slab. -/
def slabBottom : Fin 3 → ℝ :=
  ![1 / 2, 9 / 16, 19 / 32]

theorem slabHeight_pos (j : Fin 3) : 0 < slabHeight j := by
  fin_cases j <;> norm_num [slabHeight]

theorem slab_bounds (j : Fin 3) :
    1 / 2 ≤ slabBottom j ∧ slabBottom j + slabHeight j ≤ 5 / 8 := by
  fin_cases j <;> norm_num [slabBottom, slabHeight]

theorem slab_separate {i j : Fin 3} (h : i ≠ j) :
    slabBottom i + slabHeight i ≤ slabBottom j ∨ slabBottom j + slabHeight j ≤ slabBottom i := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num [slabBottom, slabHeight]

/-- The cube of the `j`-th open Hopf link in the closure. -/
def piece (j : Fin 3) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  slab (1 / 2) 0 (slabHeight j) (slabBottom j)

/-- The inverse of `RibbonDiagramB.HopfRing.piece`. -/
def unpiece (j : Fin 3) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  slab 2 0 (slabHeight j)⁻¹ (-(slabBottom j / slabHeight j))

/-- The linear part of `RibbonDiagramB.HopfRing.piece`. -/
def pieceLin (j : Fin 3) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1, 1 / 2 * v.2.1, slabHeight j * v.2.2)

theorem contDiff_slab (p q k m : ℝ) : ContDiff ℝ ∞ (slab p q k m) := by
  unfold slab
  fun_prop

theorem unpiece_piece (j : Fin 3) (w : ℝ × ℝ × ℝ) : unpiece j (piece j w) = w := by
  have := (slabHeight_pos j).ne'
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [unpiece, piece, slab]
  field_simp
  ring

theorem piece_injective (j : Fin 3) : Function.Injective (piece j) :=
  Function.LeftInverse.injective (unpiece_piece j)

theorem fderiv_piece (j : Fin 3) (w v : ℝ × ℝ × ℝ) : fderiv ℝ (piece j) w v = pieceLin j v :=
  fderiv_slab _ _ _ _ w v

theorem fderiv_unpiece_pieceLin (j : Fin 3) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (unpiece j) p (pieceLin j v) = v := by
  have := (slabHeight_pos j).ne'
  rw [unpiece, fderiv_slab]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [pieceLin]
  field_simp

theorem pieceLin_smul (j : Fin 3) (a : ℝ) (v : ℝ × ℝ × ℝ) :
    pieceLin j (a • v) = a • pieceLin j v := by
  simp [pieceLin]
  constructor <;> ring

theorem linearIndependent_pieceLin {j : Fin 3} {v w : ℝ × ℝ × ℝ} {a : ℝ} (ha : a ≠ 0)
    (h : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![a • pieceLin j v, pieceLin j w] := by
  have hk := (slabHeight_pos j).ne'
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y e
  simp only [pieceLin, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at e
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨hx, hy⟩ := h (x * a) y (Prod.ext (by simp; linarith)
    (Prod.ext (by simp; linarith) (mul_left_cancel₀ hk (by
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul, mul_zero]
      linear_combination e3))))
  exact ⟨(mul_eq_zero.1 hx).resolve_right ha, hy⟩

theorem piece_mem {j : Fin 3} {q : ℝ × ℝ × ℝ} (hq : q ∈ openCube) :
    (piece j q).2.1 < 1 / 2 ∧
      (piece j q).2.2 ∈ Ioo (slabBottom j) (slabBottom j + slabHeight j) := by
  obtain ⟨⟨-, hy⟩, hz⟩ := hq
  have := slabHeight_pos j
  simp only [piece, slab, mem_Ioo] at *
  refine ⟨by linarith [hy.2], ?_, ?_⟩ <;> nlinarith [hz.1, hz.2]

theorem piece_mem_openCube {j : Fin 3} {q : ℝ × ℝ × ℝ} (hq : q ∈ openCube) :
    piece j q ∈ openCube := by
  obtain ⟨h1, h2⟩ := piece_mem (j := j) hq
  obtain ⟨hb1, hb2⟩ := slab_bounds j
  obtain ⟨⟨hx, hy⟩, -⟩ := hq
  exact ⟨⟨hx, ⟨by simp only [piece, slab]; linarith [hy.1], by linarith⟩⟩,
    by linarith [h2.1], by linarith [h2.2]⟩

/-! ### The loop and the rings -/

/-- The piece of the loop in the slab `j`, for the profile `P`. -/
def strandCurve (j : Fin 3) (P : ℝ → ℝ × ℝ) (τ : ℝ) : ℝ × ℝ × ℝ :=
  piece j ((P τ).1, (P τ).2, τ)

/-- A point outside the region of the loop that the moves change. -/
def IsOuter (p : ℝ × ℝ × ℝ) : Prop :=
  p.2.2 ≤ 1 / 2 ∨ 5 / 8 ≤ p.2.2 ∨ 5 / 8 ≤ p.2.1

/-- A point, direction and framing of the loop with the profiles `P` in the slabs. -/
def IsSlabLoopPoint (P : Fin 3 → ℝ → ℝ × ℝ) (p v n : ℝ × ℝ × ℝ) : Prop :=
  UnknotLoop.IsLoopElem p v n ∧ IsOuter p ∨
    ∃ j, ∃ τ ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
      p = strandCurve j (P j) τ ∧ v = a • deriv (strandCurve j (P j)) τ ∧
        n = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + e • v

/-- A point, direction and framing of the ring of the slab `j`. -/
def IsSlabRingPoint (j : Fin 3) (R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop)
    (p v n : ℝ × ℝ × ℝ) : Prop :=
  ∃ q u w, R q u w ∧ q ∈ openCube ∧ p = piece j q ∧ ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
    v = a • pieceLin j u ∧ n = b • pieceLin j w + e • v

/-- Framed closed curves, each marked as a part of the loop with the profiles `P` or as a part of
one of the rings `R j`; the parts of the loop are compared with the curves `γ₀`: they keep the
heights, and the points outside the slabs. -/
structure IsStage {m : ℕ} (γ₀ : Fin m → ℝ → ℝ × ℝ × ℝ) (kind : Fin m → Option (Fin 3))
    (P : Fin 3 → ℝ → ℝ × ℝ) (R : Fin 3 → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop)
    (γ ν : Fin m → ℝ → ℝ × ℝ × ℝ) : Prop where
  system : IsLoopSystem γ ν
  profile : ∀ j, ContDiff ℝ ∞ (P j) ∧ (∀ τ, τ ≤ 0 ∨ 1 ≤ τ → P j τ = (1 / 2, 1 / 2)) ∧
    ∀ τ, P j τ ∈ openSquare
  loop : ∀ r, kind r = none → ∀ s, IsSlabLoopPoint P (γ r s) (deriv (γ r) s) (ν r s) ∧
    (γ r s).2.2 = (γ₀ r s).2.2 ∧ (IsOuter (γ r s) ↔ IsOuter (γ₀ r s)) ∧
      (IsOuter (γ₀ r s) → γ r s = γ₀ r s)
  ring : ∀ r j, kind r = some j → ∀ s, IsSlabRingPoint j (R j) (γ r s) (deriv (γ r) s) (ν r s)

/-! ### The shift of one slab -/

/-- The indicator of the left column. -/
def leftCut (y : ℝ) : ℝ :=
  1 - smoothStep (1 / 2) (5 / 8) y

/-- The height coordinate of the slab `j`. -/
def slabTime (j : Fin 3) (z : ℝ) : ℝ :=
  (z - slabBottom j) / slabHeight j

/-- The displacement of the loop by a change of the profile in the slab `j`. -/
def shift (j : Fin 3) (Q : ℝ → ℝ → ℝ × ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  p + leftCut p.2.1 • (((Q t (slabTime j p.2.2)).1 - (Q 0 (slabTime j p.2.2)).1,
    1 / 2 * ((Q t (slabTime j p.2.2)).2 - (Q 0 (slabTime j p.2.2)).2), 0) : ℝ × ℝ × ℝ)

theorem contDiff_shift (j : Fin 3) {Q : ℝ → ℝ → ℝ × ℝ}
    (hQ : ContDiff ℝ ∞ fun z : ℝ × ℝ => Q z.1 z.2) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => shift j Q z.1 z.2 := by
  have hT : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => slabTime j z.2.2.2 := by
    unfold slabTime
    fun_prop
  have h1 := hQ.comp ((contDiff_fst (E := ℝ) (F := ℝ × ℝ × ℝ)).prodMk hT)
  have h2 := hQ.comp ((contDiff_const (c := (0 : ℝ))).prodMk hT)
  have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => leftCut z.2.2.1 :=
    (contDiff_const.sub (contDiff_smoothStep _ _)).comp (contDiff_fst.comp
      (contDiff_snd.comp contDiff_snd))
  simp only [Function.comp_def] at h1 h2
  exact contDiff_snd.add (h3.smul ((h1.fst.sub h2.fst).prodMk
    ((contDiff_const.mul (h1.snd.sub h2.snd)).prodMk contDiff_const)))

theorem shift_height (j : Fin 3) (Q : ℝ → ℝ → ℝ × ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) :
    (shift j Q t p).2.2 = p.2.2 := by
  simp [shift]

/-- A differentiable map that is the identity near a set is the identity to first order on the
closure of that set. -/
theorem fderiv_eq_id_of_eqOn {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (h : EqOn F (fun p => p) U) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ _root_.closure U) (v : ℝ × ℝ × ℝ) : fderiv ℝ F p v = v := by
  have hc : Continuous fun q => fderiv ℝ F q v :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hUv : ∀ q ∈ U, fderiv ℝ F q v = v := fun q hq => by
    rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hq) h).fderiv_eq, fderiv_fun_id]
    rfl
  exact EqOn.closure hUv hc continuous_const hp

variable {j : Fin 3} {Q : ℝ → ℝ → ℝ × ℝ}
  (hrest : ∀ t τ, τ ≤ 0 ∨ 1 ≤ τ → Q t τ = (1 / 2, 1 / 2))
include hrest

/-- Away from the slab `j` and right of the left column the displacement does nothing. -/
theorem shift_eq_self (hQ : ContDiff ℝ ∞ fun z : ℝ × ℝ => Q z.1 z.2) (t : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ≤ slabBottom j ∨ slabBottom j + slabHeight j ≤ p.2.2 ∨ 5 / 8 ≤ p.2.1)
    (v : ℝ × ℝ × ℝ) : shift j Q t p = p ∧ fderiv ℝ (shift j Q t) p v = v := by
  have hk := slabHeight_pos j
  have hzero : ∀ q : ℝ × ℝ × ℝ,
      q.2.2 ≤ slabBottom j ∨ slabBottom j + slabHeight j ≤ q.2.2 ∨ 5 / 8 ≤ q.2.1 →
      shift j Q t q = q := by
    rintro q (h | h | h)
    · have hτ : slabTime j q.2.2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le
      simp [shift, hrest _ _ (Or.inl hτ)]
    · have hτ : 1 ≤ slabTime j q.2.2 := (le_div_iff₀ hk).2 (by linarith)
      simp [shift, hrest _ _ (Or.inr hτ)]
    · simp only [shift, leftCut, smoothStep_of_ge (a := (1 / 2 : ℝ)) (by norm_num) h, sub_self,
        zero_smul, add_zero]
  refine ⟨hzero p hp, ?_⟩
  have hs : ContDiff ℝ ∞ (shift j Q t) :=
    (contDiff_shift j hQ).comp ((contDiff_const (c := t)).prodMk contDiff_id)
  rcases hp with h | h | h
  · refine fderiv_eq_id_of_eqOn hs (isOpen_lt continuous_snd.snd continuous_const)
      (fun q hq => hzero q (Or.inl (le_of_lt hq))) (U := {q | q.2.2 < slabBottom j}) ?_ v
    refine mem_closure_of_tendsto (f := fun ε : ℝ => (p.1, p.2.1, p.2.2 - ε))
      (b := nhdsWithin 0 (Ioi 0)) ?_ ?_
    · refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ ?_)
      simp
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [mem_Ioi] at hε
      linarith
  · refine fderiv_eq_id_of_eqOn hs (isOpen_lt continuous_const continuous_snd.snd)
      (fun q hq => hzero q (Or.inr (Or.inl (le_of_lt hq))))
      (U := {q | slabBottom j + slabHeight j < q.2.2}) ?_ v
    refine mem_closure_of_tendsto (f := fun ε : ℝ => (p.1, p.2.1, p.2.2 + ε))
      (b := nhdsWithin 0 (Ioi 0)) ?_ ?_
    · refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ ?_)
      simp
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [mem_Ioi] at hε
      linarith
  · refine fderiv_eq_id_of_eqOn hs (isOpen_lt continuous_const continuous_snd.fst)
      (fun q hq => hzero q (Or.inr (Or.inr (le_of_lt hq))))
      (U := {q | (5 / 8 : ℝ) < q.2.1}) ?_ v
    refine mem_closure_of_tendsto (f := fun ε : ℝ => (p.1, p.2.1 + ε, p.2.2))
      (b := nhdsWithin 0 (Ioi 0)) ?_ ?_
    · refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ ?_)
      simp
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [mem_Ioi] at hε
      linarith

omit hrest in
/-- The displacement carries the piece of the loop with the first profile to the moved piece. -/
theorem shift_strandCurve (hmem : ∀ τ, Q 0 τ ∈ openSquare) (t τ : ℝ) :
    shift j Q t (strandCurve j (Q 0) τ) = strandCurve j (Q t) τ := by
  have hy : (strandCurve j (Q 0) τ).2.1 ≤ 1 / 2 := by
    have := (hmem τ).2.2
    simp only [strandCurve, piece, slab]
    linarith
  have hτ : slabTime j (strandCurve j (Q 0) τ).2.2 = τ := by
    have := (slabHeight_pos j).ne'
    simp [slabTime, strandCurve, piece, slab]
    field_simp
  rw [shift, hτ, leftCut, smoothStep_of_le (by norm_num) hy]
  simp [strandCurve, piece, slab]
  ring

omit hrest in
/-- The displacement keeps the first coordinate direction. -/
theorem fderiv_shift_fst (hQ : ContDiff ℝ ∞ fun z : ℝ × ℝ => Q z.1 z.2) (t : ℝ)
    (p : ℝ × ℝ × ℝ) : fderiv ℝ (shift j Q t) p (1, 0, 0) = (1, 0, 0) := by
  have hs : ContDiff ℝ ∞ (shift j Q t) :=
    (contDiff_shift j hQ).comp ((contDiff_const (c := t)).prodMk contDiff_id)
  refine UnknotLoop.fderiv_eq_of_line (hs.differentiable (by simp) p) ?_
  have e : (fun s : ℝ => shift j Q t (p + s • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))) =
      fun s => shift j Q t p + s • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    funext s
    simp only [shift, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one,
      add_zero]
    abel
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ), (0 : ℝ))).const_add
    (shift j Q t p)

omit hrest in
theorem contDiff_strandCurve (j : Fin 3) {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (strandCurve j P) :=
  (contDiff_slab _ _ _ _).comp (hP.fst.prodMk (hP.snd.prodMk contDiff_id))

omit hrest in
theorem strandCurve_height (j : Fin 3) {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (τ : ℝ) :
    (strandCurve j P τ).2.2 = slabHeight j * τ + slabBottom j ∧
      (deriv (strandCurve j P) τ).2.2 = slabHeight j := by
  refine ⟨rfl, ?_⟩
  have hd := ((hP.fst.differentiable (by simp) τ).hasDerivAt.prodMk
    ((hP.snd.differentiable (by simp) τ).hasDerivAt.prodMk (hasDerivAt_id τ)))
  have h : HasDerivAt (strandCurve j P)
      (pieceLin j (deriv (fun x => (P x).1) τ, deriv (fun x => (P x).2) τ, 1)) τ := by
    rw [← fderiv_piece j]
    exact ((contDiff_slab _ _ _ _).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ hd
  rw [h.deriv]
  simp [pieceLin]

/-! ### One move in one slab -/

omit hrest in
/-- **One move in one slab** deforms the system: the loop takes the moved profile and the ring of
the slab the moved ring. -/
theorem IsStage.exists_step {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {m : ℕ} {γ₀ γ ν : Fin m → ℝ → ℝ × ℝ × ℝ}
    {kind : Fin m → Option (Fin 3)} {P : Fin 3 → ℝ → ℝ × ℝ}
    {R : Fin 3 → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop}
    (h : IsStage γ₀ kind P R γ ν) (j : Fin 3) {g f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {R' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop}
    (hmove : IsMove Q g f (R j) R') (hQ : Q 0 = P j) (col : Fin m → C) :
    ∃ (γ' ν' : Fin m → ℝ → ℝ × ℝ × ℝ)
      (h' : IsStage γ₀ kind (Function.update P j (Q 1)) (Function.update R j R') γ' ν'),
        (Diagram.ofLoops h.system col).IsDeformableTo (Diagram.ofLoops h'.system col) := by
  classical
  have hrest := hmove.strand_rest
  have hsq0 : ∀ τ, Q 0 τ ∈ openSquare := fun τ => hQ ▸ (h.profile j).2.2 τ
  set G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := shift j Q with hG
  have hGs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2 :=
    contDiff_shift j hmove.contDiff_strand
  have hGt : ∀ t, Differentiable ℝ (G t) := fun t =>
    ((hGs.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable (by simp))
  have hQt : ∀ t, ContDiff ℝ ∞ (Q t) := fun t =>
    hmove.contDiff_strand.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  -- the moved points of the loop
  have hloop : ∀ r, kind r = none → ∀ t s,
      (G t (γ r s) = γ r s ∧ (∀ v, fderiv ℝ (G t) (γ r s) v = v) ∧
        ((γ r s).2.1 ≥ 5 / 8 ∨ (γ r s).2.2 ≤ slabBottom j ∨
          slabBottom j + slabHeight j ≤ (γ r s).2.2)) ∨
      ∃ τ ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
        γ r s = strandCurve j (Q 0) τ ∧ G t (γ r s) = strandCurve j (Q t) τ ∧
          fderiv ℝ (G t) (γ r s) (deriv (γ r) s) = a • deriv (strandCurve j (Q t)) τ ∧
            fderiv ℝ (G t) (γ r s) (ν r s) = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
              e • fderiv ℝ (G t) (γ r s) (deriv (γ r) s) := by
    intro r hr t s
    obtain ⟨hp, -⟩ := h.loop r hr s
    rcases hp with ⟨-, ho⟩ | ⟨i, τ, hτ, a, ha, b, hb, e, hp, hv, hn⟩
    · have hcase : (γ r s).2.2 ≤ slabBottom j ∨ slabBottom j + slabHeight j ≤ (γ r s).2.2 ∨
          5 / 8 ≤ (γ r s).2.1 := by
        obtain ⟨hb1, hb2⟩ := slab_bounds j
        rcases ho with ho | ho | ho
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr ho)
      refine Or.inl ⟨(shift_eq_self hrest hmove.contDiff_strand t hcase 0).1,
        fun v => (shift_eq_self hrest hmove.contDiff_strand t hcase v).2, ?_⟩
      rcases hcase with h1 | h1 | h1
      exacts [Or.inr (Or.inl h1), Or.inr (Or.inr h1), Or.inl h1]
    by_cases hij : i = j
    · subst hij
      rw [← hQ] at hp hv
      refine Or.inr ⟨τ, hτ, a, ha, b, hb, e, hp, ?_, ?_, ?_⟩
      · rw [hp]
        exact shift_strandCurve hsq0 t τ
      · rw [hv, hp, map_smul]
        congr 1
        rw [← fderiv_comp_deriv τ (hGt t _)
          ((contDiff_strandCurve i (hQt 0)).differentiable (by simp) τ)]
        exact congrArg (fun F => deriv F τ) (funext fun x => shift_strandCurve hsq0 t x)
      · rw [hn, map_add, map_smul, map_smul, fderiv_shift_fst hmove.contDiff_strand t]
    · have hz := (strandCurve_height i (h.profile i).1 τ).1
      rw [← hp] at hz
      have hk := slabHeight_pos i
      have hcase : (γ r s).2.2 ≤ slabBottom j ∨ slabBottom j + slabHeight j ≤ (γ r s).2.2 := by
        rcases slab_separate hij with h1 | h1
        · exact Or.inl (by rw [hz]; nlinarith [hτ.1, hτ.2])
        · exact Or.inr (by rw [hz]; nlinarith [hτ.1, hτ.2])
      have hfix := shift_eq_self hrest hmove.contDiff_strand t (hcase.imp (fun h => h) Or.inl)
      exact Or.inl ⟨(hfix 0).1, fun v => (hfix v).2, Or.inr hcase⟩
  -- the points of the rings
  have hringpt : ∀ r i, kind r = some i → ∀ s,
      (γ r s).2.1 < 1 / 2 ∧ (γ r s).2.2 ∈ Ioo (slabBottom i) (slabBottom i + slabHeight i) :=
    fun r i hr s => by
      obtain ⟨q, -, -, -, hq, hp, -⟩ := h.ring r i hr s
      rw [hp]
      exact piece_mem hq
  -- the moving curves and framings
  set S : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t p => piece j (g t (unpiece j p)) with hS
  set γt : Fin m → ℝ × ℝ → ℝ × ℝ × ℝ := fun r z =>
    if kind r = none then G z.1 (γ r z.2)
    else if kind r = some j then S z.1 (γ r z.2) else γ r z.2 with hγt
  set νt : Fin m → ℝ × ℝ → ℝ × ℝ × ℝ := fun r z =>
    if kind r = none then fderiv ℝ (G z.1) (γ r z.2) (ν r z.2)
    else if kind r = some j then pieceLin j (f z.1 (unpiece j (γ r z.2))) else ν r z.2 with hνt
  have hγs : ∀ r, ContDiff ℝ ∞ (γt r) := fun r => by
    have h0 := (h.system.strand_contDiff r).comp (contDiff_snd (E := ℝ) (F := ℝ))
    simp only [hγt]
    split_ifs
    · exact hGs.comp (contDiff_fst.prodMk h0)
    · exact (contDiff_slab _ _ _ _).comp
        (hmove.contDiff_ring.comp (contDiff_fst.prodMk ((contDiff_slab _ _ _ _).comp h0)))
    · exact h0
  have hνs : ∀ r, ContDiff ℝ ∞ (νt r) := fun r => by
    have h0 := (h.system.strand_contDiff r).comp (contDiff_snd (E := ℝ) (F := ℝ))
    have h1 := (h.system.framing_contDiff r).comp (contDiff_snd (E := ℝ) (F := ℝ))
    simp only [hνt]
    split_ifs
    · have e : (fun z : ℝ × ℝ => fderiv ℝ (G z.1) (γ r z.2) (ν r z.2)) = fun z =>
          fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ => G w.1 w.2) (z.1, γ r z.2) ((0 : ℝ), ν r z.2) := by
        funext z
        exact congrArg (fun L => L (ν r z.2))
          ((hGs.differentiable (by simp) _).hasFDerivAt.comp (γ r z.2)
            (hasFDerivAt_prodMk_right z.1 (γ r z.2))).fderiv
      rw [e]
      exact ((hGs.fderiv_right (m := ∞) (by simp)).comp (contDiff_fst.prodMk h0)).clm_apply
        (contDiff_const.prodMk h1)
    · have h2 := hmove.contDiff_field.comp
        (contDiff_fst.prodMk ((contDiff_slab 2 0 _ _).comp h0) :
          ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1, unpiece j (γ r z.2)))
      simp only [Function.comp_def] at h2
      exact h2.fst.prodMk ((contDiff_const.mul h2.snd.fst).prodMk
        (contDiff_const.mul h2.snd.snd))
    · exact h1
  have hstrand : ∀ t r, kind r = none → ∀ s,
      deriv (fun s => γt r (t, s)) s = fderiv ℝ (G t) (γ r s) (deriv (γ r) s) :=
    fun t r hr s => by
      simp only [hγt, hr, if_true]
      exact fderiv_comp_deriv s (hGt t _) ((h.system.strand_contDiff r).differentiable (by simp) s)
  have hringd : ∀ t r, kind r = some j → ∀ s, ∃ q u w, R j q u w ∧ q ∈ openCube ∧
      γ r s = piece j q ∧ γt r (t, s) = piece j (g t q) ∧
      νt r (t, s) = pieceLin j (f t q) ∧ ∃ a > (0 : ℝ),
        deriv (fun s => γt r (t, s)) s = a • pieceLin j (fderiv ℝ (g t) q u) := by
    intro t r hr s
    obtain ⟨q, u, w, hR, hq, hp, a, ha, b, hb, e, hv, hn⟩ := h.ring r j hr s
    refine ⟨q, u, w, hR, hq, hp, ?_, ?_, a, ha, ?_⟩
    · simp [hγt, hr, hS, hp, unpiece_piece]
    · simp [hνt, hr, hp, unpiece_piece]
    · simp only [hγt, hr, reduceCtorEq, if_false, if_true]
      have hg : Differentiable ℝ (g t) :=
        (hmove.contDiff_ring.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable
          (by simp)
      have hd : HasDerivAt (γ r) (deriv (γ r) s) s :=
        ((h.system.strand_contDiff r).differentiable (by simp) s).hasDerivAt
      have h1 : HasDerivAt (fun x => unpiece j (γ r x)) (a • u) s := by
        have := (((contDiff_slab 2 0 (slabHeight j)⁻¹ (-(slabBottom j / slabHeight j))
          ).differentiable (by simp)) (γ r s)).hasFDerivAt.comp_hasDerivAt s hd
        rwa [hv, map_smul, show fderiv ℝ (slab 2 0 (slabHeight j)⁻¹
          (-(slabBottom j / slabHeight j))) (γ r s) (pieceLin j u) = u from
          fderiv_unpiece_pieceLin j _ u] at this
      have h2 : HasDerivAt (fun x => g t (unpiece j (γ r x))) (a • fderiv ℝ (g t) q u) s := by
        have := (hg (unpiece j (γ r s))).hasFDerivAt.comp_hasDerivAt s h1
        rwa [map_smul, hp, unpiece_piece] at this
      have h3 := ((differentiable_slab (1 / 2) 0 (slabHeight j) (slabBottom j))
        (g t (unpiece j (γ r s)))).hasFDerivAt.comp_hasDerivAt s h2
      refine h3.deriv.trans ?_
      rw [map_smul]
      exact congrArg (a • ·) (fderiv_piece j _ _)
  -- the systems
  have hsys : ∀ t ∈ Icc (0 : ℝ) 1,
      IsLoopSystem (fun r s => γt r (t, s)) fun r s => νt r (t, s) := by
    intro t ht
    refine ⟨fun r => (hγs r).comp (contDiff_const.prodMk contDiff_id),
      fun r => (hνs r).comp (contDiff_const.prodMk contDiff_id),
      fun r => ⟨fun s => ?_, fun s => ?_⟩, fun r s hs => ?_, fun r r' s hs s' hs' e => ?_,
      fun r s hs => ?_⟩
    · simp only [hγt, (h.system.periodic r).1 s]
    · simp only [hνt, (h.system.periodic r).1 s, (h.system.periodic r).2 s]
    · rcases hk : kind r with _ | i
      · rw [hstrand t r hk]
        simp only [hνt, hk, if_true]
        rcases hloop r hk t s with ⟨-, hid, -⟩ | ⟨τ, -, a, ha, b, hb, e, -, -, h3, h4⟩
        · rw [hid, hid]
          exact h.system.independent r s hs
        · rw [h4, h3, LinearIndependent.pair_iff]
          intro x y hxy
          have hz := (strandCurve_height j (hQt t) τ).2
          have hk0 := (slabHeight_pos j).ne'
          have e3 := congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) hxy
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hz, Prod.snd_zero, mul_zero,
            zero_add] at e3
          have hx : x + y * e = 0 :=
            (mul_eq_zero.1 (show (x + y * e) * (a * slabHeight j) = 0 by linarith)).resolve_right
              (mul_ne_zero ha.ne' hk0)
          have e1 := congrArg (fun w : ℝ × ℝ × ℝ => w.1) hxy
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at e1
          have hy : y = 0 := (mul_eq_zero.1 (show y * b = 0 by
            linear_combination e1 - (a * (deriv (strandCurve j (Q t)) τ).1) * hx)).resolve_right
              hb.ne'
          exact ⟨by rw [hy] at hx; linarith, hy⟩
      · by_cases hij : i = j
        · subst hij
          obtain ⟨q, u, w, hR, -, -, -, h2, a, ha, h3⟩ := hringd t r hk s
          rw [h3, h2]
          exact linearIndependent_pieceLin ha.ne' (hmove.independent t ht q u w hR)
        · simp only [hγt, hνt, hk, reduceCtorEq, if_false, Option.some.injEq, if_neg hij]
          exact h.system.independent r s hs
    · -- no double point
      have hLL : ∀ r r' s s', kind r = none → kind r' = none →
          G t (γ r s) = G t (γ r' s') → γ r s = γ r' s' := by
        intro r r' s s' hr hr' e
        have key : ∀ r r' s s', kind r = none → kind r' = none →
            G t (γ r s) = G t (γ r' s') → G t (γ r s) = γ r s →
            ((γ r s).2.1 ≥ 5 / 8 ∨ (γ r s).2.2 ≤ slabBottom j ∨
              slabBottom j + slabHeight j ≤ (γ r s).2.2) →
            ∀ τ ∈ Icc (0 : ℝ) 1, γ r' s' = strandCurve j (Q 0) τ →
              G t (γ r' s') = strandCurve j (Q t) τ → γ r s = γ r' s' := by
          intro r r' s s' _ _ e e1 hc τ hτ e2 e3
          have hp : γ r s = strandCurve j (Q t) τ := e1.symm.trans (e.trans e3)
          rw [hp] at hc ⊢
          have hk := slabHeight_pos j
          have hy := (hmove.strand_mem t ht τ).2.2
          have hrest' : τ ≤ 0 ∨ 1 ≤ τ := by
            simp only [strandCurve, piece, slab] at hc
            rcases hc with h1 | h1 | h1
            · linarith
            · exact Or.inl (by nlinarith)
            · exact Or.inr (by nlinarith)
          rw [e2]
          simp only [strandCurve, hrest t τ hrest', hrest 0 τ hrest']
        rcases hloop r hr t s with ⟨h1, -, hc⟩ | ⟨τ, hτ, a, -, b, -, e0, h1, h2, -⟩ <;>
          rcases hloop r' hr' t s' with ⟨h1', -, hc'⟩ | ⟨τ', hτ', a', -, b', -, e0', h1', h2', -⟩
        · rw [h1, h1'] at e
          exact e
        · exact key r r' s s' hr hr' e h1 hc τ' hτ' h1' h2'
        · exact (key r' r s' s hr' hr e.symm h1' hc' τ hτ h1 h2).symm
        · rw [h2, h2'] at e
          have e3 := congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) e
          rw [(strandCurve_height j (hQt t) τ).1, (strandCurve_height j (hQt t) τ').1] at e3
          have hk := slabHeight_pos j
          rw [h1, h1', mul_left_cancel₀ hk.ne' (by linarith : slabHeight j * τ = slabHeight j * τ')]
      have hLR : ∀ r r' s, ∀ s' ∈ Icc (0 : ℝ) 1, ∀ i, kind r = none → kind r' = some i →
          s ∈ Icc (0 : ℝ) 1 → G t (γ r s) ≠ γt r' (t, s') := by
        intro r r' s s' hs' i hr hr' hs e
        obtain ⟨hy0, hz0⟩ := hringpt r' i hr' s'
        by_cases hij : i = j
        · subst hij
          obtain ⟨q, u, w, hR, -, -, h1, -⟩ := hringd t r' hr' s'
          rw [h1] at e
          have hgq := hmove.ring_mem t ht q u w hR
          rcases hloop r hr t s with ⟨h2, -, hc⟩ | ⟨τ, -, a, -, b, -, e0, -, h2, -⟩
          · rw [h2] at e
            obtain ⟨hy, hz1, hz2⟩ := piece_mem (j := i) hgq
            rw [← e] at hy hz1 hz2
            rcases hc with hc | hc | hc <;> linarith
          · rw [h2] at e
            have e1 := congrArg (unpiece i) e
            rw [strandCurve, unpiece_piece, unpiece_piece] at e1
            exact hmove.ring_off_strand t ht q u w hR (by rw [← e1])
        · have e' : G t (γ r s) = γ r' s' := by
            simpa [hγt, hr', hij] using e
          rcases hloop r hr t s with ⟨h2, -⟩ | ⟨τ, hτ, a, -, b, -, e0, -, h2, -⟩
          · rw [h2] at e'
            have := (h.system.injective r r' s hs s' hs' e').1
            rw [this, hr'] at hr
            exact Option.some_ne_none i hr
          · have hz := (strandCurve_height j (hQt t) τ).1
            rw [← h2, e'] at hz
            have hk := slabHeight_pos j
            rcases slab_separate hij with h3 | h3 <;> nlinarith [hτ.1, hτ.2, hz0.1, hz0.2]
      rcases hk : kind r with _ | i <;> rcases hk' : kind r' with _ | i'
      · simp only [hγt, hk, hk', if_true] at e
        exact h.system.injective r r' s hs s' hs' (hLL r r' s s' hk hk' e)
      · refine absurd ?_ (hLR r r' s s' hs' i' hk hk' hs)
        simpa only [hγt, hk, if_true] using e
      · refine absurd ?_ (hLR r' r s' s hs i hk' hk hs')
        simpa only [hγt, hk', if_true] using e.symm
      · -- two points of rings
        have hz : ∀ r i s, kind r = some i →
            (γt r (t, s)).2.2 ∈ Ioo (slabBottom i) (slabBottom i + slabHeight i) := by
          intro r i s hr
          by_cases hij : i = j
          · subst hij
            obtain ⟨q, u, w, hR, -, -, h1, -⟩ := hringd t r hr s
            rw [h1]
            exact (piece_mem (hmove.ring_mem t ht q u w hR)).2
          · simpa [hγt, hr, hij] using (hringpt r i hr s).2
        obtain rfl : i = i' := by
          by_contra hne
          have h1 := hz r i s hk
          have h2 := hz r' i' s' hk'
          rw [e] at h1
          rcases slab_separate hne with h3 | h3 <;> linarith [h1.1, h1.2, h2.1, h2.2]
        by_cases hij : i = j
        · subst hij
          obtain ⟨q, u, w, hR, -, hp, h1, -⟩ := hringd t r hk s
          obtain ⟨q', u', w', hR', -, hp', h1', -⟩ := hringd t r' hk' s'
          rw [h1, h1'] at e
          have hqq := hmove.ring_injective t ht q u w q' u' w' hR hR' (piece_injective i e)
          exact h.system.injective r r' s hs s' hs' (by rw [hp, hp', hqq])
        · exact h.system.injective r r' s hs s' hs' (by simpa [hγt, hk, hk', hij] using e)
    · rcases hk : kind r with _ | i
      · simp only [hγt, hk, if_true]
        rcases hloop r hk t s with ⟨h1, -⟩ | ⟨τ, hτ, a, -, b, -, e0, -, h2, -⟩
        · rw [h1]
          exact h.system.mem_openCube r s hs
        · rw [h2]
          obtain ⟨hx, hy⟩ := hmove.strand_mem t ht τ
          obtain ⟨hb1, hb2⟩ := slab_bounds j
          have hk0 := slabHeight_pos j
          simp only [strandCurve, piece, slab, openCube, openSquare, mem_ofPred_eq, mem_prod,
            mem_Ioo] at hx hy ⊢
          refine ⟨⟨⟨hx.1, hx.2⟩, by linarith, by linarith⟩, ?_, ?_⟩ <;> nlinarith [hτ.1, hτ.2]
      · by_cases hij : i = j
        · subst hij
          obtain ⟨q, u, w, hR, -, -, h1, -⟩ := hringd t r hk s
          show γt r (t, s) ∈ openCube
          rw [h1]
          exact piece_mem_openCube (hmove.ring_mem t ht q u w hR)
        · simpa [hγt, hk, hij] using h.system.mem_openCube r s hs
  -- the stage at the end
  have h' : IsStage γ₀ kind (Function.update P j (Q 1)) (Function.update R j R')
      (fun r s => γt r (1, s)) fun r s => νt r (1, s) := by
    refine ⟨hsys 1 (right_mem_Icc.2 zero_le_one), fun i => ?_, fun r hr s => ?_,
      fun r i hr s => ?_⟩
    · by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        exact ⟨hQt 1, hrest 1, hmove.strand_mem 1 (right_mem_Icc.2 zero_le_one)⟩
      · rw [Function.update_of_ne hij]
        exact h.profile i
    · obtain ⟨hp, hz, ho, hid⟩ := h.loop r hr s
      have hγ1 : γt r (1, s) = G 1 (γ r s) := by simp [hγt, hr]
      have hν1 : νt r (1, s) = fderiv ℝ (G 1) (γ r s) (ν r s) := by simp [hνt, hr]
      rw [hstrand 1 r hr, hγ1, hν1]
      have hz1 : (G 1 (γ r s)).2.2 = (γ₀ r s).2.2 := (shift_height j Q 1 _).trans hz
      rcases hloop r hr 1 s with ⟨h1, h2, -⟩ | ⟨τ, hτ, a, ha, b, hb, e, h0, h1, h2, h3⟩
      · rw [h1, h2, h2]
        refine ⟨?_, hz, ho, hid⟩
        rcases hp with hp | ⟨i, τ, hτ, a, ha, b, hb, e, hp, hv, hn⟩
        · exact Or.inl hp
        by_cases hij : i = j
        · subst hij
          -- the point is fixed, so it is a point of the moved piece
          rw [← hQ] at hp hv
          refine Or.inr ⟨i, τ, hτ, a, ha, b, hb, e, ?_, ?_, hn⟩
          · rw [Function.update_self, ← h1, hp, hG, shift_strandCurve hsq0]
          · rw [Function.update_self, ← h2 (deriv (γ r) s), hv, map_smul, hp]
            congr 1
            rw [← fderiv_comp_deriv τ (hGt 1 _)
              ((contDiff_strandCurve i (hQt 0)).differentiable (by simp) τ)]
            exact congrArg (fun F => deriv F τ) (funext fun x => shift_strandCurve hsq0 1 x)
        · exact Or.inr ⟨i, τ, hτ, a, ha, b, hb, e, by rw [Function.update_of_ne hij]; exact hp,
            by rw [Function.update_of_ne hij]; exact hv, hn⟩
      · refine ⟨Or.inr ⟨j, τ, hτ, a, ha, b, hb, e, by rw [Function.update_self]; exact h1,
          by rw [Function.update_self]; exact h2, h3⟩, hz1, ?_, ?_⟩
        · have hy0 : (γ r s).2.1 < 1 / 2 := by
            rw [h0]
            have := (hsq0 τ).2.2
            simp only [strandCurve, piece, slab]
            linarith
          have hy1 : (G 1 (γ r s)).2.1 < 1 / 2 := by
            rw [h1]
            have := (hmove.strand_mem 1 (right_mem_Icc.2 zero_le_one) τ).2.2
            simp only [strandCurve, piece, slab]
            linarith
          rw [← ho]
          simp only [IsOuter, hG, shift_height]
          constructor <;> rintro (h' | h' | h')
          all_goals first | exact Or.inl h' | exact Or.inr (Or.inl h') | (exfalso; linarith)
        · intro ho'
          have heq := hid ho'
          have ho1 : IsOuter (γ r s) := ho.2 ho'
          have hy0 : (γ r s).2.1 < 1 / 2 := by
            rw [h0]
            have := (hsq0 τ).2.2
            simp only [strandCurve, piece, slab]
            linarith
          have hk := slabHeight_pos j
          obtain ⟨hb1, hb2⟩ := slab_bounds j
          have hτ' : τ ≤ 0 ∨ 1 ≤ τ := by
            have hzz := (strandCurve_height j (hQt 0) τ).1
            rw [← h0] at hzz
            rcases ho1 with h' | h' | h'
            · exact Or.inl (by nlinarith)
            · exact Or.inr (by nlinarith)
            · linarith
          rw [← heq, h1, h0]
          simp only [strandCurve, hrest 1 τ hτ', hrest 0 τ hτ']
    · by_cases hij : i = j
      · subst hij
        obtain ⟨q, u, w, hR, -, -, h1, h2, a, ha, h3⟩ := hringd 1 r hr s
        rw [Function.update_self]
        refine ⟨g 1 q, fderiv ℝ (g 1) q u, f 1 q, hmove.arrive q u w hR,
          hmove.ring_mem 1 (right_mem_Icc.2 zero_le_one) q u w hR, h1, a, ha, 1, one_pos, 0, h3,
          ?_⟩
        rw [h2, one_smul, zero_smul, add_zero]
      · rw [Function.update_of_ne hij]
        simpa [hγt, hνt, hr, hij] using h.ring r i hr s
  refine ⟨_, _, h', (Diagram.isDeformableTo_of_figure_eq ?_).trans
    (Diagram.isDeformableTo_ofLoops hγs hνs hsys col)⟩
  -- at the time zero only the framing of the ring of the slab changes
  rw [Diagram.figure_ofLoops, Diagram.figure_ofLoops]
  refine Prod.ext (iUnion_congr fun r => ?_) rfl
  have hG0 : G 0 = fun p => p := by
    funext p
    simp [hG, shift]
  rcases hk : kind r with _ | i
  · simp [hγt, hνt, hk, hG0]
  · by_cases hij : i = j
    · subst hij
      have hg0 : ∀ p, piece i (g 0 (unpiece i p)) = p := fun p => by
        rw [hmove.ring_zero]
        have := (slabHeight_pos i).ne'
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [unpiece, piece, slab]
        field_simp
        ring
      simp only [hγt, hνt, hk, reduceCtorEq, if_false, if_true, hS, hg0]
      refine congrArg Prod.fst (curveFigure_congr_framing fun s hs => ?_)
      obtain ⟨q, u, w, hR, -, hp, a, ha, b, hb, e, hv, hn⟩ := h.ring r i hk s
      obtain ⟨b', hb', e', hw⟩ := hmove.field_zero q u w hR
      refine ⟨b * b', mul_pos hb hb', b * e' / a + e, ?_⟩
      rw [hn, hw, hp, unpiece_piece, hv]
      simp only [pieceLin, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
    · simp [hγt, hνt, hk, hij]

end RibbonDiagramB.HopfRing

end

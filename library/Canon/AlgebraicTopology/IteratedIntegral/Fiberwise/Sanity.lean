import Canon.AlgebraicTopology.IteratedIntegral.Fiberwise
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Category.CompHaus.Basic

open CategoryTheory IteratedIntegral

local notation "I" => unitInterval

namespace FiberwiseSanity

/-- The point `b : I` as the fiberwise space `{b} → I`. -/
def ptAt (b : I) : Over (TopCat.of I) := Over.mk (TopCat.ofHom (ContinuousMap.const PUnit.{1} b))

/-- `I` as a fiberwise space over itself. -/
def wholeI : Over (TopCat.of I) := Over.mk (𝟙 (TopCat.of I))

/-- The identity path of `I` as a `0`-chain of paths. -/
def idChain : C(PUnit.{1}, C(I, I)) := ContinuousMap.const _ (ContinuousMap.id I)

/-- The identity path of `I` as a `0`-chain of `PB`, `b₀ = 0`. -/
def idChainFrom : C(PUnit.{1}, PathsFrom (0 : I)) := ContinuousMap.const _ ⟨ContinuousMap.id I, rfl⟩

/-- The point fiberwise space over a point. -/
def pt : Over (TopCat.of PUnit.{1}) := Over.mk (TopCat.ofHom (ContinuousMap.const PUnit.{1} .unit))

/-- The empty fiberwise space over a point. -/
abbrev em : Over (TopCat.of PUnit.{1}) := emptySpace PUnit.{1}

/-- The matrix with `pt` at `(0, 1)`. -/
def E01 : Fin 2 → Fin 2 → Over (TopCat.of PUnit.{1}) := ![![em, pt], ![em, em]]

/-- The matrix with `pt` at `(1, 0)`. -/
def E10 : Fin 2 → Fin 2 → Over (TopCat.of PUnit.{1}) := ![![em, em], ![pt, em]]

/-- The matrix with `pt` at `(0, 0)` only. -/
def E00 : Fin 2 → Fin 2 → Over (TopCat.of PUnit.{1}) := ![![pt, em], ![em, em]]

/-- The constant path at the point. -/
def constFrom : PathsFrom PUnit.unit.{1} := ⟨ContinuousMap.const _ .unit, rfl⟩

/-- One locus and no trajectories over a point. -/
def noTraj : Fin 1 → Fin 1 → Over (TopCat.of PUnit.{1}) := fun _ _ => em

/-- For the empty word (`k = 0`), `∫_σ` is `C` itself: its map to `C` is bijective. -/
theorem iteratedIntegral_zero_bijective {C : Type} [TopologicalSpace C] (σ : C(C, C(I, I))) :
    Function.Bijective fun x : (iteratedIntegral σ (Fin.elim0 : Fin 0 → Over (TopCat.of I))).left =>
      ((x : ChenPullback σ fun a : (∀ i : Fin 0, (Fin.elim0 i : Over (TopCat.of I)).left) =>
        fun i => (Fin.elim0 i : Over (TopCat.of I)).hom (a i)).1.1.1 : C) := by
  refine ⟨?_, fun c => ⟨(⟨((c, ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩), fun i => i.elim0),
    funext fun i => i.elim0⟩ :
      ChenPullback σ fun a : (∀ i : Fin 0, (Fin.elim0 i : Over (TopCat.of I)).left) =>
        fun i => (Fin.elim0 i : Over (TopCat.of I)).hom (a i)), rfl⟩⟩
  rintro ⟨⟨⟨c, t⟩, a⟩, -⟩ ⟨⟨⟨c', t'⟩, a'⟩, -⟩ (h : c = c')
  subst h
  have ht : t = t' := Subtype.ext (funext fun i => i.elim0)
  have ha : a = a' := funext fun i => i.elim0
  subst ht ha
  rfl

/-- Along the identity path of `I`, the last factor sits over `γ(1) = 1`: `∫ {1}` is nonempty and
`∫ {0}` is empty. -/
theorem iteratedIntegral_last_at_one :
    Nonempty (iteratedIntegral idChain fun _ : Fin 1 => ptAt 1).left ∧
      IsEmpty (iteratedIntegral idChain fun _ : Fin 1 => ptAt 0).left := by
  refine ⟨⟨(⟨((PUnit.unit, ⟨fun _ => 1, monotone_const, fun _ _ => rfl⟩), fun _ => PUnit.unit),
    rfl⟩ : ChenPullback idChain fun a : (∀ _ : Fin 1, (ptAt 1).left) =>
      fun i => (ptAt 1).hom (a i))⟩, ⟨fun y => ?_⟩⟩
  obtain ⟨⟨⟨_, t⟩, a⟩, h⟩ := (y : ChenPullback idChain fun a : (∀ _ : Fin 1, (ptAt 0).left) =>
      fun i => (ptAt 0).hom (a i))
  have h1 : t.1 0 = 1 := t.2.2 0 rfl
  have h2 : (0 : I) = t.1 0 := congrFun h 0
  exact zero_ne_one (h2.trans h1)

/-- Two factors along the identity path: `∫ {0}{1}` is nonempty (times `s₁ = 0 ≤ 1`). -/
theorem iteratedIntegral_two_nonempty :
    Nonempty (iteratedIntegral idChain fun i => ptAt (![0, 1] i)).left :=
  ⟨(⟨((PUnit.unit, ⟨![0, 1], Fin.monotone_iff_le_succ.2 fun i => by
      fin_cases i; exact unitInterval.nonneg', fun i hi => by
        fin_cases i <;> first | rfl | simp at hi⟩), fun _ => PUnit.unit), rfl⟩ :
    ChenPullback idChain fun a : (∀ i, (ptAt (![0, 1] i)).left) =>
      fun i => (ptAt (![0, 1] i)).hom (a i))⟩

/-- Reversal moves the free endpoint to the start: `ι(id)(0) = 1`. -/
theorem reversal_apply_zero : (reversal (0 : I) ⟨ContinuousMap.id I, rfl⟩).1 0 = 1 :=
  unitInterval.symm_zero

/-- The reversal `ι : PB → P'B` is injective. -/
theorem reversal_injective {B : Type} [TopologicalSpace B] (c : B) :
    Function.Injective (reversal c) := by
  intro γ γ' h
  refine Subtype.ext (ContinuousMap.ext fun t => ?_)
  have h' : γ.1 (unitInterval.symm (unitInterval.symm t)) =
      γ'.1 (unitInterval.symm (unitInterval.symm t)) :=
    congrArg (fun δ : PathsTo c => δ.1 (unitInterval.symm t)) h
  rwa [unitInterval.symm_symm] at h'

/-- `E01 × E10` has a point at `(0, 0)` and none at `(1, 1)` or `(0, 1)`. -/
theorem matrixProd_E01_E10 :
    Nonempty (MatrixProd (n := fun _ => Fin 2) ![E01, E10] 0 0) ∧
      IsEmpty (MatrixProd (n := fun _ => Fin 2) ![E01, E10] 1 1) ∧
        IsEmpty (MatrixProd (n := fun _ => Fin 2) ![E01, E10] 0 1) := by
  refine ⟨⟨⟨⟨![0, 1, 0], rfl, rfl⟩, fun l => Fin.cases
      (motive := fun l => (![E01, E10] l (![0, 1, 0] l.castSucc) (![0, 1, 0] l.succ)).left)
      PUnit.unit (fun l => Fin.cases (motive := fun l =>
        (![E01, E10] l.succ (![0, 1, 0] l.succ.castSucc) (![0, 1, 0] l.succ.succ)).left)
        PUnit.unit (fun l => l.elim0) l) l⟩⟩,
    ⟨fun ⟨⟨c, h0, _⟩, f⟩ => ?_⟩, ⟨fun ⟨⟨c, _, h2⟩, f⟩ => ?_⟩⟩
  · have e : (E01 (c 0) (c 1)).left := f 0
    rw [h0] at e
    generalize c 1 = m at e
    fin_cases m <;> exact PEmpty.elim e
  · have e : (E10 (c 1) (c 2)).left := f 1
    have h2' : c 2 = 1 := h2
    rw [h2'] at e
    generalize c 1 = m at e
    fin_cases m <;> exact PEmpty.elim e

/-- `E01 × E01 = 0`: every entry of the product is empty. -/
theorem matrixProd_E01_sq (i j : Fin 2) :
    IsEmpty (MatrixProd (n := fun _ => Fin 2) ![E01, E01] i j) := by
  refine ⟨fun ⟨⟨c, _, _⟩, f⟩ => ?_⟩
  have e0 : (E01 (c 0) (c 1)).left := f 0
  have e1 : (E01 (c 1) (c 2)).left := f 1
  generalize c 0 = a at e0
  generalize c 2 = d at e1
  generalize c 1 = b at e0 e1
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    first | exact PEmpty.elim e0 | exact PEmpty.elim e1

section Loci

variable {B : Type} [TopologicalSpace B] {N : ℕ} (D : CompactifiedLoci B N)

/-- `Ω` has empty diagonal. -/
theorem trajMatrix_diag_isEmpty (i : Fin (N + 2)) : IsEmpty (D.trajMatrix i i).1.left := by
  unfold CompactifiedLoci.trajMatrix offDiag
  rw [if_pos rfl]
  exact ⟨fun e => PEmpty.elim e⟩

/-- `X` and `Y` carry `-ℓ∞` at opposite ends: `X₀ = -ℓ∞`, `X_{N+1} = +Ā∞`, `Y₀ = +D̄∞`,
`Y_{N+1} = -ℓ∞`. -/
theorem ascRow_descRow_ends :
    D.ascRow 0 = (D.ellInf, -1) ∧ D.ascRow (Fin.last N).succ = (D.ascInf, 1) ∧
      D.descRow 0 = (D.descInf, 1) ∧ D.descRow (Fin.last N).succ = (D.ellInf, -1) := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · rw [CompactifiedLoci.ascRow, Fin.cons_succ, Fin.snoc_last]
  · rw [CompactifiedLoci.descRow, Fin.cons_succ, Fin.snoc_last]

/-- The interior entries: `X_{i} = Ā_{pᵢ}(ξ)`, `Y_{i} = D̄_{pᵢ}(ξ)`, `p_i = locus i`, sign `+1`. -/
theorem ascRow_descRow_interior (i : Fin N) :
    D.ascRow i.castSucc.succ = (D.asc i, 1) ∧ D.descRow i.castSucc.succ = (D.desc i, 1) ∧
      D.locusAt i.castSucc.succ = D.locus i := by
  refine ⟨?_, ?_, ?_⟩
  · rw [CompactifiedLoci.ascRow, Fin.cons_succ, Fin.snoc_castSucc]
  · rw [CompactifiedLoci.descRow, Fin.cons_succ, Fin.snoc_castSucc]
  · rw [CompactifiedLoci.locusAt, Fin.cons_succ, Fin.snoc_castSucc]

/-- The `k = 0` summand of `D⁰_{p_{N+1}}` (the word `e_{ℓ∞} Yᵀ`) carries the sign `-1` of `-ℓ∞`. -/
theorem descZero_sign_ellInf {C : Type} [TopologicalSpace C] {c : B} (σ : C(C, PathsFrom c))
    (x : DescZero D σ (Fin.last N).succ) (hx : x.1 = 0) : WordSeries.sign _ _ _ x = -1 := by
  obtain ⟨k, ⟨⟨y, c', l, ms, r⟩, h⟩⟩ := x
  subst hx
  have hc : c' 0 = (Fin.last N).succ := by
    by_contra hne
    have e : (basisRow D.locusAt (Fin.last N).succ (c' 0)).1.left := l
    rw [basisRow, if_neg hne] at e
    exact PEmpty.elim e
  have hc' : c' (Fin.last 0) = (Fin.last N).succ := hc
  simp only [WordSeries.sign, basisRow, Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_mul,
    hc', (ascRow_descRow_ends D).2.2.2]

/-- `e_p` is pinned at `F_c`: if the locus `p` lies over a point `b ≠ c` only, then `D⁰_p` has no
`k = 0` term. -/
theorem descZero_ne_zero_of_ne {C : Type} [TopologicalSpace C] {b c : B} (hbc : b ≠ c)
    (σ : C(C, PathsFrom c)) (p : Fin (N + 2)) (hp : ∀ a, (D.locusAt p).hom a = b)
    (x : DescZero D σ p) : x.1 ≠ 0 := by
  obtain ⟨k, ⟨⟨⟨y, s⟩, c', l, ms, r⟩, h⟩⟩ := x
  rintro (rfl : k = 0)
  have hc : c' 0 = p := by
    by_contra hne
    have e : (basisRow D.locusAt p (c' 0)).1.left := l
    rw [basisRow, if_neg hne] at e
    exact PEmpty.elim e
  have h0 : (basisRow D.locusAt p (c' 0)).1.hom l = (σ y).1 0 := congrFun h 0
  have key : ∀ E : Over (TopCat.of B) × ℤˣ, E = (D.locusAt p, 1) → ∀ e : E.1.left,
      E.1.hom e ≠ c := by
    rintro E rfl e he
    exact hbc ((hp e).symm.trans he)
  exact key _ (by rw [hc, basisRow, if_pos rfl]) l (h0.trans (σ y).2)

/-- `p₀ = p_{N+1} = ℓ∞`: the rows `0` and `N + 1` of `Ω` agree off the corners, and so do its
columns `0` and `N + 1`; the corners are `Ω_{0,N+1} = Ω_{N+1,0} = M̄'_{ℓ∞ℓ∞}`. -/
theorem trajMatrix_ellInf_rows_cols (i : Fin N) :
    D.trajMatrix 0 i.castSucc.succ = D.trajMatrix (Fin.last N).succ i.castSucc.succ ∧
      D.trajMatrix i.castSucc.succ 0 = D.trajMatrix i.castSucc.succ (Fin.last N).succ ∧
        D.trajMatrix 0 (Fin.last N).succ = (D.traj none none, 1) ∧
          D.trajMatrix (Fin.last N).succ 0 = (D.traj none none, 1) := by
  have h0 : ∀ j : Fin (N + 1), (0 : Fin (N + 2)) ≠ j.succ := fun j h => Fin.succ_ne_zero j h.symm
  have hl : i.castSucc.succ ≠ (Fin.last N).succ := fun h =>
    (Fin.castSucc_lt_last i).ne (Fin.succ_injective _ h)
  simp only [CompactifiedLoci.trajMatrix, offDiag, CompactifiedLoci.locusIndex, Fin.cons_zero,
    Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, if_neg (h0 _), if_neg (h0 _).symm,
    if_neg hl, if_neg hl.symm, and_self]

end Loci

/-- Test data over `I`, `N = 1`: `ℓ∞ = I`, `p₁ = {0}`, `Ā_{p₁} = D̄_{p₁} = Ā∞ = D̄∞ = {1}`,
`M̄'_{pq} = ∅` for all loci `p, q ∈ {ℓ∞, p₁}`. -/
def exLoci : CompactifiedLoci I 1 where
  ellInf := wholeI
  locus _ := ptAt 0
  asc _ := ptAt 1
  desc _ := ptAt 1
  ascInf := ptAt 1
  descInf := ptAt 1
  traj _ _ := emptySpace I
  compact_asc_desc _ := ⟨inferInstanceAs (CompactSpace PUnit), inferInstanceAs (CompactSpace PUnit)⟩
  compact_inf := ⟨inferInstanceAs (CompactSpace PUnit), inferInstanceAs (CompactSpace PUnit)⟩
  compact_traj _ _ := inferInstanceAs (CompactSpace PEmpty)

/-- `D⁰_{ℓ∞}` along the identity path is nonempty (its `k = 0` term `∫_σ e_{ℓ∞} Yᵀ`: `e_{ℓ∞} = I`
over `γ(0) = 0`, `Y₀ = {1}` over `γ(1) = 1`). -/
theorem descZero_nonempty : Nonempty (DescZero exLoci idChainFrom 0) :=
  ⟨⟨0, ⟨((PUnit.unit, ⟨Fin.elim0, fun i => i.elim0⟩),
    ⟨fun _ => 0, (0 : I), fun l => l.elim0, PUnit.unit⟩), funext fun i => by fin_cases i <;> rfl⟩⟩⟩

/-- `A⁰_{p₁}` along the identity path from `0` is nonempty: over the reversed path `γ'` the row
`X₁ = Ā_{p₁} = {1}` sits over `γ'(0) = γ(1) = 1` and the column `e_{p₁}ᵀ = {0}` over
`γ'(1) = γ(0) = 0`. -/
theorem ascZero_nonempty : Nonempty (AscZero exLoci idChainFrom 1) :=
  ⟨⟨0, ⟨((PUnit.unit, ⟨Fin.elim0, fun i => i.elim0⟩),
    ⟨fun _ => 1, PUnit.unit, fun l => l.elim0, PUnit.unit⟩), funext fun i => by
      fin_cases i
      · exact unitInterval.symm_zero.symm
      · exact unitInterval.symm_one.symm⟩⟩⟩

/-- Over a point with `M'_{01} = pt`, there is a Z-path from `p₀` to `p₁` (the `k = 1` term). -/
theorem zPathSet_zero_one_nonempty : Nonempty (ZPathSet constFrom (fun _ => pt) E01 0 1) :=
  ⟨⟨1, ⟨((PUnit.unit, ⟨fun _ => 1, monotone_const⟩),
    ⟨![0, 1], PUnit.unit, fun l => Fin.cases (motive := fun l : Fin 1 =>
      (offDiag E01 (![0, 1] l.castSucc) (![0, 1] l.succ)).1.left) PUnit.unit (fun l => l.elim0) l,
      PUnit.unit⟩),
    funext fun _ => rfl⟩⟩⟩

/-- With `M'_{10} = ∅`, there is no Z-path from `p₁` to `p₀`; `e_p` vanishes off `p`. -/
theorem zPathSet_one_zero_isEmpty : IsEmpty (ZPathSet constFrom (fun _ => pt) E01 1 0) := by
  refine ⟨fun ⟨k, ⟨⟨_, c, l, ms, r⟩, _⟩⟩ => ?_⟩
  have hc0 : c 0 = 1 := by
    by_contra hne
    have e : (basisRow (fun _ => pt) 1 (c 0)).1.left := l
    rw [basisRow, if_neg hne] at e
    exact PEmpty.elim e
  cases k with
  | zero =>
    have e : (basisRow (fun _ => pt) 0 (c 0)).1.left := r
    rw [basisRow, hc0, if_neg (by decide : ¬(1 : Fin 2) = 0)] at e
    exact PEmpty.elim e
  | succ k =>
    have e : (offDiag E01 (c (Fin.castSucc 0)) (c (Fin.succ 0))).1.left := ms 0
    rw [Fin.castSucc_zero, hc0] at e
    generalize c (Fin.succ 0) = m at e
    fin_cases m <;> exact PEmpty.elim e

/-- With `M'_{00} = pt` only, the Z-paths from `p₀` to `p₀` are the constant one (`k = 0`): the
diagonal of `Ω_α` is empty. -/
theorem zPathSet_diag_constant (x : ZPathSet constFrom (fun _ => pt) E00 0 0) : x.1 = 0 := by
  obtain ⟨k, ⟨⟨_, c, l, ms, r⟩, _⟩⟩ := x
  cases k with
  | zero => rfl
  | succ k =>
    exfalso
    have hc0 : c 0 = 0 := by
      by_contra hne
      have e : (basisRow (fun _ => pt) 0 (c 0)).1.left := l
      rw [basisRow, if_neg hne] at e
      exact PEmpty.elim e
    have e : (offDiag E00 (c (Fin.castSucc 0)) (c (Fin.succ 0))).1.left := ms 0
    rw [Fin.castSucc_zero, hc0] at e
    generalize c (Fin.succ 0) = m at e
    fin_cases m <;> exact PEmpty.elim e

/-- The set of Z-paths from `p_{α(0)}` to `p_{α(1)}` is the constant Z-path alone, so `ZPathSet` is a
subsingleton (`e_p` is pinned at `α(0)`, not at a free time). -/
theorem zPathSet_constant_subsingleton :
    Subsingleton (ZPathSet constFrom (fun _ => pt) noTraj 0 0) := by
  have hk : ∀ x : ZPathSet constFrom (fun _ => pt) noTraj 0 0, x.1 = 0 := by
    rintro ⟨k, ⟨⟨_, c, l, ms, r⟩, _⟩⟩
    cases k with
    | zero => rfl
    | succ k =>
      have e : (offDiag noTraj (c (Fin.castSucc 0)) (c (Fin.succ 0))).1.left := ms 0
      simp only [offDiag, noTraj, ite_self] at e
      exact PEmpty.elim e
  have hb : ∀ i : Fin 1, Subsingleton (basisRow (fun _ => pt) 0 i).1.left := fun i => by
    fin_cases i
    exact inferInstanceAs (Subsingleton PUnit)
  refine ⟨fun x x' => ?_⟩
  have hx := hk x
  have hx' := hk x'
  obtain ⟨k, ⟨⟨⟨u, s⟩, c, l, ms, r⟩, h⟩⟩ := x
  obtain ⟨k', ⟨⟨⟨u', s'⟩, c', l', ms', r'⟩, h'⟩⟩ := x'
  obtain rfl : k = 0 := hx
  obtain rfl : k' = 0 := hx'
  obtain rfl : u = u' := Subsingleton.elim _ _
  obtain rfl : s = s' := Subtype.ext (funext fun i => i.elim0)
  obtain rfl : c = c' := Subsingleton.elim _ _
  obtain rfl : l = l' := (hb _).elim _ _
  obtain rfl : ms = ms' := funext fun i => i.elim0
  obtain rfl : r = r' := (hb _).elim _ _
  rfl

namespace CancellingPair

/-- The closed unit ball `Dⁿ ⊂ ℝⁿ` as a compact Hausdorff space. -/
noncomputable def disk (n : ℕ) : CompHaus.{0} :=
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  CompHaus.of (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- The unit sphere `Sⁿ ⊂ ℝⁿ⁺¹` as a compact Hausdorff space. -/
noncomputable def sphere (n : ℕ) : CompHaus.{0} :=
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  CompHaus.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The empty compact Hausdorff space. -/
def empty : CompHaus.{0} := CompHaus.of PEmpty.{1}

/-- The trivial fiberwise space `S¹ × F → S¹` with compact fibre `F`. -/
noncomputable def trivialOver (F : CompHaus.{0}) : Over (TopCat.of Circle) :=
  Over.mk (TopCat.ofHom ⟨(Prod.fst : Circle × F → Circle), continuous_fst⟩)

theorem compactSpace_trivialOver (F : CompHaus.{0}) : CompactSpace (trivialOver F).left :=
  inferInstanceAs (CompactSpace (Circle × F))

/-- Which locus is which: `none = ℓ∞ ↦ 0`, `some 0 = p₁ ↦ 1` (index 1), `some 1 = p₂ ↦ 2`
(index 0). -/
def kind : Option (Fin 2) → Fin 3 := fun p => p.elim 0 Fin.succ

/-- The fibre of `M̄'_{pq}` for `p, q ∈ {ℓ∞, p₁, p₂}` (the diagonal `p₁p₁`, `p₂p₂` is discarded by
`offDiag`; it is `∅` here). -/
noncomputable def trajFibre : Fin 3 → Fin 3 → CompHaus.{0} :=
  ![![disk 3, sphere 2, disk 3], ![disk 0, empty, disk 0], ![empty, empty, empty]]

end CancellingPair

/-- The compactified Morse data of the cancelling index-1/index-0 pair on the trivial
`(ℝ⁴, U∞')`-bundle `S¹ × ℝ⁴ → S¹` (Watanabe §3.1, §3.6 Props 3.9, 3.10, Remark 3.11, §3.10,
pp. 17, 24–25, 28; fibres computed directly): `N = 2`, loci `p₁, p₂ ≅ S¹`, `Ā_{p₁} = S¹ × D³`,
`Ā_{p₂} = S¹ × D⁴`, `D̄_{p₁} = S¹ × D¹`, `D̄_{p₂} = S¹ × pt`, `Ā∞ = D̄∞ = S¹ × D⁴`,
`M̄'_{∞∞} = S¹ × D³`, `M̄'_{∞p₁} = S¹ × S²`, `M̄'_{∞p₂} = S¹ × D³`,
`M̄'_{p₁∞} = M̄'_{p₁p₂} = S¹ × pt`, `M̄'_{p₂q} = ∅`.
Catalogue: ht-not-matrices-x-y-omega-adjoining-the-ell-infinity-entries. -/
noncomputable def cancellingPairLoci_prepWitness : CompactifiedLoci Circle 2 where
  ellInf := CancellingPair.trivialOver (CancellingPair.disk 0)
  locus _ := CancellingPair.trivialOver (CancellingPair.disk 0)
  asc := ![CancellingPair.trivialOver (CancellingPair.disk 3),
    CancellingPair.trivialOver (CancellingPair.disk 4)]
  desc := ![CancellingPair.trivialOver (CancellingPair.disk 1),
    CancellingPair.trivialOver (CancellingPair.disk 0)]
  ascInf := CancellingPair.trivialOver (CancellingPair.disk 4)
  descInf := CancellingPair.trivialOver (CancellingPair.disk 4)
  traj i j := CancellingPair.trivialOver
    (CancellingPair.trajFibre (CancellingPair.kind i) (CancellingPair.kind j))
  compact_asc_desc i := by
    fin_cases i <;>
      exact ⟨CancellingPair.compactSpace_trivialOver _, CancellingPair.compactSpace_trivialOver _⟩
  compact_inf :=
    ⟨CancellingPair.compactSpace_trivialOver _, CancellingPair.compactSpace_trivialOver _⟩
  compact_traj _ _ := CancellingPair.compactSpace_trivialOver _

/-- In the model, `M̄'_{p₁p₂}` is nonempty (the flow line from `p₁` to `p₂`) and `M̄'_{p₂p₁}` is
empty. Catalogue: ht-not-matrices-x-y-omega-adjoining-the-ell-infinity-entries. -/
theorem cancellingPairLoci_prepWitness_traj :
    Nonempty (cancellingPairLoci_prepWitness.traj (some 0) (some 1)).left ∧
      IsEmpty (cancellingPairLoci_prepWitness.traj (some 1) (some 0)).left :=
  ⟨⟨((1 : Circle), (⟨0, Metric.mem_closedBall_self zero_le_one⟩ :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1))⟩,
    inferInstanceAs (IsEmpty (Circle × PEmpty.{1}))⟩

/-- The `k = 0` point of `D⁰_{p₂}` for `exLoci` (`p₂ = p_{N+1} = ℓ∞`) along the identity path: the
word `e_{ℓ∞} Yᵀ`, with `e_{ℓ∞} = I` over `γ(0) = 0` and `Y₂ = -ℓ∞ = -I` over `γ(1) = 1`. -/
def descZeroLastPt : DescZero exLoci idChainFrom (Fin.last 1).succ :=
  ⟨0, ⟨((PUnit.unit, ⟨Fin.elim0, fun i => i.elim0⟩),
    ⟨fun _ => (Fin.last 1).succ, (0 : I), fun l => l.elim0, (1 : I)⟩),
    funext fun i => by fin_cases i <;> rfl⟩⟩

/-- The sign of a point counts its column entry: the `k = 0` point `e_{ℓ∞} Yᵀ` of `D⁰_{p₂}` for
`exLoci` has sign `-1`, from `Y₂ = -ℓ∞`. Catches a sign that forgets the column `Rᵀ` (it gives `+1`
here, and agrees with the correct sign whenever the column entry carries `+1`).
Catalogue: ht-con-iterated-integral-building-blocks-x-y-d-0-p-a-0-q. -/
theorem descZeroLastPt_sign : WordSeries.sign _ _ _ descZeroLastPt = -1 := by
  decide

/-- With `N = 2` loci, the positions `0, 1, 2, 3` of `Ω` read `ℓ∞, p₁, p₂, ℓ∞`, in the numbering
`f(p₁(b₀)) > f(p₂(b₀))` that `X` and `Y` use. Catches an `Ω` whose interior reads the loci in the
opposite order (it agrees with the correct one for `N ≤ 1`).
Catalogue: ht-not-matrices-x-y-omega-adjoining-the-ell-infinity-entries. -/
theorem locusIndex_two :
    CompactifiedLoci.locusIndex (N := 2) 0 = none ∧
      CompactifiedLoci.locusIndex (N := 2) 1 = some 0 ∧
        CompactifiedLoci.locusIndex (N := 2) 2 = some 1 ∧
          CompactifiedLoci.locusIndex (N := 2) 3 = none := by
  decide

end FiberwiseSanity

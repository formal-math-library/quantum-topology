/-
Models for the curve invariant: the solid torus with meridian of slope one and curves in it.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.BorderedFloer.DecoratedCurve
import Canon.Lemmas.BorderedFloer.CurveSum.Models
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Parallel
import Canon.Lemmas.BorderedFloer.PuncturedTorus.Homotopy
import Canon.Lemmas.BorderedFloer.SolidDiagram

/-!
# Models for the curve invariant

The type D invariant of the solid torus with meridian of slope one is that of the diagonal curve,
and so of the diagonal curve with a kink, which is freely homotopic to it.

## Main results

* `BorderedFloer.CurveInvariantModel.slopeOne_isCFD`: the invariant of the solid torus.
* `BorderedFloer.CurveInvariantModel.isTypeDOfCurves_slopeOne`: its curve.
-/

namespace BorderedFloer.CurveInvariantModel

noncomputable section

open BorderedFloer TorusAlgebra SolidDiagram SolidTorus PuncturedTorus

/-- The type D invariant of the solid torus with meridian of slope one on two numbered
generators. -/
def slopeOne : TypeD (Fin 2) where
  idem := ![0, 1]
  δ := !![0, ρ {1} + ρ {3}; 0, 0]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

/-- The numbering of the generators as a morphism. -/
def numbering (i : Fin 2) (x : SolidGen) : TorusAlgebra :=
  if (x.1 = {2} ↔ i = 0) then ι (slopeOne.idem i) else 0

theorem slopeOne_isHomotopyEquivalent : slopeOne.IsHomotopyEquivalent solidCFD := by
  have h1 : ∀ (i : Fin 2) (x : SolidGen), ι (slopeOne.idem i) * numbering i x = numbering i x ∧
      numbering i x * ι (solidCFD.idem x) = numbering i x ∧
      ι (solidCFD.idem x) * numbering i x = numbering i x ∧
      numbering i x * ι (slopeOne.idem i) = numbering i x := by decide +kernel
  refine ⟨Matrix.of numbering, (Matrix.of numbering).transpose, 0, 0,
    fun i x => by simp [(h1 i x).1, (h1 i x).2.1],
    fun x i => by simp [(h1 i x).2.2.1, (h1 i x).2.2.2],
    fun x y => by simp, fun x y => by simp, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

/-- The solid torus has this invariant. -/
theorem slopeOne_isCFD : IsCFD edge solidParam slopeOne :=
  ⟨isBorderedStructure_solid, 0, collar, core, fun i => i.elim0, solidBeta, solidLoop, 3, 0,
    solidEdge, solidLow, solidUp, solidBase, solidCFD, isBorderedDiagram_solid,
    isNice_solid, isBorderedCode_solid, fun _ => rfl, rfl, slopeOne_isHomotopyEquivalent⟩

/-- The diagonal line is an immersed closed curve. -/
theorem diagonalLine_isImmersed : IsImmersedCurve fun t : ℝ => (t, t + 1 / 2) := by
  have hd : ∀ t, HasDerivAt (fun t : ℝ => ((t, t + 1 / 2) : ℝ × ℝ)) (1, 1) t := fun t =>
    (hasDerivAt_id t).prodMk ((hasDerivAt_id t).add_const _)
  refine ⟨⟨by fun_prop, ⟨(1, 1), fun t => by simp [latticePoint]; ring⟩, fun t p h => ?_⟩,
    by fun_prop, fun t => by rw [(hd t).deriv]; simp⟩
  have h1 : t = (p.1 : ℝ) := congrArg Prod.fst h
  have h2 : t + 1 / 2 = (p.2 : ℝ) := congrArg Prod.snd h
  have : (2 * (p.2 - p.1) : ℤ) = 1 := by
    exact_mod_cast (by linarith : (2 : ℝ) * ((p.2 : ℝ) - p.1) = 1)
  omega

/-- The diagonal curve with trivial local system. -/
def diagonal : DecoratedCurve where
  curve t := (t, t + 1 / 2)
  rank := 1
  monodromy := 1
  rank_pos := one_pos
  isImmersed := diagonalLine_isImmersed

/-- Freely homotopic curves have equal displacements. -/
theorem displacement_eq {γ γ' : ℝ → ℝ × ℝ} (h : IsFreelyHomotopic γ γ') :
    γ 1 - γ 0 = γ' 1 - γ' 0 :=
  CurveSumModel.displacement_eq h

/-- The staircase of the word right, up: its vertices alternate between the diagonal through the
centres of squares and the next one below. -/
theorem staircase_eq (t : ℝ) :
    ∃ (n : ℤ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧
      (2 * t = 2 * n + r ∧ wordCurve ![3, 2] t = ((1 / 2 + n + r, 1 / 2 + n) : ℝ × ℝ) ∨
        2 * t = 2 * n + 1 + r ∧
          wordCurve ![3, 2] t = ((3 / 2 + n, 1 / 2 + n + r) : ℝ × ℝ)) := by
  have e3 : stepVector 3 = (1, 0) := if_neg (by decide) |>.trans ((if_neg (by decide)).trans (if_neg (by decide)))
  have e2 : stepVector 2 = (0, 1) := (if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl))
  rcases Int.even_or_odd' ⌊(2 : ℝ) * t⌋ with ⟨n, hn | hn⟩ <;>
    refine ⟨n, Int.fract (2 * t), Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩ <;>
    have hf := Int.floor_add_fract (2 * t) <;> rw [hn] at hf <;> push_cast at hf
  · refine Or.inl ⟨hf.symm, ?_⟩
    have hd : (2 * n) / (2 : ℤ) = n := by omega
    have hr : (2 * n) % (2 : ℤ) = 0 := by omega
    simp only [wordCurve, wordVertex, Nat.cast_one, one_add_one_eq_two, hn, hd, hr,
      Finset.sum_filter]
    simp [Fin.sum_univ_two, e3, e2, Fin.ofNat]
  · refine Or.inr ⟨hf.symm, ?_⟩
    have hd : (2 * n + 1) / (2 : ℤ) = n := by omega
    have hr : (2 * n + 1) % (2 : ℤ) = 1 := by omega
    simp only [wordCurve, wordVertex, Nat.cast_one, one_add_one_eq_two, hn, hd, hr,
      Finset.sum_filter]
    simp [Fin.sum_univ_two, e3, e2, Prod.ext_iff, Fin.ofNat]
    ring

/-- The diagonal curve crosses `α` and `β` once each, like the word right, up. -/
theorem diagonal_homotopic_word : IsFreelyHomotopic diagonal.curve (wordCurve ![3, 2]) := by
  obtain ⟨⟨hcont, ⟨q, hq⟩, -⟩, -, -⟩ := diagonal.isImmersed
  have hw : Continuous (wordCurve ![3, 2]) ∧
      ∀ t, wordCurve ![3, 2] (t + 1) = wordCurve ![3, 2] t + latticePoint (1, 1) := by
    constructor
    · have h : ∀ t, wordCurve ![3, 2] t =
          ((1 / 2 + |2 * t - 2 * ⌊(2 * t + 1) / 2⌋| / 2 + t,
            1 / 2 - |2 * t - 2 * ⌊(2 * t + 1) / 2⌋| / 2 + t) : ℝ × ℝ) := fun t => by
        obtain ⟨n, r, h0, h1, ⟨ht, e⟩ | ⟨ht, e⟩⟩ := staircase_eq t
        · rw [e, show ⌊(2 * t + 1) / 2⌋ = n from
            Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩, ht,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + r - 2 * n)]
          ext <;> simp <;> linarith
        · rw [e, show ⌊(2 * t + 1) / 2⌋ = n + 1 from
            Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩, ht,
            abs_of_nonpos (by push_cast; linarith : (2 * n + 1 + r - 2 * ((n + 1 : ℤ) : ℝ)) ≤ 0)]
          ext <;> push_cast <;> linarith
      let g : ℝ → ℝ := fun x => |x - 1 / 2|
      have hg : Continuous fun t : ℝ => g (Int.fract (t + 1 / 2)) :=
        (ContinuousOn.comp_fract'' (f := g) (by simp only [g]; fun_prop)
          (by norm_num [g])).comp (by fun_prop : Continuous fun t : ℝ => t + 1 / 2)
      have hfun : wordCurve ![3, 2] = fun t =>
          ((1 / 2 + g (Int.fract (t + 1 / 2)) + t, 1 / 2 - g (Int.fract (t + 1 / 2)) + t) :
            ℝ × ℝ) := funext fun t => by
        have e : |2 * t - 2 * (⌊(2 * t + 1) / 2⌋ : ℝ)| / 2 = g (Int.fract (t + 1 / 2)) := by
          simp only [g, Int.fract, show t + 1 / 2 = (2 * t + 1) / 2 by ring]
          rw [show |2 * t - 2 * (⌊(2 * t + 1) / 2⌋ : ℝ)| =
            |2 * ((2 * t + 1) / 2 - ⌊(2 * t + 1) / 2⌋ - 1 / 2)| by ring_nf, abs_mul,
            abs_two]
          ring
        rw [h, e]
      rw [hfun]
      exact ((continuous_const.add hg).add continuous_id).prodMk
        ((continuous_const.sub hg).add continuous_id)
    · intro t
      obtain ⟨n, r, h0, h1, ⟨ht, e⟩ | ⟨ht, e⟩⟩ := staircase_eq t <;>
        obtain ⟨n', r', h0', h1', ⟨ht', e'⟩ | ⟨ht', e'⟩⟩ := staircase_eq (t + 1)
      all_goals
        have a1 : (-3 : ℝ) < 2 * (n' - n - 1) := by linarith
        have a2 : (2 : ℝ) * (n' - n - 1) < 3 := by linarith
        have b1 : -3 < 2 * (n' - n - 1) := by exact_mod_cast a1
        have b2 : 2 * (n' - n - 1) < 3 := by exact_mod_cast a2
        rcases (by omega : n' = n ∨ n' = n + 1 ∨ n' = n + 2) with rfl | rfl | rfl <;>
          push_cast at ht' e' <;>
          first
            | linarith
            | (rw [e, e']; simp [latticePoint, Prod.ext_iff]; constructor <;> linarith)
  refine ⟨fun u t => (1 - u) • diagonal.curve t + u • (wordCurve ![3, 2] t + latticePoint (-1, 0)),
    (-1, 0), by have := hw.1; simp only [diagonal]; fun_prop,
    fun u hu => ⟨⟨(1, 1), fun t => ?_⟩, fun t p h => ?_⟩, funext fun t => by simp,
    fun t => by simp⟩
  · simp only [hw.2]
    simp [diagonal, latticePoint, Prod.ext_iff]
    constructor <;> ring
  · have hh : ∀ k : ℤ, (1 / 2 : ℝ) ≠ k := fun k hk => by
      have : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 1)
      omega
    have hp1 := congrArg Prod.fst h
    have hp2 := congrArg Prod.snd h
    obtain ⟨n, r, h0, h1, ⟨ht, e⟩ | ⟨ht, e⟩⟩ := staircase_eq t <;>
      (simp [diagonal, latticePoint, e] at hp1 hp2
       have a1 : (-1 : ℝ) < p.2 - p.1 := by nlinarith [hu.1, hu.2]
       have a2 : ((p.2 : ℝ) - p.1) < 2 := by nlinarith [hu.1, hu.2]
       have b1 : -1 < p.2 - p.1 := by exact_mod_cast a1
       have b2 : p.2 - p.1 < 2 := by exact_mod_cast a2
       obtain rfl | hlt := hu.2.eq_or_lt
       · first
           | exact hh (p.2 - n) (by push_cast; linarith)
           | exact hh (p.1 - n) (by push_cast; linarith)
       · rcases (by omega : p.2 = p.1 ∨ p.2 = p.1 + 1) with hb | hb <;> rw [hb] at hp2 <;>
           push_cast at hp2 <;> nlinarith [hu.1])

/-- The diagonal curve gives, in this parametrisation, the type D invariant of the solid torus
found from its diagram. -/
theorem isTypeDOfCurves_slopeOne :
    IsTypeDOfCurves slopeOne (fun _ : Fin 1 => diagonal) (Homeomorph.refl (ℝ × ℝ)) := by
  let G := (_ : Fin 1) × (Fin (1 + 1) × Fin 1)
  let δ' : Matrix G G TorusAlgebra :=
    Matrix.blockDiagonal' fun _ : Fin 1 => wordArrows (n := 1) (k := 1) ![3, 2] 1
  let N' : TypeD G :=
    { idem := fun x => ((![3, 2] : Fin 2 → ZMod 4) x.2.1).val + 1
      δ := δ'
      idem_mul_δ_mul_idem := fun ⟨c, a, b⟩ ⟨c', a', b'⟩ => by
        fin_cases c <;> fin_cases c' <;> fin_cases a <;> fin_cases a' <;> fin_cases b <;>
          fin_cases b' <;> decide +kernel
      δ_mul_δ := by decide +kernel }
  let f : Matrix (Fin 2) G TorusAlgebra :=
    Matrix.of fun i x => if x.2.1 = i then ι (slopeOne.idem i) else 0
  refine ⟨⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩, fun _ => 1, fun _ => ![3, 2], N', fun c => ⟨?_, ?_⟩,
    fun x => rfl, rfl, f, f.transpose, 0, 0, ?_, ?_, fun x y => by simp, fun x y => by simp,
    ?_, ?_, ?_, ?_⟩
  · show IsReducedWord (k := 1) ![3, 2]
    unfold IsReducedWord; decide +kernel
  · exact diagonal_homotopic_word
  · rintro i ⟨c, a, b⟩
    fin_cases i <;> fin_cases c <;> fin_cases a <;> fin_cases b <;> decide +kernel
  · rintro ⟨c, a, b⟩ i
    fin_cases i <;> fin_cases c <;> fin_cases a <;> fin_cases b <;> decide +kernel
  all_goals decide +kernel

/-- The class of a curve whose displacement has abscissa one is no proper power. -/
theorem not_isProperPower_of_displacement {c : DecoratedCurve}
    (hd : (c.curve 1 - c.curve 0).1 = 1) : ¬ c.IsProperPower := fun ⟨δ, n, hn, hδ', h⟩ => by
  have h' := congrArg Prod.fst (displacement_eq h)
  obtain ⟨q, hq⟩ := hδ'.1.2.1
  have hiter : ∀ j : ℕ, δ (j : ℝ) = δ 0 + (j : ℝ) • latticePoint q := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => push_cast; rw [hq, ih, add_smul, one_smul, add_assoc]
  rw [hd] at h'
  simp [hiter n, latticePoint] at h'
  have h1 : (n : ℤ) * q.1 = 1 := by exact_mod_cast h'.symm
  have := Int.eq_one_of_mul_eq_one_right (by omega) h1
  omega

/-- The diagonal curve is pulled tight. -/
theorem diagonal_isPulledTight : diagonal.IsPulledTight := by
  refine ⟨fun x h => ?_, fun γ' _ _ => ?_⟩
  · have h' := congrArg Prod.fst (displacement_eq h)
    simp [diagonal] at h'
  · suffices hz : selfIntersections diagonal.curve = ∅ by simp [hz]
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨s, t⟩ ⟨hs, hst, ht, q, h⟩
    dsimp only at hs hst ht
    have h1 : s = t + q.1 := congrArg Prod.fst h
    have a1 : (-1 : ℝ) < q.1 := by linarith
    have a2 : (q.1 : ℝ) < 0 := by linarith
    have b1 : -1 < q.1 := by exact_mod_cast a1
    have b2 : q.1 < 0 := by exact_mod_cast a2
    omega

/-- The shear that carries horizontal lines to diagonal ones. -/
def shear : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The inverse shear. -/
def unshear : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] theorem shear_apply (x : ℝ × ℝ) : shear x = (x.1, x.1 + x.2) := rfl

@[simp] theorem unshear_apply (x : ℝ × ℝ) : unshear x = (x.1, x.2 - x.1) := rfl

/-- A linear map that preserves the lattice. -/
def PreservesLattice (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : Prop :=
  ∃ L' : ℝ × ℝ →L[ℝ] ℝ × ℝ, (∀ x, L' (L x) = x) ∧
    (∀ q, ∃ q', L' (latticePoint q) = latticePoint q') ∧ ∀ q, ∃ q', L (latticePoint q) = latticePoint q'

/-- The shear preserves the lattice. -/
theorem shear_preservesLattice : PreservesLattice shear :=
  ⟨unshear, fun x => by simp, fun q => ⟨(q.1, q.2 - q.1), by simp [latticePoint]⟩,
    fun q => ⟨(q.1, q.1 + q.2), by simp [latticePoint]⟩⟩

/-- The inverse shear preserves the lattice. -/
theorem unshear_preservesLattice : PreservesLattice unshear :=
  ⟨shear, fun x => by simp, fun q => ⟨(q.1, q.1 + q.2), by simp [latticePoint]⟩,
    fun q => ⟨(q.1, q.2 - q.1), by simp [latticePoint]⟩⟩

variable {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : PreservesLattice L)
include hL

/-- The image of a closed curve is closed. -/
theorem isClosedCurve_map {γ : ℝ → ℝ × ℝ} (h : IsClosedCurve γ) :
    IsClosedCurve fun t => L (γ t) := by
  obtain ⟨L', hinv, h', hq⟩ := hL
  obtain ⟨hc, ⟨p, hp⟩, ha⟩ := h
  obtain ⟨p', hp'⟩ := hq p
  refine ⟨L.continuous.comp hc, ⟨p', fun t => by simp [hp, map_add, hp']⟩, fun t q e => ?_⟩
  obtain ⟨q', hq'⟩ := h' q
  exact ha t q' (by rw [← hq', ← e, hinv])

/-- The image of an immersed curve is immersed, with the image velocity. -/
theorem isImmersedCurve_map {γ : ℝ → ℝ × ℝ} (h : IsImmersedCurve γ) :
    IsImmersedCurve (fun t => L (γ t)) ∧ ∀ t, deriv (fun t => L (γ t)) t = L (deriv γ t) := by
  have hd : ∀ t, deriv (fun t => L (γ t)) t = L (deriv γ t) := fun t =>
    (L.hasFDerivAt.comp_hasDerivAt t
      ((h.2.1.differentiable (by simp)).differentiableAt).hasDerivAt).deriv
  refine ⟨⟨isClosedCurve_map hL h.1, L.contDiff.comp h.2.1, fun t e => h.2.2 t ?_⟩, hd⟩
  obtain ⟨L', hinv, -, -⟩ := hL
  rw [← hinv (deriv γ t), ← hd t, e, map_zero]

/-- The image of a free homotopy. -/
theorem isFreelyHomotopic_map {γ γ' : ℝ → ℝ × ℝ} (h : IsFreelyHomotopic γ γ') :
    IsFreelyHomotopic (fun t => L (γ t)) fun t => L (γ' t) := by
  obtain ⟨F, p, hF, hc, h0, h1⟩ := h
  obtain ⟨L', hinv, h', hq⟩ := hL
  obtain ⟨p', hp'⟩ := hq p
  refine ⟨fun u t => L (F u t), p', L.continuous.comp hF, fun u hu => ⟨?_, fun t q e => ?_⟩,
    funext fun t => by simp [h0], fun t => by simp [h1, map_add, hp']⟩
  · obtain ⟨q, hq'⟩ := (hc u hu).1
    obtain ⟨q', hq''⟩ := hq q
    exact ⟨q', fun t => by simp [hq', map_add, hq'']⟩
  · obtain ⟨q', hq'⟩ := h' q
    exact (hc u hu).2 t q' (by rw [← hq', ← e, hinv])

/-- The image of a regular homotopy. -/
theorem isRegularlyHomotopic_map {γ γ' : ℝ → ℝ × ℝ} (h : IsRegularlyHomotopic γ γ') :
    IsRegularlyHomotopic (fun t => L (γ t)) fun t => L (γ' t) := by
  obtain ⟨F, p, hF, hD, hc, h0, h1⟩ := h
  obtain ⟨q', hq'⟩ : ∃ q', L (latticePoint p) = latticePoint q' := by
    obtain ⟨-, -, -, hq⟩ := hL
    exact hq p
  let c : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hcm : ∀ x, c x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun u t => L (F (c u) t), q', L.continuous.comp (hF.comp (f := fun y : ℝ × ℝ =>
    (c y.1, y.2)) (by simp only [c]; fun_prop)), ?_, fun u _ => (isImmersedCurve_map hL (hc _ (hcm u))).1,
    funext fun t => by simp [c, h0], fun t => by simp [c, h1, map_add, hq']⟩
  simp only [(isImmersedCurve_map hL (hc _ (hcm _))).2]
  exact L.continuous.comp (hD.comp (f := fun y : ℝ × ℝ => (c y.1, y.2)) (by simp only [c]; fun_prop))

/-- The image has the same self-intersections. -/
theorem selfIntersections_map (γ : ℝ → ℝ × ℝ) :
    selfIntersections (fun t => L (γ t)) = selfIntersections γ := by
  obtain ⟨L', hinv, h', hq⟩ := hL
  ext x
  simp only [selfIntersections, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩
    obtain ⟨p', hp'⟩ := h' p
    exact ⟨p', by rw [← hinv (γ x.1), hp, map_add, hinv, hp']⟩
  · rintro ⟨p, hp⟩
    obtain ⟨p', hp'⟩ := hq p
    exact ⟨p', by rw [hp, map_add, hp']⟩

omit hL

/-- The diagonal curve with a kink, with trivial local system. -/
def kinkedDiagonal : DecoratedCurve :=
  ⟨fun t => shear (CurveSumModel.kinked t), 1, 1, one_pos,
    (isImmersedCurve_map shear_preservesLattice CurveSumModel.kinked_isImmersed.1).1⟩

/-- The kinked diagonal is freely homotopic to the diagonal. -/
theorem kinkedDiagonal_isFreelyHomotopic :
    IsFreelyHomotopic kinkedDiagonal.curve diagonal.curve := by
  refine isFreelyHomotopic_trans
    (isFreelyHomotopic_map shear_preservesLattice CurveSumModel.kinked_isImmersed.2) ?_
  refine ⟨fun u t => ((1 - u) / 2 + t, (1 - u) / 2 + t + 1 / 2), 0, by fun_prop,
    fun u _ => ⟨⟨(1, 1), fun t => ?_⟩, fun t p h => ?_⟩, funext fun t => ?_, fun t => ?_⟩
  · simp [latticePoint]; constructor <;> ring
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [latticePoint] at h1 h2
    have h3 : (2 * (p.2 - p.1) : ℤ) = 1 := by
      exact_mod_cast (by push_cast; linarith : ((2 * (p.2 - p.1) : ℤ) : ℝ) = 1)
    omega
  · simp [CurveSumModel.line, latticePoint]
  · simp [diagonal, latticePoint]

/-- The curves freely homotopic to the diagonal have the invariant of the solid torus as their type D
structure. -/
theorem isTypeDOfCurves_kinkedDiagonal :
    IsTypeDOfCurves slopeOne (fun _ : Fin 1 => kinkedDiagonal) (Homeomorph.refl (ℝ × ℝ)) := by
  obtain ⟨hH, k, w, N', hw, hi, hδ, hN'⟩ := isTypeDOfCurves_slopeOne
  exact ⟨hH, k, w, N', fun c => ⟨(hw c).1,
    isFreelyHomotopic_trans kinkedDiagonal_isFreelyHomotopic (hw c).2⟩, hi, hδ, hN'⟩

end

end BorderedFloer.CurveInvariantModel

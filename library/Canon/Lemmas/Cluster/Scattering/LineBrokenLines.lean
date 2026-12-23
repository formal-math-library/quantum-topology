import Canon.Cluster.Scattering.MultiplierTheta
import Canon.Lemmas.Cluster.LineDiagram
import Canon.Lemmas.Cluster.Scattering.Generic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Localization.Module
import Mathlib.Tactic.FinCases

/-!
# Broken lines for the exponent `(-1, 0)` of diagrams of one line

In the diagram of the line `x₁ = 0` with the function `1 + X` a broken line for `(-1, 0)` is
straight, or its end point is on the positive side and it bends once, to `(-1, 1)`.  With the
geometric series as function there are infinitely many on the positive side.  General points lie
near every point.

## Main statements

* `Cluster.exists_linearIndependent_mem_nhds`;
* `Cluster.lineDiagram_brokenLine_negOne`;
* `Cluster.geometricLineDiagram_not_finite`, `Cluster.geometricLineDiagram_finite`;
* `Cluster.geometricLineDiagram_not_finite_pos`.
-/

open Filter Topology Matrix

namespace Cluster

/-- Points with coordinates linearly independent over `ℚ` lie near every point. -/
theorem exists_linearIndependent_mem_nhds {ι : Type*} [Fintype ι] {y : ι → ℝ} {U : Set (ι → ℝ)}
    (hU : U ∈ 𝓝 y) : ∃ z ∈ U, LinearIndependent ℚ z := by
  obtain ⟨z, hz, hg⟩ := exists_isGenericOn_nhds (0 : ι → ℤ) (intPairing_zero_left y) hU
  refine ⟨z, hz, ?_⟩
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro c hc
  refine congrFun (hg.eq_zero (c := c) ?_)
  simpa [intPairing, dotProduct, zsmul_eq_mul] using hc

/-- A piecewise linear path whose exponents all have the `i`-th coordinate of the first moves
linearly in this coordinate. -/
theorem brokenPath_coord {ι : Type*} [Fintype ι] (m₀ : ι → ℤ) (l : List (ℝ × (ι → ℤ)))
    (Q : ι → ℝ) (t : ℝ) (i : ι) (h : ∀ b ∈ l, b.2 i = m₀ i) :
    brokenPath m₀ l Q t i = Q i - t * m₀ i := by
  induction l generalizing m₀ t with
  | nil => simp [brokenPath]
  | cons b l ih =>
    have hb : b.2 i = m₀ i := h b List.mem_cons_self
    have hl : ∀ c ∈ l, c.2 i = b.2 i := fun c hc => by
      rw [h c (List.mem_cons_of_mem _ hc), hb]
    unfold brokenPath
    split
    · rw [Pi.add_apply, ih b.2 b.1 hl, hb, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [ih b.2 t hl, hb]

/-- For the multipliers `1` the height on the line is the first coordinate. -/
theorem dualNormalPairing_one_lineNormal (m : Fin 2 → ℤ) :
    dualNormalPairing 1 lineNormal m = m 0 := by
  have hD : multiplierLcm (1 : Fin 2 → ℕ+) = 1 :=
    Nat.dvd_one.1 (Finset.lcm_dvd fun i _ => by simp)
  have hc : normalMultiplier (1 : Fin 2 → ℕ+) lineNormal = 1 :=
    Nat.dvd_one.1 (Finset.lcm_dvd fun j _ => by simp)
  simp [dualNormalPairing, hD, hc, wallHeight, wallNormal_lineNormal, dotProduct,
    Fin.sum_univ_two]

/-- For the multipliers `1` every integer point is an exponent. -/
theorem isMultiplierExponent_one_fin_two (m : Fin 2 → ℤ) :
    IsMultiplierExponent (1 : Fin 2 → ℕ+) m := by
  have hD : multiplierLcm (1 : Fin 2 → ℕ+) = 1 :=
    Nat.dvd_one.1 (Finset.lcm_dvd fun i _ => by simp)
  intro i
  simp [hD]

/-- For the multipliers `1` the matrix of the line is that of fixed data. -/
theorem hasMultipliers_one_lineB : HasMultipliers lineB (1 : Fin 2 → ℕ+) := by
  have hD : multiplierLcm (1 : Fin 2 → ℕ+) = 1 :=
    Nat.dvd_one.1 (Finset.lcm_dvd fun i _ => by simp)
  intro i j
  simp [hD]

/-- The exponent of the normal of the line is `(0, 1)`. -/
theorem wallExponent_lineNormal : wallExponent lineB lineNormal = ![0, 1] := by
  funext i
  fin_cases i <;> simp [wallExponent, lineB, lineNormal, Matrix.mulVec, dotProduct,
    Finsupp.single_apply]

/-- The diagram of the line with the geometric series `∑ X ^ j` as function. -/
noncomputable def geometricLineWall : Wall lineB ℚ :=
  { lineWall with
    series := PowerSeries.mk 1
    series_constantCoeff := by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply] }

/-- The diagram whose only wall is the line with the geometric series. -/
noncomputable def geometricLineDiagram : ScatteringDiagram lineB ℚ where
  walls := {geometricLineWall}
  finite_nontrivialAt := fun _ =>
    (Set.finite_singleton geometricLineWall).subset fun _ hW => hW.1

/-- A point is on the geometric line when its first coordinate vanishes, and there is no
singular point. -/
theorem geometricLineDiagram_support :
    (∀ x, x ∈ geometricLineDiagram.support ↔ x 0 = 0) ∧
      geometricLineDiagram.singularLocus = ∅ := by
  constructor
  · intro x
    rw [← mem_lineWall_support]
    simp [ScatteringDiagram.support, geometricLineDiagram, geometricLineWall]
  · rw [← lineDiagram_singularLocus]
    simp [ScatteringDiagram.singularLocus, geometricLineDiagram, lineDiagram, geometricLineWall]

/-- A product over no index is `1`. -/
theorem finprod_of_forall_not {α M : Type*} [CommMonoid M] {p : α → Prop} {f : α → M}
    (h : ∀ a, ¬ p a) : (∏ᶠ (a) (_ : p a), f a) = 1 :=
  finprod_eq_one_of_forall_eq_one fun a => by
    classical
    rw [finprod_eq_if, if_neg (h a)]

section Lines

variable {𝔇 : ScatteringDiagram lineB ℚ} {W₀ : Wall lineB ℚ} {Q : Fin 2 → ℝ}

/-- In a diagram of one wall on the line a broken line for `(-1, 0)` bends at most once, at the
time `-Q₁`. -/
theorem oneLine_bends (hW : 𝔇.walls = {W₀}) (hs : W₀.support = lineWall.support)
    (hn : W₀.normal = lineNormal) (γ : MultiplierBrokenLine 𝔇 1 ![-1, 0] Q) :
    γ.bends = [] ∨ 0 < Q 0 ∧ ∃ j : ℕ, 0 < j ∧ γ.bends = [(-Q 0, PowerSeries.coeff j W₀.series,
        ![-1, (j : ℤ)])] ∧ PowerSeries.coeff j W₀.series ≠ 0 := by
  classical
  have hexp : ∀ b ∈ γ.bends, b.2.2 0 = (-1 : ℤ) := by
    intro b hb
    refine List.IsChain.cons_induction (fun a : ℝ × ℚ × (Fin 2 → ℤ) => a.2.2 0 = (-1 : ℤ)) _
      γ.bend_rule ?_ (by simp) b hb
    rintro x y ⟨-, n, hn', j, hj, hm, hc, hc'⟩ hx
    by_cases hmem : ∃ W, W ∈ 𝔇.walls ∧
        brokenPath ![-1, 0] (γ.bends.map fun b => (b.1, b.2.2)) Q y.1 ∈ W.support
    · obtain ⟨W, hWm, hWx⟩ := hmem
      obtain rfl := hn' W hWm hWx
      rw [hW] at hWm
      obtain rfl : W = W₀ := hWm
      rw [hm, Pi.add_apply, hx, hn, Pi.smul_apply, wallExponent_lineNormal]
      simp
    · exfalso
      apply hc'
      rw [hc]
      have h1 : ∀ (W : Wall lineB ℚ), (W ∈ 𝔇.walls ∧
          brokenPath ![-1, 0] (γ.bends.map fun b => (b.1, b.2.2)) Q y.1 ∈ W.support ∧
          W.NontrivialAt (j * n.degree)) = False :=
        fun W => propext ⟨fun h => hmem ⟨W, h.1, h.2.1⟩, False.elim⟩
      rw [finprod_of_forall_not fun W => (h1 W).mp]
      simp [hj.ne']
  have hpos : ∀ b ∈ γ.bends, b.1 = -Q 0 ∧
      brokenPath ![-1, 0] (γ.bends.map fun b => (b.1, b.2.2)) Q b.1 0 = Q 0 + b.1 ∧ True := by
    intro b hb
    have hx : brokenPath ![-1, 0] (γ.bends.map fun b => (b.1, b.2.2)) Q b.1 0 = Q 0 + b.1 := by
      rw [brokenPath_coord _ _ _ _ 0 (by
        intro c hc
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
        simpa using hexp c' hc')]
      simp
    refine ⟨?_, hx, trivial⟩
    refine List.IsChain.cons_induction (fun a : ℝ × ℚ × (Fin 2 → ℤ) =>
      a ∈ γ.bends → a.1 = -Q 0) _ (γ.bend_rule) ?_ (fun h => ?_) b hb hb
    · rintro x y ⟨-, n, hn', j, hj, -, hc, hc'⟩ - hy
      by_contra hne
      refine hc' ?_
      rw [hc]
      have hxy : brokenPath ![-1, 0] (γ.bends.map fun b => (b.1, b.2.2)) Q y.1 0 = Q 0 + y.1 := by
        rw [brokenPath_coord _ _ _ _ 0 (by
          intro c hc
          obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
          simpa using hexp c' hc')]
        simp
      have h1 : ∀ (W : Wall lineB ℚ), (W ∈ 𝔇.walls ∧
          brokenPath ![-1, 0] (γ.bends.map fun b => (b.1, b.2.2)) Q y.1 ∈ W.support ∧
          W.NontrivialAt (j * n.degree)) = False := fun W => propext ⟨fun h => hne (by
            have hWm := h.1
            rw [hW] at hWm
            obtain rfl : W = W₀ := hWm
            have h2 := h.2.1
            rw [hs, mem_lineWall_support, hxy] at h2
            linarith), False.elim⟩
      rw [finprod_of_forall_not fun W => (h1 W).mp]
      simp [hj.ne']
    · exact absurd (γ.times_neg _ h) (lt_irrefl 0)
  cases hb : γ.bends with
  | nil => exact Or.inl rfl
  | cons b l =>
    refine Or.inr ?_
    have hbm : b ∈ γ.bends := by
      rw [hb]
      exact List.mem_cons_self
    obtain ⟨hbt, hbx, -⟩ := hpos b hbm
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons c l' =>
        exfalso
        have h1 := γ.times_increasing
        rw [hb, List.pairwise_cons] at h1
        have h2 := h1.1 c List.mem_cons_self
        rw [hbt, (hpos c (by rw [hb]; simp)).1] at h2
        exact lt_irrefl _ h2
    subst hl
    have hneg := γ.times_neg b hbm
    rw [hbt] at hneg
    have hQ : 0 < Q 0 := by linarith
    have hrule := γ.bend_rule
    rw [hb] at hrule hbx
    rw [List.isChain_pair] at hrule
    obtain ⟨-, n, hn', j, hj, hm, hc, hc'⟩ := hrule
    have hx : brokenPath ![-1, 0] ([b].map fun b => (b.1, b.2.2)) Q b.1 ∈ W₀.support := by
      rw [hs, mem_lineWall_support, hbx, hbt, add_neg_cancel]
    obtain rfl := hn' W₀ (by rw [hW]; rfl) hx
    have hne : PowerSeries.coeff j W₀.series ≠ 0 ∧
        b.2.1 = PowerSeries.coeff j W₀.series := by
      rw [one_mul] at hc
      have hpow : dualNormalPairing 1 W₀.normal (![-1, 0] : Fin 2 → ℤ) = -1 := by
        rw [hn, dualNormalPairing_one_lineNormal]
        simp
      by_cases hnt : W₀.NontrivialAt (j * W₀.normal.degree)
      · have hp : ∀ W : Wall lineB ℚ, (W ∈ 𝔇.walls ∧
            brokenPath ![-1, 0] ([b].map fun b => (b.1, b.2.2)) Q b.1 ∈ W.support ∧
            W.NontrivialAt (j * W₀.normal.degree)) = (W ∈ ({W₀} : Set (Wall lineB ℚ))) :=
          fun W => propext ⟨fun h => hW ▸ h.1, fun h => by
            obtain rfl : W = W₀ := h
            exact ⟨hW ▸ rfl, hx, hnt⟩⟩
        rw [finprod_congr fun W => finprod_congr_Prop (hp W) fun _ => rfl,
          finprod_mem_singleton, hpow] at hc
        simp at hc
        exact ⟨hc ▸ hc', hc⟩
      · exfalso
        apply hc'
        rw [hc]
        have h1 : ∀ (W : Wall lineB ℚ), (W ∈ 𝔇.walls ∧
            brokenPath ![-1, 0] ([b].map fun b => (b.1, b.2.2)) Q b.1 ∈ W.support ∧
            W.NontrivialAt (j * W₀.normal.degree)) = False := fun W => propext ⟨fun h => hnt (by
              have hWm := h.1
              rw [hW] at hWm
              obtain rfl : W = W₀ := hWm
              exact h.2.2), False.elim⟩
        rw [finprod_of_forall_not fun W => (h1 W).mp]
        simp [hj.ne']
    refine ⟨hQ, j, hj, ?_, hne.1⟩
    rw [hn, wallExponent_lineNormal] at hm
    refine congrArg (fun x => [x]) (Prod.ext hbt (Prod.ext hne.2 ?_))
    rw [hm]
    funext i
    fin_cases i <;> simp

/-- A bent line for `(-1, 0)` at the time `-Q₁`. -/
theorem oneLine_exists_bent (hW : 𝔇.walls = {W₀}) (hs : W₀.support = lineWall.support)
    (hn : W₀.normal = lineNormal) (hsing : 𝔇.singularLocus = ∅) (hQ : 0 < Q 0) {j : ℕ}
    (hj : 0 < j) (hc : PowerSeries.coeff j W₀.series ≠ 0) :
    ∃ γ : MultiplierBrokenLine 𝔇 1 ![-1, 0] Q,
      γ.finalExponent = ![-1, (j : ℤ)] ∧ γ.finalCoeff = PowerSeries.coeff j W₀.series := by
  refine ⟨⟨[(-Q 0, PowerSeries.coeff j W₀.series, ![-1, (j : ℤ)])], by simp,
    isMultiplierExponent_one_fin_two _, hasMultipliers_one_lineB, ?_,
    List.pairwise_singleton _ _, by simpa using hQ, ?_,
    fun t _ => by rw [hsing]; exact Set.notMem_empty _⟩,
    by simp [MultiplierBrokenLine.finalExponent], by simp [MultiplierBrokenLine.finalCoeff]⟩
  · simp [ScatteringDiagram.support, hW, hs, mem_lineWall_support, hQ.ne']
  · rw [List.isChain_pair]
    set x := brokenPath ![-1, 0] (List.map (fun b : ℝ × ℚ × (Fin 2 → ℤ) => (b.1, b.2.2))
      [(-Q 0, PowerSeries.coeff j W₀.series, ![-1, (j : ℤ)])]) Q (-Q 0) with hxdef
    have hx : x ∈ W₀.support := by
      rw [hs, mem_lineWall_support, hxdef, brokenPath_coord _ _ _ _ 0 (by simp)]
      simp
    have hnt : W₀.NontrivialAt (j * W₀.normal.degree) := ⟨j, hj, le_refl _, hc⟩
    have hp : ∀ W : Wall lineB ℚ, (W ∈ 𝔇.walls ∧ x ∈ W.support ∧
        W.NontrivialAt (j * W₀.normal.degree)) = (W ∈ ({W₀} : Set (Wall lineB ℚ))) :=
      fun W => propext ⟨fun h => hW ▸ h.1, fun h => by
        obtain rfl : W = W₀ := h
        exact ⟨hW ▸ rfl, hx, hnt⟩⟩
    refine ⟨fun h => ?_, W₀.normal, fun W hWm _ => by rw [hW] at hWm; exact congrArg _ hWm,
      j, hj, ?_, ?_, hc⟩
    · have := congrFun h 1
      simp at this
      omega
    · rw [hn, wallExponent_lineNormal]
      funext i
      fin_cases i <;> simp
    · rw [finprod_congr fun W => finprod_congr_Prop (hp W) fun _ => rfl, finprod_mem_singleton,
        hn, dualNormalPairing_one_lineNormal]
      simp

/-- A bent line for `(1, 0)` at the time `Q₁`. -/
theorem oneLine_exists_bent_pos (hW : 𝔇.walls = {W₀}) (hs : W₀.support = lineWall.support)
    (hn : W₀.normal = lineNormal) (hsing : 𝔇.singularLocus = ∅) (hQ : Q 0 < 0) {j : ℕ}
    (hj : 0 < j) (hc : PowerSeries.coeff j W₀.series ≠ 0) :
    ∃ γ : MultiplierBrokenLine 𝔇 1 ![1, 0] Q, γ.finalExponent = ![1, (j : ℤ)] := by
  refine ⟨⟨[(Q 0, PowerSeries.coeff j W₀.series, ![1, (j : ℤ)])], by simp,
    isMultiplierExponent_one_fin_two _, hasMultipliers_one_lineB, ?_, List.pairwise_singleton _ _,
    by simpa using hQ, ?_, fun t _ => by rw [hsing]; exact Set.notMem_empty _⟩,
    by simp [MultiplierBrokenLine.finalExponent]⟩
  · simp [ScatteringDiagram.support, hW, hs, mem_lineWall_support, hQ.ne]
  · rw [List.isChain_pair]
    set x := brokenPath ![1, 0] (List.map (fun b : ℝ × ℚ × (Fin 2 → ℤ) => (b.1, b.2.2))
      [(Q 0, PowerSeries.coeff j W₀.series, ![1, (j : ℤ)])]) Q (Q 0) with hxdef
    have hx : x ∈ W₀.support := by
      rw [hs, mem_lineWall_support, hxdef, brokenPath_coord _ _ _ _ 0 (by simp)]
      simp
    have hnt : W₀.NontrivialAt (j * W₀.normal.degree) := ⟨j, hj, le_refl _, hc⟩
    have hp : ∀ W : Wall lineB ℚ, (W ∈ 𝔇.walls ∧ x ∈ W.support ∧
        W.NontrivialAt (j * W₀.normal.degree)) = (W ∈ ({W₀} : Set (Wall lineB ℚ))) :=
      fun W => propext ⟨fun h => hW ▸ h.1, fun h => by
        obtain rfl : W = W₀ := h
        exact ⟨hW ▸ rfl, hx, hnt⟩⟩
    refine ⟨fun h => ?_, W₀.normal, fun W hWm _ => by rw [hW] at hWm; exact congrArg _ hWm,
      j, hj, ?_, ?_, hc⟩
    · have := congrFun h 1
      simp at this
      omega
    · rw [hn, wallExponent_lineNormal]
      funext i
      fin_cases i <;> simp
    · rw [finprod_congr fun W => finprod_congr_Prop (hp W) fun _ => rfl, finprod_mem_singleton,
        hn, dualNormalPairing_one_lineNormal]
      simp

/-- The straight line for `(-1, 0)` at an end point off the line. -/
theorem oneLine_exists_straight (hW : 𝔇.walls = {W₀}) (hs : W₀.support = lineWall.support)
    (hsing : 𝔇.singularLocus = ∅) (hQ : Q 0 ≠ 0) :
    ∃ γ : MultiplierBrokenLine 𝔇 1 ![-1, 0] Q, γ.bends = [] := by
  refine ⟨⟨[], by simp, isMultiplierExponent_one_fin_two _, hasMultipliers_one_lineB, ?_,
    List.Pairwise.nil, by simp,
    List.isChain_singleton _, fun t _ => by rw [hsing]; exact Set.notMem_empty _⟩, rfl⟩
  simp [ScatteringDiagram.support, hW, hs, mem_lineWall_support, hQ]

end Lines

/-- A broken line is determined by its bends. -/
theorem MultiplierBrokenLine.eq_of_bends {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    {B : Matrix ι ex ℤ} {k : Type*} [CommRing k] {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+}
    {m₀ : ι → ℤ} {Q : ι → ℝ} {γ δ : MultiplierBrokenLine 𝔇 d m₀ Q} (h : γ.bends = δ.bends) :
    γ = δ := by
  cases γ
  cases δ
  simp only at h
  subst h
  rfl

/-- The broken lines for `(-1, 0)` of the line with the function `1 + X`: at an end point on the
negative side only the straight one, and on the positive side also one that ends with
`z ^ (-1, 1)`. -/
theorem lineDiagram_brokenLine_negOne (Q : Fin 2 → ℝ) :
    (∀ γ : MultiplierBrokenLine lineDiagram 1 ![-1, 0] Q,
      γ.bends = [] ∨ 0 < Q 0 ∧ γ.bends = [(-Q 0, 1, ![-1, 1])]) ∧
      (Q 0 ≠ 0 → ∃ γ : MultiplierBrokenLine lineDiagram 1 ![-1, 0] Q, γ.bends = []) ∧
      (0 < Q 0 → ∃ γ : MultiplierBrokenLine lineDiagram 1 ![-1, 0] Q,
        γ.finalExponent = ![-1, 1] ∧ γ.finalCoeff = 1) := by
  refine ⟨fun γ => ?_, oneLine_exists_straight rfl rfl lineDiagram_singularLocus, fun hQ => ?_⟩
  · rcases oneLine_bends (W₀ := lineWall) rfl rfl rfl γ with h | ⟨hQ, j, hj, h, hc⟩
    · exact Or.inl h
    · obtain rfl : j = 1 := by
        by_contra h1
        refine hc ?_
        simp [lineWall, PowerSeries.coeff_one, PowerSeries.coeff_X, h1, hj.ne']
      refine Or.inr ⟨hQ, ?_⟩
      simpa [lineWall] using h
  · obtain ⟨γ, he, hc⟩ := oneLine_exists_bent (W₀ := lineWall) rfl rfl rfl
      lineDiagram_singularLocus hQ one_pos (by simp [lineWall])
    exact ⟨γ, by simpa using he, by simpa [lineWall] using hc⟩

/-- With the geometric series infinitely many lines for `(-1, 0)` end at a point of the positive
side. -/
theorem geometricLineDiagram_not_finite {Q : Fin 2 → ℝ} (hQ : 0 < Q 0) :
    ¬ Finite (MultiplierBrokenLine geometricLineDiagram 1 ![-1, 0] Q) := by
  have h : ∀ j : ℕ, ∃ γ : MultiplierBrokenLine geometricLineDiagram 1 ![-1, 0] Q,
      γ.finalExponent = ![-1, ((j + 1 : ℕ) : ℤ)] := fun j => by
    obtain ⟨γ, he, -⟩ := oneLine_exists_bent (W₀ := geometricLineWall) rfl rfl rfl
      geometricLineDiagram_support.2 hQ j.succ_pos (by simp [geometricLineWall])
    exact ⟨γ, he⟩
  choose γ hγ using h
  refine not_finite_iff_infinite.2 (Infinite.of_injective γ fun i j hij => ?_)
  have h1 := congrArg (fun δ => δ.finalExponent 1) hij
  simp only [hγ] at h1
  simpa using h1

/-- With the geometric series finitely many lines for `(-1, 0)` end at a point of the negative
side. -/
theorem geometricLineDiagram_finite {Q : Fin 2 → ℝ} (hQ : Q 0 < 0) :
    Finite (MultiplierBrokenLine geometricLineDiagram 1 ![-1, 0] Q) := by
  have hnil : ∀ γ : MultiplierBrokenLine geometricLineDiagram 1 ![-1, 0] Q, γ.bends = [] := by
    intro γ
    rcases oneLine_bends (W₀ := geometricLineWall) rfl rfl rfl γ with h | ⟨h, -⟩
    · exact h
    · exact absurd h (not_lt.2 hQ.le)
  have : Subsingleton (MultiplierBrokenLine geometricLineDiagram 1 ![-1, 0] Q) :=
    ⟨fun γ δ => MultiplierBrokenLine.eq_of_bends ((hnil γ).trans (hnil δ).symm)⟩
  infer_instance

/-- With the geometric series infinitely many lines for `(1, 0)` end at a point of the negative
side. -/
theorem geometricLineDiagram_not_finite_pos {Q : Fin 2 → ℝ} (hQ : Q 0 < 0) :
    ¬ Finite (MultiplierBrokenLine geometricLineDiagram 1 ![1, 0] Q) := by
  have h : ∀ j : ℕ, ∃ γ : MultiplierBrokenLine geometricLineDiagram 1 ![1, 0] Q,
      γ.finalExponent = ![1, ((j + 1 : ℕ) : ℤ)] := fun j =>
    oneLine_exists_bent_pos (W₀ := geometricLineWall) rfl rfl rfl geometricLineDiagram_support.2 hQ
      j.succ_pos (by simp [geometricLineWall])
  choose γ hγ using h
  refine not_finite_iff_infinite.2 (Infinite.of_injective γ fun i j hij => ?_)
  have h1 := congrArg (fun δ => δ.finalExponent 1) hij
  simp only [hγ] at h1
  simpa using h1

end Cluster

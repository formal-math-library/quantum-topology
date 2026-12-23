import Canon.Geometry.Manifold.GenericMap.Graphic
import Canon.Lemmas.ComplementaryLemmas.GenericMap.CrossedArc
import Canon.Lemmas.ComplementaryLemmas.GenericMap.JoinedSurface
import Canon.Lemmas.ComplementaryLemmas.GenericMap.TripleMove
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.MorseForm
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Tests for graphics in `ℝ² × I` and movie moves
-/

namespace ComplementaryLemmas.GraphicSanity

open Set Filter GenericMap
open scoped Manifold ContDiff Topology

variable {X : Set (Fin 2 → ℝ)}

/-- Where three folds cross at one point, no two of them are tangent inside the time slice. -/
theorem pairwise_slope_ne (G : Graphic3D X) {p : Fin 3 → ℝ} {g : Fin 3 → ℝ × ℝ → ℝ}
    (hg : ∀ i, IsLocalBranchAt G.sheet p (g i))
    (h : Pairwise fun i j => fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2)) :
    Pairwise fun i j => fderiv ℝ (g i) (p 1, p 2) (1, 0) ≠ fderiv ℝ (g j) (p 1, p 2) (1, 0) := by
  intro i j hij e
  obtain ⟨k, hki, hkj⟩ := (by decide : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j) i j
  rcases (G.nondegenerate_inversion p (g i) (g j) (hg i) (hg j) (h hij)
    ![fderiv ℝ (g i) (p 1, p 2) (1, 0), 1, 0] (fun h0 => one_ne_zero (congrFun h0 1)) rfl rfl
    e).2 (g k) (hg k) with hk | hk
  exacts [h hki hk, h hkj hk]

/-- The graphic of a 2D Morse or cusp singularity lies on one side of the plane `y₁ = 0`. -/
theorem exists_side (l : SingularityType.morse2D.Index ⊕ SingularityType.cusp.Index) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      (Sum.elim SingularityType.morse2D.normalForm SingularityType.cusp.normalForm l),
        0 ≤ σ * y 1 := by
  rcases l with ε | ε
  · have h1 := CuspForm.units_sq ε.1
    have h2 := CuspForm.units_sq ε.2
    refine ⟨((ε.1 : ℤ) : ℝ), fun h => by simp [h] at h1, fun y hy => ?_⟩
    rw [Sum.elim_inl, MorseForm.normalForm_morse2D,
      MorseForm.graphic_morseF fun h => by simp [h] at h2] at hy
    rw [show y 1 = _ from hy, ← mul_assoc, ← sq, h1, one_mul]
    positivity
  · have h1 := CuspForm.units_sq ε
    refine ⟨-((ε : ℤ) : ℝ), fun h => by simp [neg_eq_zero.1 h] at h1, fun y hy => ?_⟩
    rw [Sum.elim_inr, CuspForm.normalForm_cusp, CuspForm.graphic_cuspF _ h1] at hy
    obtain ⟨s, -, h⟩ := hy
    have h2 : -((ε : ℤ) : ℝ) * y 1 = 3 * s ^ 2 := by rw [h]; linear_combination 3 * s ^ 2 * h1
    rw [h2]
    positivity

/-- A local branch of a fold surface that passes through an arc lies in the graphic. -/
theorem eventually_mem_sheet (G : Graphic3D X) {a : G.Arc} {p : Fin 3 → ℝ} (hp : p ∈ G.arc a)
    (hi : prism X (Icc 0 1) ∈ 𝓝 p) {g : ℝ × ℝ → ℝ} (hg : IsLocalBranchAt G.sheet p g) :
    ∀ᶠ u in 𝓝 (p 1, p 2), ![g u, u.1, u.2] ∈ ⋃ s, G.sheet s := by
  obtain ⟨hc, h0, s, hs, U, hU, hgU⟩ := hg
  obtain ⟨ψ, hψ, hψ0, γ, hγ, hγ0, -, -, V, hV, hT, -⟩ := G.transverse_arc s a p ⟨hs, hp⟩
  have h1 := CrossedArc.eventually_exists_mem_graph hψ hψ0 hγ hγ0 (inter_mem hU (inter_mem hV hi))
  have h2 : Tendsto (fun u : ℝ × ℝ => ![g u, u.1, u.2]) (𝓝 (p 1, p 2)) (𝓝 p) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [h0] using hc.continuousAt.tendsto
    · exact continuous_fst.tendsto (p 1, p 2)
    · exact continuous_snd.tendsto (p 1, p 2)
  filter_upwards [h1, h2.eventually hU] with u ⟨y, ⟨hyU, hyV, hyR⟩, hy, h3, h4⟩ hu
  exact mem_iUnion.2 ⟨s, hgU _ hu y ⟨hT ⟨⟨hy, hyV⟩, hyR⟩, hyU⟩ h3 h4 rfl⟩

/-- At most one fold surface passes through a point of an arc. -/
theorem fderiv_eq_of_mem_arc (G : Graphic3D X) {a : G.Arc} {p : Fin 3 → ℝ} (hp : p ∈ G.arc a)
    (hi : prism X (Icc 0 1) ∈ 𝓝 p) {g g' : ℝ × ℝ → ℝ} (hg : IsLocalBranchAt G.sheet p g)
    (hg' : IsLocalBranchAt G.sheet p g') :
    fderiv ℝ g (p 1, p 2) = fderiv ℝ g' (p 1, p 2) := by
  obtain ⟨s, hs, -⟩ := hg.2.2
  obtain ⟨ψ, hψ, hψ0, γ, hγ, hγ0, -, -, V, hV, -, hS, -⟩ := G.transverse_arc s a p ⟨hs, hp⟩
  obtain ⟨σ, hσ, hσ'⟩ := exists_side (G.arcLabel a)
  refine CrossedArc.fderiv_eq hψ hψ0 (hγ.differentiable (by simp) 0) hσ hσ' (S := ⋃ s, G.sheet s) ?_
    (hg.1.differentiableAt (by simp)) hg.2.1 (eventually_mem_sheet G hp hi hg)
    (hg'.1.differentiableAt (by simp)) hg'.2.1 (eventually_mem_sheet G hp hi hg')
  filter_upwards [hV, hi] with q hqV hqR hq
  exact (hS.subset ⟨⟨.inl (.inl hq), hqV⟩, hqR⟩).1.1

/-- The elementary changes of a movie at the point `p`: a labelled point, three folds that cross, a
fold that passes through an arc, and two folds that are tangent inside the time slice. -/
def changeAt (G : Graphic3D X) (p : Fin 3 → ℝ) : Fin 4 → Prop :=
  ![p ∈ G.point,
    ∃ g : Fin 3 → ℝ × ℝ → ℝ, (∀ i, IsLocalBranchAt G.sheet p (g i)) ∧
      Pairwise fun i j => fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2),
    ∃ s a, p ∈ G.sheet s ∩ G.arc a,
    ∃ g g', IsLocalBranchAt G.sheet p g ∧ IsLocalBranchAt G.sheet p g' ∧
      fderiv ℝ g (p 1, p 2) ≠ fderiv ℝ g' (p 1, p 2) ∧
        fderiv ℝ g (p 1, p 2) (1, 0) = fderiv ℝ g' (p 1, p 2) (1, 0)]

theorem inversion_iff {L L' : ℝ × ℝ →L[ℝ] ℝ} : (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ v 2 = 0 ∧
    v 0 = L (v 1, v 2) ∧ v 0 = L' (v 1, v 2)) ↔ L (1, 0) = L' (1, 0) := by
  constructor
  · rintro ⟨v, hv, h2, h0, h0'⟩
    have e (L : ℝ × ℝ →L[ℝ] ℝ) : L (v 1, v 2) = v 1 * L (1, 0) := by
      rw [← smul_eq_mul, ← map_smul, Prod.smul_mk, h2]
      simp
    rw [e] at h0 h0'
    refine mul_left_cancel₀ (fun h1 => hv ?_) (h0.symm.trans h0')
    ext i
    fin_cases i
    exacts [by simpa [h1] using h0, h1, h2]
  · exact fun h => ⟨![L (1, 0), 1, 0], fun h0 => one_ne_zero (congrFun h0 1), rfl, rfl, h⟩

/-- In a movie move a fold surface can pass through an arc only off the boundary of the box. -/
theorem prism_mem_nhds (M : MovieMove) {p : Fin 3 → ℝ} {s : M.Sheet} {a : M.Arc}
    (hp : p ∈ M.sheet s ∩ M.arc a) : prism (Icc 0 1) (Icc 0 1) ∈ 𝓝 p := by
  have hX : p ∈ prism (Icc 0 1) (Icc 0 1) := M.subset (.inl (.inl (mem_iUnion.2 ⟨s, hp.1⟩)))
  obtain ⟨β, γ, H, hH⟩ := M.relative
  have hF : p ∉ prism (frontier (Icc 0 1)) univ := by
    have h := H.2.2.2.2.2.2.1
    rw [hH] at h
    exact h.notMem_of_mem_left (.inr (.inl ⟨s, a, hp⟩))
  have ht (j : Fin 2) : p 2 ≠ ((j : ℕ) : ℝ) := by
    intro h
    have e : ![p 0, p 1, ((j : ℕ) : ℝ)] = p := by
      ext i
      fin_cases i
      exacts [rfl, rfl, h.symm]
    have h1 : ![p 0, p 1] ∈ (M.ends j).foldLocus (M.sheetIndex s) := by
      rw [← M.ends_fold j]
      exact (show ![p 0, p 1, ((j : ℕ) : ℝ)] ∈ ⋃ (t) (_ : M.sheetIndex t = M.sheetIndex s),
        M.sheet t from e.symm ▸ mem_iUnion₂.2 ⟨s, rfl, hp.1⟩)
    obtain ⟨c, -, hc⟩ := mem_iUnion₂.1 h1
    refine ((M.ends j).disjoint c).notMem_of_mem_left hc ?_
    have h2 (l) (hl : M.arcLabel a = l) : ![p 0, p 1, ((j : ℕ) : ℝ)] ∈
        ⋃ (a) (_ : M.arcLabel a = l), M.arc a := e.symm ▸ mem_iUnion₂.2 ⟨a, hl, hp.2⟩
    rcases hl : M.arcLabel a with i | i
    · exact .inl ((M.ends_morse j i).subset (h2 _ hl)).choose
    · exact .inr ((M.ends_cusp j i).subset (h2 _ hl)).choose
  have h1 : ∀ᶠ y in 𝓝 p, ![y 0, y 1] ∈ Icc (0 : Fin 2 → ℝ) 1 := by
    refine (show Continuous fun y : Fin 3 → ℝ => ![y 0, y 1] by fun_prop).continuousAt ?_
    rw [← mem_interior_iff_mem_nhds, ← self_sdiff_frontier]
    exact ⟨hX.1, fun h => hF ⟨h, trivial⟩⟩
  have h2 : ∀ᶠ y in 𝓝 p, y 2 ∈ Icc (0 : ℝ) 1 :=
    (continuous_apply (2 : Fin 3)).continuousAt (Icc_mem_nhds
      (hX.2.1.lt_of_ne (by simpa using (ht 0).symm)) (hX.2.2.lt_of_ne (by simpa using ht 1)))
  exact h1.and h2

/-- A movie move consists of a single elementary change, of one of the four kinds. -/
theorem existsUnique_changeAt (M : MovieMove) :
    ∃! x : (Fin 3 → ℝ) × Fin 4, changeAt M.toGraphic3D x.1 x.2 := by
  obtain ⟨p, hp⟩ := M.event
  have hall (q : Fin 3 → ℝ) :
      (∃ i, changeAt M.toGraphic3D q i) ↔ q = p := by
    rw [← mem_singleton_iff, ← hp]
    simp only [multijetEvents, inversion_iff]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      exacts [.inl hi, .inr (.inl hi), .inr (.inr (.inl hi)), .inr (.inr (.inr hi))]
    · rintro (h | h | h | h)
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  have hdis {i j : Fin 4} (hi : changeAt M.toGraphic3D p i) (hj : changeAt M.toGraphic3D p j)
      (hij : i < j) : False := by
    have hpt (h : p ∈ M.point) (h' : p ∈ ⋃ s, M.sheet s) : False :=
      M.disjoint_point.notMem_of_mem_left (.inl h') h
    have hsh {g : ℝ × ℝ → ℝ} (hg : IsLocalBranchAt M.sheet p g) : p ∈ ⋃ s, M.sheet s :=
      mem_iUnion.2 ⟨_, hg.2.2.choose_spec.1⟩
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · obtain ⟨g, hg, -⟩ := hj
      exact hpt hi (hsh (hg 0))
    · obtain ⟨s, a, hs⟩ := hj
      exact hpt hi (mem_iUnion.2 ⟨s, hs.1⟩)
    · obtain ⟨g, -, hg, -⟩ := hj
      exact hpt hi (hsh hg)
    · obtain ⟨g, hg, h⟩ := hi
      obtain ⟨s, a, hs⟩ := hj
      exact h (show (0 : Fin 3) ≠ 1 by decide)
        (fderiv_eq_of_mem_arc _ hs.2 (prism_mem_nhds M hs) (hg 0) (hg 1))
    · obtain ⟨g, hg, h⟩ := hi
      obtain ⟨f, f', hf, hf', hne, he⟩ := hj
      obtain ⟨v, hv, h2, h0, h0'⟩ := inversion_iff.2 he
      have h3 (i : Fin 3) := (M.nondegenerate_inversion p f f' hf hf' hne v hv h2 h0 h0').2 _ (hg i)
      have h01 := h (show (0 : Fin 3) ≠ 1 by decide)
      have h02 := h (show (0 : Fin 3) ≠ 2 by decide)
      have h12 := h (show (1 : Fin 3) ≠ 2 by decide)
      rcases h3 0 with e0 | e0 <;> rcases h3 1 with e1 | e1 <;> rcases h3 2 with e2 | e2 <;>
        simp_all
    · obtain ⟨s, a, hs⟩ := hi
      obtain ⟨f, f', hf, hf', hne, -⟩ := hj
      exact hne (fderiv_eq_of_mem_arc _ hs.2 (prism_mem_nhds M hs) hf hf')
  obtain ⟨i, hi⟩ := (hall p).2 rfl
  refine ⟨(p, i), hi, fun ⟨q, j⟩ hj => ?_⟩
  obtain rfl := (hall q).1 ⟨j, hj⟩
  rcases lt_trichotomy i j with h | h | h
  exacts [(hdis hi hj h).elim, h ▸ rfl, (hdis hj hi h).elim]

/-- The three folds `y₀ = 0`, `y₀ = y₁² - (y₂ - 1/2)` and `y₀ = y₁`. The first two are tangent
inside the time slice at the point `(0, 0, 1/2)`, through which the third one passes too. -/
noncomputable def tangentFolds : Fin 3 → ℝ × ℝ → ℝ :=
  ![fun _ => 0, fun u => u.1 ^ 2 - (u.2 - 1 / 2), fun u => u.1]

/-- Non-example: in no graphic do these three folds cross at that point. -/
theorem not_exists_tangentFolds : ¬ ∃ G : Graphic3D (univ : Set (Fin 2 → ℝ)),
    ∀ i, IsLocalBranchAt G.sheet ![0, 0, 1 / 2] (tangentFolds i) := by
  rintro ⟨G, hG⟩
  have h0 : HasFDerivAt (tangentFolds 0) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 1 / 2) := hasFDerivAt_const 0 _
  have h1 : HasFDerivAt (tangentFolds 1) (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1 / 2) := by
    have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (1 / 2 : ℝ)))).pow 2).fun_sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (1 / 2 : ℝ)))).sub_const (1 / 2))
    simpa [tangentFolds] using h
  have h2 : HasFDerivAt (tangentFolds 2) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1 / 2) :=
    hasFDerivAt_fst
  have e (i : Fin 3) : fderiv ℝ (tangentFolds i) (0, 1 / 2) =
      ![0, -ContinuousLinearMap.snd ℝ ℝ ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ] i := by
    fin_cases i
    exacts [h0.fderiv, h1.fderiv, h2.fderiv]
  have h01 := pairwise_slope_ne G hG (p := ![0, 0, 1 / 2]) ?_ (show (0 : Fin 3) ≠ 1 by decide)
  · refine h01 ?_
    show fderiv ℝ (tangentFolds 0) (0, 1 / 2) (1, 0) = fderiv ℝ (tangentFolds 1) (0, 1 / 2) (1, 0)
    rw [e, e]
    simp
  · intro i j hij he
    have he : fderiv ℝ (tangentFolds i) (0, 1 / 2) = fderiv ℝ (tangentFolds j) (0, 1 / 2) := he
    rw [e, e] at he
    have ha := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) he
    have hb := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) he
    fin_cases i <;> fin_cases j <;> simp at hij ha hb

/-- Example: three strands run up the unit square, and the third one passes over the crossing of the
other two. This is a movie move whose elementary change is a triple crossing. -/
theorem exists_tripleCrossing : ∃ M : MovieMove, ∃ p, changeAt M.toGraphic3D p 1 := by
  refine ⟨TripleMove.move, TripleMove.centre, TripleMove.branch,
    fun i => TripleMove.isLocalBranchAt (TripleMove.centre_mem i), fun i j hij h => hij ?_⟩
  have hc := TripleMove.mem_square (TripleMove.centre_mem 0).2
  rw [(TripleMove.hasFDerivAt_branch i _).fderiv, (TripleMove.hasFDerivAt_branch j _).fderiv] at h
  have h := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) h
  exact TripleMove.slopeAt_injective hc (by simpa [TripleMove.branchSlope] using h)

/-- Example: a fold surface that crosses a line of cusps on which it ends. -/
theorem exists_crosses_own_end : ∃ (G : Graphic3D CuspPlane.half) (s : G.Sheet) (a : G.Arc)
    (p : Fin 3 → ℝ), (G.arcLabel a).isRight ∧ p ∈ G.sheet s ∩ G.arc a ∧
      G.arc a ⊆ closure (G.sheet s) :=
  CuspPlane.exists_crosses_own_end

end ComplementaryLemmas.GraphicSanity

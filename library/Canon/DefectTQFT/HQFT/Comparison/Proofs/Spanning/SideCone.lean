/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.PushedCycle
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SideBox
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FreeTriangles
import Canon.Lemmas.FurtherProofs.Exterior.BoxChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedCells

/-!
# The sign of a free face on the side of a box

A system of tetrahedra lies outside a box.  A free face that lies near one of its points on a side
of the box is the base of a tetrahedron that goes into the box.  With the sign of the face this
tetrahedron continues the chain of the system across the side, so it is a local cycle of the
manifold there, and the sign is the turn of the face seen in the box.

## Main results

* `FieldTheoryResults.CutExterior.outgoing_eq_of_sideBox`: the sign of such a face.
* `FieldTheoryResults.CutExterior.outgoing_eq_of_side`: the sign for the box of an arc of a ribbon graph.
-/

open Set Function Filter AlgebraicTopology Module CategoryTheory TensorCat DefectTQFT
open HQFTExterior (graphBody exists_boxChart)
open FieldTheoryResults.SurgeryHQFT FurtherProofs.HQFTComparison
open RibbonGraphB (spaceOrientation finrank_space)
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior

/-- A chain avoiding a point avoids a neighbourhood of it. -/
theorem exists_isOpen_avoiding {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ}
    {c : singularChain M n} {p : M} (hc : c ∈ singularChainsIn M {p}ᶜ n) :
    ∃ V, IsOpen V ∧ p ∈ V ∧ c ∈ singularChainsIn M Vᶜ n := by
  refine ⟨(⋃ σ ∈ c.support, range (SingularSimplex.toMap σ))ᶜ, ?_, ?_, ?_⟩
  · exact (c.support.finite_toSet.isClosed_biUnion fun σ _ =>
      (isCompact_range (SingularSimplex.toMap σ).continuous).isClosed).isOpen_compl
  · simp only [mem_compl_iff, mem_iUnion, mem_range, not_exists]
    exact fun σ hσ t e => (mem_singularChainsIn_iff c).1 hc σ hσ t e
  · rw [compl_compl]
    exact (mem_singularChainsIn_iff c).2 fun σ hσ t => mem_biUnion hσ (mem_range_self t)

/-- The point of the base under a point of the tetrahedron with its top over `q₀`. -/
def coneBase (q₀ : stdSimplex ℝ (Fin 3)) : C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 3)) where
  toFun y := ⟨fun i => y i.castSucc + y (3 : Fin 4) * q₀ i,
    fun i => add_nonneg (y.2.1 _) (mul_nonneg (y.2.1 _) (q₀.2.1 i)), by
      show ∑ i : Fin 3, ((y i.castSucc : ℝ) + y (3 : Fin 4) * q₀ i) = 1
      have h := stdSimplex.sum_eq_one y
      rw [Fin.sum_univ_castSucc] at h
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, stdSimplex.sum_eq_one q₀, mul_one]
      exact h⟩
  continuous_toFun := by
    have h : ∀ l, Continuous fun y : stdSimplex ℝ (Fin 4) => (y l : ℝ) := fun l =>
      (continuous_apply l).comp continuous_subtype_val
    exact (continuous_pi fun i : Fin 3 => (h i.castSucc).add ((h 3).mul
      continuous_const)).subtype_mk _

/-- The only zero coordinate of an inner point of a face. -/
theorem eq_of_map_succAbove_eq_zero {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) {i j : Fin 4}
    (h : stdSimplex.map i.succAbove q j = 0) : j = i := by
  by_contra hne
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne
  exact (hq l).ne' ((stdSimplex.map_succAbove_apply i q l).symm.trans h)

theorem card_zero_map_succAbove_le_one {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) (i : Fin 4) :
    (Finset.univ.filter fun j => stdSimplex.map i.succAbove q j = 0).card ≤ 1 :=
  Finset.card_le_one.2 fun _ hj _ hj' =>
    (eq_of_map_succAbove_eq_zero hq (Finset.mem_filter.1 hj).2).trans
      (eq_of_map_succAbove_eq_zero hq (Finset.mem_filter.1 hj').2).symm

theorem coneBase_apply (q₀ : stdSimplex ℝ (Fin 3)) (y : stdSimplex ℝ (Fin 4)) (i : Fin 3) :
    (coneBase q₀ y i : ℝ) = y i.castSucc + y (3 : Fin 4) * q₀ i :=
  rfl

section

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {O : Manifold.Orientation (𝓡∂ 3) N} {Y : Type} [TopologicalSpace Y]
  {Z : Set Y} {T : TetraSystem Y Z} {f : C(Y, N)} {body : Set N} {a : Fin T.card × Fin 4}
  {e : ℝ × ℝ × ℝ → N} {σ : ℝ} {b : Bool} {H : Set (ℝ × ℝ × ℝ)} {q₀ : stdSimplex ℝ (Fin 3)}
  {F : ℂ → ℂ}

/-- **The sign of a free face on a side of a box** `e`, for a system outside a set that near a point
of the face consists of the box. -/
theorem outgoing_eq_of_sideBox (hf : Injective f) (hrange : Disjoint (range f) (interior body))
    (hcyc : ∀ U ⊆ bodyᶜ ∩ (𝓡∂ 3).interior N, IsOpen U → U.Nonempty →
      ∃ x ∈ U, Manifold.IsLocalCycleAt O (singularChainPush 3 f T.chain) x)
    (ha : T.mate a = none) (hbody : ∀ q, f (FieldTheoryResults.Orbifold.faceMapping T a q) ∈ body)
    (hσ : σ = 1 ∨ σ = -1)
    (hH : ∀ u ∈ besideAxis σ, ∀ t ∈ Icc (0 : ℝ) 1, sideBox σ b u + (-(σ / 2) * t, 0, 0) ∈ H)
    (hc : ContinuousOn e H) (hi : InjOn e H) (hm : MapsTo e H body) (hq₀ : ∀ i, 0 < q₀ i)
    (o : C(stdSimplex ℝ (Fin 3), ℂ))
    (hg : ∀ᶠ q in 𝓝 q₀, f (FieldTheoryResults.Orbifold.faceMapping T a q) = e (sideBox σ b (o q)))
    (hF : ∀ᶠ q in 𝓝 q₀, o q = F ⟨q 1, q 2⟩) (hd : DifferentiableAt ℝ F ⟨q₀ 1, q₀ 2⟩)
    (ho : F ⟨q₀ 1, q₀ 2⟩ ∈ besideAxis σ) (hdet : (fderiv ℝ F ⟨q₀ 1, q₀ 2⟩).det ≠ 0)
    (hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ e (sideBox σ b (F ⟨q₀ 1, q₀ 2⟩)))
    (hor : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt O e
      (sideBox σ b (F ⟨q₀ 1, q₀ 2⟩)))
    (hnear : ∀ᶠ p in 𝓝 (sideBox σ b (F ⟨q₀ 1, q₀ 2⟩)), e p ∈ body ↔ p.1 ∈ Icc (0 : ℝ) 1) :
    T.outgoing a = decide (0 < sheetSign b * (fderiv ℝ F ⟨q₀ 1, q₀ 2⟩).det) := by
  classical
  set u₀ : ℂ := ⟨q₀ 1, q₀ 2⟩
  set g : C(stdSimplex ℝ (Fin 3), N) := f.comp (T.triangle a)
  set p := g q₀ with hp
  -- the points of the face over the side
  have hu : Continuous fun q : stdSimplex ℝ (Fin 3) => (⟨q 1, q 2⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_subtype_val)).mul
        continuous_const)
  have huinj : Injective fun q : stdSimplex ℝ (Fin 3) => (⟨q 1, q 2⟩ : ℂ) := fun q q' h => by
    have h₁ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    have hs := stdSimplex.sum_eq_one q
    have hs' := stdSimplex.sum_eq_one q'
    rw [Fin.sum_univ_three] at hs hs'
    simp only at h₁ h₂
    refine Subtype.ext (funext fun i => ?_)
    show (q i : ℝ) = q' i
    fin_cases i
    exacts [show (q 0 : ℝ) = q' 0 by linarith, h₁, h₂]
  have hoq₀ : o q₀ = F u₀ := hF.self_of_nhds
  have hmem : ∀ᶠ q in 𝓝 q₀, o q ∈ besideAxis σ :=
    o.continuous.continuousAt.eventually_mem
      (hoq₀.symm ▸ (isOpen_besideAxis σ).mem_nhds ho)
  have hall := hg.and (hF.and hmem)
  rw [(hu.isClosedEmbedding huinj).isInducing.nhds_eq_comap] at hall
  obtain ⟨t, ht, hts⟩ := mem_comap.1 hall
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ht
  have hball : ∀ q : stdSimplex ℝ (Fin 3), ‖(⟨q 1, q 2⟩ : ℂ) - u₀‖ ≤ r → g q = e (sideBox σ b (o q))
      ∧ o q = F ⟨q 1, q 2⟩ ∧ o q ∈ besideAxis σ := fun q hq =>
    hts (hrt (mem_closedBall_iff_norm.2 hq))
  set B := sideBox σ b (F u₀)
  have hpB : p = e B := by
    rw [hp, (hball q₀ (by simpa [u₀] using hr.le)).1, hoq₀]
  have hadd₀ : ∀ z : ℝ × ℝ × ℝ, z + (-(σ / 2) * 0, 0, 0) = z := fun z => by simp [Prod.ext_iff]
  -- the face is injective at the point
  have hgp : ∀ q, g q = p → q = q₀ := fun q h => by
    have h' := hf h
    rcases T.cell_injective a.1 a.1 _ _ (card_zero_map_succAbove_le_one hq₀ a.2) h'.symm
      with ⟨-, e'⟩ | ⟨j, j', hm, hj, -, -⟩
    · refine Subtype.ext (funext fun l => ?_)
      have := congrArg (fun z : stdSimplex ℝ (Fin 4) => (z (a.2.succAbove l) : ℝ)) e'
      exact ((stdSimplex.map_succAbove_apply a.2 q₀ l).symm.trans (this.trans
        (stdSimplex.map_succAbove_apply a.2 q l))).symm
    · rw [eq_of_map_succAbove_eq_zero hq₀ hj, ha] at hm
      cases hm
  -- the tetrahedron into the box
  set W : stdSimplex ℝ (Fin 4) → ℂ := fun y => ⟨y 1 + y 3 * q₀ 1, y 2 + y 3 * q₀ 2⟩
  have hWb : ∀ y, (⟨coneBase q₀ y 1, coneBase q₀ y 2⟩ : ℂ) = W y := fun y => rfl
  have hWc : Continuous W := hu.comp (coneBase q₀).continuous
  set χ : stdSimplex ℝ (Fin 4) → ℝ :=
    fun y => y 3 * max 0 (1 - ‖W y - u₀‖ ^ 2 / r ^ 2) with hχdef
  have hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1 := fun y => by
    have h₁ : 0 ≤ ‖W y - u₀‖ ^ 2 / r ^ 2 := by positivity
    refine ⟨mul_nonneg (y.2.1 _) (le_max_left _ _), ?_⟩
    exact mul_le_one₀ (stdSimplex.le_one y 3) (le_max_left _ _)
      (max_le zero_le_one (by linarith))
  have hχc : Continuous χ := ((continuous_apply _).comp continuous_subtype_val).mul
    (continuous_const.max (continuous_const.sub
      (((hWc.sub continuous_const).norm.pow 2).div_const _)))
  have hzero : ∀ y, ‖W y - u₀‖ = r → χ y = 0 := fun y h => by
    simp [χ, h, div_self (pow_ne_zero 2 hr.ne')]
  let G : C(stdSimplex ℝ (Fin 4), N) :=
    ⟨fun y => if ‖W y - u₀‖ ≤ r then
        e (sideBox σ b (o (coneBase q₀ y)) + (-(σ / 2) * χ y, 0, 0))
      else g (coneBase q₀ y), by
      have hin : ∀ y ∈ {y | ‖W y - u₀‖ ≤ r}, o (coneBase q₀ y) ∈ besideAxis σ := fun y hy =>
        (hball _ (by rw [hWb]; exact hy)).2.2
      refine continuous_if_le (hWc.sub continuous_const).norm continuous_const ?_
        (g.continuous.comp (coneBase q₀).continuous).continuousOn fun y hy => ?_
      · exact hc.comp
          (((continuousOn_sideBox σ b).comp
            (o.continuous.comp (coneBase q₀).continuous).continuousOn
            hin).add ((continuous_const.mul hχc).prodMk
              (continuous_const.prodMk continuous_const)).continuousOn)
          fun y hy => hH _ (hin y hy) _ (hχ y)
      · rw [hzero y hy, hadd₀, (hball _ (by rw [hWb]; exact hy.le)).1]⟩
  have hG₁ : ∀ y, ‖W y - u₀‖ ≤ r →
      G y = e (sideBox σ b (o (coneBase q₀ y)) + (-(σ / 2) * χ y, 0, 0)) := fun y h => if_pos h
  have hG₂ : ∀ y, r < ‖W y - u₀‖ → G y = g (coneBase q₀ y) := fun y h => if_neg h.not_ge
  have hGbody : ∀ y, G y ∈ body := fun y => by
    rcases le_or_gt ‖W y - u₀‖ r with h | h
    · rw [hG₁ y h]
      exact hm (hH _ (hball _ (by rwa [hWb])).2.2 _ (hχ y))
    · rw [hG₂ y h]
      exact hbody _
  -- the only points over the points next to the side
  have hover : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖W y - u₀‖ ≤ r →
      G y = e (B + (-(σ / 2) * t, 0, 0)) → coneBase q₀ y = q₀ ∧ (y 3 : ℝ) = t := by
    intro t ht y hy h
    obtain ⟨hgy, -, hoy⟩ := hball _ (by rw [hWb]; exact hy :
      ‖(⟨coneBase q₀ y 1, coneBase q₀ y 2⟩ : ℂ) - u₀‖ ≤ r)
    rw [hG₁ y hy] at h
    have h' := hi (hH _ hoy _ (hχ y)) (hH _ ho t ht) h
    have e₁ := congrArg Prod.fst h'
    have e₂ := congrArg Prod.snd h'
    simp only [Prod.fst_add, Prod.snd_add] at e₁ e₂
    have hside : sideBox σ b (o (coneBase q₀ y)) = B :=
      Prod.ext rfl (add_right_cancel e₂)
    have hq : coneBase q₀ y = q₀ := hgp _ (by rw [hgy, hside, hpB])
    refine ⟨hq, ?_⟩
    have hWy : W y = u₀ := by rw [← hWb y, hq]
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hχt : χ y = t := by
      have e₁' : -(σ / 2) * χ y = -(σ / 2) * t := add_left_cancel e₁
      exact mul_left_cancel₀ (neg_ne_zero.2 (div_ne_zero hσ0 two_ne_zero)) e₁'
    simpa [χ, hWy] using hχt
  have hGp : ∀ y, G y = p → ∀ i : Fin 3, 0 < y i.castSucc := fun y h i => by
    rcases le_or_gt ‖W y - u₀‖ r with hy | hy
    · obtain ⟨hq, h3⟩ := hover 0 ⟨le_rfl, zero_le_one⟩ y hy (by rw [h, hpB, hadd₀])
      have := coneBase_apply q₀ y i
      rw [hq, h3, zero_mul, add_zero] at this
      exact this ▸ hq₀ i
    · rw [hG₂ y hy] at h
      rw [← hWb, hgp _ h, sub_self, norm_zero] at hy
      exact absurd hy hr.not_gt
  -- the boundary of the continued chain keeps off the point
  set ε : ℤ := if T.outgoing a then 1 else -1 with hε
  set A := singularChainPush 3 f T.chain
  set Bch : singularChain N 3 := Finsupp.single (SingularSimplex.ofMap G) 1 with hBch
  have hG3 : G.comp ⟨stdSimplex.map (3 : Fin 4).succAbove, stdSimplex.continuous_map _⟩ = g := by
    refine ContinuousMap.ext fun q => ?_
    show G (stdSimplex.map (3 : Fin 4).succAbove q) = g q
    set y : stdSimplex ℝ (Fin 4) := stdSimplex.map (3 : Fin 4).succAbove q
    have h3 : (y 3 : ℝ) = 0 := stdSimplex.map_succAbove_apply_self _ _
    have hq : coneBase q₀ y = q := Subtype.ext (funext fun i => by
      show (coneBase q₀ y i : ℝ) = q i
      rw [coneBase_apply, h3, zero_mul, add_zero, ← Fin.succAbove_last_apply]
      exact stdSimplex.map_succAbove_apply _ q i)
    rcases le_or_gt ‖W y - u₀‖ r with hy | hy
    · rw [hG₁ y hy, show χ y = 0 by simp [χ, h3], hadd₀, hq,
        (hball q (by rwa [← hWb, hq] at hy)).1]
    · rw [hG₂ y hy, hq]
  have hbd : singularChainBoundary N 3 (A + ε • Bch) ∈ singularChainsIn N {p}ᶜ (3 - 1) := by
    have h₁ : singularChainBoundary N 3 A - Finsupp.single (SingularSimplex.ofMap g) ε ∈
        singularChainsIn N {p}ᶜ 2 := by
      rw [singularChainBoundary_singularChainPush, ← singularChainPush_single_ofMap, ← map_sub]
      refine singularChainPush_mem_singularChainsIn _ f (T := {p}ᶜ)
        (S := {T.triangle a q₀}ᶜ) (fun z hz e => hz (hf e))
        (FieldTheoryResults.RimSystem.boundary_chain_sub_single_mem T ha
          (card_zero_map_succAbove_le_one hq₀ a.2))
    have h₂ : singularChainBoundary N 3 Bch + Finsupp.single (SingularSimplex.ofMap g) 1 ∈
        singularChainsIn N {p}ᶜ 2 := by
      rw [hBch, singularChainBoundary_single_eq_sum_single, Fin.sum_univ_castSucc]
      simp only [SingularSimplex.δ_ofMap, show (Fin.last 3 : Fin 4) = 3 from rfl, hG3]
      rw [add_assoc, ← Finsupp.single_add,
        show (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) * 1 + 1 = 0 by norm_num, Finsupp.single_zero, add_zero]
      refine Submodule.sum_mem _ fun i _ => single_mem_singularChainsIn_of_forall_mem _
        (fun q => mem_compl_singleton_iff.2 fun h => ?_) _
      rw [SingularSimplex.toMap_ofMap] at h
      exact (hGp _ h i).ne' (stdSimplex.map_succAbove_apply_self _ _)
    have h₃ : singularChainBoundary N 3 (A + ε • Bch) =
        (singularChainBoundary N 3 A - Finsupp.single (SingularSimplex.ofMap g) ε) +
          ε • (singularChainBoundary N 3 Bch + Finsupp.single (SingularSimplex.ofMap g) 1) := by
      rw [map_add, map_smul, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
    rw [h₃]
    exact Submodule.add_mem _ h₁ (Submodule.smul_mem _ _ h₂)
  -- a connected neighbourhood
  obtain ⟨V, hV, hpV, hVb⟩ := exists_isOpen_avoiding hbd
  have hev := hnear.and (hor.eventually (hloc.contMDiffAt.of_le (by simp)))
  have hVB : ∀ᶠ y in 𝓝 B, e y ∈ V :=
    hloc.contMDiffAt.continuousAt.eventually_mem (hV.mem_nhds (hpB ▸ hpV))
  obtain ⟨Φ, hBΦ, hΦ⟩ := hloc
  obtain ⟨δ, hδ, hδsub⟩ := Metric.eventually_nhds_iff_ball.1
    ((hev.and hVB).and (Φ.open_source.eventually_mem hBΦ))
  have hopen : ∀ U ⊆ Metric.ball B δ, IsOpen U → IsOpen (e '' U) := fun U hU hUo => by
    rw [(hΦ.mono fun y hy => (hδsub y (hU hy)).2).image_eq]
    exact Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hUo
      fun y hy => (hδsub y (hU hy)).2
  have hdiff : ∀ y ∈ Metric.ball B δ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ e y :=
    fun y hy => ⟨Φ, (hδsub y hy).2, hΦ⟩
  set s : ℝ := min δ 1 / 2 with hs
  have hs₀ : 0 < s := by positivity
  have hs₁ : s < 1 := by linarith [min_le_right δ 1]
  have hsδ : s < δ := by linarith [min_le_left δ 1]
  have hball' : ∀ c : ℝ, |c| ≤ s / 2 → B + (c, 0, 0) ∈ Metric.ball B δ := fun c hc => by
    rw [Metric.mem_ball, dist_self_add_left]
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, max_self]
    rw [max_eq_left (abs_nonneg c)]
    linarith
  have habs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hin₁ : B + (-(σ / 2) * s, 0, 0) ∈ Metric.ball B δ := hball' _ (by
    rw [abs_mul, abs_neg, abs_div, habs, abs_of_pos hs₀]; norm_num; linarith)
  have hin₂ : B + (σ / 2 * s, 0, 0) ∈ Metric.ball B δ := hball' _ (by
    rw [abs_mul, abs_div, habs, abs_of_pos hs₀]; norm_num; linarith)
  set Ω := e '' Metric.ball B δ with hΩdef
  have hΩ : IsOpen Ω := hopen _ subset_rfl Metric.isOpen_ball
  have hΩc : IsPreconnected Ω := (convex_ball B δ).isPreconnected.image e
    fun y hy => (hdiff y hy).contMDiffAt.continuousAt.continuousWithinAt
  have hΩi : ∀ z ∈ Ω, (𝓡∂ 3).IsInteriorPoint z := by
    rintro _ ⟨y, hy, rfl⟩
    exact ((hdiff y hy).contMDiffAt.mdifferentiableAt
      (by simp)).isInteriorPoint_of_surjective_mfderiv
        ((hdiff y hy).mfderivToContinuousLinearEquiv (by simp)).surjective
          BoundarylessManifold.isInteriorPoint
  -- a point outside
  obtain ⟨x', ⟨y', ⟨hy', hyout⟩, rfl⟩, hA⟩ := hcyc
    (e '' (Metric.ball B δ ∩ {y | y.1 ∉ Icc (0 : ℝ) 1}))
    (by
      rintro _ ⟨y, ⟨hy, hyout⟩, rfl⟩
      exact ⟨fun h => hyout ((hδsub y hy).1.1.1.1 h), hΩi _ (mem_image_of_mem e hy)⟩)
    (hopen _ inter_subset_left (Metric.isOpen_ball.inter
      (isClosed_Icc.isOpen_compl.preimage continuous_fst)))
    (Nonempty.image e ⟨_, hin₂, fun h => by
      simp only [B, Prod.fst_add, sideBox, mem_Icc] at h
      rcases hσ with rfl | rfl <;> linarith [h.1, h.2]⟩)
  have hx'body : e y' ∉ body := fun h => hyout ((hδsub y' hy').1.1.1.1 h)
  -- a point in the box
  set x₀ := e (B + (-(σ / 2) * s, 0, 0)) with hx₀def
  have hx₀i : x₀ ∈ interior body := by
    refine mem_interior.2 ⟨e '' (Metric.ball B δ ∩ {y | y.1 ∈ Ioo (0 : ℝ) 1}), ?_,
      hopen _ inter_subset_left (Metric.isOpen_ball.inter (isOpen_Ioo.preimage continuous_fst)),
        mem_image_of_mem _ ⟨hin₁, ?_⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (hδsub y hy.1).1.1.1.2 (Ioo_subset_Icc_self hy.2)
    · show 1 / 2 + σ / 2 + -(σ / 2) * s ∈ Ioo (0 : ℝ) 1
      rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hx₀r : x₀ ∉ range f := fun h => disjoint_left.1 hrange h hx₀i
  have hsum₀ : (q₀ 0 : ℝ) + q₀ 1 + q₀ 2 = 1 := by
    have := stdSimplex.sum_eq_one q₀
    rwa [Fin.sum_univ_three] at this
  let y₀ : stdSimplex ℝ (Fin 4) := ⟨![(1 - s) * q₀ 0, (1 - s) * q₀ 1, (1 - s) * q₀ 2, s],
    fun i => by
      fin_cases i <;> simp [hs₀.le, hs₁.le, mul_nonneg],
    by rw [Fin.sum_univ_four]; simp; linear_combination (1 - s) * hsum₀⟩
  have hy₀3 : (y₀ 3 : ℝ) = s := rfl
  have hy₀l : ∀ l : Fin 3, (y₀ l.castSucc : ℝ) = (1 - s) * q₀ l := fun l => by
    fin_cases l <;> rfl
  have hy₀pos : ∀ i, 0 < y₀ i := fun i => by
    induction i using Fin.lastCases with
    | last => exact hy₀3.symm ▸ hs₀
    | cast l => exact hy₀l l ▸ mul_pos (sub_pos.2 hs₁) (hq₀ l)
  have hbase : coneBase q₀ y₀ = q₀ := Subtype.ext (funext fun i => by
    show (coneBase q₀ y₀ i : ℝ) = q₀ i
    rw [coneBase_apply, hy₀l, hy₀3]
    ring)
  have hW₀ : W y₀ = u₀ := by rw [← hWb, hbase]
  have hG₀ : G y₀ = x₀ := by
    rw [hG₁ y₀ (by simp [hW₀, hr.le]), hbase, hoq₀, show χ y₀ = s by simp [χ, hW₀, hy₀3]]
  have hGx : ∀ y, G y = x₀ → y = y₀ := fun y h => by
    rcases le_or_gt ‖W y - u₀‖ r with hy | hy
    · obtain ⟨hq, h3⟩ := hover s ⟨hs₀.le, hs₁.le⟩ y hy (by rw [h, hx₀def])
      refine Subtype.ext (funext fun i => ?_)
      show (y i : ℝ) = y₀ i
      induction i using Fin.lastCases with
      | last => exact h3
      | cast l =>
        have := coneBase_apply q₀ y l
        rw [hq, h3] at this
        rw [hy₀l]
        linarith
    · rw [hG₂ y hy] at h
      exact absurd (h ▸ mem_range_self (T.triangle a (coneBase q₀ y))) hx₀r
  -- the tetrahedron is a local cycle there
  set c : ℝ := sheetSign b * (fderiv ℝ F u₀).det
  let κ : ℤ := if 0 < c then 1 else -1
  have hκB : Manifold.IsLocalCycleAt O (κ • Bch) x₀ := by
    set v₀ : ℝ × ℝ × ℝ := SingularSimplex.affine spaceCorner y₀
    have hv₀ : v₀ = ((1 - s) * q₀ 1, (1 - s) * q₀ 2, s) := by
      rw [show v₀ = _ from affine_spaceCorner y₀, hy₀3]
      exact Prod.ext (hy₀l 1) (Prod.ext (hy₀l 2) rfl)
    obtain ⟨hΨd, hΨo⟩ := exists_preservesAt_moved_sideBox (b := b) hσ hd ho hdet r (q₀ 1) (q₀ 2)
      rfl s
    rw [← hv₀] at hΨd hΨo
    set Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v =>
      sideBox σ b (F ⟨v.1 + v.2.2 * q₀ 1, v.2.1 + v.2.2 * q₀ 2⟩) +
        (-(σ / 2) * v.2.2 * max 0
          (1 - ‖(⟨v.1 + v.2.2 * q₀ 1, v.2.1 + v.2.2 * q₀ 2⟩ : ℂ) - u₀‖ ^ 2 / r ^ 2), 0, 0)
    set f' : C(ℝ × ℝ × ℝ, N) := G.comp simplexRetract
    have hfv : f' v₀ = x₀ := (congrArg G (simplexRetract_affine y₀)).trans hG₀
    have hret₀ : simplexRetract v₀ = y₀ := simplexRetract_affine y₀
    have hWr : ContinuousAt (fun v => ‖W (simplexRetract v) - u₀‖) v₀ :=
      ((hWc.comp simplexRetract.continuous).sub continuous_const).norm.continuousAt
    have hpos : ∀ᶠ v in 𝓝 v₀, ∀ i, 0 < simplexRetract v i := eventually_all.2 fun i =>
      continuousAt_const.eventually_lt (((continuous_apply i).comp
        (continuous_subtype_val.comp simplexRetract.continuous)).continuousAt)
        (show (0 : ℝ) < simplexRetract v₀ i by rw [hret₀]; exact hy₀pos i)
    have heq : ⇑f' =ᶠ[𝓝 v₀] e ∘ Ψ := by
      filter_upwards [hpos, hWr.eventually_lt continuousAt_const
        (show ‖W (simplexRetract v₀) - u₀‖ < r by simpa [hret₀, hW₀] using hr)] with v hv hvr
      show G (simplexRetract v) = e (Ψ v)
      rw [hG₁ _ hvr.le, (hball _ (by rw [hWb]; exact hvr.le)).2.1, hWb]
      conv_rhs => rw [eq_of_simplexRetract_pos hv]
      simp [Ψ, χ, W, mul_assoc]
    have hΨv : Ψ v₀ = B + (-(σ / 2) * s, 0, 0) := by
      have hw : (⟨(1 - s) * q₀ 1 + s * q₀ 1, (1 - s) * q₀ 2 + s * q₀ 2⟩ : ℂ) = u₀ :=
        Complex.ext (by simp [u₀]; ring) (by simp [u₀]; ring)
      simp [Ψ, hv₀, hw, B]
    have hed : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) e (Ψ v₀) ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt O e
          (Ψ v₀) := by
      rw [hΨv]
      exact ⟨(hdiff _ hin₁).contMDiffAt.mdifferentiableAt (by simp), (hδsub _ hin₁).1.1.2⟩
    have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) f' v₀ :=
      (hed.1.comp v₀ hΨd.mdifferentiableAt).congr_of_eventuallyEq heq
    have hfo := (hed.2.comp hΨo hed.1 hΨd.mdifferentiableAt).congr_of_eventuallyEq heq.symm
    have hfx : ∀ v, f' v = f' v₀ → v = v₀ := fun v h => by
      have h' := hGx _ (h.trans hfv)
      have hp : ∀ i, 0 < simplexRetract v i := fun i => by rw [h']; exact hy₀pos i
      refine (eq_of_simplexRetract_pos hp).trans ?_
      rw [h']
      exact (affine_spaceCorner y₀).symm
    have hx₀int : (𝓡∂ 3).IsInteriorPoint (f' v₀) := hfv.symm ▸ hΩi x₀ (mem_image_of_mem e hin₁)
    have hstd := isLocalCycleAt_cornerSimplex hy₀pos
    have hpush : singularChainPush 3 f'
        (Finsupp.single (SingularSimplex.ofMap (SingularSimplex.affine spaceCorner)) 1) = Bch := by
      rw [singularChainPush_single_ofMap, hBch]
      exact congrArg (fun h : C(stdSimplex ℝ (Fin 4), N) =>
        Finsupp.single (SingularSimplex.ofMap h) (1 : ℤ))
        (ContinuousMap.ext fun y => congrArg G (simplexRetract_affine y))
    rw [← hfv]
    by_cases hc : 0 < c
    · rw [if_pos hc] at hfo
      have h := hstd.push finrank_space f' BoundarylessManifold.isInteriorPoint hx₀int hfd hfo hfx
      rw [hpush] at h
      simpa [κ, hc] using h
    · rw [if_neg hc] at hfo
      have h := (hstd.neg_of_toFun_eq_neg (o' := CutOrientation.reversedSpace) rfl).push
        finrank_space f' BoundarylessManifold.isInteriorPoint hx₀int hfd hfo hfx
      rw [map_neg, hpush] at h
      simpa [κ, hc] using h
  -- compare
  have hBx' : Bch ∈ singularChainsIn N {e y'}ᶜ 3 :=
    single_mem_singularChainsIn_of_forall_mem _ (fun y => mem_compl_singleton_iff.2 fun h =>
      hx'body (by
        rw [SingularSimplex.toMap_ofMap] at h
        exact h ▸ hGbody y)) _
  have hAx : A ∈ singularChainsIn N {x₀}ᶜ 3 :=
    singularChainPush_mem_singularChainsIn_of_forall 3 f (T := {x₀}ᶜ) (fun w h => hx₀r ⟨w, h⟩) _
  have hVΩ : Vᶜ ⊆ Ωᶜ := compl_subset_compl.2 fun _ ⟨y, hy, e'⟩ => e' ▸ (hδsub y hy).1.2
  have hεκ : ε = κ := sign_eq_of_boundary_avoid hΩ hΩc hΩi
    (singularChainsIn_mono hVΩ _ hVb) (mem_image_of_mem e hin₁) (mem_image_of_mem e hy') hA hBx'
    hAx hκB (by by_cases hc : 0 < c <;> simp [κ, hc])
  by_cases hc : 0 < c <;> cases hout : T.outgoing a <;>
    simp [hε, κ, hc, hout] at hεκ ⊢

end

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- **The sign of a free face of an exterior on a side of the box of an arc.** -/
theorem outgoing_eq_of_side (D : ExteriorData P)
    {T : TetraSystem D.cob.W ((𝓡∂ (2 + 1)).boundary D.cob.W)}
    (hT : T.IsOriented D.cob.orientation.toOrientation) {a : Fin T.card × Fin 4}
    (ha : T.mate a = none) (arc : P.graph.Arc) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (b : Bool)
    {q₀ : stdSimplex ℝ (Fin 3)} (hq₀ : ∀ i, 0 < q₀ i) (o : C(stdSimplex ℝ (Fin 3), ℂ))
    {F : ℂ → ℂ}
    (hbody : ∀ q, D.place (FieldTheoryResults.Orbifold.faceMapping T a q) ∈ graphBody P.graph)
    (hg : ∀ᶠ q in 𝓝 q₀, D.place (FieldTheoryResults.Orbifold.faceMapping T a q) =
      P.graph.arc arc (sideBox σ b (o q)))
    (hF : ∀ᶠ q in 𝓝 q₀, o q = F ⟨q 1, q 2⟩) (hd : DifferentiableAt ℝ F ⟨q₀ 1, q₀ 2⟩)
    (ho : F ⟨q₀ 1, q₀ 2⟩ ∈ besideAxis σ) (hdet : (fderiv ℝ F ⟨q₀ 1, q₀ 2⟩).det ≠ 0) :
    T.outgoing a = decide (0 < sheetSign b * (fderiv ℝ F ⟨q₀ 1, q₀ 2⟩).det) := by
  obtain ⟨E⟩ := exists_boxChart (P.graph.isBoxEmbedding_arc arc)
  set B := sideBox σ b (F ⟨q₀ 1, q₀ 2⟩)
  have hbox : ∀ u ∈ besideAxis σ, ∀ t ∈ Icc (0 : ℝ) 1,
      sideBox σ b u + (-(σ / 2) * t, 0, 0) ∈ box := fun u hu t ⟨t₀, t₁⟩ => by
    obtain ⟨h₁, h₂⟩ := sideBox_mem_Ioo hσ b hu
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, add_zero]
    · show 1 / 2 + σ / 2 + -(σ / 2) * t ∈ Icc (0 : ℝ) 1
      rcases hσ with rfl | rfl <;> constructor <;> linarith
    · exact Ioo_subset_Icc_self h₁
    · exact Ioo_subset_Icc_self h₂
  have hB := sideBox_mem_Ioo hσ b ho
  have hB0 : B ∈ box := by
    have h := hbox _ ho 0 ⟨le_rfl, zero_le_one⟩
    rwa [mul_zero, show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero] at h
  obtain ⟨U, hU, hbU, hs, -, -, hor⟩ := P.graph.isBoxEmbedding_arc arc
  have hsB : ∀ᶠ y in 𝓝 B, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (P.graph.arc arc) y :=
    eventually_of_mem (hU.mem_nhds (hbU hB0)) fun y hy => hs.contMDiffAt (hU.mem_nhds hy)
  -- nothing else of the graph is near the point
  set K : Set P.bare.W := (⋃ c, P.graph.coupon c '' box) ∪
    ⋃ a' : {a' : P.graph.Arc // a' ≠ arc}, P.graph.arc a'.1 '' box
  have hboxc : IsClosed box := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  have hK : IsClosed K :=
    (isClosed_iUnion_of_finite fun c =>
      (exists_boxChart (P.graph.isBoxEmbedding_coupon c)).some.isClosed_image hboxc
        subset_rfl).union
      (isClosed_iUnion_of_finite fun a' =>
        (exists_boxChart (P.graph.isBoxEmbedding_arc a'.1)).some.isClosed_image hboxc subset_rfl)
  have hpK : P.graph.arc arc B ∉ K := by
    rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
    · obtain ⟨c, Q, hQ, hQB⟩ := h
      rcases P.graph.arc_coupon arc c B hB0 Q hQ hQB.symm with ⟨h', -⟩ | ⟨h', -⟩
      · exact hB.1.2.ne h'
      · exact hB.1.1.ne' h'
    · obtain ⟨⟨a', ha'⟩, Q, hQ, hQB⟩ := h
      exact (P.graph.arc_disjoint a' arc ha').ne_of_mem (mem_image_of_mem _ hQ)
        (mem_image_of_mem _ hB0) hQB
  have hsub : ∀ y ∈ box, P.graph.arc arc y ∈ graphBody P.graph := fun y hy =>
    Or.inr (mem_iUnion.2 ⟨arc, mem_image_of_mem _ hy⟩)
  refine outgoing_eq_of_sideBox (H := box) D.isClosedEmbedding.injective ?_ (fun U' hU' _ hne => ?_)
    ha hbody hσ hbox (E.contMDiffOn.continuousOn.mono E.box_subset) (E.injOn.mono E.box_subset) hsub
    hq₀ o hg hF hd ho hdet ((hor B (hbU hB0)).isLocalDiffeomorphAt
      BoundarylessManifold.isInteriorPoint hsB) (hor B (hbU hB0)) ?_
  · rw [D.range_eq]
    exact disjoint_compl_left
  · obtain ⟨x', hx'⟩ := hne
    obtain ⟨hx'body, hx'i⟩ := hU' hx'
    obtain ⟨z, rfl⟩ : x' ∈ range D.place := by
      rw [D.range_eq]
      exact fun h => hx'body (interior_subset h)
    refine ⟨_, hx', isLocalCycleAt_place D hT ?_⟩
    by_contra h
    have hb : z ∈ (𝓡∂ (2 + 1)).boundary D.cob.W := ModelWithCorners.compl_interior.subset h
    rw [← D.cob.range_union] at hb
    rcases hb with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact hx'body ((HQFTExterior.isCompact_graphBody P.graph).isClosed.frontier_subset
        (D.place_incl₀_mem m))
    · refine disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := P.bare.W)) hx'i ?_
      rw [D.apply_incl₁, ← P.bare.range_union]
      exact Or.inr (mem_range_self _)
  · have h₂ : ∀ᶠ y in 𝓝 B, y.2.1 ∈ Ioo (0 : ℝ) 1 ∧ y.2.2 ∈ Ioo (-1 : ℝ) 1 :=
      ((isOpen_Ioo.preimage (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ => y.2.1)).inter
        (isOpen_Ioo.preimage (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ => y.2.2))).mem_nhds hB
    filter_upwards [h₂, E.isOpen_dom.mem_nhds (E.box_subset hB0),
      hsB.self_of_nhds.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds hpK)]
      with y hy hyE hyK
    refine ⟨fun h => ?_, fun h => hsub y ⟨h, Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩⟩
    rcases h with h | h
    · exact absurd (Or.inl h) hyK
    · obtain ⟨a', Q, hQ, hQx⟩ := mem_iUnion.1 h
      rcases eq_or_ne a' arc with rfl | ha'
      · exact E.injOn (E.box_subset hQ) hyE hQx ▸ hQ.1
      · exact (hyK (Or.inr (mem_iUnion.2 ⟨⟨a', ha'⟩, Q, hQ, hQx⟩))).elim

end FieldTheoryResults.CutExterior

end

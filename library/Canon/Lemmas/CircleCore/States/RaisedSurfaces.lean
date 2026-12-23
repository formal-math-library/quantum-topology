/-
Planar surfaces that begin with another surface.
-/
import Canon.Lemmas.CircleCore.Geometry.FramedGraphs
import Canon.Lemmas.CircleCore.States.SurfaceStacks

/-!
# Surfaces that are cut at a middle level

A planar surface up to the bounding circle may consist of a lower part and another such surface,
above a middle level. Then it is a planar surface with three levels, and the discs at its lower end
lie in those of the upper surface.

## Main results

* `AdditionalLemmas.CircleCore.exists_stack_of_raised`: the surface with its three levels.
* `AdditionalLemmas.CircleCore.region_subset`: the discs of the lower end lie in those of the upper part.
-/

open CategoryTheory Simplicial HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set
open SimplexCategory (δ)
open scoped Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

open Discs

/-- **Discs that contain others**: let two surfaces have the same graph above the level `c'`, where
the second one begins, and let the first one begin at a lower level. Then the discs of the second
one contain those of the first one, since the circles are those of the same quadratic functions. -/
theorem region_subset_of_graph {D D' : Set ((ℝ × ℝ) × ℝ × ℝ)} {c c' : ℝ} {h h' : ℝ × ℝ → ℝ}
    (hc : c ≤ c') (hc' : c' ≤ 0) (hh : Continuous h) (hh' : Continuous h')
    (hD : IsCut (fun d : D => discHeight d.1) c h)
    (hD' : IsCut (fun d : D' => discHeight d.1) c' h') (hP : ∀ q, h q ≤ 1 → q ∈ interior plate)
    (hg : ∀ q, ∀ t ∈ Ioo c' 1, h q = t ↔ h' q = t) : region D ⊆ region D' := by
  rintro q ⟨d, hd, hq⟩
  by_cases hlt : h q < c' + 1
  · obtain ⟨A, hA, hA'⟩ := exists_between (max_lt hlt (lt_add_one c'))
    obtain ⟨B, hB, hB'⟩ := exists_between hA'
    have hA₁ := (le_max_right _ _).trans_lt hA
    have h₁ := lt_of_forall_eq isCompact_plate hh hh' hB (fun q _ hq => hP q (by linarith))
      (fun p _ hp => by
        obtain hp | hp := hp
        · exact (hg p (h p) ⟨hA₁.trans_le hp.1, by linarith [hp.2]⟩).1 rfl
        · exact ((hg p (h' p) ⟨hA₁.trans_le hp.1, by linarith [hp.2]⟩).2 rfl).symm)
      (interior_subset (hP q (by linarith))) ((le_max_left _ _).trans_lt hA)
    by_contra H
    refine absurd (hD'.above fun d' => ?_) (by linarith : ¬ c' + 1 < h' q)
    by_contra! H'
    exact H ⟨d'.1, d'.2, H'⟩
  · have hq' : -1 / 8 < discHeight d q := by
      by_contra! H
      have := hD.below (i := ⟨d, hd⟩) H
      linarith
    have e : h q = discHeight d q + c := hD.near (i := ⟨d, hd⟩) hq' hq
    obtain ⟨p, hp⟩ := mem_range_of_exists_le_of_exists_ge (contDiff_discHeight d).continuous
      (c := 1 / 2) ⟨d.2, by norm_num [discHeight]⟩ ⟨q, by linarith⟩
    have hp₁ : h p = 1 / 2 + c := (hD.near (i := ⟨d, hd⟩) (hp ▸ by norm_num)
      (hp ▸ by norm_num)).trans (congrArg (· + c) hp)
    have hp₂ : h p ∈ Ioo c' 1 := ⟨by linarith, by linarith⟩
    have hp₃ : h' p = h p := (hg p _ hp₂).1 rfl
    obtain ⟨d', hd'⟩ := hD'.exists_mem (hp₃ ▸ hp₂.1.le) (hp₃ ▸ by linarith)
    have key : discHeight d'.1 = fun q => discHeight d q + (c - c') := by
      have hA (d : (ℝ × ℝ) × ℝ × ℝ) : AnalyticOnNhd ℝ (discHeight d) univ := fun x _ =>
        ((analyticAt_const.mul ((analyticAt_fst.sub analyticAt_const).pow 2)).add
          (analyticAt_const.mul ((analyticAt_snd.sub analyticAt_const).pow 2))).sub analyticAt_const
      refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := p) (hA _)
        (fun x hx => (hA d x hx).add analyticAt_const) ?_
      · have hn (d : (ℝ × ℝ) × ℝ × ℝ) (h₁ : 0 ≤ discHeight d p) (h₂ : discHeight d p ≤ 1) :
            ∀ᶠ x in 𝓝 p, discHeight d x ∈ Ioo (-1 / 8) (9 / 8) :=
          (contDiff_discHeight d).continuous.continuousAt.eventually
            (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
        filter_upwards [hn d (by rw [hp]; norm_num) (by rw [hp]; norm_num), hn d'.1 hd'.1 hd'.2,
          hh.continuousAt.eventually (isOpen_Ioo.mem_nhds hp₂)] with x h₁ h₃ h₅
        have e₁ := hD.near (i := ⟨d, hd⟩) h₁.1 h₁.2
        have e₂ := hD'.near (i := d') h₃.1 h₃.2
        have e₃ := (hg x _ h₅).1 rfl
        simp only at e₁ e₂
        linarith
    exact ⟨d'.1, d'.2, by rw [key]; linarith⟩

/-- The framed graph depends on the heights over the simplex alone. -/
theorem framedGraph_congr {k : Fin 3 → ℕ} {l : ℕ} {I : ∀ i, IntSimplex (k i) l}
    {h h' : (Fin (l + 1) → ℝ) → ℝ × ℝ → ℝ} (H : ∀ s : ExtSimplex l, h s.1 = h' s.1) :
    framedGraph I h = framedGraph I h' := by
  ext z
  refine exists_congr fun x => exists_congr fun u => ?_
  rw [H]

/-- A planar surface as a chain of one surface. -/
theorem isColour_stack (Z : SurfaceFamily 0) : (Z.stack 0).IsColour Z.bordism 0 where
  cuts := Z.cuts_eq
  graph := Z.graph.trans (framedGraph_congr fun s => funext fun _ => Circles.sum_mixWeight_mul s _)

/-- A planar surface lies over the plate. -/
theorem isInside_stack (Z : SurfaceFamily 0) : (Z.stack 0).IsInside plate := fun _ hq =>
  interior_mono (SurfaceFamily.innerPlate_subset.trans interior_subset)
    (SurfaceFamily.mem_interior_innerPlate (Z.height_mem 0) hq)

variable {K : (Bord 1 2).Obj} {Z Z' : SurfaceFamily 0}
  (h₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) K = Z.bordism)
  (h₀ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 0)) K = Z'.bordism)

include h₁ h₀

/-- The cuts of the surface. -/
theorem cuts_raised : ∃ h : Monotone ![Z.level, Z'.level, 0],
    K.1.1 = levelCuts ![Z.level, Z'.level, 0] h 0 := by
  have key {i : Fin 3} {Y : SurfaceFamily 0}
      (h : objMap (gridsMap (𝟙 _) (𝟙 _) (δ i)) K = Y.bordism) :
      (fun j => (K.1.1 j).reindex (levelMap 1 (δ i) j)) =
        levelCuts Y.levels Y.monotone_levels 0 := by
    rw [objMap_level] at h
    exact (congrArg (fun N => N.1.1) h).trans Y.cuts_eq
  have hl (j : Fin 3) (p) : (K.1.1 1).a j p = ![Z.level, Z'.level, 0] j ∧
      (K.1.1 1).b j p = ![Z.level, Z'.level, 0] j + 1 := by
    have c {i : Fin 3} {Y : SurfaceFamily 0}
        (h : objMap (gridsMap (𝟙 _) (𝟙 _) (δ i)) K = Y.bordism) (j : Fin 2) :
        (K.1.1 1).a ((δ i).toOrderHom j) p = Y.levels j ∧
          (K.1.1 1).b ((δ i).toOrderHom j) p = Y.levels j + 1 :=
      ⟨congrArg (fun I : ∀ i, IntSimplex (steps 1 1 i) 0 => (I 1).a j p) (key h),
        congrArg (fun I : ∀ i, IntSimplex (steps 1 1 i) 0 => (I 1).b j p) (key h)⟩
    fin_cases j
    · exact c h₁ 0
    · exact c h₀ 0
    · exact c h₁ 1
  have hc : Monotone ![Z.level, Z'.level, 0] := fun i j h => by
    have h' := (K.1.1 1).a_mono i j h (ExtSimplex.vertex 0)
    rwa [(hl i _).1, (hl j _).1] at h'
  refine ⟨hc, funext fun i => ?_⟩
  fin_cases i
  · exact congrFun (key h₁) 0
  · exact IntSimplex.ext (funext fun j => funext fun p => (hl j p).1)
      (funext fun j => funext fun p => (hl j p).2)
  · exact congrFun (key h₁) 2

/-- **A surface that is cut at a middle level.** -/
theorem exists_stack_of_raised : ∃ S : Stack 2, S.M = Z.height 0 ∧ S.c = ![Z.level, Z'.level, 0] ∧
    S.IsColour K 0 := by
  obtain ⟨hc, hK⟩ := cuts_raised h₁ h₀
  rw [objMap_level] at h₁
  exact Stack.exists_isColour_of_select hK (g := δ 1) rfl rfl (isInside_stack Z)
    (h₁ ▸ isColour_stack Z)

/-- Above the middle level the two surfaces have the same graph. -/
theorem height_eq_iff (q : ℝ × ℝ) {t : ℝ} (ht : t ∈ Ioo Z'.level 1) :
    Z.height 0 q = t ↔ Z'.height 0 q = t := by
  by_cases hq : q ∈ plate
  · have hq' : q.2 ∈ Ioo (0 : ℝ) 1 := by
      have h := mem_Ioo_of_mem_plate hq
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    obtain ⟨S, hM, hc, hS⟩ := exists_stack_of_raised h₁ h₀
    have h := hS.select (δ 0)
    rw [← objMap_level, h₀] at h
    have ht' : t ∈ Ioo ((S.select (δ 0).toOrderHom).c 0)
        ((S.select (δ 0).toOrderHom).c (Fin.last _) + 1) := by
      change t ∈ Ioo (S.c 1) (S.c 2 + 1)
      rw [hc]
      exact ⟨ht.1, ht.2.trans_eq (zero_add 1).symm⟩
    have := (h.mem_iff hq' ht').symm.trans ((isColour_stack Z').mem_iff hq'
      (t := t) ⟨ht.1, ht.2.trans_eq (zero_add 1).symm⟩)
    rw [← hM]
    exact this
  · refine iff_of_false (fun e => hq (interior_subset (isInside_stack Z q ?_))) fun e =>
      hq (interior_subset (isInside_stack Z' q ?_))
    · exact e.trans_le (ht.2.le.trans_eq (zero_add 1).symm)
    · exact e.trans_le (ht.2.le.trans_eq (zero_add 1).symm)

/-- The discs of the lower surface lie in those of the upper one. -/
theorem region_subset : region Z.discs ⊆ region Z'.discs := by
  obtain ⟨hc, -⟩ := cuts_raised h₁ h₀
  exact region_subset_of_graph (hc (Fin.zero_le 1)) Z'.level_nonpos (Z.contDiff 0).continuous
    (Z'.contDiff 0).continuous (Z.isCut 0) (Z'.isCut 0)
    (fun q hq => isInside_stack Z q (hq.trans_eq (zero_add 1).symm))
    fun q _ => height_eq_iff h₁ h₀ q

/-- Up to the middle level the surface lies over the discs of the upper one. -/
theorem mem_region_of_le {q : ℝ × ℝ} (hq : Z.height 0 q ≤ Z'.level + 1) : q ∈ region Z'.discs := by
  obtain ⟨S, hM, hc, hS⟩ := exists_stack_of_raised h₁ h₀
  have hl := Z'.level_nonpos
  have hA : Agree plate (Z'.height 0) Z'.level 1 (Z.height 0) := by
    refine agree_of_graph isCompact_plate (Z'.contDiff 0) (Z.contDiff 0) (by linarith)
      (fun q _ hq => isInside_stack Z' q (hq.trans_eq (zero_add 1).symm))
      (fun q _ hq => isInside_stack Z q (hq.trans_eq (zero_add 1).symm)) (fun q hq => ?_)
      (fun q hq => ?_) fun q _ t ht => (height_eq_iff h₁ h₀ q ht).symm
    · refine (Z'.stack 0).exists_fderiv_ne_zero (hq.imp id fun h => h.trans (zero_add 1).symm)
    · rw [← hM] at hq ⊢
      obtain hq | hq := hq
      · exact S.regular 1 q (by rw [hq, hc]; exact ⟨le_rfl, (lt_add_one _).le⟩)
      · exact S.regular 2 q (by rw [hq, hc]; exact ⟨zero_le_one, (zero_add 1).ge⟩)
  have hq' : q ∈ plate := interior_subset (isInside_stack Z q (hq.trans (add_le_add_left hl 1)))
  by_contra H
  have h := (Z'.isCut 0).above (q := q) fun d => by
    by_contra! H'
    exact H ⟨d.1, d.2, H'⟩
  obtain h' | h' := le_or_gt (Z'.height 0 q) 1
  · exact ((hA.eq q hq' ⟨by linarith, h'⟩).trans_gt h).not_ge hq
  · linarith [hA.gt q hq' h']

end AdditionalLemmas.CircleCore

end

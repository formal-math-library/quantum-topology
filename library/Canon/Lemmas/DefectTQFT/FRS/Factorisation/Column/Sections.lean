/-
Sections of flat drawings at straight levels with given crossings.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Section
import Canon.Lemmas.RibbonGraph.Eval.Objects

/-!
# Sections of a flat drawing

A flat drawing lies in the plane of the centres and is framed towards the viewer. At a level that
it crosses in vertical lines at a given list of points, from left to right, it has a cut and a
centred section whose word is that list.

## Main definitions

* `RibbonGraphB.Diagram.IsFlat`: flat drawings.
* `RibbonGraphB.Diagram.IsCrossingList`: the crossings of a straight level.
* `RibbonGraphB.Diagram.crossEnd`: the colour and the direction at a crossing.
* `RibbonGraphB.Diagram.IsLevelSection`: a section with its ribbons and its word.

## Main results

* `RibbonGraphB.Diagram.IsCrossingList.exists_section`: the cut and the section.
* `RibbonGraphB.Diagram.exists_levelSection`: the same from a table of crossings.
-/

universe v u

open CategoryTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A diagram is flat when it lies in the plane of the centres, framed towards the viewer, with
every ribbon parametrised in its direction and none closed. -/
structure IsFlat (D : Diagram A B) : Prop where
  strand_fst : ∀ r s, (D.strand r s).1 = 1 / 2
  framing : ∀ r s, D.framing r s = ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  dir : ∀ r, D.graph.dir r = true
  annular : ∀ r, D.graph.annular r = false
  plaque_fst : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).1 = 1 / 2

/-- A flat diagram lies in the plane of the centres. -/
theorem IsFlat.inCentrePlane {D : Diagram A B} (h : D.IsFlat) : D.InCentrePlane :=
  fun r s _ => ⟨h.strand_fst r s, by rw [h.framing]; exact one_pos⟩

/-- The colour of a ribbon and whether it rises, at a crossing of a level. -/
def crossEnd (D : Diagram A B) (p : Fin D.graph.ribbons × ℝ) : C × Bool :=
  (D.colouring.ribbon p.1, decide (0 < (deriv (D.strand p.1) p.2).2.2))

/-- The list `xs` has the crossings of the level `t`, from left to right: there the ribbons are
vertical lines, and no coupon meets the level. -/
structure IsCrossingList (D : Diagram A B) (t : ℝ) (xs : List (Fin D.graph.ribbons × ℝ)) :
    Prop where
  mem : ∀ p ∈ xs, p.2 ∈ Icc (0 : ℝ) 1 ∧ (D.strand p.1 p.2).2.2 = t ∧
    (deriv (D.strand p.1) p.2).2.2 ≠ 0 ∧
    ∀ᶠ s in 𝓝[Icc 0 1] p.2, (D.strand p.1 s).2.1 = (D.strand p.1 p.2).2.1
  complete : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 = t → (r, s) ∈ xs
  sorted : xs.Pairwise fun p p' => (D.strand p.1 p.2).2.1 < (D.strand p'.1 p'.2).2.1
  avoid : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ≠ t

variable {D : Diagram A B} {t : ℝ} {xs : List (Fin D.graph.ribbons × ℝ)}

/-- A curve that stands still in one coordinate has no velocity there. -/
theorem deriv_eq_zero_of_eventuallyEq {f : ℝ → ℝ} {s y : ℝ} (hf : DifferentiableAt ℝ f s)
    (hs : s ∈ Icc (0 : ℝ) 1) (h : ∀ᶠ u in 𝓝[Icc 0 1] s, f u = y) : deriv f s = 0 := by
  have hu := uniqueDiffOn_Icc_zero_one s hs
  have hy : f s = y := h.self_of_nhdsWithin hs
  rw [← hf.derivWithin hu, EventuallyEq.derivWithin_eq h hy, derivWithin_fun_const]
  rfl

/-- The velocity at a crossing is vertical. -/
theorem IsCrossingList.deriv_eq (h : D.IsCrossingList t xs) (hD : D.IsFlat)
    {p : Fin D.graph.ribbons × ℝ} (hp : p ∈ xs) :
    deriv (D.strand p.1) p.2 = (0, 0, (deriv (D.strand p.1) p.2).2.2) := by
  obtain ⟨hs, -, -, hev⟩ := h.mem p hp
  have hd : DifferentiableAt ℝ (D.strand p.1) p.2 :=
    (D.strand_contDiff p.1).differentiable (by simp) _
  have h1 : deriv (fun u => (D.strand p.1 u).1) p.2 = (deriv (D.strand p.1) p.2).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt p.2 hd.hasDerivAt).deriv
  have h2 : deriv (fun u => (D.strand p.1 u).2.1) p.2 = (deriv (D.strand p.1) p.2).2.1 :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt p.2 hd.hasDerivAt).deriv
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · rw [← h1]
    simp only [hD.strand_fst, deriv_const]
  · rw [← h2]
    exact deriv_eq_zero_of_eventuallyEq hd.snd.fst hs hev

/-- **The cut and the section at a straight level.** -/
theorem IsCrossingList.exists_section (h : D.IsCrossingList t xs) (hD : D.IsFlat)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    D.toSurface.IsCut t ∧ ∃ Y : Boundary C, Y.IsCentred ∧
      Y.toSurface.IsSection D.toSurface.figure t ∧
      Y.pointList = xs.map fun p =>
        (((1 / 2 : ℝ), (D.strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)), D.crossEnd p) := by
  refine ⟨SurfaceDiagram.IsStraightLevel.isCut
    { avoid := fun c q hq => h.avoid c q hq
      speed_ne := fun r s hs e => ?_
      straight := fun r s hs e => ?_ } (Ioo_subset_Icc_self ht), ?_⟩
  · have := (h.mem _ (h.complete r s hs e)).2.2.1
    show deriv (fun y => (D.strand r y).2.2) s ≠ 0
    rwa [← TangleB.Curve.deriv_snd_snd ((D.strand_contDiff r).differentiable (by simp) s)]
  · filter_upwards [(h.mem _ (h.complete r s hs e)).2.2.2] with u hu
    refine ⟨Prod.ext ?_ hu, ?_, ?_⟩
    · exact (hD.strand_fst r u).trans (hD.strand_fst r s).symm
    · exact congrArg Prod.fst ((hD.framing r u).trans (hD.framing r s).symm)
    · exact congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) ((hD.framing r u).trans (hD.framing r s).symm)
  let pt : Fin D.graph.ribbons × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool := fun p =>
    (((1 / 2 : ℝ), (D.strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)), D.crossEnd p)
  have hpos : ∀ p ∈ xs, ∀ p' ∈ xs, (D.strand p.1 p.2).2.1 = (D.strand p'.1 p'.2).2.1 → p = p' := by
    intro p hp p' hp' e
    obtain ⟨hs, h1, -, -⟩ := h.mem p hp
    obtain ⟨hs', h1', -, -⟩ := h.mem p' hp'
    obtain ⟨e1, e2 | ⟨e2, -⟩⟩ := D.strand_injective p.1 p'.1 p.2 p'.2 hs hs'
      (Prod.ext ((hD.strand_fst _ _).trans (hD.strand_fst _ _).symm)
        (Prod.ext e (h1.trans h1'.symm)))
    · exact Prod.ext e1 e2
    · simp [hD.annular] at e2
  let Y : Boundary C :=
    { pts := {a | ∃ p ∈ xs, a = pt p}
      finite := (xs.finite_toSet.image pt).subset fun a ⟨p, hp, e⟩ => ⟨p, hp, e.symm⟩
      mem_openSquare := by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨hs, h1, -, -⟩ := h.mem p hp
        refine ⟨⟨by norm_num [pt], by norm_num [pt]⟩, ?_⟩
        refine (D.strand_mem_openCube p.1 p.2 hs fun e he hse => ?_).1.2
        obtain ⟨top, a, -, -, -, hv, -⟩ := D.free_end (p.1, e) he
        have h2 : t = level top := by
          rw [← h1, hse]
          exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hv
        cases top <;> simp [level] at h2 <;> linarith [ht.1, ht.2]
      framing_ne_zero := by
        rintro _ ⟨p, -, rfl⟩
        simp [pt]
      position_injective := by
        rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ e
        rw [hpos p hp p' hp' (congrArg Prod.snd e)] }
  refine ⟨Y, ?_, ?_, ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact ⟨rfl, rfl⟩
  · ext z
    rw [mem_ofPred_eq, D.figure_toSurface]
    constructor
    · rintro ⟨⟨_, ⟨r, s, hs, x, hx, y, hy, w, rfl⟩, rfl⟩, e⟩
      have hp := h.complete r s hs e
      obtain ⟨-, -, hne, -⟩ := h.mem _ hp
      have hd : deriv (D.strand r) s = _ := h.deriv_eq hD hp
      obtain ⟨v, hv⟩ : ∃ v, v = (deriv (D.strand r) s).2.2 := ⟨_, rfl⟩
      simp only [← hv] at hd hne
      refine ⟨(⟨((1 / 2 : ℝ), (D.strand r s).2.1), ((1 : ℝ), (0 : ℝ))⟩, D.crossEnd (r, s)),
        ⟨_, ⟨(r, s), hp, rfl⟩, rfl⟩, t, rfl, x * |v|, mul_pos hx (abs_pos.2 hne), y, hy, w * v,
        ?_⟩
      have hout : x * |v| * outward (decide (0 < v)) = x * v := by
        rcases lt_or_gt_of_ne hne with h' | h'
        · simp [outward, not_lt.2 h'.le, abs_of_neg h']
        · simp [outward, h', abs_of_pos h']
      refine Prod.ext (Prod.ext (Prod.ext (hD.strand_fst r s) rfl) e)
        (Prod.ext ?_ (Prod.ext ?_ rfl))
      · simp only [crossEnd, hout, hD.dir, hd]
        simp [outward]
      · simp [hD.framing, hd]
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, s, rfl, x, hx, y, hy, w, rfl⟩
      obtain ⟨hs, h1, hne, -⟩ := h.mem p hp
      have hd := h.deriv_eq hD hp
      obtain ⟨v, hv⟩ : ∃ v, v = (deriv (D.strand p.1) p.2).2.2 := ⟨_, rfl⟩
      simp only [← hv] at hd hne
      refine ⟨⟨_, ⟨p.1, p.2, hs, x / |v|, div_pos hx (abs_pos.2 hne), y, hy, w / v, rfl⟩, ?_⟩,
        rfl⟩
      have hout : x / |v| * v = x * outward (decide (0 < v)) := by
        rcases lt_or_gt_of_ne hne with h' | h'
        · rw [abs_of_neg h']
          simp [outward, not_lt.2 h'.le]
          field_simp
        · rw [abs_of_pos h']
          simp [outward, h']
          field_simp
      refine Prod.ext (Prod.ext (Prod.ext (hD.strand_fst _ _) rfl) h1)
        (Prod.ext ?_ (Prod.ext ?_ rfl))
      · simp only [pt, crossEnd, hD.dir, hd]
        simp [outward, hout]
      · simp [pt, hD.framing, hd, hne]
  · refine (Y.eq_pointList ?_ fun a => ?_).symm
    · exact List.pairwise_map.2 (h.sorted.imp fun h' => Or.inl h')
    · simp only [List.mem_map]
      exact ⟨fun ⟨p, hp, e⟩ => ⟨p, hp, e.symm⟩, fun ⟨p, hp, e⟩ => ⟨p, hp, e.symm⟩⟩

/-- The boundary `Y` is the section at the level `t`, which crosses the ribbons `labels` from left
to right with the word `word`. -/
def IsLevelSection (D : Diagram A B) (t : ℝ) (Y : Boundary C) (labels : List (Fin D.graph.ribbons))
    (word : List (C × Bool)) : Prop :=
  Y.IsCentred ∧ Y.toSurface.IsSection D.toSurface.figure t ∧
    ∃ xs, D.IsCrossingList t xs ∧
      (Y.pointList = xs.map fun p =>
        (((1 / 2 : ℝ), (D.strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)), D.crossEnd p)) ∧
      xs.map Prod.fst = labels ∧ Y.colWord = word

/-- **The section of a level of a drawing in units of a fortieth**, from the list of its
crossings: the ribbon, the parameter, the place and whether it rises. -/
theorem exists_levelSection (hD : D.IsFlat) {u w : Fin D.graph.ribbons → ℝ → ℝ}
    (hstrand : ∀ r s, D.strand r s = (1 / 2, u r s / 40, w r s / 40))
    (hw : ∀ r, ContDiff ℝ ∞ (w r)) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 40)
    (hav : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ≠ v / 40)
    (l : List (Fin D.graph.ribbons × ℝ × ℝ × Bool))
    (hmem : ∀ e ∈ l, e.2.1 ∈ Icc (0 : ℝ) 1 ∧ w e.1 e.2.1 = v ∧
      (if e.2.2.2 then 0 < deriv (w e.1) e.2.1 else deriv (w e.1) e.2.1 < 0) ∧
      ∀ᶠ s in 𝓝 e.2.1, u e.1 s = e.2.2.1)
    (hsort : (l.map fun e => e.2.2.1).Pairwise (· < ·))
    (hcomp : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, w r s = v → (r, s) ∈ l.map fun e => (e.1, e.2.1)) :
    D.toSurface.IsCut (v / 40) ∧ ∃ Y, D.IsLevelSection (v / 40) Y (l.map fun e => e.1)
      (l.map fun e => (D.colouring.ribbon e.1, e.2.2.2)) := by
  have hd : ∀ r s, (deriv (D.strand r) s).2.2 = deriv (w r) s / 40 := fun r s => by
    have hs : DifferentiableAt ℝ (D.strand r) s := (D.strand_contDiff r).differentiable (by simp) s
    have h2 : HasDerivAt (fun u => (D.strand r u).2.2) (deriv (D.strand r) s).2.2 s :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt
    have h3 : HasDerivAt (fun u => (D.strand r u).2.2) (deriv (w r) s / 40) s := by
      simp only [hstrand]
      exact (((hw r).differentiable (by simp)) s).hasDerivAt.div_const 40
    exact h2.unique h3
  have hx : ∀ e ∈ l, (D.strand e.1 e.2.1).2.1 = e.2.2.1 / 40 := fun e he => by
    rw [hstrand]
    exact congrArg (· / 40) (hmem e he).2.2.2.self_of_nhds
  have hlist : D.IsCrossingList (v / 40) (l.map fun e => (e.1, e.2.1)) :=
    { mem := by
        simp only [List.mem_map]
        rintro _ ⟨e, he, rfl⟩
        obtain ⟨h1, h2, h3, h4⟩ := hmem e he
        refine ⟨h1, by rw [hstrand]; exact congrArg (· / 40) h2, ?_, ?_⟩
        · rw [hd]
          refine div_ne_zero ?_ (by norm_num)
          cases hb : e.2.2.2 <;> simp only [hb, if_true, if_false, Bool.false_eq_true] at h3 <;>
            [exact h3.ne; exact h3.ne']
        · refine (eventually_nhdsWithin_of_eventually_nhds h4).mono fun s hs => ?_
          rw [hx e he, hstrand]
          exact congrArg (· / 40) hs
      complete := fun r s hs e => by
        rw [hstrand] at e
        exact hcomp r s hs ((div_left_inj' (by norm_num)).1 e)
      sorted := by
        rw [List.pairwise_map] at hsort ⊢
        refine hsort.imp_of_mem fun {e e'} he he' hlt => ?_
        rw [hx e he, hx e' he']
        exact div_lt_div_of_pos_right hlt (by norm_num)
      avoid := hav }
  obtain ⟨hcut, Y, hY, hsec, hpts⟩ := hlist.exists_section hD
    ⟨div_pos hv.1 (by norm_num), (div_lt_one (by norm_num)).2 hv.2⟩
  refine ⟨hcut, Y, hY, hsec, _, hlist, hpts, by simp [Function.comp_def], ?_⟩
  rw [Boundary.colWord, hpts, List.map_map, List.map_map]
  refine List.map_congr_left fun e he => ?_
  obtain ⟨-, -, h3, -⟩ := hmem e he
  simp only [Function.comp_apply, crossEnd, hd, Prod.mk.injEq, true_and]
  cases hb : e.2.2.2 <;> simp only [hb, if_true, if_false, Bool.false_eq_true] at h3
  · exact decide_eq_false (by linarith)
  · exact decide_eq_true (by linarith)

end RibbonGraphB.Diagram

end

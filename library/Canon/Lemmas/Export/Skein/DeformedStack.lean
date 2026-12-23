/-
Stacks and juxtapositions of deformable diagrams are deformable into each other.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Box.StraightFamily
import Canon.Lemmas.RibbonGraph.Stacks

/-!
# Stacks of deformable diagrams

A deformation may slide ribbons along the bases of coupons, so it is not a motion of the cube,
and the stacks of deformed diagrams are not obtained by moving space. Here two smooth families
of diagrams with straight ends are stacked time by time: the ribbons that are joined are the same
at all times, and the merged curves depend smoothly on the time.

## Main statements

* `Export.exists_stackFamily`: the stack of two smooth families.
* `Export.exists_isDeformationStep_stack_left`, `Export.exists_isDeformationStep_stack_right`: a
  deformation of one of two stacked diagrams deforms the stack.
* `Export.isDeformableTo_of_isStack`: stacks of deformable diagrams are deformable.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B D : Boundary C}

/-- In a family of diagrams with straight ends the free ends stay over their points. -/
theorem endsAt_of_family (F : Diagram.Family A B univ)
    (hF : ∀ t ht, (F.diagram t ht).IsStraight) {t : ℝ} (s : ℝ) {r : Fin F.graph.ribbons}
    {e top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (h : (F.diagram t trivial).EndsAt r e top a) : (F.diagram s trivial).EndsAt r e top a := by
  obtain ⟨top', a', h'⟩ := (hF s trivial).exists_endsAt_of_isFree (r := r) (e := e) h.1
  have h1 := h.strand_level.symm.trans
    ((F.strand_free_eq isPreconnected_univ (b := (r, e)) h.1 (mem_univ t) (mem_univ s)).trans
      h'.strand_level)
  simp only [Prod.mk.injEq] at h1
  obtain rfl : top = top' := level_injective h1.2.2
  have ha : a = a' := by
    cases top
    · exact A.position_injective a h.2.1 a' h'.2.1 (Prod.ext h1.1 h1.2.1)
    · exact B.position_injective a h.2.1 a' h'.2.1 (Prod.ext h1.1 h1.2.1)
  rwa [ha]

/-- Two families of diagrams with straight ends have one matching of their pieces at all
times. -/
theorem stackMatching_eq (F : Diagram.Family A B univ) (G : Diagram.Family B D univ)
    (hF : ∀ t ht, (F.diagram t ht).IsStraight) (hG : ∀ t ht, (G.diagram t ht).IsStraight)
    (t : ℝ) :
    Stack.matching (F.diagram t trivial) (G.diagram t trivial) =
      Stack.matching (F.diagram 0 trivial) (G.diagram 0 trivial) := by
  have hJ : ∀ (t s : ℝ) z w, Stack.Joined (F.diagram t trivial) (G.diagram t trivial) z w →
      Stack.Joined (F.diagram s trivial) (G.diagram s trivial) z w := by
    rintro t s ⟨r | r, e⟩ ⟨r' | r', e'⟩ h
    · exact h
    · obtain ⟨a, h1, h2⟩ := h
      exact ⟨a, endsAt_of_family F hF s h1, endsAt_of_family G hG s h2⟩
    · obtain ⟨a, h1, h2⟩ := h
      exact ⟨a, endsAt_of_family F hF s h1, endsAt_of_family G hG s h2⟩
    · exact h
  refine Matching.eq_of_mate_eq (funext fun z => ?_)
  by_cases h : ∃ w, Stack.Joined (F.diagram 0 trivial) (G.diagram 0 trivial) z w
  · obtain ⟨w, hw⟩ := h
    exact (Stack.mate_eq_of_joined (F := F.diagram t trivial) (G := G.diagram t trivial)
      (hJ 0 t z w hw)).trans
      (Stack.mate_eq_of_joined (F := F.diagram 0 trivial) (G := G.diagram 0 trivial) hw).symm
  · exact (Stack.mate_eq_self (F := F.diagram t trivial) (G := G.diagram t trivial)
      fun ⟨w, hw⟩ => h ⟨w, hJ t 0 z w hw⟩).trans
      (Stack.mate_eq_self (F := F.diagram 0 trivial) (G := G.diagram 0 trivial) h).symm

/-- Assemblies with the same pieces, joins, directions and colours form diagrams of one coloured
graph. -/
theorem shape_diagram_congr {P K : Type} [Finite P] [Finite K] (T T₀ : Assembly A D P K)
    (hM : T.M = T₀.M) (hdir : T.dir = T₀.dir) (hcol : T.col = T₀.col) (hlegs : T.legs = T₀.legs)
    (harrow : T.arrow = T₀.arrow) :
    T.diagram.shape = ⟨T₀.graph, T₀.diagram.colouring,
      fun r s => T₀.M.merged T.curve (T₀.chain r) s,
      fun r s => T₀.M.merged T.frame (T₀.chain r) s,
      fun c q => T.plaque ((Finite.equivFin K).symm c) q⟩ := by
  cases T
  cases T₀
  dsimp only at hM hdir hcol hlegs harrow
  subst hM hdir hcol hlegs harrow
  rfl

/-- The diagram of the assembly of two stacked diagrams, given by equal data, is their stack. -/
theorem isStack_copy_diagram {X : Diagram A B} {Y : Diagram B D} (hX : X.IsStraight)
    (hY : Y.IsStraight) (M : Matching (Stack.Piece X Y)) (dir : Stack.Piece X Y → Bool)
    (col : Stack.Piece X Y → C)
    (legs : Stack.Coupon X Y → Bool → List (Stack.Piece X Y × Bool))
    (arrow : Stack.Coupon X Y → Arrow C)
    (h : (Stack.assembly X Y hX hY).M = M ∧ (Stack.assembly X Y hX hY).dir = dir ∧
      (Stack.assembly X Y hX hY).col = col ∧ (Stack.assembly X Y hX hY).legs = legs ∧
      (Stack.assembly X Y hX hY).arrow = arrow ∧
      (Stack.assembly X Y hX hY).curve = Stack.curve X Y ∧
      (Stack.assembly X Y hX hY).frame = Stack.frame X Y ∧
      (Stack.assembly X Y hX hY).plaque = Stack.plaque X Y) :
    X.IsStack Y ((Stack.assembly X Y hX hY).copy M dir col legs arrow (Stack.curve X Y)
      (Stack.frame X Y) (Stack.plaque X Y) h).diagram := by
  rw [Assembly.copy_eq _ _ _ _ _ _ _ _ _ h]
  exact Stack.isStack_diagram hX hY

/-- **The stack of two smooth families**, run with the smooth step of the time. -/
theorem exists_stackFamily (F : Diagram.Family A B (Icc (0 : ℝ) 1))
    (G : Diagram.Family B D (Icc (0 : ℝ) 1)) :
    ∃ S : Diagram.Family A D univ, ∀ t, (F.extendTime.diagram t trivial).IsStack
      (G.extendTime.diagram t trivial) (S.diagram t trivial) := by
  obtain ⟨F', hF, hFfig⟩ := LatticeConjectures.Skein.exists_straightFamily F
  obtain ⟨G', hG, hGfig⟩ := LatticeConjectures.Skein.exists_straightFamily G
  let Fl : ℝ → Diagram A B := fun t => F'.diagram t trivial
  let Gl : ℝ → Diagram B D := fun t => G'.diagram t trivial
  have hFs : ∀ t, (Fl t).IsStraight := fun t => hF t trivial
  have hGs : ∀ t, (Gl t).IsStraight := fun t => hG t trivial
  let T : ℝ → Assembly A D (Stack.Piece (Fl 0) (Gl 0)) (Stack.Coupon (Fl 0) (Gl 0)) := fun t =>
    (Stack.assembly (Fl t) (Gl t) (hFs t) (hGs t)).copy (Stack.matching (Fl 0) (Gl 0))
      (Stack.dir (Fl 0) (Gl 0)) (Stack.col (Fl 0) (Gl 0)) (Stack.legs (Fl 0) (Gl 0))
      (Stack.arrow (Fl 0) (Gl 0)) (Stack.curve (Fl t) (Gl t)) (Stack.frame (Fl t) (Gl t))
      (Stack.plaque (Fl t) (Gl t))
      ⟨stackMatching_eq F' G' hF hG t, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hT : ∀ t, (Fl t).IsStack (Gl t) (T t).diagram := fun t => by
    exact isStack_copy_diagram (X := Fl t) (Y := Gl t) (hFs t) (hGs t)
      (Stack.matching (Fl 0) (Gl 0)) (Stack.dir (Fl 0) (Gl 0)) (Stack.col (Fl 0) (Gl 0))
      (Stack.legs (Fl 0) (Gl 0)) (Stack.arrow (Fl 0) (Gl 0))
      ⟨stackMatching_eq F' G' hF hG t, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcurve : ∀ p : Stack.Piece (Fl 0) (Gl 0),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => Stack.curve (Fl z.1) (Gl z.1) p z.2 := by
    rintro (r | r)
    · have h : ContDiff ℝ ∞ (F'.strand r) :=
        contDiffOn_univ.1 (by simpa using F'.strand_contDiffOn r)
      exact (contDiff_squeeze false).comp h
    · have h : ContDiff ℝ ∞ (G'.strand r) :=
        contDiffOn_univ.1 (by simpa using G'.strand_contDiffOn r)
      exact (contDiff_squeeze true).comp h
  have hframe : ∀ p : Stack.Piece (Fl 0) (Gl 0),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => Stack.frame (Fl z.1) (Gl z.1) p z.2 := by
    rintro (r | r)
    · have h : ContDiff ℝ ∞ (F'.framing r) :=
        contDiffOn_univ.1 (by simpa using F'.framing_contDiffOn r)
      exact squeezeL.contDiff.comp h
    · have h : ContDiff ℝ ∞ (G'.framing r) :=
        contDiffOn_univ.1 (by simpa using G'.framing_contDiffOn r)
      exact squeezeL.contDiff.comp h
  have hshape : ∀ t, (T t).diagram.shape = _ := fun t => shape_diagram_congr (T t) (T 0)
    (rfl : Stack.matching (Fl 0) (Gl 0) = Stack.matching (Fl 0) (Gl 0))
    (rfl : Stack.dir (Fl 0) (Gl 0) = Stack.dir (Fl 0) (Gl 0))
    (rfl : Stack.col (Fl 0) (Gl 0) = Stack.col (Fl 0) (Gl 0))
    (rfl : Stack.legs (Fl 0) (Gl 0) = Stack.legs (Fl 0) (Gl 0))
    (rfl : Stack.arrow (Fl 0) (Gl 0) = Stack.arrow (Fl 0) (Gl 0))
  let S : Diagram.Family A D univ :=
    { graph := (T 0).graph
      colouring := (T 0).diagram.colouring
      strand := fun r z => (Stack.matching (Fl 0) (Gl 0)).merged
        (Stack.curve (Fl z.1) (Gl z.1)) ((T 0).chain r) z.2
      framing := fun r z => (Stack.matching (Fl 0) (Gl 0)).merged
        (Stack.frame (Fl z.1) (Gl z.1)) ((T 0).chain r) z.2
      plaque := fun c z =>
        Stack.plaque (Fl z.1) (Gl z.1) ((Finite.equivFin (Stack.Coupon (Fl 0) (Gl 0))).symm c) z.2
      strand_contDiffOn := fun r => (LatticeConjectures.Skein.contDiff_merged_family
        (M := Stack.matching (Fl 0) (Gl 0)) (γ := fun t => Stack.curve (Fl t) (Gl t))
        (fun t => (T t).fits_curve) hcurve
        ((T 0).chain r)).contDiffOn
      framing_contDiffOn := fun r => (LatticeConjectures.Skein.contDiff_merged_family
        (M := Stack.matching (Fl 0) (Gl 0)) (γ := fun t => Stack.frame (Fl t) (Gl t))
        (fun t => (T t).fits_frame) hframe
        ((T 0).chain r)).contDiffOn
      plaque_contDiffOn := fun c => by
        rcases (Finite.equivFin (Stack.Coupon (Fl 0) (Gl 0))).symm c with c | c
        · exact (contDiff_squeeze false).comp_contDiffOn (F'.plaque_contDiffOn c)
        · exact (contDiff_squeeze true).comp_contDiffOn (G'.plaque_contDiffOn c)
      exists_diagram := fun t _ => ⟨(T t).diagram, hshape t⟩ }
  refine ⟨S, fun t => ?_⟩
  rw [← S.eq_diagram (D := (T t).diagram) trivial (hshape t)]
  have h := hT t
  unfold Diagram.IsStack at h ⊢
  rwa [← hFfig t trivial, ← hGfig t trivial]

/-- A smooth family of diagrams ends in diagrams with the data of its ends. -/
theorem extendTime_diagram_zero_one (F : Diagram.Family A B (Icc (0 : ℝ) 1)) :
    F.extendTime.diagram 0 trivial = F.diagram 0 (left_mem_Icc.2 zero_le_one) ∧
      F.extendTime.diagram 1 trivial = F.diagram 1 (right_mem_Icc.2 zero_le_one) := by
  constructor
  · refine F.eq_diagram _ (show F.extendTime.shapeAt 0 = F.shapeAt 0 from ?_)
    simp [Diagram.Family.shapeAt, Diagram.Family.extendTime, Real.smoothTransition.zero]
  · refine F.eq_diagram _ (show F.extendTime.shapeAt 1 = F.shapeAt 1 from ?_)
    simp [Diagram.Family.shapeAt, Diagram.Family.extendTime, Real.smoothTransition.one]

/-- Two diagrams with one figure have the stacks of each other. -/
theorem isStack_congr {F F' : Diagram A B} {G G' : Diagram B D} {S : Diagram A D}
    (hF : F.figure = F'.figure) (hG : G.figure = G'.figure) (h : F.IsStack G S) :
    F'.IsStack G' S := by
  unfold Diagram.IsStack at h ⊢
  rwa [← hF, ← hG]

/-- Two stacks of the same diagrams have the same figure. -/
theorem figure_eq_of_isStack {F : Diagram A B} {G : Diagram B D} {S S' : Diagram A D}
    (h : F.IsStack G S) (h' : F.IsStack G S') : S.figure = S'.figure :=
  Prod.ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

/-- Two stacks of the same diagrams are deformable into each other. -/
theorem isDeformableTo_of_isStack_self {F : Diagram A B} {G : Diagram B D} {S S' : Diagram A D}
    (h : F.IsStack G S) (h' : F.IsStack G S') : S.IsDeformableTo S' :=
  Diagram.isDeformableTo_of_figure_eq (figure_eq_of_isStack h h')

/-- **Two smooth families of composable diagrams deform the stack of their first ends into the
stack of their last ends**, up to diagrams with the same figures. -/
theorem exists_isDeformationStep_of_isStack_family (F : Diagram.Family A B (Icc (0 : ℝ) 1))
    (G : Diagram.Family B D (Icc (0 : ℝ) 1)) {S S' : Diagram A D}
    (h : (F.diagram 0 (left_mem_Icc.2 zero_le_one)).IsStack
      (G.diagram 0 (left_mem_Icc.2 zero_le_one)) S)
    (h' : (F.diagram 1 (right_mem_Icc.2 zero_le_one)).IsStack
      (G.diagram 1 (right_mem_Icc.2 zero_le_one)) S') :
    ∃ X X' : Diagram A D, X.figure = S.figure ∧ X.IsDeformationStep X' ∧
      X'.figure = S'.figure := by
  obtain ⟨Φs, hΦs⟩ := exists_stackFamily F G
  have h0 := hΦs 0
  have h1 := hΦs 1
  rw [(extendTime_diagram_zero_one F).1, (extendTime_diagram_zero_one G).1] at h0
  rw [(extendTime_diagram_zero_one F).2, (extendTime_diagram_zero_one G).2] at h1
  exact ⟨_, _, figure_eq_of_isStack h0 h, Diagram.isDeformationStep_iff_exists_family.2
    ⟨Φs.restrict (subset_univ (Icc (0 : ℝ) 1)), rfl, rfl⟩, figure_eq_of_isStack h1 h'⟩

/-- A deformation step of the lower of two stacked diagrams deforms the stack, up to diagrams
with the same figures. -/
theorem exists_isDeformationStep_stack_left {F F' : Diagram A B} {G : Diagram B D}
    {S S' : Diagram A D} (hF : F.IsDeformationStep F') (h : F.IsStack G S) (h' : F'.IsStack G S') :
    ∃ X X' : Diagram A D, X.figure = S.figure ∧ X.IsDeformationStep X' ∧
      X'.figure = S'.figure := by
  obtain ⟨Φ, h₀, h₁⟩ := Diagram.isDeformationStep_iff_exists_family.1 hF
  obtain ⟨K, hK⟩ := LatticeConjectures.Skein.exists_family_const G
  refine exists_isDeformationStep_of_isStack_family Φ K ?_ ?_ <;> rw [hK]
  · rwa [← Φ.eq_diagram (left_mem_Icc.2 zero_le_one) h₀]
  · rwa [← Φ.eq_diagram (right_mem_Icc.2 zero_le_one) h₁]

/-- A deformation step of the upper of two stacked diagrams deforms the stack, up to diagrams
with the same figures. -/
theorem exists_isDeformationStep_stack_right {F : Diagram A B} {G G' : Diagram B D}
    {S S' : Diagram A D} (hG : G.IsDeformationStep G') (h : F.IsStack G S) (h' : F.IsStack G' S') :
    ∃ X X' : Diagram A D, X.figure = S.figure ∧ X.IsDeformationStep X' ∧
      X'.figure = S'.figure := by
  obtain ⟨Φ, h₀, h₁⟩ := Diagram.isDeformationStep_iff_exists_family.1 hG
  obtain ⟨K, hK⟩ := LatticeConjectures.Skein.exists_family_const F
  refine exists_isDeformationStep_of_isStack_family K Φ ?_ ?_ <;> rw [hK]
  · rwa [← Φ.eq_diagram (left_mem_Icc.2 zero_le_one) h₀]
  · rwa [← Φ.eq_diagram (right_mem_Icc.2 zero_le_one) h₁]

/-- **Stacks of deformable diagrams are deformable into each other.** -/
theorem isDeformableTo_of_isStack {F F' : Diagram A B} {G G' : Diagram B D}
    (hF : F.IsDeformableTo F') (hG : G.IsDeformableTo G') {S S' : Diagram A D}
    (h : F.IsStack G S) (h' : F'.IsStack G' S') : S.IsDeformableTo S' := by
  have left : ∀ {F F' : Diagram A B} (G : Diagram B D), F.IsDeformableTo F' →
      ∀ {S S' : Diagram A D}, F.IsStack G S → F'.IsStack G S' → S.IsDeformableTo S' := by
    intro F F' G hF
    induction hF with
    | rel F F' e =>
      intro S S' h h'
      rcases e with e | e
      · exact isDeformableTo_of_isStack_self (isStack_congr e rfl h) h'
      · obtain ⟨X, X', hX, hXX', hX'⟩ := exists_isDeformationStep_stack_left e h h'
        exact ((Diagram.isDeformableTo_of_figure_eq hX.symm).trans (.rel _ _ (.inr hXX'))).trans
          (Diagram.isDeformableTo_of_figure_eq hX')
    | refl F => exact fun h h' => isDeformableTo_of_isStack_self h h'
    | symm F F' _ ih => exact fun h h' => (ih h' h).symm
    | trans F F₁ F₂ _ _ ih ih' =>
      intro S S' h h'
      obtain ⟨S₁, h₁⟩ := F₁.exists_isStack G
      exact (ih h h₁).trans (ih' h₁ h')
  have right : ∀ (F : Diagram A B) {G G' : Diagram B D}, G.IsDeformableTo G' →
      ∀ {S S' : Diagram A D}, F.IsStack G S → F.IsStack G' S' → S.IsDeformableTo S' := by
    intro F G G' hG
    induction hG with
    | rel G G' e =>
      intro S S' h h'
      rcases e with e | e
      · exact isDeformableTo_of_isStack_self (isStack_congr rfl e h) h'
      · obtain ⟨X, X', hX, hXX', hX'⟩ := exists_isDeformationStep_stack_right e h h'
        exact ((Diagram.isDeformableTo_of_figure_eq hX.symm).trans (.rel _ _ (.inr hXX'))).trans
          (Diagram.isDeformableTo_of_figure_eq hX')
    | refl G => exact fun h h' => isDeformableTo_of_isStack_self h h'
    | symm G G' _ ih => exact fun h h' => (ih h' h).symm
    | trans G G₁ G₂ _ _ ih ih' =>
      intro S S' h h'
      obtain ⟨S₁, h₁⟩ := F.exists_isStack G₁
      exact (ih h h₁).trans (ih' h₁ h')
  obtain ⟨S₁, h₁⟩ := F'.exists_isStack G
  exact (left G hF h h₁).trans (right F' hG h₁ h')

end Export

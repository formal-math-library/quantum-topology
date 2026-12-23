/-
Two diagrams of one code moved to agree in a disc, with the maps that move them.
-/
import Canon.Lemmas.Diagram.Layout.DiscPosition

/-!
# Agreement inside a disc, keeping track of the maps

`Diagram.PD.exists_agree_in_disc` moves two diagrams of one code until they agree inside a disc
that holds all crossings.  To follow an outer side of an arc through this, the isotopies and the
change of parameters are needed: they are kept here, for two markings of the code, with the same
proof.

## Main results

* `LowDimensionalTopology.exists_agree_in_disc_of_isMarking`: the two isotopies and the agreement.
-/

open Set Filter Metric Diagram Diagram.PD
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology

variable {k : ℕ} {P : PD} {o : P.Orientation} {D D' : PlaneDiagram k}
  {comp comp' : P.Dart → Fin k} {par par' : P.Dart → ℝ}

/-- **Agreement inside a disc, with the maps.**  Two markings of one code, the first diagram in
one piece: after a numbering and new parameters of the second diagram, isotopies of the plane
carry both to diagrams that agree inside a closed disc with all crossings inside. -/
theorem exists_agree_in_disc_of_isMarking (hm : P.IsMarking o D comp par)
    (hm' : P.IsMarking o D' comp' par') (hc : D.MeetsConnected) (hk : 0 < k) :
    ∃ (σ : Equiv.Perm (Fin k)) (φ : Fin k → ℝ → ℝ) (C C' : Set (EuclideanSpace ℝ (Fin 2)))
      (ψ ψ' : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (D₁ D₂ : PlaneDiagram k) (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ),
      (∀ i, IsCircleReparam (φ i)) ∧
      (∀ d, SameParam (σ (comp d)) (comp' d) (φ (comp d) (par d)) (par' d)) ∧
      CompactFamily.IsIsotopy C ψ ∧ CompactFamily.IsIsotopy C' ψ' ∧
      (∀ i t, D₁ i t = ψ 1 (D i t)) ∧ (∀ i t, D₂ i t = ψ' 1 (D' (σ i) (φ i t))) ∧
      D.PlaneIsotopic D₁ ∧ D'.PlaneIsotopic D₂ ∧ 0 < ρ ∧
      D₁.crossings ⊆ Metric.ball c ρ ∧ D₂.crossings ⊆ Metric.ball c ρ ∧
      (∀ i, ∃ t, D₁ i t ∈ Metric.ball c ρ) ∧
      (∀ i t, D₁ i t ∈ closedBall c ρ ↔ D₂ i t ∈ closedBall c ρ) ∧
      (∀ i t, D₁ i t ∈ closedBall c ρ →
        D₁ i =ᶠ[𝓝 t] D₂ i ∧ (D₁.IsOver i t ↔ D₂.IsOver i t)) ∧
      ∀ i t, ‖D₁ i t - c‖ = ρ → ⟪D₁ i t - c, deriv (D₁ i) t⟫ ≠ 0 := by
  classical
  obtain ⟨σ, φ, hφ, hplace⟩ := hm.isCourse.exists_reparam hm'.isCourse
  have hid : ∀ d : P.Dart, SameParam ((1 : Equiv.Perm (Fin k)) (comp d)) (comp d)
      ((fun _ => id : Fin k → ℝ → ℝ) (comp d) (par d)) (par d) := fun d => ⟨rfl, 0, by simp⟩
  obtain ⟨T, -, hforest, hspan⟩ :=
    hm.isCourse.frame.exists_forest_avoiding ∅ fun e he => he.elim
  set F : Layout.Frame k := { hm.isCourse.frame with tree := T }
  obtain ⟨η, hη⟩ := F.eventually_isMargin.exists
  have hp : Layout.IsProjection F η fun i t => D i t := hm.isCourse.isProjection T (σ := 1)
    (φ := fun _ => id) (fun _ => isCircleReparam_id) hid hm.2.1 hm.2.2.2.1 hη
    fun x y e hne hpair => absurd
      (hm.isCourse.isPair_of_doublePoint hm (σ := 1) (φ := fun _ => id)
        (fun _ => isCircleReparam_id) hid e hne) hpair
  have hq : Layout.IsProjection F η fun i t => D' (σ i) (φ i t) :=
    hm.isCourse.isProjection T hφ hplace hm'.2.1 hm'.2.2.2.1 hη fun x y e hne hpair =>
      absurd (hm.isCourse.isPair_of_doublePoint hm' hφ hplace e hne) hpair
  -- equal near the tree
  obtain ⟨η', C₁, φ₁, hη', hle, hφ₁, hmatch⟩ := hp.exists_isotopy_match hq hforest
  set p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t => φ₁ 1 (D i t)
  set q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t => D' (σ i) (φ i t)
  have hp₁ : Layout.IsProjection F η' p := (hp.comp_isotopy hφ₁ 1).mono hη' hle
  have hq₁ : Layout.IsProjection F η' q := hq.mono hη' hle
  have hcore : ∀ x, F.Core x → Layout.Agree p q x := fun x hx =>
    (Layout.Frame.eventually_prohibited_of_core hη' hx).mono fun s hs => hmatch _ hs
  -- the places at which they differ
  set Z : Fin k → Set ℝ := fun i => {s | s ∈ Icc 0 (2 * Real.pi) ∧ ¬ Layout.Agree p q (i, s)}
  have hZ : ∀ i, IsCompact (Z i) := fun i =>
    isCompact_Icc.inter_right
      (isClosed_compl_iff.2 (isOpen_setOfPred_eventually_nhds (p := fun s => p i s = q i s)))
  set W : Set (EuclideanSpace ℝ (Fin 2)) := (⋃ i, p i '' Z i ∪ q i '' Z i)ᶜ
  have hW : IsOpen W := (isCompact_iUnion fun i =>
    ((hZ i).image (hp₁.continuous i)).union ((hZ i).image (hq₁.continuous i))).isClosed.isOpen_compl
  have hcoreW : ∀ x, F.Core x → p x.1 x.2 ∈ W := by
    intro x hx hmem
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    have hkey : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, Layout.IsProjection F η' f →
        ∀ s ∈ Z i, f x.1 x.2 ≠ f i s := by
      intro f hf s hs e
      refine hs.2 (hcore _ ?_)
      rcases hf.unique x (i, s) (Layout.Frame.prohibited_of_core hη'.le hx) e with hsp | hpair
      · exact hx.congr hsp.symm
      · exact Or.inl hpair.symm.isNode
    rcases hi with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
    · exact hkey hp₁ s hs e.symm
    · exact hkey hq₁ s hs ((hcore x hx).eq_of_nhds.symm.trans e.symm)
  have hagree : ∀ i t, p i t ∈ W ∨ q i t ∈ W → Layout.Agree p q (i, t) := by
    intro i t ht
    by_contra hn
    set s := toIcoMod Real.two_pi_pos 0 t
    have hst : SamePoint ((i, t) : CirclePoint k) (i, s) :=
      ⟨rfl, toIcoDiv Real.two_pi_pos 0 t, by
        show t - s = _
        rw [self_sub_toIcoMod, zsmul_eq_mul]⟩
    have hsZ : s ∈ Z i := by
      refine ⟨?_, fun ha => hn (Layout.Agree.congr hp₁ hq₁ hst ha)⟩
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      exact ⟨this.1, by linarith [this.2]⟩
    rcases ht with ht | ht
    · exact ht (mem_iUnion.2 ⟨i, Or.inl ⟨s, hsZ, (hst.apply_eq hp₁.periodic).symm⟩⟩)
    · exact ht (mem_iUnion.2 ⟨i, Or.inr ⟨s, hsZ, (hst.apply_eq hq₁.periodic).symm⟩⟩)
  -- the tree into a disc
  obtain ⟨a₀, -⟩ := (F.cover (⟨0, hk⟩, 0)).exists
  obtain ⟨C, Φ, c, r, hΦ, hCW, hr, hball, hin⟩ := hp₁.exists_isotopy_shrink hforest
    (hm.treeJoined hspan hc) a₀ hW hcoreW
  have hback : ∀ y, Φ 1 y ∈ Metric.ball c r → y ∈ W := fun y hy => by
    by_cases hyC : y ∈ C
    · exact hCW hyC
    · exact hball (hΦ.eq_self 1 y hyC ▸ hy)
  have hΦ₁ := hΦ.comp hφ₁
  obtain ⟨D₁, hD₁, hD₁c, hD₁o⟩ := D.exists_planeIsotopic_image 1 (φ := fun _ => id)
    (fun _ => isCircleReparam_id) hΦ₁
  obtain ⟨D₂, hD₂, hD₂c, hD₂o⟩ := D'.exists_planeIsotopic_image σ hφ hΦ
  have hD₁p : ∀ i t, D₁ i t = Φ 1 (p i t) := hD₁c
  have hD₂q : ∀ i t, D₂ i t = Φ 1 (q i t) := hD₂c
  -- the radius
  set K : Set (EuclideanSpace ℝ (Fin 2)) :=
    (⋃ e : F.Arc, {Φ 1 (p (F.comp e) (F.start e))}) ∪
      ⋃ e ∈ T, (fun t => Φ 1 (p (F.comp e) t)) '' Icc (F.start e) (F.stop e)
  have hK : IsCompact K := by
    refine (isCompact_iUnion fun e => isCompact_singleton).union
      (T.finite_toSet.isCompact_biUnion fun e _ => isCompact_Icc.image ?_)
    exact (hΦ.contDiff_apply 1).continuous.comp (hp₁.continuous _)
  have hKball : K ⊆ Metric.ball c r := by
    rintro y (hy | hy)
    · obtain ⟨e, rfl⟩ := mem_iUnion.1 hy
      exact hin (F.comp e, F.start e) (Or.inl ⟨e, SamePoint.refl _⟩)
    · obtain ⟨e, he, t, ht, rfl⟩ := mem_iUnion₂.1 hy
      exact hin (F.comp e, t) (Or.inr ⟨e, he, rfl, 0, by simpa using ht⟩)
  obtain ⟨r₀, ⟨hr₀, hr₀r⟩, hKr₀⟩ := exists_pos_lt_subset_ball hr hK.isClosed hKball
  obtain ⟨ρ, hρ, htrans⟩ := exists_transverse_radius (f := fun i => D₁ i) D₁.contDiff c hr₀.le
    hr₀r
  have hρr : closedBall c ρ ⊆ Metric.ball c r := closedBall_subset_ball hρ.2
  have hnodeball : ∀ x, F.IsNode x → D₁ x.1 x.2 ∈ Metric.ball c ρ := by
    rintro x ⟨e, he⟩
    refine ball_subset_ball hρ.1.le (hKr₀ (Or.inl (mem_iUnion.2 ⟨e, ?_⟩)))
    rw [mem_singleton_iff, hD₁p]
    exact congrArg (Φ 1) (he.apply_eq hp₁.periodic)
  have hpair : ∀ {x y : CirclePoint k}, p x.1 x.2 = p y.1 y.2 → ¬ SamePoint x y →
      F.IsPair x y := fun {x y} e hne =>
    hm.isCourse.isPair_of_doublePoint hm (σ := 1) (φ := fun _ => id)
      (fun _ => isCircleReparam_id) hid ((hφ₁.bijective 1).1 e) hne
  have hpair' : ∀ {x y : CirclePoint k}, q x.1 x.2 = q y.1 y.2 → ¬ SamePoint x y →
      F.IsPair x y := fun {x y} e hne => hm.isCourse.isPair_of_doublePoint hm' hφ hplace e hne
  have hsame : ∀ i t, D₁ i t ∈ closedBall c ρ ∨ D₂ i t ∈ closedBall c ρ →
      D₁ i =ᶠ[𝓝 t] D₂ i := by
    intro i t ht
    have : Layout.Agree p q (i, t) := hagree i t <| ht.imp
      (fun h => hback _ (hD₁p i t ▸ hρr h)) fun h => hback _ (hD₂q i t ▸ hρr h)
    exact this.mono fun s hs => by rw [hD₁p, hD₂q, hs]
  refine ⟨σ, φ, _, _, _, _, D₁, D₂, c, ρ, hφ, hplace, hΦ₁, hΦ, hD₁c, hD₂c, hD₁, hD₂,
    hr₀.trans hρ.1, ?_, ?_, fun i => ?_, fun i t =>
    ⟨fun h => (hsame i t (Or.inl h)).eq_of_nhds ▸ h,
      fun h => (hsame i t (Or.inr h)).eq_of_nhds.symm ▸ h⟩,
    fun i t h => ⟨hsame i t (Or.inl h), ?_⟩, htrans⟩
  · rintro y ⟨i, j, s, t, rfl, e, hne⟩
    rw [hD₁p, hD₁p] at e
    exact hnodeball (i, s)
      (hpair (x := (i, s)) (y := (j, t)) ((hΦ.bijective 1).1 e.symm) hne).isNode
  · rintro y ⟨i, j, s, t, rfl, e, hne⟩
    rw [hD₂q, hD₂q] at e
    have hn : F.IsNode (i, s) :=
      (hpair' (x := (i, s)) (y := (j, t)) ((hΦ.bijective 1).1 e.symm) hne).isNode
    rw [hD₂q, ← (hcore (i, s) (Or.inl hn)).eq_of_nhds, ← hD₁p]
    exact hnodeball (i, s) hn
  · obtain ⟨e, n, he, -⟩ := (F.cover (i, 0)).exists
    exact ⟨F.start e, hnodeball (i, F.start e) ⟨e, he, 0, by simp [Layout.Frame.endPoint]⟩⟩
  · rw [hD₁o, hD₂o]
    exact (hm.isOver_iff_isOver hm' hφ hplace i t).symm

end LowDimensionalTopology

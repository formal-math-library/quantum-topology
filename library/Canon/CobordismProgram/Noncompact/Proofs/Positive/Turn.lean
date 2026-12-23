import Canon.CobordismProgram.Noncompact.Proofs.Positive.LineDeformation
import Canon.CobordismProgram.Noncompact.Proofs.Positive.SheetStage

/-!
# Adapted labels on rising families

After the sheet stage on the first chart of the eigenlines a turn of the frames, natural along a
path of invertible matrices, puts the second vector on the marked one, which is the line in the
other chart.  The sheet stage there leaves adapted labels at all critical points.

## Main results

* `CobordismProgram.Noncompact.exists_markedTurn`: the turn onto the marked vector.
* `CobordismProgram.Noncompact.exists_labelledDeformation`: rising families with an extended
  frame deform to ones with adapted labels.
-/

open CategoryTheory Simplicial Set Filter Canon Canon.Bordism
open CobordismLow
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Generic (atParam IsChartBound)
open CobordismLow.Opens (value)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismProgram.Noncompact

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x y : StructuredFamily (fieldStructure labelType) m k b}

/-- A deformation which changes no member keeps a rising family rising. -/
theorem keepsOver_isRising_of_family {G : Tower.Deformation x y} (hx : IsRising x.family)
    (h : ∀ s r, (G.member s r).family = (atParam x s).family) :
    G.KeepsOver (fun z ↦ IsRising z.family) univ := fun s _ r ↦ by
  show IsRising (G.member s r).family
  rw [h s r]
  exact (isRising_iff_atParam x).1 hx s

/-- The last family of a deformation keeping a property over a set has it there. -/
theorem atParam_of_keepsOver {G : Tower.Deformation x y}
    {Q : StructuredFamily (fieldStructure labelType) m k ⦋0⦌ → Prop}
    {S : Set (TopologicalSimplex b.len)} (h : G.KeepsOver Q S) {s : TopologicalSimplex b.len}
    (hs : s ∈ S) : Q (atParam y s) :=
  G.member_one s ▸ h s hs 1

/-- The shear by `s v` in the second coordinate, then by `-s u` in the first. -/
def turnColumn (s u v : ℝ) (e : ℝ × ℝ) : ℝ × ℝ :=
  (e.1 - s * u * (s * v * e.1 + e.2), s * v * e.1 + e.2)

/-- **The turn onto the marked vector.** Where the labels are adapted or the marked vector lies,
a deformation of the frames makes the marked vector the second one, keeping adapted labels over
the boundary. -/
theorem exists_markedTurn {W : Set (Coords N × TopologicalSimplex b.len)}
    {f : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N}
    {A O : Set (Coords N × TopologicalSimplex b.len)}
    {slope slope' : Coords N × TopologicalSimplex b.len → ℝ}
    (hA : IsLineChart x W f A O slope slope')
    (hcov : criticalSet x N ⊆ labelledInterior x N ∪ O)
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ l, s l = 0) →
      HasCriticalPointsIn IsLabelled (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      (∀ s r, (G.member s r).family = (atParam x s).family) ∧
      G.KeepsOver (HasCriticalPointsIn IsLabelled) {s | ∃ l, s l = 0} ∧
      ∃ (W' : Set (Coords N × TopologicalSimplex b.len))
        (f' : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N)
        (A' : Set (Coords N × TopologicalSimplex b.len)),
        IsLineChart y W' f' A' ∅ 0 0 ∧ criticalSet y N ⊆ labelledInterior y N ∪ ∅ ∪ A' := by
  have hN := hA.chartBound
  let co : x.family.total → Coords N × TopologicalSimplex b.len := fun p ↦ familyCoords N p.1
  have hco : Continuous co := ((projLinear 2 N).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hco' : ∀ q (h : inclPoint N q ∈ x.family.total), co ⟨_, h⟩ = q := fun q _ ↦ by
    simp [co, familyCoords, inclPoint_eq, projLinear_inclLinear]
  let M : C(x.family.total × I, (ℝ × ℝ) × (ℝ × ℝ)) :=
    ⟨fun z ↦ (turnColumn z.2 (slope (co z.1)) (slope' (co z.1)) (1 - z.2, -z.2),
      turnColumn z.2 (slope (co z.1)) (slope' (co z.1)) (z.2, 1 - z.2)), by
      have h₁ : Continuous fun z : x.family.total × I ↦ slope (co z.1) :=
        (continuousOn_univ.1 hA.smooth_slope.continuousOn).comp (hco.comp continuous_fst)
      have h₂ : Continuous fun z : x.family.total × I ↦ slope' (co z.1) :=
        (continuousOn_univ.1 hA.smooth_slope'.continuousOn).comp (hco.comp continuous_fst)
      have h₀ : Continuous fun z : x.family.total × I ↦ (z.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      have hcol : ∀ {a c : x.family.total × I → ℝ}, Continuous a → Continuous c → Continuous
          fun z ↦ turnColumn z.2 (slope (co z.1)) (slope' (co z.1)) (a z, c z) := fun ha hc ↦
        (ha.sub ((h₀.mul h₁).mul (((h₀.mul h₂).mul ha).add hc))).prodMk
          (((h₀.mul h₂).mul ha).add hc)
      exact (hcol (continuous_const.sub h₀) h₀.neg).prodMk (hcol h₀ (continuous_const.sub h₀))⟩
  have hM : ∀ z, turnDet (M z) ≠ 0 := fun z ↦ by
    have e : turnDet (M z) = (1 - (z.2 : ℝ)) ^ 2 + (z.2 : ℝ) ^ 2 := by
      simp only [M, ContinuousMap.coe_mk, turnDet, turnColumn]
      ring
    rw [e]
    nlinarith [sq_nonneg ((z.2 : ℝ) - 1 / 2)]
  let lab : C(x.family.total × I, ℝ × ℝ) :=
    ⟨fun z ↦ turnLabel (M z) (value x z.1).2, by
      have h₁ : Continuous fun z : x.family.total × I ↦ ((value x z.1).2 : ℝ × ℝ) :=
        ((x.str : TangentField labelType x.family.total).continuous_value :
          Continuous fun p ↦ ((value x p) : (Fin 2 → Ambient 2) × (ℝ × ℝ))).snd.comp continuous_fst
      exact ((h₁.fst.mul M.continuous.fst.fst).add (h₁.snd.mul M.continuous.fst.snd)).prodMk
        ((h₁.fst.mul M.continuous.snd.fst).add (h₁.snd.mul M.continuous.snd.snd))⟩
  have hkeep : ∀ p (r : I), IsCriticalIn IsLabelled x p → ∀ c,
      IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 →
        IsLabelled (criticalData (fun ξ ↦ c (turnMap (M (p, r)) ξ)) (lab (p, r))) :=
    fun p r hlp c hc hcr ↦ isLabelled_turnChart hc hcr (hM _) (hlp c hc hcr)
  obtain ⟨y, G, hy, hval, hfam, hclass⟩ := exists_frameDeformation x M lab hM
    (fun p ↦ by simp [M, turnColumn])
    (fun p ↦ by simp [lab, M, turnColumn, turnLabel, labelValue])
  refine ⟨y, G, hfam, fun s hs r ↦ hclass _ s r fun p hp ↦
    hkeep p r (isCriticalIn_of_atParam (hbd _ (hp.symm ▸ hs))), ?_⟩
  have hyN : IsChartBound y.family N := hy.symm ▸ hN
  have hcs : criticalSet y N = criticalSet x N := by
    rw [criticalSet_eq_image hyN, criticalSet_eq_image hN, hy]
  let Mq : Coords N × TopologicalSimplex b.len → (ℝ × ℝ) × (ℝ × ℝ) := fun q ↦
    ((slope q, -1), markedVector slope slope' q)
  have hMq : ∀ q (h : inclPoint N q ∈ x.family.total), M (⟨_, h⟩, 1) = Mq q := fun q h ↦ by
    simp [M, Mq, turnColumn, markedVector, hco' q h]
  have hMs : IsSmoothAlongFibres Mq W := ((hA.smooth_slope.prodMk
    hA.smooth_slope').comp_contDiff (g := fun u : ℝ × ℝ ↦
      ((u.1, (-1 : ℝ)), (1 - u.1 * u.2, u.2))) (by fun_prop) isOpen_univ).mono (subset_univ W)
  let f' : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N := fun q ↦ turnFrame (Mq q) (f q)
  have hf' : IsFrameExtension y W f' := isFrameExtension_turn hA.extension hMs hy fun q _ h ↦ by
    rw [hval _ h, ← hMq q (hy ▸ h)]
  have hlabel : ∀ q (h : inclPoint N q ∈ y.family.total), (value y ⟨_, h⟩).2 =
      turnLabel (Mq q) (value x ⟨inclPoint N q, hy ▸ h⟩).2 := fun q h ↦ by
    rw [hval _ h, ← hMq q (hy ▸ h)]
    rfl
  refine ⟨W, f', (O ∩ W) ∩ (W ∩ orbitSecond f' ⁻¹' Ioi 0),
    ⟨hyN, hf', hcs ▸ hA.criticalSet_subset, (hA.isOpen_snd.inter hf'.1).inter
      (hf'.continuousOn_orbitSecond.2.isOpen_inter_preimage hf'.1 isOpen_Ioi),
      fun q hq ↦ hq.1.2, isOpen_empty, HigherBord.isSmoothAlongFibres_const 0,
      HigherBord.isSmoothAlongFibres_const 0, fun q hq h ↦ ⟨?_, hq.2.2⟩, fun q hq ↦ hq.elim,
      fun q hq ↦ hq.2.elim⟩, fun q hq ↦ ?_⟩
  · rw [hlabel q h]
    exact (hA.marked q hq.1.1 (hy ▸ h)).1
  · rw [hcs] at hq
    rcases hcov hq with hql | hqO
    · refine Or.inl (Or.inl ?_)
      filter_upwards [hql] with p hp h
      refine isCriticalIn_turn (z := y) (q := ⟨_, h⟩)
        (p := (⟨inclPoint N p, hy ▸ h⟩ : x.family.total)) ?_ rfl
        (hM (⟨inclPoint N p, hy ▸ h⟩, 1)) (hval _ h) (hkeep _ 1 (hp _))
      exact congrArg (fun F : BordismFamily 2 m k _ ↦ fibre F.total _) hy
    · refine Or.inr ⟨⟨hqO, hA.criticalSet_subset hq⟩, hA.criticalSet_subset hq, ?_⟩
      have hq' : q ∈ criticalSet y N := hcs.symm ▸ hq
      obtain ⟨c, hc⟩ := Slices.exists_isFrameChart x ⟨_, hq.1⟩
      have hcr := (Slices.fderiv_lastTime_eq_zero_iff hc).2 hq.2
      have hcy : IsFrameChart (fibre y.family.total (inclPoint N q).2) (inclPoint N q).1
          (value y ⟨_, hq'.1⟩).1 fun ξ ↦ c (turnMap (Mq q) ξ) := by
        rw [hval _ hq'.1, show fibre y.family.total (inclPoint N q).2 =
          fibre x.family.total (inclPoint N q).2 by rw [hy], ← hMq q hq.1]
        exact isFrameChart_turn hc _
      show 0 < orbitSecond f' q
      rw [← hf'.hessVV_eq hyN (hA.criticalSet_subset hq) hq'.1 hq'.2 hcy
        (value x ⟨_, hq.1⟩).2]
      refine lt_of_lt_of_eq ?_ (hessian_turnChart hc hcr (Mq q) _ (value x ⟨_, hq.1⟩).2
        (0, 1) (0, 1)).symm
      rw [show turnMap (Mq q) (0, 1) = markedVector slope slope' q by simp [Mq, turnMap_apply]]
      exact (hA.marked q hqO hq.1).2 c hc hcr

/-- **Adapted labels.** A rising family with an extended frame, whose labels over the boundary are
adapted, deforms, staying rising and keeping the labels there adapted, to one with adapted labels
at all critical points. -/
theorem exists_labelledDeformation (hx : IsRising x.family) (hext : HasExtendedFrame x N)
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ l, s l = 0) →
      HasCriticalPointsIn IsLabelled (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      G.KeepsOver (fun z ↦ IsRising z.family) univ ∧
      G.KeepsOver (HasCriticalPointsIn IsLabelled) {s | ∃ l, s l = 0} ∧
      HasCriticalPointsIn IsLabelled y := by
  let bd : Set (TopologicalSimplex b.len) := {s | ∃ l, s l = 0}
  have hrise : ∀ {z z' : StructuredFamily (fieldStructure labelType) m k b}
      {G : Tower.Deformation z z'}, G.KeepsOver (fun w ↦ IsRising w.family) univ →
        IsRising z'.family := fun {z z' G} h ↦
    (isRising_iff_atParam z').2 fun s ↦ atParam_of_keepsOver h (mem_univ s)
  -- the first chart
  obtain ⟨x₁, G₁, hfam₁, hb₁, W, f, A, O, s, s', hA, hcov⟩ := exists_lineDeformation hx hext hbd
  have hr₁ := keepsOver_isRising_of_family hx hfam₁
  obtain ⟨j, hj⟩ := exists_isLineCovered (onlyFst := False) hA False.elim
    (fun s hs ↦ atParam_of_keepsOver hb₁ hs) hcov
  obtain ⟨x₂, G₂, hfix₂, hr₂, hx₂⟩ := exists_sheetStage j x₁ (hrise hr₁) hj
  have hb₂ : G₂.KeepsOver (HasCriticalPointsIn IsLabelled) bd :=
    hfix₂.keepsOver fun s hs ↦ atParam_of_keepsOver hb₁ hs
  -- the second chart
  obtain ⟨W₂, f₂, A₂, O₂, t, t', hA₂, -, hcov₂⟩ := hx₂.subset
  obtain ⟨x₃, G₃, hfam₃, hb₃, W₃, f₃, A₃, hA₃, hcov₃⟩ :=
    exists_markedTurn hA₂ hcov₂ fun s hs ↦ atParam_of_keepsOver hb₂ hs
  have hr₃ := keepsOver_isRising_of_family (hrise hr₂) hfam₃
  obtain ⟨j', hj'⟩ := exists_isLineCovered (onlyFst := True) hA₃ (fun _ ↦ rfl)
    (fun s hs ↦ atParam_of_keepsOver hb₃ hs) hcov₃
  obtain ⟨x₄, G₄, hfix₄, hr₄, hx₄⟩ := exists_sheetStage j' x₃ (hrise hr₃) hj'
  have hb₄ : G₄.KeepsOver (HasCriticalPointsIn IsLabelled) bd :=
    hfix₄.keepsOver fun s hs ↦ atParam_of_keepsOver hb₃ hs
  obtain ⟨W₄, f₄, A₄, O₄, u, u', hA₄, hO₄, hcov₄⟩ := hx₄.subset
  obtain ⟨K₁, hK₁⟩ := Tower.exists_concatenation G₁ G₂
  obtain ⟨K₂, hK₂⟩ := Tower.exists_concatenation K₁ G₃
  obtain ⟨K₃, hK₃⟩ := Tower.exists_concatenation K₂ G₄
  refine ⟨x₄, K₃, hK₃ _ _ (hK₂ _ _ (hK₁ _ _ hr₁ hr₂) hr₃) hr₄,
    hK₃ _ _ (hK₂ _ _ (hK₁ _ _ hb₁ hb₂) hb₃) hb₄,
    (hasCriticalPointsIn_iff_forall_criticalSet hA₄.chartBound).2 fun q hq h ↦ ?_⟩
  have := hcov₄ hq
  rw [hO₄ trivial, union_empty] at this
  exact Filter.Eventually.self_of_nhds this h

end CobordismProgram.Noncompact

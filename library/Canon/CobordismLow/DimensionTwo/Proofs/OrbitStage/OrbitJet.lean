import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.OrbitBox
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Position

/-!
# Validity along orbits at the points of a family

A point of a member is valid along orbits when the time component of the second vector, its two
derivatives along that vector and the label on it form a good jet.  At a critical point this is
the condition of a family in position.  It is open in the points of the members, and after a move
it is read off from the derivatives of the moved last time along the old vector.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.IsOrbitValidAt`.
* `CobordismLow.DimensionTwo.Framed.IsMovedExtension`: a family and extension got by a move.

## Main results

* `CobordismLow.DimensionTwo.Framed.eventually_isOrbitValidAt`.
* `CobordismLow.DimensionTwo.Framed.exists_isMovedExtension`: the moved family is one.
* `CobordismLow.DimensionTwo.Framed.IsMovedExtension.exists_orbitBox`: moved boxes.
-/

open CategoryTheory Simplicial Opposite Set Metric Filter Canon.Bordism
open CobordismLow.Generic (Move IsChartBound)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- The last time of a point. -/
def lastTimeCoord {P : Type} (q : Coords N × P) : ℝ := q.1.2 1

/-- The last time is smooth along fibres. -/
theorem isSmoothAlongFibres_lastTimeCoord {P : Type} [TopologicalSpace P]
    (W : Set (Coords N × P)) : IsSmoothAlongFibres (lastTimeCoord : Coords N × P → ℝ) W :=
  IsSmoothAlongFibres.of_contDiff (g := fun e : Coords N ↦ e.2 1)
    ((contDiff_apply ℝ ℝ 1).comp contDiff_snd)

variable {x y : StructuredFamily (fieldStructure labelType) m k b}
  {W W' : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f f' : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

/-- The derivatives of the last time along the second vector of an extension are its time
component and the orbit derivatives. -/
theorem lieIter_lastTimeCoord (f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N)
    (q : Coords N × Canon.TopologicalSimplex b.len) :
    lieIter (fun p ↦ f p 1) lastTimeCoord 1 q = (f q 1).2 1 ∧
      lieIter (fun p ↦ f p 1) lastTimeCoord 2 q = orbitSecond f q ∧
      lieIter (fun p ↦ f p 1) lastTimeCoord 3 q = orbitThird f q := by
  have h₁ : lieIter (fun p ↦ f p 1) (lastTimeCoord (N := N)) 1 = fun p ↦ (f p 1).2 1 :=
    funext fun p ↦ by
      change fderiv ℝ (fun e : Coords N ↦ e.2 1) p.1 (f p 1) = _
      rw [show (fun e : Coords N ↦ e.2 1) = lastTimeLinear N from rfl,
        (lastTimeLinear N).hasFDerivAt.fderiv]
      rfl
  have h₂ : lieIter (fun p ↦ f p 1) (lastTimeCoord (N := N)) 2 = orbitSecond f := funext fun p ↦ by
    show fibreDeriv (lieIter (fun p ↦ f p 1) lastTimeCoord 1) p (f p 1) = _
    rw [h₁]
    rfl
  refine ⟨congrFun h₁ q, congrFun h₂ q, ?_⟩
  show fibreDeriv (lieIter (fun p ↦ f p 1) lastTimeCoord 2) q (f q 1) = _
  rw [h₂]
  rfl

/-- At a point of a member the time component of the second vector, its derivatives along that
vector and the label on it form a good jet. -/
def IsOrbitValidAt (x : StructuredFamily (fieldStructure labelType) m k b)
    (f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N)
    (q : Coords N × Canon.TopologicalSimplex b.len) : Prop :=
  ∀ h : inclPoint N q ∈ x.family.total, IsGoodJet ((f q 1).2 1) (orbitSecond f q) (orbitThird f q)
    (value x ⟨inclPoint N q, h⟩).2.2

/-- At a critical point validity along orbits is the condition of a family in position. -/
theorem IsFrameExtension.isOrbitValidAt_iff (hf : IsFrameExtension x W f)
    {q : Coords N × Canon.TopologicalSimplex b.len} (hq : q ∈ criticalSet x N) (hqW : q ∈ W) :
    IsOrbitValidAt x f q ↔ ∀ h : inclPoint N q ∈ x.family.total,
      IsGoodJet 0 (orbitSecond f q) (orbitThird f q) (value x ⟨inclPoint N q, h⟩).2.2 := by
  have h0 : (f q 1).2 1 = 0 := by
    have h := hq.2 1
    rw [hf.2.2 q hqW hq.1 1] at h
    simpa [inclLinear] using h
  simp only [IsOrbitValidAt, h0]

/-- The derivatives of the last time along the second vector are continuous on the domain of an
extension. -/
theorem IsFrameExtension.continuousOn_lieIter_lastTime (hf : IsFrameExtension x W f) (j : ℕ) :
    ContinuousOn (lieIter (fun p ↦ f p 1) (lastTimeCoord (N := N)) j) W :=
  (isSmoothAlongFibres_lieIter (isSmoothAlongFibres_lastTimeCoord W)
    (hf.2.1.comp_left (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Coords N) 1))
    hf.1 j).continuousOn

/-- Validity along orbits is open in the points of the members. -/
theorem eventually_isOrbitValidAt (hf : IsFrameExtension x W f)
    {q : Coords N × Canon.TopologicalSimplex b.len} (hqW : q ∈ W)
    (hq : inclPoint N q ∈ x.family.total) (hv : IsOrbitValidAt x f q) :
    ∀ᶠ p in 𝓝 q, IsOrbitValidAt x f p := by
  have hc : ∀ j, ContinuousAt (lieIter (fun p ↦ f p 1) (lastTimeCoord (N := N)) j) q := fun j ↦
    (hf.continuousOn_lieIter_lastTime j).continuousAt (hf.1.mem_nhds hqW)
  let S : Set (Coords N × Canon.TopologicalSimplex b.len) := inclPoint N ⁻¹' x.family.total
  let g : S → ℝ := fun p ↦ (value x ⟨inclPoint N p.1, p.2⟩).2.2
  have hg : Continuous g := ((x.str : TangentField labelType x.family.total).continuous_value.comp
    (((continuous_inclPoint N).comp continuous_subtype_val).subtype_mk _)).snd.snd
  have h : ∀ᶠ p : S in 𝓝 ⟨q, hq⟩, IsOrbitValidAt x f p.1 := by
    have hj : ContinuousAt (fun p : S ↦ (lieIter (fun p ↦ f p 1) lastTimeCoord 1 p.1,
        lieIter (fun p ↦ f p 1) lastTimeCoord 2 p.1, lieIter (fun p ↦ f p 1) lastTimeCoord 3 p.1,
        g p)) ⟨q, hq⟩ :=
      ((((hc 1).comp' (x := (⟨q, hq⟩ : S)) continuous_subtype_val.continuousAt) :).prodMk
        ((((hc 2).comp' (x := (⟨q, hq⟩ : S)) continuous_subtype_val.continuousAt) :).prodMk
          ((((hc 3).comp' (x := (⟨q, hq⟩ : S)) continuous_subtype_val.continuousAt) :).prodMk
            hg.continuousAt)))
    have hmem := hv hq
    obtain ⟨e₁, e₂, e₃⟩ := lieIter_lastTimeCoord f q
    rw [← e₁, ← e₂, ← e₃] at hmem
    filter_upwards [hj.eventually (isOpen_setOf_isGoodJet.eventually_mem hmem)] with p hp hp'
    obtain ⟨e₁, e₂, e₃⟩ := lieIter_lastTimeCoord f p.1
    rw [← e₁, ← e₂, ← e₃]
    exact hp
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  exact h.mono fun p hp h' ↦ hp ⟨p, h'⟩ rfl h'

/-- The family `y` and the extension `f'` of its frame are got from `x` and `f` by a move, apart
from the labels. -/
structure IsMovedExtension (F : Move 2 N (Canon.TopologicalSimplex b.len))
    (x : StructuredFamily (fieldStructure labelType) m k b)
    (W : Set (Coords N × Canon.TopologicalSimplex b.len))
    (f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N)
    (y : StructuredFamily (fieldStructure labelType) m k b)
    (W' : Set (Coords N × Canon.TopologicalSimplex b.len))
    (f' : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N) : Prop where
  chartBound : IsChartBound y.family N
  extension : IsFrameExtension y W' f'
  mem_total : ∀ q, inclPoint N (F.chartMap q, q.2) ∈ y.family.total ↔
    inclPoint N q ∈ x.family.total
  mem_open : ∀ q, (F.chartMap q, q.2) ∈ W' ↔ q ∈ W
  field_eq : ∀ q ∈ W, f' (F.chartMap q, q.2) 1 = fibreDeriv F.chartMap q (f q 1)
  frame_eq : ∀ q ∈ W, f' (F.chartMap q, q.2) 0 = fibreDeriv F.chartMap q (f q 0)
  lieIter_eq : ∀ q ∈ W, ∀ j, lieIter (fun p ↦ f p 1) (fun p ↦ (F.chartMap p).2 1) j q =
    lieIter (fun p ↦ f' p 1) lastTimeCoord j (F.chartMap q, q.2)

/-- A moved family keeps its bound on the coordinates. -/
theorem isChartBound_moveFamily {σ : BordismFamily 2 m k b.len}
    {F : Move 2 N (Canon.TopologicalSimplex b.len)} (hF : F.Fits σ) :
    IsChartBound hF.moveFamily N where
  zero p hp j hj := F.zero_image hF.chart.zero p (by rwa [← hF.total_moveFamily]) j hj
  part β := F.isFibrewiseSubmanifold_image
    (fun p hp ↦ hF.chart.zero p (mem_iUnion.2 ⟨β, hp⟩)) (hF.chart.part β)
  total := by
    rw [hF.total_moveFamily]
    exact F.isFibrewiseSubmanifold_image hF.chart.zero hF.chart.total

/-- A moved family with the moved extension. -/
theorem exists_isMovedExtension (hf : IsFrameExtension x W f)
    {F : Move 2 N (Canon.TopologicalSimplex b.len)} (hF : F.Fits x.1) :
    ∃ W' f', IsMovedExtension F x W f (Move.moveField x hF) W' f' ∧
      ∀ q, ∀ (h : inclPoint N q ∈ x.family.total)
        (h' : inclPoint N (F.chartMap q, q.2) ∈ (Move.moveField x hF).family.total),
        (value (Move.moveField x hF) ⟨_, h'⟩).2 = (value x ⟨_, h⟩).2 := by
  obtain ⟨W', f', hf', hmem, hval, hlie⟩ := hf.exists_moveField F hF
  refine ⟨W', f', ⟨isChartBound_moveFamily hF, hf', fun q ↦ ?_, hmem, fun q hq ↦ hval q hq 1,
    fun q hq ↦ hval q hq 0,
    fun q hq j ↦ hlie lastTimeCoord (isSmoothAlongFibres_lastTimeCoord W') j 1 q hq⟩,
    fun q h h' ↦ ?_⟩
  · show inclPoint N (F.chartMap q, q.2) ∈ hF.moveFamily.total ↔ _
    rw [hF.mem_total_moveFamily, ← F.apply_inclPoint,
      show F.apply (inclPoint N q) = F.homeo (inclPoint N q) from rfl, F.homeo.symm_apply_apply]
  · have hold : hF.oldPoint ⟨_, h'⟩ = ⟨inclPoint N q, h⟩ :=
      Subtype.ext (F.homeo.symm_apply_eq.2 (F.apply_inclPoint q).symm)
    change (labelType.map (F.tangentMap (hF.oldPoint ⟨_, h'⟩).1).toLinearMap
      (TangentField.value x.2 (hF.oldPoint ⟨_, h'⟩))).2 = _
    rw [hold]
    rfl

variable {F : Move 2 N (Canon.TopologicalSimplex b.len)}

/-- Validity after a move, from the derivatives of the moved last time along the old vector. -/
theorem IsMovedExtension.isOrbitValidAt_iff (hM : IsMovedExtension F x W f y W' f')
    {q : Coords N × Canon.TopologicalSimplex b.len} (hq : q ∈ W) :
    IsOrbitValidAt y f' (F.chartMap q, q.2) ↔
      ∀ h : inclPoint N (F.chartMap q, q.2) ∈ y.family.total,
        IsGoodJet (lieIter (fun p ↦ f p 1) (fun p ↦ (F.chartMap p).2 1) 1 q)
          (lieIter (fun p ↦ f p 1) (fun p ↦ (F.chartMap p).2 1) 2 q)
          (lieIter (fun p ↦ f p 1) (fun p ↦ (F.chartMap p).2 1) 3 q)
          (value y ⟨_, h⟩).2.2 := by
  obtain ⟨e₁, e₂, e₃⟩ := lieIter_lastTimeCoord f' (F.chartMap q, q.2)
  simp only [IsOrbitValidAt, hM.lieIter_eq q hq, e₁, e₂, e₃]

/-- A box moves along with the family, with the same square and parameters. -/
theorem IsMovedExtension.exists_orbitBox (hM : IsMovedExtension F x W f y W' f')
    (B : OrbitBox x W f) :
    ∃ B' : OrbitBox y W' f', B'.radius = B.radius ∧ B'.params = B.params ∧
      B'.coreParams = B.coreParams ∧
      (∀ q, B'.chart q = F.chartMap (B.chart q, q.2)) ∧
      ∀ q, (F.chartMap q, q.2) ∈ B'.core ↔ q ∈ B.core := by
  have : Nonempty (Canon.TopologicalSimplex b.len) := ⟨stdSimplex.vertex 0⟩
  obtain ⟨G, hGs, hGt, hG, hGsm⟩ := F.exists_chartHomeo
  let old : Coords N × Canon.TopologicalSimplex b.len →
      Coords N × Canon.TopologicalSimplex b.len := fun q ↦ ((G.symm q).1, q.2)
  have hold : ∀ q, old (F.chartMap q, q.2) = q := fun q ↦ by
    simp only [old]
    rw [← hG q, G.left_inv (hGs ▸ mem_univ q)]
  have hnew : ∀ q, ∃ q₀, (F.chartMap q₀, q₀.2) = q ∧ old q = q₀ := fun q ↦ by
    have h := G.right_inv (x := q) (hGt ▸ mem_univ q)
    rw [hG] at h
    exact ⟨G.symm q, h, Prod.ext rfl (congrArg Prod.snd h).symm⟩
  have holds : IsSmoothAlongFibres (fun q ↦ (old q).1) univ := hGt ▸ hGsm
  have holdc : Continuous old := (continuousOn_univ.1 holds.continuousOn).prodMk continuous_snd
  have hU : IsOpen (ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) := isOpen_ball.prod B.isOpen_params
  let B' : OrbitBox y W' f' :=
    { radius := B.radius
      radius_pos := B.radius_pos
      params := B.params
      isOpen_params := B.isOpen_params
      coreParams := B.coreParams
      isCompact_coreParams := B.isCompact_coreParams
      coreParams_subset := B.coreParams_subset
      chart := fun q ↦ F.chartMap (B.chart q, q.2)
      domain := old ⁻¹' B.domain
      isOpen_domain := B.isOpen_domain.preimage holdc
      coord := fun q ↦ B.coord (old q)
      isSmoothAlongFibres_chart := (F.isSmoothAlongFibres_chartMap).comp
        B.isSmoothAlongFibres_chart hU isOpen_univ fun _ _ ↦ trivial
      isSmoothAlongFibres_coord := B.isSmoothAlongFibres_coord.comp (holds.mono (subset_univ _))
        (B.isOpen_domain.preimage holdc) B.isOpen_domain fun _ hq ↦ hq
      mem_domain := fun q hq ↦ by
        show old (F.chartMap (B.chart q, q.2), q.2) ∈ B.domain
        rw [hold (B.chart q, q.2)]
        exact B.mem_domain q hq
      mem_total := fun q hq ↦ (hM.mem_total (B.chart q, q.2)).2 (B.mem_total q hq)
      coord_chart := fun q hq ↦ by
        show B.coord (old (F.chartMap (B.chart q, q.2), q.2)) = q.1
        rw [hold (B.chart q, q.2)]
        exact B.coord_chart q hq
      chart_coord := fun p hp hpy ↦ by
        obtain ⟨q, rfl, -⟩ := hnew p
        change old (F.chartMap q, q.2) ∈ B.domain at hp
        rw [hold] at hp ⊢
        obtain ⟨h₁, h₂, h₃⟩ := B.chart_coord q hp ((hM.mem_total q).1 hpy)
        refine ⟨h₁, h₂, ?_⟩
        show F.chartMap (B.chart (B.coord q, q.2), q.2) = _
        rw [h₃]
      domain_subset := fun p hp ↦ by
        obtain ⟨q, rfl, -⟩ := hnew p
        change old (F.chartMap q, q.2) ∈ B.domain at hp
        rw [hold] at hp
        exact (hM.mem_open q).2 (B.domain_subset hp)
      fibreDeriv_chart := fun q hq ↦ by
        have hd := (F.hasFDerivAt_chartMap (B.chart q, q.2)).comp q.1
          (B.isSmoothAlongFibres_chart.hasFDerivAt hq)
        change fderiv ℝ ((fun e ↦ F.chartMap (e, q.2)) ∘ fun e ↦ B.chart (e, q.2)) q.1 (1, 0) = _
        rw [hd.fderiv, hM.field_eq (B.chart q, q.2) (B.domain_subset (B.mem_domain q hq)),
          ← B.fibreDeriv_chart q hq,
          show fibreDeriv F.chartMap (B.chart q, q.2) = _ from
            (F.hasFDerivAt_chartMap (B.chart q, q.2)).fderiv]
        rfl }
  refine ⟨B', rfl, rfl, rfl, fun _ ↦ rfl, fun q ↦ ?_⟩
  simp [B', OrbitBox.core, hold]

end CobordismLow.DimensionTwo.Framed

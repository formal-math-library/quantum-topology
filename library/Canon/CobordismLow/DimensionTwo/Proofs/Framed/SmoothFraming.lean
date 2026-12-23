import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Normal
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.SmoothFrames
import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily

/-!
# Framings become smooth along fibres near a compact set

A family of labelled surfaces deforms, keeping its members and labels, the frame within a given
tolerance and fixed over a closed set of parameters over which it already extends smoothly at the
given points, to a family whose frame extends smoothly along fibres near every point of a compact
set, and wherever it did.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.frameCoords`: the frame in coordinates.
* `CobordismLow.DimensionTwo.Framed.frameMotion`: the family with a moved frame.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_smooth_framing`.
-/

open CategoryTheory Set Canon.Bordism
open CobordismLow.DimensionOne (pullFamily pullPoint continuous_pullPoint pullField
  fibre_total_pullFamily)
open CobordismLow.Opens (value)
open scoped unitInterval

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}

/-- The frame of a family in the first `N` coordinates and the two times, zero off the family. -/
def frameCoords (x : StructuredFamily (fieldStructure labelType) m k b) (N : ℕ)
    (q : Coords N × Canon.TopologicalSimplex b.len) : Fin 2 → Coords N :=
  open scoped Classical in
  if h : inclPoint N q ∈ x.family.total then
    fun i ↦ projLinear 2 N ((value x ⟨inclPoint N q, h⟩).1 i)
  else 0

theorem frameCoords_of_mem {q : Coords N × Canon.TopologicalSimplex b.len}
    (h : inclPoint N q ∈ x.family.total) :
    frameCoords x N q = fun i ↦ projLinear 2 N ((value x ⟨inclPoint N q, h⟩).1 i) :=
  dif_pos h

/-- Below a bound of the charts the frame is given by its coordinates. -/
theorem inclLinear_frameCoords (hN : Generic.IsChartBound x.family N)
    {q : Coords N × Canon.TopologicalSimplex b.len} (h : inclPoint N q ∈ x.family.total)
    (i : Fin 2) :
    inclLinear 2 N (frameCoords x N q i) = (value x ⟨inclPoint N q, h⟩).1 i := by
  have hv := ((x.str : TangentField labelType x.family.total).isAdmissible ⟨_, h⟩).2 i
  rw [verticalTangent_inclPoint hN.zero] at hv
  obtain ⟨y, -, hy⟩ := hv
  rw [frameCoords_of_mem h]
  change inclLinear 2 N (projLinear 2 N ((value x ⟨inclPoint N q, h⟩).1 i)) = _
  rw [← hy]
  exact congrArg _ (projLinear_inclLinear y)

/-- The coordinates of the frame are tangent to the members in coordinates. -/
theorem frameCoords_mem_tangent (hN : Generic.IsChartBound x.family N)
    {q : Coords N × Canon.TopologicalSimplex b.len} (h : inclPoint N q ∈ x.family.total)
    (i : Fin 2) :
    frameCoords x N q i ∈ Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, q.2) ∈ inclPoint N ⁻¹' x.family.total} q.1) := by
  have hv := ((x.str : TangentField labelType x.family.total).isAdmissible ⟨_, h⟩).2 i
  rw [verticalTangent_inclPoint hN.zero] at hv
  obtain ⟨y, hy, hye⟩ := hv
  rwa [← Function.LeftInverse.injective projLinear_inclLinear
    (hye.trans (inclLinear_frameCoords hN h i).symm)]

/-- The coordinates of the frame are independent. -/
theorem linearIndependent_frameCoords (hN : Generic.IsChartBound x.family N)
    {q : Coords N × Canon.TopologicalSimplex b.len} (h : inclPoint N q ∈ x.family.total) :
    LinearIndependent ℝ (frameCoords x N q) := by
  refine LinearIndependent.of_comp (inclLinear 2 N).toLinearMap ?_
  rw [show (inclLinear 2 N).toLinearMap ∘ frameCoords x N q = (value x ⟨inclPoint N q, h⟩).1 from
    funext fun i ↦ inclLinear_frameCoords hN h i]
  exact ((x.str : TangentField labelType x.family.total).isAdmissible ⟨_, h⟩).1

/-- The coordinates of the frame depend continuously on the point. -/
theorem continuousOn_frameCoords :
    ContinuousOn (frameCoords x N) (inclPoint N ⁻¹' x.family.total) :=
  continuousOn_iff_continuous_domRestrict.2 (by
    refine Continuous.congr ?_ fun q : inclPoint N ⁻¹' x.family.total ↦
      (frameCoords_of_mem q.2).symm
    exact continuous_pi fun i ↦ (projLinear 2 N).continuous.comp ((continuous_apply i).comp
      ((x.str : TangentField labelType x.family.total).continuous_value.comp
        (((continuous_inclPoint N).comp continuous_subtype_val).subtype_mk _)).fst))

/-- An extension of the frame agrees with its coordinates at the points of the members. -/
theorem IsFrameExtension.frameCoords_eq {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
    {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}
    (hf : IsFrameExtension x W f) {q : Coords N × Canon.TopologicalSimplex b.len} (hq : q ∈ W)
    (h : inclPoint N q ∈ x.family.total) : frameCoords x N q = f q :=
  (frameCoords_of_mem h).trans (funext fun i ↦ by rw [hf.2.2 q hq h i, projLinear_inclLinear])

/-- Where the frame extends smoothly, so do its coordinates. -/
theorem IsFrameExtension.isSmoothableAt_frameCoords
    {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
    {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}
    (hf : IsFrameExtension x W f) {q : Coords N × Canon.TopologicalSimplex b.len} (hq : q ∈ W) :
    IsSmoothableAt (frameCoords x N) (inclPoint N ⁻¹' x.family.total) q :=
  ⟨W, f, hf.1, hq, hf.2.1, fun _ hp ↦ hf.frameCoords_eq hp.1 hp.2⟩

/-- A point of a reparametrised member is given by its coordinates. -/
theorem inclPoint_coords (hN : Generic.IsChartBound x.family N)
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (p : (pullFamily u x.family).total) :
    inclPoint N (projLinear 2 N p.1.1, u p.1.2) = (pullPoint u x.family p).1 :=
  inclPoint_projLinear (p := (pullPoint u x.family p).1) (hN.zero _ (pullPoint u x.family p).2)

/-- The coordinates of a point of a reparametrised member are those of a point of the family. -/
theorem inclPoint_coords_mem (hN : Generic.IsChartBound x.family N)
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (p : (pullFamily u x.family).total) :
    inclPoint N (projLinear 2 N p.1.1, u p.1.2) ∈ x.family.total :=
  (inclPoint_coords hN u p).symm ▸ (pullPoint u x.family p).2

/-- The frame of a reparametrised member in the coordinates of the family. -/
theorem frameCoords_coords (hN : Generic.IsChartBound x.family N)
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (p : (pullFamily u x.family).total) :
    frameCoords x N (projLinear 2 N p.1.1, u p.1.2) =
      fun i ↦ projLinear 2 N ((value x (pullPoint u x.family p)).1 i) := by
  rw [frameCoords_of_mem (inclPoint_coords_mem hN u p)]
  exact congrArg (fun z ↦ fun i ↦ projLinear 2 N ((value x z).1 i))
    (Subtype.ext (inclPoint_coords hN u p))

variable (hN : Generic.IsChartBound x.family N)
  {F : ℝ → Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}
  (hFc : ContinuousOn (fun z : ℝ × Coords N × Canon.TopologicalSimplex b.len ↦ F z.1 z.2)
    (univ ×ˢ (inclPoint N ⁻¹' x.family.total)))
  (hFadm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ inclPoint N ⁻¹' x.family.total,
    LinearIndependent ℝ (F t q) ∧ ∀ i, F t q i ∈ Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, q.2) ∈ inclPoint N ⁻¹' x.family.total} q.1))

/-- A family with the members and labels of a given one, reparametrised, whose frame is a
motion of frames in coordinates taken at a time for each parameter. -/
def frameMotion (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (r : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure labelType) m k a :=
  ⟨pullFamily u x.family, ({
    value := fun p ↦ ((fun i ↦ inclLinear 2 N (F (r p.1.2) (projLinear 2 N p.1.1, u p.1.2) i),
      (value x (pullPoint u x.family p)).2) : (Fin 2 → Ambient 2) × (ℝ × ℝ))
    continuous_value := by
      refine Continuous.prodMk (continuous_pi fun i ↦ (inclLinear 2 N).continuous.comp
        ((continuous_apply i).comp (hFc.comp_continuous
          (((continuous_subtype_val.comp r.continuous).comp
            (continuous_snd.comp continuous_subtype_val)).prodMk
              (((projLinear 2 N).continuous.comp
                (continuous_fst.comp continuous_subtype_val)).prodMk
                  (u.continuous.comp (continuous_snd.comp continuous_subtype_val))))
          fun p ↦ ⟨mem_univ _, inclPoint_coords_mem hN u p⟩))) ?_
      exact ((x.str : TangentField labelType x.family.total).continuous_value.comp
        (continuous_pullPoint u x.family)).snd
    isAdmissible := fun p ↦ by
      obtain ⟨hi, ht⟩ := hFadm _ (r p.1.2).2 _ (inclPoint_coords_mem hN u p)
      refine ⟨hi.map' _ (LinearMap.ker_eq_bot.2
        (Function.LeftInverse.injective projLinear_inclLinear)), fun i ↦ ?_⟩
      rw [show verticalTangent (pullFamily u x.family).total p.1 =
          verticalTangent x.family.total (pullPoint u x.family p).1 by
        simp only [verticalTangent, fibre_total_pullFamily]
        rfl, ← inclPoint_coords hN u p, verticalTangent_inclPoint hN.zero]
      exact ⟨_, ht i, rfl⟩ } : TangentField labelType (pullFamily u x.family).total)⟩

/-- The moved frame is the motion in coordinates. -/
theorem projLinear_value_frameMotion
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (r : C(Canon.TopologicalSimplex a.len, I)) (p : (pullFamily u x.family).total) :
    (fun i ↦ projLinear 2 N ((value (frameMotion hN hFc hFadm u r) p).1 i)) =
      F (r p.1.2) (projLinear 2 N p.1.1, u p.1.2) :=
  funext fun _ ↦ projLinear_inclLinear _

/-- Where the motion is the given frame, the moved family is the given one. -/
theorem frameMotion_eq_pullField
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (r : C(Canon.TopologicalSimplex a.len, I))
    (h : ∀ p : (pullFamily u x.family).total, F (r p.1.2) (projLinear 2 N p.1.1, u p.1.2) =
      frameCoords x N (projLinear 2 N p.1.1, u p.1.2)) :
    frameMotion hN hFc hFadm u r = pullField u x := by
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ Prod.ext (funext fun i ↦ ?_) rfl
  show inclLinear 2 N (F (r p.2) (projLinear 2 N p.1, u p.2) i) =
    (value x (pullPoint u x.family ⟨p, hp'⟩)).1 i
  rw [h ⟨p, hp'⟩, inclLinear_frameCoords hN (inclPoint_coords_mem hN u ⟨p, hp'⟩) i]
  exact congrArg (fun z ↦ (value x z).1 i) (Subtype.ext (inclPoint_coords hN u ⟨p, hp'⟩))

/-- Where the motion ends smoothly, the moved family extends its frame. -/
theorem exists_isFrameExtension_frameMotion
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    {r : C(Canon.TopologicalSimplex a.len, I)} (hr : ∀ t, r t = 1)
    {q : Coords N × Canon.TopologicalSimplex a.len}
    (h : IsSmoothableAt (F 1) (inclPoint N ⁻¹' x.family.total) (q.1, u q.2)) :
    ∃ W f, IsFrameExtension (frameMotion hN hFc hFadm u r) W f ∧ q ∈ W := by
  obtain ⟨W, f, hW, hqW, hf, he⟩ := h
  refine ⟨_, fun q ↦ f (q.1, u q.2), ⟨hW.preimage (continuous_id.prodMap u.continuous),
    (hf.pullback u.continuous).mono fun _ hp ↦ hp, fun p hp hmem i ↦ ?_⟩, hqW⟩
  have hS := inclPoint_coords_mem hN u ⟨inclPoint N p, hmem⟩
  have hc : (projLinear 2 N (inclPoint N p).1, u (inclPoint N p).2) = (p.1, u p.2) := by
    simp only [inclPoint_eq, projLinear_inclLinear]
  show inclLinear 2 N (F (r (inclPoint N p).2)
      (projLinear 2 N (inclPoint N p).1, u (inclPoint N p).2) i) =
    inclLinear 2 N (f (p.1, u p.2) i)
  rw [hr, hc]
  exact congrArg (fun z ↦ inclLinear 2 N (z i))
    (he ⟨hp, (congrArg (· ∈ inclPoint N ⁻¹' x.family.total) hc).mp hS⟩)

/-- **Smoothing of the frame.** A family of labelled surfaces has a homotopy, natural in the
parameters, through families with the same members and labels and nearby frames, fixed over a
closed set of parameters over which the frame extends smoothly at the points of a compact set,
to families whose frame extends smoothly near the points over that compact set and wherever it
did. -/
theorem exists_smooth_framing (x : StructuredFamily (fieldStructure labelType) m k b)
    (hN : Generic.IsChartBound x.family N)
    {C : Set (Coords N × Canon.TopologicalSimplex b.len)} (hC : IsCompact C)
    (hCx : C ⊆ inclPoint N ⁻¹' x.family.total)
    {A : Set (Canon.TopologicalSimplex b.len)} (hA : IsClosed A)
    (hgood : ∀ q ∈ C, q.2 ∈ A → ∃ W f, IsFrameExtension x W f ∧ q ∈ W)
    {ε : Coords N × Canon.TopologicalSimplex b.len → ℝ}
    (hε : ContinuousOn ε (inclPoint N ⁻¹' x.family.total))
    (hεpos : ∀ q ∈ inclPoint N ⁻¹' x.family.total, 0 < ε q) :
    ∃ G : ∀ a : SimplexCategory,
        C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len) →
          C(Canon.TopologicalSimplex a.len, I) →
          StructuredFamily (fieldStructure labelType) m k a,
      (∀ {a c : SimplexCategory}
        (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
        (r : C(Canon.TopologicalSimplex a.len, I))
        (v : C(Canon.TopologicalSimplex c.len, Canon.TopologicalSimplex a.len)),
          pullField v (G a u r) = G c (u.comp v) (r.comp v)) ∧
      (∀ {a : SimplexCategory} u r, (G a u r).family = pullFamily u x.family) ∧
      (∀ {a : SimplexCategory}
        (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)) r
        (p : Point 2 a.len) (hp : p ∈ (G a u r).family.total)
        (hp' : p ∈ (pullFamily u x.family).total),
          (value (G a u r) ⟨p, hp⟩).2 = (value (pullField u x) ⟨p, hp'⟩).2) ∧
      (∀ {a : SimplexCategory}
        (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)) r
        (p : Point 2 a.len) (hp : p ∈ (G a u r).family.total)
        (hp' : p ∈ (pullFamily u x.family).total),
          dist (fun i ↦ projLinear 2 N ((value (G a u r) ⟨p, hp⟩).1 i))
            (fun i ↦ projLinear 2 N ((value (pullField u x) ⟨p, hp'⟩).1 i)) <
              ε (projLinear 2 N p.1, u p.2)) ∧
      (∀ {a : SimplexCategory}
        (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
        (r : C(Canon.TopologicalSimplex a.len, I)),
          (∀ t, r t = 0 ∨ u t ∈ A) → G a u r = pullField u x) ∧
      ∀ {a : SimplexCategory}
        (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
        (r : C(Canon.TopologicalSimplex a.len, I)), (∀ t, r t = 1) →
          ∀ q : Coords N × Canon.TopologicalSimplex a.len,
            ((q.1, u q.2) ∈ C ∨ ∃ W f, IsFrameExtension x W f ∧ (q.1, u q.2) ∈ W) →
              ∃ W f, IsFrameExtension (G a u r) W f ∧ q ∈ W := by
  obtain ⟨F, hFc, hF, hF0, hFA, hkeep, hFC⟩ := exists_frame_smoothing hN.total
    (continuousOn_frameCoords (x := x)) (fun _ h ↦ frameCoords_mem_tangent hN h)
    (fun _ h ↦ linearIndependent_frameCoords hN h) hA hC hCx
    (fun q hq hqA ↦ let ⟨_, _, hf, hqW⟩ := hgood q hq hqA; hf.isSmoothableAt_frameCoords hqW)
    hε hεpos
  have hFadm := fun t ht q hq ↦ And.intro (hF t ht q hq).1 (hF t ht q hq).2.2
  refine ⟨fun a u r ↦ frameMotion hN hFc hFadm u r, fun u r v ↦ rfl, fun u r ↦ rfl,
    fun u r p hp hp' ↦ rfl, fun u r p hp hp' ↦ ?_, fun u r h ↦ ?_, fun u r hr q hq ↦ ?_⟩
  · exact Eq.trans_lt (congrArg₂ dist (projLinear_value_frameMotion hN hFc hFadm u r ⟨p, hp'⟩)
      (frameCoords_coords hN u ⟨p, hp'⟩).symm) (hF _ (r p.2).2 _ (inclPoint_coords_mem hN u _)).2.1
  · refine frameMotion_eq_pullField hN hFc hFadm u r fun p ↦ ?_
    rcases h p.1.2 with h0 | h0
    · rw [h0]
      exact hF0 _
    · exact hFA _ _ h0
  · exact exists_isFrameExtension_frameMotion hN hFc hFadm u hr
      (hq.elim (fun hqC ↦ hFC _ hqC) fun ⟨_, _, hf, hqW⟩ ↦
        hkeep _ (hf.isSmoothableAt_frameCoords hqW))

end CobordismLow.DimensionTwo.Framed

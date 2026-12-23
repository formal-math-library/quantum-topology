/-
The hyperboloid frame of a piece: the slice and the cusps.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LorentzLabels
import Canon.Lemmas.LowDimensionalTopology.Tower.StarChart
import Canon.Lemmas.LowDimensionalTopology.Tower.Developed
import Canon.Lemmas.LowDimensionalTopology.Tower.StraightHomotopy
import Canon.Lemmas.Hyperbolic.CuspRegion

/-!
# The frame of a piece

Hyperbolic space is the slice at time one of the future cone, the isometries acting by the linear
action brought to time one.  Outside the cone a developed slice whose cusp vertices are multiples
of translates of the null vectors of the cusps has only such points, and the vertices of the
complex of orbits at them correspond to the cusps: the null vectors of two cusps are in different
orbits, as their horoballs are precisely invariant.

## Main definitions

* `LowDimensionalTopology.Tower.sliceHomeomorph`: hyperbolic space as the slice.

## Main results

* `LowDimensionalTopology.Tower.exists_eq_smul_cuspVector`: the points of a developed slice outside the
  cone.
* `LowDimensionalTopology.Tower.exists_cuspVertexEquiv`: the cusps and the cusp vertices.
-/

open Set Filter Topology Pointwise Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten
open scoped MatrixGroups Classical

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Hyperbolic space as the slice** at time one of the future cone. -/
def sliceHomeomorph : UpperHalfSpace ≃ₜ coneSlice timeForm futureCone where
  toFun p := ⟨(timeForm (toHyperboloid p))⁻¹ • toHyperboloid p,
    smul_toHyperboloid_mem_futureCone (inv_pos.2 (toHyperboloid_zero_pos p)) p, by
      rw [map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ (toHyperboloid_zero_pos p).ne'⟩
  invFun v := Manifold3.Straighten.rayPoint v.1
  left_inv p := (rayPoint_smul (inv_pos.2 (toHyperboloid_zero_pos p))
    (toHyperboloid_mem_futureCone p)).trans (rayPoint_toHyperboloid p)
  right_inv v := Subtype.ext <| by
    have hr := Real.sqrt_pos.2 (neg_pos.2 v.2.1.1)
    show (timeForm (toHyperboloid (Manifold3.Straighten.rayPoint v.1)))⁻¹ •
      toHyperboloid (Manifold3.Straighten.rayPoint v.1) = v.1
    rw [toHyperboloid_rayPoint v.2.1, map_smul, smul_eq_mul, v.2.2, mul_one, smul_smul,
      inv_mul_cancel₀ (inv_ne_zero hr.ne'), one_smul]
  continuous_toFun := (((timeForm.continuous.comp continuous_toHyperboloid).inv₀
    fun p => (toHyperboloid_zero_pos p).ne').smul continuous_toHyperboloid).subtype_mk _
  continuous_invFun :=
    continuousOn_rayPoint.comp_continuous continuous_subtype_val fun v => v.2.1

/-- A point outside the cone is the mark of its label. -/
theorem IsDeveloped.eq_mark_of_notMem_future {G V : Type*} [Group G] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ}
    {future C : Set V} {q : Set G → V} (h : IsDeveloped ρ B τ future C q) {x : V} (hx : x ∈ C)
    (hxf : x ∉ future) : x = (τ (q (labels B x)))⁻¹ • q (labels B x) := by
  obtain ⟨hw, hwx⟩ := h.markWeight_spec hx
  have hS := h.support_eq_of_notMem_future hx hxf
  have hone := hw.sum_eq
  rw [hS, Finset.sum_singleton] at hone
  rw [markSum, Finsupp.sum, hS, Finset.sum_singleton, hone, one_smul] at hwx
  exact hwx.symm

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {α β : Fin k → ℂ} {m l : Fin k → S.Γ} {o : UpperHalfSpace}

/-- The slice moves as the points. -/
theorem sliceHomeomorph_apply_smul (γ : S.Γ) (p : UpperHalfSpace) :
    (sliceHomeomorph (γ.1 p)).1 =
      actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm γ (sliceHomeomorph p).1 := by
  have hne : timeForm (toHyperboloid p) ≠ 0 := (toHyperboloid_zero_pos p).ne'
  show (timeForm (toHyperboloid (γ.1 p)))⁻¹ • toHyperboloid (γ.1 p) =
    (timeForm (lorentzRep γ.1 ((timeForm (toHyperboloid p))⁻¹ • toHyperboloid p)))⁻¹ •
      lorentzRep γ.1 ((timeForm (toHyperboloid p))⁻¹ • toHyperboloid p)
  rw [map_smul, lorentzRep_toHyperboloid, map_smul, smul_smul, smul_eq_mul, mul_inv, inv_inv,
    mul_comm (timeForm (toHyperboloid p)), mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- **The points outside the cone** of a developed slice are multiples of translates of the null
vectors of the cusps, if its cusp vertices are. -/
theorem exists_eq_smul_cuspVector {t : ℕ} {z : Fin t → Fin 4 → Fin 4 → ℝ}
    {P : Fin t → Finset (Fin 4)}
    (hz : ∀ a, ∀ i ∉ P a, ∃ j, ∃ γ : S.Γ, ∃ r : ℝ, z a i = r • lorentzRep γ.1 (cuspVector (g j)))
    {x : Fin 4 → ℝ}
    (hx : x ∈ developedSlice (lorentzRep.comp S.Γ.subtype) timeForm futureCone z P)
    (hxf : x ∉ futureCone) :
    ∃ j, ∃ γ : S.Γ, ∃ r : ℝ, x = r • lorentzRep γ.1 (cuspVector (g j)) := by
  obtain ⟨δ, a, i, hi, c, -, rfl⟩ := hx.2.resolve_left hxf
  obtain ⟨j, γ, r, hr⟩ := hz a i hi
  refine ⟨j, δ * γ, c * r, ?_⟩
  show c • lorentzRep δ.1 (z a i) = _
  rw [hr, map_smul, smul_smul, Subgroup.coe_mul, map_mul]
  rfl

/-- **A cusp among the cusp vertices** of a cover has its null vector, at time one, in the
developed slice. -/
theorem smul_cuspVector_mem_developedSlice {t : ℕ} {z : Fin t → Fin 4 → Fin 4 → ℝ}
    {P : Fin t → Finset (Fin 4)} {a : Fin t} {i : Fin 4} (hi : i ∉ P a) {j : Fin k} {γ : S.Γ}
    {r : ℝ} (hr : 0 < r) (hz : z a i = r • lorentzRep γ.1 (cuspVector (g j))) :
    (timeForm (cuspVector (g j)))⁻¹ • cuspVector (g j) ∈
      developedSlice (lorentzRep.comp S.Γ.subtype) timeForm futureCone z P := by
  have hpos : 0 < timeForm (cuspVector (g j)) :=
    time_pos_of_mem_closure (cuspVector_mem (g j)).2.1 (cuspVector_mem (g j)).2.2.2
  refine ⟨by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne'], Or.inr ⟨γ⁻¹, a, i, hi,
    (timeForm (cuspVector (g j)))⁻¹ * r⁻¹, by positivity, ?_⟩⟩
  rw [hz, map_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  congr 1
  show cuspVector (g j) =
    ((lorentzRep.comp S.Γ.subtype) γ⁻¹ * (lorentzRep.comp S.Γ.subtype) γ) (cuspVector (g j))
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

/-- Two cusps whose null vectors are in one orbit up to a positive factor are equal, and the
element between them is a translation of the cusp. -/
theorem eq_of_cuspVector_eq (hc : S.IsCuspCoordinates m l g α β) {i j : Fin k} {δ : S.Γ} {r : ℝ}
    (hr : 0 < r) (h : cuspVector (g j) = r • lorentzRep δ.1 (cuspVector (g i))) :
    i = j ∧ δ.1 ∈ Subgroup.closure {(m i).1, (l i).1} := by
  have key : ∀ p : UpperHalfSpace, ((g i)⁻¹ • p).t = r * ((g j)⁻¹ • δ.1 p).t := fun p => by
    have h2 : distanceForm S.Γ p δ (lorentzRep δ.1 (cuspVector (g i))) =
        1 / ((g i)⁻¹ • p).t := by
      have h1 := (isLabelSpace_lorentz S p).equivariant δ 1 (cuspVector (g i))
      rw [mul_one, distanceForm_cuspVector, Subgroup.coe_one] at h1
      exact h1
    have h3 := distanceForm_cuspVector S (g j) p δ
    rw [h, map_smul, h2, smul_eq_mul] at h3
    have ht1 := ((g i)⁻¹ • p).t_pos.ne'
    have ht2 := ((g j)⁻¹ • δ.1 p).t_pos.ne'
    field_simp at h3
    linarith
  set p := UpperHalfSpace.mk 0 (max 2 (2 * r)) (lt_of_lt_of_le two_pos (le_max_left _ _))
  refine hc.eq_of_nonempty i j δ.1 δ.2
    ⟨δ.1 (g i • p), mem_image_of_mem _ ⟨p, (?_ : (1 : ℝ) < p.t), rfl⟩,
    (g j)⁻¹ • δ.1 (g i • p), ?_, smul_inv_smul _ _⟩
  · exact lt_of_lt_of_le one_lt_two (le_max_left _ _)
  · have hk := key (g i • p)
    rw [inv_smul_smul] at hk
    show 1 < ((g j)⁻¹ • δ.1 (g i • p)).t
    have : 2 * r ≤ r * ((g j)⁻¹ • δ.1 (g i • p)).t := hk ▸ le_max_right _ _
    nlinarith

/-- **The cusps are the cusp vertices** of the complex of orbits. -/
theorem exists_cuspVertexEquiv (hc : S.IsCuspCoordinates m l g α β) {C : Set (Fin 4 → ℝ)}
    {q : Set S.Γ → Fin 4 → ℝ}
    (h : IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ o) timeForm futureCone C q)
    (hcusp : ∀ x ∈ C, x ∉ futureCone →
      ∃ i, ∃ γ : S.Γ, ∃ r : ℝ, x = r • lorentzRep γ.1 (cuspVector (g i)))
    (hall : ∀ i, (timeForm (cuspVector (g i)))⁻¹ • cuspVector (g i) ∈ C) :
    ∃ (d : Fin k → LabelChain (labels (distanceForm S.Γ o) '' C))
      (e : Fin k ≃ {v : ChainOrbit (labels (distanceForm S.Γ o) '' C) // IsCuspVertex v}),
      ∀ i, (d i).1 = {labels (distanceForm S.Γ o) (cuspVector (g i))} ∧ (e i).1 = (d i).orbit ∧
        (labels (distanceForm S.Γ o) (cuspVector (g i))).Infinite := by
  set B := distanceForm S.Γ o
  set ρ := lorentzRep.comp S.Γ.subtype
  set n := fun i => (timeForm (cuspVector (g i)))⁻¹ • cuspVector (g i)
  have hpos : ∀ i, 0 < timeForm (cuspVector (g i)) := fun i =>
    h.labelSpace.time_pos _ (cuspVector_mem (g i)).2.1 (cuspVector_mem (g i)).2.2.2
  have hlab : ∀ i, labels B (n i) = labels B (cuspVector (g i)) := fun i =>
    labels_smul (inv_pos.2 (hpos i)) _
  have hnf : ∀ i, n i ∉ futureCone := fun i hf => (cuspVector_mem (g i)).2.2.1 (by
    have := h.labelSpace.smul_mem _ hf _ (hpos i)
    rwa [smul_smul, mul_inv_cancel₀ (hpos i).ne', one_smul] at this)
  have hL : ∀ i, labels B (cuspVector (g i)) ∈ labels B '' C := fun i => ⟨n i, hall i, hlab i⟩
  have hinf : ∀ i, (labels B (cuspVector (g i))).Infinite := fun i =>
    hlab i ▸ h.infinite_of_notMem _ (hall i) (hnf i)
  have hmark : ∀ x ∈ C, x ∉ futureCone →
      x = (timeForm (q (labels B x)))⁻¹ • q (labels B x) := fun x => h.eq_mark_of_notMem_future
  let d : Fin k → LabelChain (labels B '' C) := fun i =>
    ⟨{labels B (cuspVector (g i))}, Finset.singleton_nonempty _, by simpa using hL i, by simp⟩
  have hv : ∀ i, IsCuspVertex (d i).orbit := fun i => ⟨d i, rfl, fun A hA => by
    rw [Finset.mem_singleton.1 hA]
    exact hinf i⟩
  let f : Fin k → {v : ChainOrbit (labels B '' C) // IsCuspVertex v} := fun i => ⟨_, hv i⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => ?_, fun ⟨v, hv⟩ => ?_⟩
    · obtain ⟨δ, hδ⟩ := LabelChain.orbit_eq_iff.1 (congrArg Subtype.val hij)
      have hA : δ • labels B (cuspVector (g i)) = labels B (cuspVector (g j)) := by
        have h' : δ • labels B (cuspVector (g i)) ∈ (d j).1 := by
          rw [hδ, mem_translateChain, inv_smul_smul]
          exact Finset.mem_singleton_self _
        exact Finset.mem_singleton.1 h'
      have hj := hmark _ (hall j) (hnf j)
      have hi := hmark _ (hall i) (hnf i)
      rw [hlab] at hi hj
      rw [← hA, h.mark_map δ _ (hL i)] at hj
      have hqi : q (labels B (cuspVector (g i))) =
          (timeForm (q (labels B (cuspVector (g i)))) * (timeForm (cuspVector (g i)))⁻¹) •
            cuspVector (g i) := by
        rw [mul_smul, hi, smul_smul, mul_inv_cancel₀ (h.mark_pos _ (hL i)).ne', one_smul]
      rw [hqi, map_smul, smul_smul] at hj
      set a := (timeForm ((timeForm (q (labels B (cuspVector (g i)))) *
        (timeForm (cuspVector (g i)))⁻¹) • ρ δ (cuspVector (g i))))⁻¹ *
          (timeForm (q (labels B (cuspVector (g i)))) * (timeForm (cuspVector (g i)))⁻¹)
      have hcv : cuspVector (g j) = (timeForm (cuspVector (g j)) * a) •
          lorentzRep δ.1 (cuspVector (g i)) := by
        have h' := congrArg (fun v => timeForm (cuspVector (g j)) • v) hj
        simp only [smul_smul, mul_inv_cancel₀ (hpos j).ne', one_smul] at h'
        exact h'
      refine (eq_of_cuspVector_eq hc ?_ hcv).1
      have h' := congrArg timeForm hcv
      rw [map_smul, smul_eq_mul] at h'
      have hδpos : 0 < timeForm (lorentzRep δ.1 (cuspVector (g i))) :=
        h.labelSpace.time_pos _ (h.labelSpace.map_closure δ (cuspVector_mem (g i)).2.1)
          fun h0 => (cuspVector_mem (g i)).2.2.2 ((lorentzRep δ.1).map_eq_zero_iff.1 h0)
      exact pos_of_mul_pos_left (h' ▸ hpos j) hδpos.le
    · obtain ⟨c, rfl, hcinf⟩ := hv
      obtain ⟨A, hAi, hcA⟩ := h.family.eq_singleton_of_forall_infinite hcinf
      have hA : A ∈ labels B '' C := c.2.2.1 (by rw [hcA]; exact Finset.mem_singleton_self A)
      obtain ⟨hnC, hnf'⟩ := h.mark_mem hA hAi
      obtain ⟨i, γ, r, hx⟩ := hcusp _ hnC hnf'
      have hrpos : 0 < r := by
        have h' := h.time_eq _ hnC
        rw [hx, map_smul, smul_eq_mul] at h'
        exact pos_of_mul_pos_left (h'.symm ▸ one_pos) (h.labelSpace.time_pos _
          (h.labelSpace.map_closure γ (cuspVector_mem (g i)).2.1)
          fun h0 => (cuspVector_mem (g i)).2.2.2 ((lorentzRep γ.1).map_eq_zero_iff.1 h0)).le
      have hAeq : γ • labels B (cuspVector (g i)) = A := by
        have hlA : labels B ((timeForm (q A))⁻¹ • q A) = A := by
          obtain ⟨y, hy, hyA⟩ := hA
          have h1 := OrderDual.toDual.injective (h.labelling.mark y hy).2
          rwa [OrderDual.ofDual_toDual, hyA] at h1
        rw [hx, labels_smul hrpos, show lorentzRep γ.1 = ρ γ from rfl,
          h.labelSpace.labels_map] at hlA
        exact hlA
      refine ⟨i, Subtype.ext (LabelChain.orbit_eq_iff.2 ⟨γ, ?_⟩)⟩
      ext D
      simp [d, mem_translateChain, hcA, ← hAeq, inv_smul_eq_iff]
  exact ⟨d, Equiv.ofBijective f hf, fun i => ⟨rfl, rfl, hinf i⟩⟩

end LowDimensionalTopology.Tower

import Canon.CobordismLow.Structured.Proofs.Generic.Thinning
import Canon.TangleGeneral.Generic.Proofs.ThinProjections

/-!
# Deforming to generic position by one small move

The deformation of a family to generic position is one move of the first coordinates and the
times, parametrised by the parameters and the time of the deformation.  For a given number of
coordinates sufficient for the family it can be taken so small that no point leaves a given open
set, for example a set missing some walls.  The positions of the points over each time then take
values with empty interior in each coordinate.

## Main results

* `CobordismGeneral.FramedFunctions.exists_thinning_tracked`: the deformation, by such a move.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism
open CobordismLow.DimensionOne (pullFamily pullField fibre_total_pullFamily)
open CobordismLow (CubeExtends cubeExtends_const_of_dense exists_extension_stdSimplex)
open CobordismLow.Generic
open TangleGeneral.Generic (IsSpatiallyThinImage interior_position_moveFamily)
open scoped Topology unitInterval

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N K : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {D : FieldType n}

/-- A parametrised move which does nothing at the value zero, or outside a compact part of the
box, carries no point of a family out of an open set around it at all small values. -/
theorem exists_pos_forall_moved_mem (θ : BordismFamily n m k b.len) (hN : IsChartBound θ N)
    (F : Move n N (TopologicalSimplex b.len × (Fin K → ℝ)))
    (hF0 : ∀ e s, F.change (e, (s, 0)) = 0) {Kt : Set ((Fin n → ℝ) × TopologicalSimplex b.len)}
    (hKt : IsCompact Kt) (hKtbox : Kt ⊆ θ.intervals.box)
    (hsupp : ∀ e s c, (e.2, s) ∉ Kt → F.change (e, (s, c)) = 0)
    {U : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)} (hU : IsOpen U)
    (hθU : ∀ q, inclPoint N q ∈ θ.total → q ∈ U) :
    ∃ δ > 0, ∀ q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len,
      inclPoint N q ∈ θ.total →
      ∀ c : Fin K → ℝ, ‖c‖ < δ → (q.1 + F.change (q.1, (q.2, c)), q.2) ∈ U := by
  set C := (fun p : Canon.Bordism.Ambient n × TopologicalSimplex b.len ↦ (projLinear n N p.1, p.2))
    '' (θ.total ∩ timeParam ⁻¹' Kt)
  have hC : IsCompact C := (θ.isBordismFamily_total.proper Kt hKt hKtbox).image
    (((projLinear n N).continuous.comp continuous_fst).prodMk continuous_snd)
  have hCθ : ∀ q ∈ C, inclPoint N q ∈ θ.total := by
    rintro _ ⟨p, hp, rfl⟩
    rw [inclPoint_projLinear (hN.zero p hp.1)]
    exact hp.1
  let W : Set ((((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len) × (Fin K → ℝ)) :=
    {z | (z.1.1 + F.change (z.1.1, (z.1.2, z.2)), z.1.2) ∈ U}
  have hW : IsOpen W := hU.preimage (((continuous_fst.comp continuous_fst).add
    (F.continuous_change.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).prodMk
    (continuous_snd.comp continuous_fst))
  obtain ⟨U', V, -, hV, hCU', h0V, hUV⟩ := generalized_tube_lemma hC
    (isCompact_singleton (x := (0 : Fin K → ℝ))) hW (by
      rintro ⟨q, c⟩ ⟨hq, rfl : c = 0⟩
      show (_, _) ∈ U
      rw [hF0, add_zero]
      exact hθU q (hCθ q hq))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  refine ⟨δ, hδ, fun q hq c hc ↦ ?_⟩
  by_cases h : (q.1.2, q.2) ∈ Kt
  · refine (hUV (show (q, c) ∈ U' ×ˢ V from ⟨hCU' ?_, hball (mem_ball_zero_iff.2 hc)⟩) :)
    refine ⟨inclPoint N q, ⟨hq, ?_⟩, ?_⟩
    · show timeParam (inclPoint N q) ∈ Kt
      simpa [timeParam, inclPoint] using h
    · simp [inclPoint_eq, projLinear_inclLinear]
  · rw [hsupp _ _ _ h, add_zero]
    exact hθU q hq

/-- **Deformation to generic position by a move.** As in
`CobordismLow.Generic.exists_thinning_of_keep`, for a given number of coordinates sufficient for
the family; moreover the families along the deformation are those moved by one move over the
parameters and the time, which does nothing at time zero and carries no point out of a given open
set. -/
theorem exists_thinning_tracked (x : StructuredFamily (fieldStructure D) m k b)
    (hN : IsChartBound x.family N)
    {U : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)}
    (hU : IsOpen U) (hxU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U)
    (lo hi : C(TopologicalSimplex b.len, Fin n → ℝ))
    (hlo : ∀ s i, (x.1.intervals i).lo 0 s < lo s i)
    (hhi : ∀ s i, hi s i < (x.1.intervals i).hi (Fin.last _) s)
    (P Q : StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop)
    (hPopen : ∀ {a : SimplexCategory} (y : StructuredFamily (fieldStructure D) m k a),
      IsOpen {t | P (atParam y t)})
    (hP : ∀ s, P (atParam x s))
    (hopen : ∀ {a : SimplexCategory} (y : StructuredFamily (fieldStructure D) m k a),
      IsOpen {t | Q (atParam y t)})
    (hthin : ∀ (s : TopologicalSimplex b.len) (y : StructuredFamily (fieldStructure D) m k ⦋0⦌),
      y.1.intervals = (atParam x s).1.intervals → P y →
      (∀ t, IsThinOver y.1 t (lo s) (hi s)) →
      (∀ t (j : Fin N) (z : Fin n → ℝ),
        interior ((fun e : Canon.Bordism.Ambient n ↦ (projLinear n N e).1 j) ''
          {e | e ∈ memberOver y.1 t (lo s) (hi s) ∧ e.2 = z}) = ∅) → Q y)
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → Q (atParam x s)) :
    ∃ (G : ∀ (a : SimplexCategory), C(TopologicalSimplex a.len, TopologicalSimplex b.len) →
        C(TopologicalSimplex a.len, I) → StructuredFamily (fieldStructure D) m k a)
      (Φ : Move n N (TopologicalSimplex b.len × I)),
      (∀ {a c : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, I))
        (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len)),
          pullField v (G a u r) = G c (u.comp v) (r.comp v)) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, I)),
          (∀ t, r t = 0 ∨ ∃ i, u t i = 0) → G a u r = pullField u x) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, I)) (t), P (atParam (G a u r) t)) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, I)),
          (∀ t, r t = 1) → ∀ t, Q (atParam (G a u r) t)) ∧
      (∀ e s, Φ.change (e, (s, 0)) = 0) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, I)), ∃ h : (Φ.pull (u.prodMk r)).Fits (pullFamily u x.1),
          G a u r = Move.moveField (pullField u x) h) ∧
      ∀ q, inclPoint N q ∈ x.family.total → ∀ r : I,
        (q.1 + Φ.change (q.1, (q.2, r)), q.2) ∈ U := by
  obtain ⟨K, ev, hev, hgen⟩ :=
    TangleGeneral.Generic.exists_dense_isSpatiallyThinImage N n b.len
  obtain ⟨ε₀, hε₀, F, hF0, hfit, hwin, Kt, hKt, hKtbox, hsupp⟩ :=
    exists_bumpMove x.1 hN ev hev lo hi hlo hhi
  obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_moved_mem x.1 hN F hF0 hKt hKtbox hsupp hU hxU
  let base : C(TopologicalSimplex b.len × (Fin K → ℝ), TopologicalSimplex b.len) :=
    ⟨Prod.fst, continuous_fst⟩
  let fam : ∀ a : SimplexCategory, C(TopologicalSimplex a.len,
      TopologicalSimplex b.len × (Fin K → ℝ)) → StructuredFamily (fieldStructure D) m k a :=
    fun a w ↦ Move.moveField (pullField (base.comp w) x) (hfit a w)
  have hnat : ∀ {a c : SimplexCategory}
      (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × (Fin K → ℝ)))
      (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len)),
      pullField v (fam a w) = fam c (w.comp v) := fun w v ↦
    pullField_moveField _ (hfit _ w) v
  have hzero : ∀ (a : SimplexCategory) (w : C(TopologicalSimplex a.len,
      TopologicalSimplex b.len × (Fin K → ℝ))), (∀ t, (w t).2 = 0) →
      fam a w = pullField (base.comp w) x := fun a w hw ↦
    moveField_eq_self _ _ fun q ↦ by
      show F.change (q.1, w q.2) = 0
      rw [show w q.2 = ((w q.2).1, 0) from Prod.ext rfl (hw _)]
      exact hF0 _ _
  let pt : TopologicalSimplex b.len × (Fin K → ℝ) →
      C(TopologicalSimplex (⦋0⦌ : SimplexCategory).len, TopologicalSimplex b.len × (Fin K → ℝ)) :=
    fun p ↦ ContinuousMap.const _ p
  -- values small enough keep the property and stay inside the open set
  obtain ⟨ε, hε, hεε₀, hεδ, hkeep⟩ :
      ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ δ ∧ ∀ s c, ‖c‖ < ε → P (fam ⦋0⦌ (pt (s, c))) := by
    obtain ⟨U', V, -, hV, hsU, h0V, hUV⟩ := generalized_tube_lemma
      (isCompact_univ (X := TopologicalSimplex b.len)) (isCompact_singleton (x := (0 : Fin K → ℝ)))
      (isOpen_smallParameters fam hnat P hPopen hε₀) (by
        rintro ⟨s, c⟩ ⟨-, rfl : c = 0⟩
        exact ⟨by simpa using hε₀, by rw [hzero _ _ fun _ ↦ rfl]; exact hP s⟩)
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
    exact ⟨min η (min δ ε₀), lt_min hη (lt_min hδ hε₀),
      (min_le_right _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      fun s c hc ↦ (hUV (show (s, c) ∈ U' ×ˢ V from
        ⟨hsU trivial, hball (mem_ball_zero_iff.2 (hc.trans_le (min_le_left _ _)))⟩)).2⟩
  let Good : Set (TopologicalSimplex b.len × (Fin K → ℝ)) :=
    {p | ‖p.2‖ < ε ∧ Q (fam ⦋0⦌ (pt p))}
  have hGood : IsOpen Good := isOpen_smallParameters fam hnat Q (fun y ↦ hopen y) hε
  -- extensions over cubes at one parameter: cones with generic apex
  have hcube : ∀ (s : TopologicalSimplex b.len) (J : Type) [Fintype J],
      Fintype.card J ≤ b.len → CubeExtends Good (ContinuousMap.const (I^J) s) := fun s J _ hJ ↦ by
    let X : Set ((Fin N → ℝ) × (Fin n → ℝ)) := {v | inclPoint N (v, s) ∈ x.1.total}
    refine cubeExtends_const_of_dense hGood hε (fun c hc ↦ hc.1)
      (T := {c | IsSpatiallyThinImage X (ev c)}) (fun c hc hcε ↦ ⟨hcε, ?_⟩) J fun g hg ↦
        hgen X (hN.total.isSubmanifold_fibre s) J hJ g hg
    have hset : ∀ t, {v | inclPoint N (v, t) ∈
        (pullFamily (base.comp (pt (s, c))) x.1).total} = X := fun t ↦ by
      ext v
      exact Set.ext_iff.1 (fibre_total_pullFamily _ x.1 t) (inclPoint N (v, t)).1
    exact hthin s _ rfl (hkeep s c hcε)
      (fun t ↦ isThinOver_moveFamily (hfit ⦋0⦌ (pt (s, c))) t (f := ev c)
        (fun v hv hw ↦ hwin s c v (hcε.le.trans hεε₀) ((hset t).subset hv) hw)
        (by rw [hset t]; exact hc.toIsThinImage))
      fun t ↦ interior_position_moveFamily (hfit ⦋0⦌ (pt (s, c))) t (f := ev c)
        (fun v hv hw ↦ hwin s c v (hcε.le.trans hεε₀) ((hset t).subset hv) hw)
        (by rw [hset t]; exact hc)
  have h0 : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → (s, 0) ∈ Good := fun s hs ↦
    ⟨by simpa using hε, by rw [hzero _ _ fun _ ↦ rfl]; exact hbd s hs⟩
  obtain ⟨c, hc0, hc⟩ := exists_extension_stdSimplex hGood hcube h0
  let w : C(TopologicalSimplex b.len × I, TopologicalSimplex b.len × (Fin K → ℝ)) :=
    ⟨fun z ↦ (z.1, (z.2 : ℝ) • c z.1), by fun_prop⟩
  have hnorm : ∀ s (r : I), ‖(r : ℝ) • c s‖ < ε := fun s r ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg r.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) r.2.2).trans_lt (hc s).1
  refine ⟨fun a u r ↦ fam a (w.comp (u.prodMk r)), F.pull w, fun u r v ↦ hnat _ v,
    fun {a} u r hr ↦ ?_, fun {a} u r t ↦ ?_, fun {a} u r hr t ↦ ?_,
    fun e s ↦ ?_, fun {a} u r ↦ ⟨hfit a (w.comp (u.prodMk r)), rfl⟩,
    fun q hq r ↦ hδU q hq _ ((hnorm q.2 r).trans_le hεδ)⟩
  · refine hzero a _ fun t ↦ ?_
    show (r t : ℝ) • c (u t) = 0
    rcases hr t with h | h
    · rw [h]
      exact zero_smul ℝ _
    · rw [hc0 _ h]
      exact smul_zero _
  · show P (pullField _ (fam a _))
    rw [hnat]
    exact hkeep (u t) ((r t : ℝ) • c (u t)) (hnorm _ _)
  · show Q (pullField _ (fam a _))
    rw [hnat]
    have e : (w.comp (u.prodMk r)).comp (ContinuousMap.const _ t) = pt (u t, c (u t)) :=
      ContinuousMap.ext fun _ ↦ Prod.ext rfl (by
        show (r t : ℝ) • c (u t) = c (u t)
        rw [hr t]
        exact one_smul ℝ _)
    rw [e]
    exact (hc (u t)).2
  · show F.change (e, (s, ((0 : I) : ℝ) • c s)) = 0
    rw [Set.Icc.coe_zero, zero_smul]
    exact hF0 e s

end CobordismGeneral.FramedFunctions

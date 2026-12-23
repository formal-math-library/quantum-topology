import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.MilnorJoin.HigherHomotopy
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Lifting extended simplices to locally trivial maps

A continuous map from an extended simplex to the base of a locally trivial map lifts.  On a
closed ball around a vertex this is homotopy lifting along the radial contraction; as lifts of
constant tracks are constant, the lift on a ball extends to the next one.

## Main results

* `CobordismLow.exists_extSimplex_lift`: the lift.
* `CobordismLow.exists_continuous_smul_eq`: two maps into a principal bundle over one map to the
  base differ by a continuous map to the group.
-/

open Set Metric Topology HigherBord
open scoped unitInterval

namespace CobordismLow

section Shrink

variable {l : ℕ}

/-- The distance of a point of an extended simplex to the first vertex. -/
noncomputable def vertexDist (s : ExtSimplex l) : ℝ :=
  ‖s.1 - (ExtSimplex.vertex (l := l) 0).1‖

/-- The point at the proportion `a` of the way from the first vertex to `s`. -/
noncomputable def shrink (a : ℝ) (s : ExtSimplex l) : ExtSimplex l :=
  ⟨(1 - a) • (ExtSimplex.vertex (l := l) 0).1 + a • s.1, by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, ExtSimplex.sum_eq_one]⟩

/-- Shrinking is continuous. -/
theorem continuous_shrink : Continuous fun z : ℝ × ExtSimplex l => shrink z.1 z.2 :=
  Continuous.subtype_mk (((continuous_const.sub continuous_fst).smul continuous_const).add
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))) _

/-- Shrinking by one is the identity. -/
theorem shrink_one (s : ExtSimplex l) : shrink 1 s = s :=
  Subtype.ext (by simp [shrink])

/-- Shrinking multiplies the distance to the first vertex. -/
theorem vertexDist_shrink {a : ℝ} (ha : 0 ≤ a) (s : ExtSimplex l) :
    vertexDist (shrink a s) = a * vertexDist s := by
  have h : (shrink a s).1 - (ExtSimplex.vertex (l := l) 0).1 =
      a • (s.1 - (ExtSimplex.vertex (l := l) 0).1) := by
    simp only [shrink, smul_sub, sub_smul, one_smul]
    abel
  rw [vertexDist, h, norm_smul, Real.norm_of_nonneg ha, vertexDist]

/-- The distance to the first vertex is continuous. -/
theorem continuous_vertexDist : Continuous (vertexDist (l := l)) :=
  (continuous_subtype_val.sub continuous_const).norm

/-- The factor that moves a point into the ball of radius `k + 1`. -/
noncomputable def ballFactor (k : ℕ) (s : ExtSimplex l) : ℝ :=
  ((k : ℝ) + 1) / max ((k : ℝ) + 1) (vertexDist s)

/-- The factor is continuous. -/
theorem continuous_ballFactor (k : ℕ) : Continuous (ballFactor (l := l) k) :=
  continuous_const.div (continuous_const.max continuous_vertexDist) fun s =>
    (lt_max_of_lt_left (by positivity)).ne'

/-- The factor moves every point into the ball. -/
theorem vertexDist_shrink_ballFactor (k : ℕ) (s : ExtSimplex l) :
    vertexDist (shrink (ballFactor k s) s) ≤ k + 1 := by
  have hm : (0 : ℝ) < max ((k : ℝ) + 1) (vertexDist s) := lt_max_of_lt_left (by positivity)
  rw [ballFactor, vertexDist_shrink (div_nonneg (by positivity) hm.le), div_mul_eq_mul_div,
    div_le_iff₀ hm]
  gcongr
  exact le_max_right _ _

/-- On the ball the factor is one. -/
theorem ballFactor_eq_one {k : ℕ} {s : ExtSimplex l} (h : vertexDist s ≤ k + 1) :
    ballFactor k s = 1 := by
  rw [ballFactor, max_eq_left h, div_self (by positivity)]

/-- The closed balls around the first vertex are compact. -/
theorem isCompact_vertexBall (R : ℝ) : IsCompact {s : ExtSimplex l | vertexDist s ≤ R} := by
  have hc : IsClosed {x : Fin (l + 1) → ℝ | ∑ i, x i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have h : IsCompact
      (closedBall (ExtSimplex.vertex (l := l) 0).1 R ∩ {x : Fin (l + 1) → ℝ | ∑ i, x i = 1}) :=
    (isCompact_closedBall _ _).inter_right hc
  refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
  convert h using 1
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(dist_eq_norm _ _).trans_le hs, s.2⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨⟨x, hx'⟩, ((dist_eq_norm _ _).symm.trans_le hx : _), rfl⟩

end Shrink

variable {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
  {p : E → B} {l : ℕ}

/-- A lift given on one ball extends to the next ball. -/
theorem exists_lift_next (hp : ∀ b, ∃ e : Bundle.Trivialization F p, b ∈ e.baseSet)
    (f : C(ExtSimplex l, B)) (k : ℕ)
    (L : C({s : ExtSimplex l // vertexDist s ≤ k + 1}, E)) (hL : ∀ s, p (L s) = f s.1) :
    ∃ L' : C({s : ExtSimplex l // vertexDist s ≤ (k + 1 : ℕ) + 1}, E), (∀ s, p (L' s) = f s.1) ∧
      ∀ (s : ExtSimplex l) (h : vertexDist s ≤ k + 1) (h' : vertexDist s ≤ (k + 1 : ℕ) + 1),
        L' ⟨s, h'⟩ = L ⟨s, h⟩ := by
  let Y := {s : ExtSimplex l // vertexDist s ≤ (k + 1 : ℕ) + 1}
  let _ : PseudoMetricSpace (ExtSimplex l) := PseudoMetricSpace.induced Subtype.val inferInstance
  have : CompactSpace Y := isCompact_iff_compactSpace.1 (isCompact_vertexBall _)
  let h : C(Y × I, B) :=
    ⟨fun z => f (shrink ((1 - z.2.1) * ballFactor k z.1.1 + z.2.1) z.1.1),
      f.continuous.comp (continuous_shrink.comp
        ((((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
          ((continuous_ballFactor k).comp (continuous_subtype_val.comp continuous_fst))).add
          (continuous_subtype_val.comp continuous_snd)).prodMk
            (continuous_subtype_val.comp continuous_fst)))⟩
  let g : C(Y, E) := L.comp ⟨fun y => ⟨shrink (ballFactor k y.1) y.1,
      vertexDist_shrink_ballFactor k y.1⟩,
    Continuous.subtype_mk (continuous_shrink.comp
      (((continuous_ballFactor k).comp continuous_subtype_val).prodMk continuous_subtype_val)) _⟩
  obtain ⟨M, hM, -, hMc⟩ := Bundle.exists_lift hp h g (fun y => by
    refine (hL _).trans (congrArg f ?_)
    simp)
  refine ⟨M.comp ⟨fun y => (y, 1), continuous_id.prodMk continuous_const⟩, fun y => ?_,
    fun s hs hs' => ?_⟩
  · refine (hM y 1).trans (congrArg f ?_)
    simp [shrink_one]
  · refine (hMc ⟨s, hs'⟩ (fun t => congrArg f ?_) 1).trans (congrArg L (Subtype.ext ?_))
    · simp [ballFactor_eq_one hs, shrink_one]
    · simp [ballFactor_eq_one hs, shrink_one]

/-- A lift on the ball of radius one. -/
theorem exists_lift_first (hp : ∀ b, ∃ e : Bundle.Trivialization F p, b ∈ e.baseSet)
    [Nonempty F] (f : C(ExtSimplex l, B)) :
    ∃ L : C({s : ExtSimplex l // vertexDist s ≤ ((0 : ℕ) : ℝ) + 1}, E),
      ∀ s, p (L s) = f s.1 := by
  let Y := {s : ExtSimplex l // vertexDist s ≤ ((0 : ℕ) : ℝ) + 1}
  let _ : PseudoMetricSpace (ExtSimplex l) := PseudoMetricSpace.induced Subtype.val inferInstance
  have : CompactSpace Y := isCompact_iff_compactSpace.1 (isCompact_vertexBall _)
  obtain ⟨e, he⟩ := hp (f (ExtSimplex.vertex 0))
  let h : C(Y × I, B) :=
    ⟨fun z => f (shrink z.2.1 z.1.1),
      f.continuous.comp (continuous_shrink.comp ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst)))⟩
  obtain ⟨v⟩ := ‹Nonempty F›
  obtain ⟨M, hM, -, -⟩ := Bundle.exists_lift hp h
    (ContinuousMap.const Y (e.toOpenPartialHomeomorph.symm (f (ExtSimplex.vertex 0), v)))
        (fun y => by
      refine (e.proj_symm_apply' he).trans (congrArg f (Subtype.ext ?_))
      simp [shrink])
  refine ⟨M.comp ⟨fun y => (y, 1), continuous_id.prodMk continuous_const⟩, fun y => ?_⟩
  exact (hM y 1).trans (congrArg f (shrink_one _))

/-- **A map from an extended simplex to the base of a locally trivial map lifts.** -/
theorem exists_extSimplex_lift (hp : ∀ b, ∃ e : Bundle.Trivialization F p, b ∈ e.baseSet)
    [Nonempty F] (f : C(ExtSimplex l, B)) : ∃ τ : C(ExtSimplex l, E), ∀ s, p (τ s) = f s := by
  obtain ⟨L₀, hL₀⟩ := exists_lift_first hp f
  choose next hnext hext using exists_lift_next hp f
  let P : ℕ → Type _ := fun k =>
    {L : C({s : ExtSimplex l // vertexDist s ≤ (k : ℝ) + 1}, E) // ∀ s, p (L s) = f s.1}
  let L : ∀ k, P k := fun k => Nat.rec (motive := P) ⟨L₀, hL₀⟩
    (fun k L => ⟨next k L.1 L.2, hnext k L.1 L.2⟩) k
  have hstep : ∀ (k d : ℕ) (s : ExtSimplex l) (h : vertexDist s ≤ (k : ℝ) + 1)
      (h' : vertexDist s ≤ ((k + d : ℕ) : ℝ) + 1), (L (k + d)).1 ⟨s, h'⟩ = (L k).1 ⟨s, h⟩ := by
    intro k d
    induction d with
    | zero => exact fun s h h' => rfl
    | succ d ih =>
      intro s h h'
      have h'' : vertexDist s ≤ ((k + d : ℕ) : ℝ) + 1 :=
        h.trans (by push_cast; linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
      exact (hext (k + d) _ (L (k + d)).2 s h'' h').trans (ih s h h'')
  have hle : ∀ {i j : ℕ}, i ≤ j → ∀ (s : ExtSimplex l) (h : vertexDist s ≤ (i : ℝ) + 1)
      (h' : vertexDist s ≤ (j : ℝ) + 1), (L j).1 ⟨s, h'⟩ = (L i).1 ⟨s, h⟩ := by
    intro i j hij s h h'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact hstep i d s h h'
  let S : ℕ → Set (ExtSimplex l) := fun k => {s | vertexDist s < (k : ℝ) + 1}
  let φ : ∀ k, C(S k, E) := fun k => (L k).1.comp
    ⟨fun s => ⟨s.1, le_of_lt s.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  have hφ : ∀ (i j) (x : ExtSimplex l) (hi : x ∈ S i) (hj : x ∈ S j), φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩
      := by
    intro i j x hi hj
    rcases le_total i j with hij | hij
    · exact (hle hij x hi.le hj.le).symm
    · exact hle hij x hj.le hi.le
  have hS : ∀ x : ExtSimplex l, ∃ k, S k ∈ 𝓝 x := fun x => by
    obtain ⟨k, hk⟩ := exists_nat_gt (vertexDist x)
    exact ⟨k, (isOpen_lt continuous_vertexDist continuous_const).mem_nhds
      (show vertexDist x < k + 1 by linarith)⟩
  refine ⟨ContinuousMap.liftCover S φ hφ hS, fun s => ?_⟩
  obtain ⟨k, hk⟩ := hS s
  exact (congrArg p (ContinuousMap.liftCover_coe (S := S) (φ := φ) (hφ := hφ) (hS := hS)
    ⟨s, mem_of_mem_nhds hk⟩)).trans ((L k).2 _)

/-- Two maps into the total space of a principal bundle over one map to the base differ by a
continuous map to the group. -/
theorem exists_continuous_smul_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {P X Z : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Z] [MulAction G P] {π : P → X} (h : IsPrincipalBundle G π)
    (a b : C(Z, P)) (hab : ∀ z, π (a z) = π (b z)) :
    ∃ g : C(Z, G), ∀ z, g z • a z = b z := by
  choose g hg using fun z => h.exists_smul_eq (hab z)
  have hc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    obtain ⟨e, hx, he⟩ := h (π (a z₀))
    have hz : ∀ᶠ z in 𝓝 z₀, a z ∈ e.source :=
      a.continuous.continuousAt.eventually (e.open_source.mem_nhds (e.mem_source.2 hx))
    have hb : b z₀ ∈ e.source := e.mem_source.2 (hab z₀ ▸ hx)
    have hform : ∀ᶠ z in 𝓝 z₀, ((e (b z)).2)⁻¹ * (e (a z)).2 = g z := by
      filter_upwards [hz] with z hza
      rw [← hg z, (he (a z) hza (g z)).2, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    refine ContinuousAt.congr ?_ hform
    exact ((continuous_snd.continuousAt.comp
        ((e.continuousAt hb).comp b.continuous.continuousAt)).inv).mul
      (continuous_snd.continuousAt.comp
        ((e.continuousAt (e.mem_source.2 hx)).comp a.continuous.continuousAt))
  exact ⟨⟨g, hc⟩, hg⟩

end CobordismLow

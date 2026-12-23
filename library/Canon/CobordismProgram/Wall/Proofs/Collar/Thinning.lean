import Canon.CobordismProgram.Strata.Proofs.Generic.WallThinning
import Canon.CobordismProgram.Wall.Proofs.Collar.Moved
import Canon.CobordismProgram.Wall.Proofs.Collar.MoveThin
import Canon.CobordismProgram.Wall.Proofs.Collar.Position

/-!
# Deforming collared families to generic position

A family with a collar over a box is deformed, constantly over the boundary and keeping an open
property, to one with a property of thin members over a smaller window, with collars over the
window all the time.  The perturbations are blended along the collar in a band, so the generic
position needed of them is that of blends on a product over an open set.

## Main results

* `CobordismProgram.Collar.exists_collarThinning`: the deformation.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType)
open scoped Topology ContDiff unitInterval

noncomputable section

namespace CobordismProgram.Collar

open CobordismLow
open CobordismLow.Generic (memberOver IsThinOver Move atParam)
open CobordismLow.DimensionOne (pullFamily pullField)
open CobordismLow.Tower (Scale trim trimGrid)

variable {n m : ℕ} {b : SimplexCategory} {k : Fin (n + 1) → ℕ} {L : Type} [TopologicalSpace L]

/-- **Thinning with collars.** A family with a collar over a box is deformed, constantly over the
boundary, to one with a given property at every parameter, keeping another one and collars over
a window inside the box all the time.  Both are properties of families at single parameters, open
in the parameter; the first is true over the boundary and of a family at a parameter whenever
this has the second and is thin over the window. -/
theorem exists_collarThinning
    (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b) {r₀ : Scale b.len}
    (hcol : HasCollar (trim r₀ x)) (lo hi : C(TopologicalSimplex b.len, Fin (n + 1) → ℝ))
    (hlo : ∀ s i, (trimGrid r₀ x.family.intervals i).lo 0 s < lo s i)
    (hhi : ∀ s i, hi s i < (trimGrid r₀ x.family.intervals i).hi (Fin.last _) s)
    (P Q : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k ⦋0⦌ → Prop)
    (hPopen : ∀ {a : SimplexCategory}
      (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a),
        IsOpen {t | P (atParam y t)})
    (hP : ∀ s, P (atParam x s))
    (hopen : ∀ {a : SimplexCategory}
      (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a),
        IsOpen {t | Q (atParam y t)})
    (hthin : ∀ (s : TopologicalSimplex b.len)
      (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k ⦋0⦌),
        y.1.intervals = (atParam x s).1.intervals → P y →
          (∀ t, IsThinOver y.1 t (lo s) (hi s)) → Q y)
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → Q (atParam x s)) :
    ∃ G : ∀ (a : SimplexCategory), C(TopologicalSimplex a.len, TopologicalSimplex b.len) →
        C(TopologicalSimplex a.len, unitInterval) →
          StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a,
      (∀ {a c : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval))
        (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len)),
          pullField v (G a u r) = G c (u.comp v) (r.comp v)) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)),
          (∀ t, r t = 0 ∨ ∃ i, u t i = 0) → G a u r = pullField u x) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)) (t), P (atParam (G a u r) t)) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)),
          (∀ t, r t = 1) → ∀ t, Q (atParam (G a u r) t)) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)),
          (G a u r).family.intervals = (pullField u x).family.intervals) ∧
      ∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)) {m' : ℕ} {k' : Fin (n + 1) → ℕ}
        {e : SimplexCategory}
        {τ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m' k' e}
        {c : C(TopologicalSimplex e.len, TopologicalSimplex a.len)},
          Stage.IsPiece 0 (G a u r) τ c →
          (∀ t i, lo (u (c t)) i ≤ (τ.family.intervals i).lo 0 t ∧
            (τ.family.intervals i).hi (Fin.last _) t ≤ hi (u (c t)) i) → HasCollar τ := by
  obtain ⟨M, hN⟩ := Strata.exists_isChartBound_succ x.1
  obtain ⟨K, ev, hev, hdense⟩ := exists_dense_isThinImage_collar M n b.len
  -- an intermediate box and the margin to both
  let I₀ := trimGrid r₀ x.family.intervals
  let lo' : C(TopologicalSimplex b.len, Fin (n + 1) → ℝ) :=
    ⟨fun s i ↦ ((I₀ i).lo 0 s + lo s i) / 2, continuous_pi fun i ↦
      (((I₀ i).continuous_lo 0).add ((continuous_apply i).comp lo.continuous)).div_const _⟩
  let hi' : C(TopologicalSimplex b.len, Fin (n + 1) → ℝ) :=
    ⟨fun s i ↦ ((I₀ i).hi (Fin.last _) s + hi s i) / 2, continuous_pi fun i ↦
      (((I₀ i).continuous_hi _).add ((continuous_apply i).comp hi.continuous)).div_const _⟩
  have hlo' : ∀ s i, (I₀ i).lo 0 s < lo' s i := fun s i ↦ by
    change _ < ((I₀ i).lo 0 s + lo s i) / 2
    linarith [hlo s i]
  have hhi' : ∀ s i, hi' s i < (I₀ i).hi (Fin.last _) s := fun s i ↦ by
    change ((I₀ i).hi (Fin.last _) s + hi s i) / 2 < _
    linarith [hhi s i]
  obtain ⟨μ, hμ, hμle⟩ := Generic.exists_pos_le
    (f := fun i s ↦ min (lo s i - lo' s i) (hi' s i - hi s i))
    (fun i ↦ ((((continuous_apply i).comp lo.continuous).sub
      ((continuous_apply i).comp lo'.continuous))).min
        (((continuous_apply i).comp hi'.continuous).sub ((continuous_apply i).comp hi.continuous)))
    (fun i s ↦ lt_min
      (show 0 < lo s i - ((I₀ i).lo 0 s + lo s i) / 2 by linarith [hlo s i])
      (show 0 < ((I₀ i).hi (Fin.last _) s + hi s i) / 2 - hi s i by linarith [hhi s i]))
  obtain ⟨a₀, ha₀, hband⟩ := exists_band x r₀ hcol lo' hi' hlo' hhi' (M := M)
  obtain ⟨a, δ, hδ, hδa, haa₀, ha1, hδμ, haμ⟩ : ∃ a δ : ℝ,
      0 < δ ∧ δ < a ∧ 2 * a ≤ a₀ ∧ a ≤ 1 ∧ 3 * δ ≤ μ ∧ δ + a < μ := by
    obtain ⟨a, ha, h₁, h₂, h₃⟩ : ∃ a > 0, a ≤ a₀ / 2 ∧ a ≤ μ / 4 ∧ a ≤ 1 :=
      ⟨min (a₀ / 2) (min (μ / 4) 1), by positivity, min_le_left _ _,
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    exact ⟨a, a / 2, by linarith, by linarith, by linarith, h₃, by linarith, by linarith⟩
  have ha : 0 < a := hδ.trans hδa
  have hmargin : ∀ s i, lo' s i + 3 * δ ≤ lo s i ∧ hi s i + 3 * δ ≤ hi' s i := fun s i ↦
    ⟨by linarith [hμle i s, min_le_left (lo s i - lo' s i) (hi' s i - hi s i)],
      by linarith [hμle i s, min_le_right (lo s i - lo' s i) (hi' s i - hi s i)]⟩
  let ev' := collarBlend a ∘ₗ ev
  have hbox : ∀ s i, (x.1.intervals i).lo 0 s ≤ (I₀ i).lo 0 s ∧
      (I₀ i).hi (Fin.last _) s ≤ (x.1.intervals i).hi (Fin.last _) s :=
    fun s i ↦ (Tower.isPiece_trim r₀ x).span i s
  obtain ⟨ε₀, hε₀, F, hF0, hfit, hwin, Kt, hKt, -, hKz⟩ := Generic.exists_bumpMove x.1 hN ev'
    (contDiff_collarBlend a ev hev) lo' hi' (fun s i ↦ (hbox s i).1.trans_lt (hlo' s i))
    (fun s i ↦ (hhi' s i).trans_le (hbox s i).2)
  -- the changes of the members are small
  obtain ⟨ε₁, hε₁, hsmall⟩ : ∃ ε₁ > 0, ∀ v s c, ‖c‖ < ε₁ →
      inclPoint (M + 1) (v, s) ∈ x.1.total → ‖F.change (v, (s, c))‖ ≤ δ := by
    obtain ⟨R, -, hR⟩ := Generic.exists_norm_le_of_mem_total (N := M + 1) x.1
    obtain ⟨O, V, -, hV, hTO, h0V, hOV⟩ := generalized_tube_lemma
      (Generic.isCompact_setOf_norm_le_and_mem (N := M + 1) R hKt)
      (isCompact_singleton (x := (0 : Fin K → ℝ)))
      (n := {z | ‖F.change (z.1.1, (z.1.2, z.2))‖ < δ})
      (isOpen_lt (F.continuous_change.comp (by fun_prop)).norm continuous_const) (by
        rintro ⟨⟨v, s⟩, c⟩ ⟨-, rfl : c = 0⟩
        simpa [hF0] using hδ)
    obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
    refine ⟨ε₁, hε₁, fun v s c hc hv ↦ ?_⟩
    by_cases hK : (v.2, s) ∈ Kt
    · exact le_of_lt (hOV (show ((v, s), c) ∈ O ×ˢ V from
        ⟨hTO ⟨hR v s hv, hK⟩, hball (mem_ball_zero_iff.2 hc)⟩) :
          ‖F.change (v, (s, c))‖ < δ)
    · rw [hKz v s c hK, norm_zero]
      exact hδ.le
  let base : C(TopologicalSimplex b.len × (Fin K → ℝ), TopologicalSimplex b.len) :=
    ⟨Prod.fst, continuous_fst⟩
  let fam : ∀ (a : SimplexCategory), C(TopologicalSimplex a.len,
      TopologicalSimplex b.len × (Fin K → ℝ)) →
        StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a :=
    fun a w ↦ Move.moveField (pullField (base.comp w) x) (hfit a w)
  have hnat : ∀ {a c : SimplexCategory}
      (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × (Fin K → ℝ)))
      (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len)),
      pullField v (fam a w) = fam c (w.comp v) := fun w v ↦
    Generic.pullField_moveField _ (hfit _ w) v
  have hzero : ∀ (a : SimplexCategory) (w : C(TopologicalSimplex a.len,
      TopologicalSimplex b.len × (Fin K → ℝ))), (∀ t, (w t).2 = 0) →
      fam a w = pullField (base.comp w) x := fun a w hw ↦
    Generic.moveField_eq_self _ _ fun q ↦ by
      show F.change (q.1, w q.2) = 0
      rw [show w q.2 = ((w q.2).1, 0) from Prod.ext rfl (hw _)]
      exact hF0 _ _
  let pt : TopologicalSimplex b.len × (Fin K → ℝ) →
      C(TopologicalSimplex (⦋0⦌ : SimplexCategory).len,
      TopologicalSimplex b.len × (Fin K → ℝ)) := fun p ↦ ContinuousMap.const _ p
  -- one radius for everything
  obtain ⟨ε, hε, hεε₀, hεε₁, hkeep⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₁ ∧
      ∀ s c, ‖c‖ < ε → P (fam ⦋0⦌ (pt (s, c))) := by
    obtain ⟨U, V, -, hV, hsU, h0V, hUV⟩ := generalized_tube_lemma
      (isCompact_univ (X := TopologicalSimplex b.len)) (isCompact_singleton (x := (0 : Fin K → ℝ)))
      (Generic.isOpen_smallParameters fam hnat P hPopen hε₀) (by
        rintro ⟨s, c⟩ ⟨-, rfl : c = 0⟩
        exact ⟨by simpa using hε₀, by rw [hzero _ _ fun _ ↦ rfl]; exact hP s⟩)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
    exact ⟨min ρ (min ε₀ ε₁), lt_min hρ (lt_min hε₀ hε₁), (min_le_right _ _).trans
      (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _), fun s c hc ↦
        (hUV (show (s, c) ∈ U ×ˢ V from
          ⟨hsU trivial, hball (mem_ball_zero_iff.2 (hc.trans_le (min_le_left _ _)))⟩)).2⟩
  let Good : Set (TopologicalSimplex b.len × (Fin K → ℝ)) :=
    {p | ‖p.2‖ < ε ∧ Q (fam ⦋0⦌ (pt p))}
  have hGood : IsOpen Good :=
    Generic.isOpen_smallParameters fam hnat Q (fun y ↦ hopen y) hε
  -- extensions over cubes at one parameter: cones with generic apex
  have hcube : ∀ (s : TopologicalSimplex b.len) (J : Type) [Fintype J],
      Fintype.card J ≤ b.len → CubeExtends Good (ContinuousMap.const (I^J) s) := by
    intro s J _ hJ
    let X : Set ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
      {v | inclPoint (M + 1) (v, s) ∈ x.1.total}
    let B : Set (Fin (n + 1) → ℝ) := {t | ∀ i, lo' s i < t i ∧ t i < hi' s i}
    have hB : IsOpen B := by
      simp only [B, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦ (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)
    let U : Set ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
      {v | v.2 ∈ B ∧ (a < |v.1 0| ∨ (collarPoint v).2 ∈ B)}
    have hU : IsOpen U := (hB.preimage continuous_snd).inter
      ((isOpen_lt continuous_const
        (continuous_abs.comp ((continuous_apply 0).comp continuous_fst))).union
        (hB.preimage (contDiff_collarPoint.continuous.snd)))
    have hUa : ∀ z ∈ U, |z.1 0| ≤ a → collarPoint z ∈ U := fun z hz hza ↦ by
      have h := hz.2.resolve_left (not_lt.2 hza)
      refine ⟨h, Or.inr ?_⟩
      simpa [collarPoint] using h
    have hUband : ∀ z ∈ U, |z.1 0| < 2 * a → (z ∈ X ↔ collarPoint z ∈ X) := fun z hz hza ↦
      hband z s (hza.le.trans haa₀) ⟨fun i ↦ (hz.1 i).1.le, fun i ↦ (hz.1 i).2.le⟩
    refine cubeExtends_const_of_dense hGood hε (fun c hc ↦ hc.1)
      (T := {c | IsThinImage (X ∩ U) (ev' c)}) (fun c hc hcε ↦ ⟨hcε, ?_⟩) J fun g hg ↦
        hdense X (hN.total.isSubmanifold_fibre s) a U ⟨ha, hU, hUa, hUband⟩ J hJ g hg
    refine hthin s _ rfl (hkeep s c hcε) fun t ↦ ?_
    have hset : {v | inclPoint (M + 1) (v, t) ∈
        (pullFamily (base.comp (pt (s, c))) x.1).total} = X := by
      ext v
      exact Set.ext_iff.1 (DimensionOne.fibre_total_pullFamily _ x.1 t)
        (inclPoint (M + 1) (v, t)).1
    refine isThinOver_moveFamily_of_subset (hfit ⦋0⦌ (pt (s, c))) t (f := ev' c) ?_ (U := U)
      (fun v hv hw ↦ ?_) (by rw [hset]; exact hc)
    · intro v hv hw
      refine hwin s c v (hcε.le.trans hεε₀) (hset.subset hv) ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have h : lo s i ≤ (v + F.change (v, (s, c))).2 i := hw.1 i
        linarith [hmargin s i]
      · have h : (v + F.change (v, (s, c))).2 i ≤ hi s i := hw.2 i
        linarith [hmargin s i]
    have hvX : inclPoint (M + 1) (v, s) ∈ x.1.total := hset.subset hv
    have hmove : ∀ i, |(F.change (v, (s, c))).2 i| ≤ δ := fun i ↦
      ((norm_le_pi_norm _ i).trans (norm_snd_le (F.change (v, (s, c))))).trans
        (hsmall v s c (hcε.trans_le hεε₁) hvX)
    have hvt : ∀ i, lo s i - δ ≤ v.2 i ∧ v.2 i ≤ hi s i + δ := fun i ↦ by
      have h₁ : lo s i ≤ v.2 i + (F.change (v, (s, c))).2 i := hw.1 i
      have h₂ : v.2 i + (F.change (v, (s, c))).2 i ≤ hi s i := hw.2 i
      have := abs_le.1 (hmove i)
      constructor <;> linarith
    have hμ' : ∀ i, lo' s i + μ ≤ lo s i ∧ hi s i + μ ≤ hi' s i := fun i ↦
      ⟨by linarith [hμle i s, min_le_left (lo s i - lo' s i) (hi' s i - hi s i)],
        by linarith [hμle i s, min_le_right (lo s i - lo' s i) (hi' s i - hi s i)]⟩
    refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · linarith [hvt i, hμ' i]
    · linarith [hvt i, hμ' i]
    · by_cases hva : a < |v.1 0|
      · exact Or.inl hva
      · have hsq : v.1 0 ^ 2 ≤ a := by
          rw [← sq_abs]
          nlinarith [not_lt.1 hva, abs_nonneg (v.1 0)]
        refine Or.inr fun i ↦ ?_
        rcases eq_or_ne i (Fin.last n) with rfl | hi
        · simp only [collarPoint, Function.update_self]
          have := sq_nonneg (v.1 0)
          constructor <;> linarith [hvt (Fin.last n), hμ' (Fin.last n)]
        · simp only [collarPoint, Function.update_of_ne hi]
          constructor <;> linarith [hvt i, hμ' i]
  have h0 : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → (s, 0) ∈ Good := fun s hs ↦
    ⟨by simpa using hε, by rw [hzero _ _ fun _ ↦ rfl]; exact hbd s hs⟩
  obtain ⟨c, hc0, hc⟩ := exists_extension_stdSimplex hGood hcube h0
  let w : ∀ (a : SimplexCategory), C(TopologicalSimplex a.len, TopologicalSimplex b.len) →
      C(TopologicalSimplex a.len, unitInterval) →
      C(TopologicalSimplex a.len, TopologicalSimplex b.len × (Fin K → ℝ)) := fun a u r ↦
    ⟨fun t ↦ (u t, (r t : ℝ) • c (u t)), by fun_prop⟩
  have hwε : ∀ (d : SimplexCategory) (u : C(TopologicalSimplex d.len, TopologicalSimplex b.len))
      (r : C(TopologicalSimplex d.len, unitInterval)) (t), ‖(w d u r t).2‖ < ε := fun d u r t ↦ by
    show ‖(r t : ℝ) • c (u t)‖ < ε
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (r t).2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (r t).2.2).trans_lt (hc (u t)).1
  refine ⟨fun a u r ↦ fam a (w a u r), fun u r v ↦ hnat _ v, fun {a} u r hr ↦ ?_,
    fun {a} u r t ↦ ?_, fun {a} u r hr t ↦ ?_, fun u r ↦ rfl, fun {d} u r {_ _ _ τ v} hτ hspan ↦ ?_⟩
  · refine hzero a _ fun t ↦ ?_
    rcases hr t with h | h
    · show (r t : ℝ) • c (u t) = 0
      rw [h]
      exact zero_smul ℝ _
    · show (r t : ℝ) • c (u t) = 0
      rw [hc0 _ h]
      exact smul_zero _
  · show P (pullField _ (fam a (w a u r)))
    rw [hnat]
    exact hkeep (u t) _ (hwε a u r t)
  · show Q (pullField _ (fam a (w a u r)))
    rw [hnat]
    have e : (w a u r).comp (ContinuousMap.const _ t) = pt (u t, c (u t)) :=
      ContinuousMap.ext fun _ ↦ Prod.ext rfl (by
        show (r t : ℝ) • c (u t) = c (u t)
        rw [hr t]
        exact one_smul ℝ _)
    rw [e]
    exact (hc (u t)).2
  · have hXu : ∀ (v : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) (t : TopologicalSimplex d.len),
        inclPoint (M + 1) (v, t) ∈ (pullFamily (base.comp (w d u r)) x.1).total ↔
          inclPoint (M + 1) (v, u t) ∈ x.1.total := fun v t ↦
      Set.ext_iff.1 (DimensionOne.fibre_total_pullFamily _ x.1 t) (inclPoint (M + 1) (v, t)).1
    have hcolu : HasCollar (trim (r₀.comp u) (pullField u x)) := by
      rw [← Tower.pullField_trim]
      exact hcol.piece (Stage.isPiece_pullField 0 _ u)
    refine hasCollar_of_piece_moveField (pullField (base.comp (w d u r)) x)
      (hfit d (w d u r)) hcolu hδ hδa (lo := fun t ↦ lo (u t)) (hi := fun t ↦ hi (u t))
      (lo' := fun t ↦ lo' (u t)) (hi' := fun t ↦ hi' (u t))
      (fun t i ↦ hlo' (u t) i) (fun t i ↦ hhi' (u t) i) (fun t i ↦ hmargin (u t) i)
      (fun p t hp ↦ hsmall p (u t) _ ((hwε d u r t).trans_le hεε₁) ((hXu p t).1 hp))
      (fun t ↦ ev (w d u r t).2) (fun t ↦ ?_)
      (fun p t hp hbox ↦ hwin (u t) _ p ((hwε d u r t).le.trans hεε₀) ((hXu p t).1 hp) hbox)
      (fun p t hp hbox ↦ ?_) hτ hspan
    · exact (hev.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    · exact (hXu p t).trans ((hband p (u t) (hp.trans (by linarith)) hbox).trans
        (hXu (collarPoint p) t).symm)

end CobordismProgram.Collar

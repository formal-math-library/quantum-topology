/-
Operators along representatives of families of tamed paths that depend on the time.
-/
import Canon.FloerAnalysis.Naturality.StripTransversality
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Families

/-!
# Tamed joinings

The continuation equation of a family `K t` of paths that does not depend on `t` for `|t| ≥ T`
reads, in the frame of a representative, the structure of `K t` at the points of time `t`.  When
every `K t` is tamed the field obtained is tamed in a gauge, with the limits of `K (-T)` and
`K T`; so its operator is realised by a Fredholm operator, and scaling the paths along a
continuous family of representatives gives a norm continuous family of such operators.

## Main definitions

* `FloerAnalysis.Orientation.IsTamedJoining`: families of tamed paths in time.
* `FloerAnalysis.Orientation.familyLead`: the structures in the frame, each at its time.

## Main results

* `FloerAnalysis.Orientation.IsTamedJoining.scaled`: scaling keeps tamed joinings.
* `FloerAnalysis.Orientation.IsTamedJoining.realises`: the realisation.
* `FloerAnalysis.Orientation.IsTamedJoining.realises_scaled_family`: the continuous family.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The structure of the path at the time of the point, read in the frame. -/
def familyLead (r : StripRep d X) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  lead r (K q.2) q

/-- The operator of a family over the strip that is given by its paths in time is the one of the
family read in the frame. -/
theorem familyOperator_eq_fieldOperator (r : StripRep d X)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    familyOperator r (fun s t => K t s) = fieldOperator (familyLead r K) r.potential := by
  funext ξ p
  show r.operator (K p.2) ξ p = _
  rw [operator_eq_fieldOperator]
  by_cases hp : p ∈ HeegaardFloer.strip
  · rw [fieldOperator_apply _ _ ξ hp, fieldOperator_apply _ _ ξ hp]
    rfl
  · rw [fieldOperator_of_notMem _ _ ξ hp, fieldOperator_of_notMem _ _ ξ hp]

/-- For a family constant in time it is the operator of the representative. -/
theorem fieldOperator_familyLead_const (r : StripRep d X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    fieldOperator (familyLead r fun _ => J) r.potential = r.operator J :=
  (operator_eq_fieldOperator r J).symm

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Tamed paths `K t`, constant in `t` for `t ≤ -T` and for `T ≤ t`, whose coefficients are smooth
in `t`, `s` and the coordinates together. -/
structure IsTamedJoining (Tα Tβ : Set X) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (T : ℝ) :
    Prop where
  /-- Every path is tamed. -/
  tamed : ∀ t, IsTamedPath Tα Tβ (K t)
  /-- The family is constant early. -/
  eq_bot : ∀ t ≤ -T, K t = K (-T)
  /-- The family is constant late. -/
  eq_top : ∀ t, T ≤ t → K t = K T
  /-- The coefficients are smooth in all variables. -/
  contDiffOn : ∀ x₀ : X, ContDiffOn ℝ ∞
    (fun a : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (K a.1) x₀ a.2)
    (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))

variable {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}
  {F : FramedTori (d := d) Tα Tβ} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}

/-- Far out at an end the family is the path of that end. -/
theorem IsTamedJoining.eq_end (h : IsTamedJoining Tα Tβ K T) (σ : ℤˣ) {t : ℝ}
    (ht : T ≤ ((σ : ℤ) : ℝ) * t) : K t = K (((σ : ℤ) : ℝ) * T) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using h.eq_top t (by simpa using ht)
  · have := h.eq_bot t (by simp at ht; linarith)
    simpa using this

/-- A tamed path, constant in time. -/
theorem IsTamedPath.isTamedJoining {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsTamedPath Tα Tβ J) (T : ℝ) : IsTamedJoining Tα Tβ (fun _ => J) T :=
  ⟨fun _ => hJ, fun _ _ => rfl, fun _ _ => rfl, fun z =>
    (contDiffOn_coefficients hJ.1.2 z).comp contDiff_snd.contDiffOn fun _ ha => ha.2⟩

/-- The family read in the frame squares to minus one. -/
theorem IsTamedJoining.familyLead_familyLead (h : IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ)
    {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) (v : Fin d → ℂ) :
    familyLead r K q (familyLead r K q v) = -v :=
  lead_lead hr (h.tamed q.2).1 hq v

/-- The family read in the frame is smooth with bounded derivatives. -/
theorem IsTamedJoining.hasBoundedDeriv_lead (h : IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ) :
    HasBoundedDeriv (familyLead r K) HeegaardFloer.strip := by
  have hs : ContDiffOn ℝ ∞ (familyLead r K) HeegaardFloer.strip := by
    intro p hp
    set z := r.map p
    obtain ⟨hF, hev⟩ := contDiffWithinAt_frameInChart hr hp (mem_extChartAt_source z)
    obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 p hp) (mem_extChartAt_source z)
    have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart z q))
        HeegaardFloer.strip p :=
      (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse (r.frameInChart z p))
        |>.comp_contDiffWithinAt p hF
    have hg : ContDiffWithinAt ℝ ∞
        (fun q : ℝ × ℝ => (q.2, (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))))
        HeegaardFloer.strip p :=
      contDiffWithinAt_snd.prodMk (contDiffWithinAt_fst.prodMk
        (contMDiffWithinAt_iff_contDiffWithinAt.1
          (contMDiffAt_extChartAt.comp_contMDiffWithinAt p (contMDiffOn_map hr p hp))))
    have hC : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ =>
        coefficients (K q.2) z (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)))
          HeegaardFloer.strip p := by
      refine (h.contDiffOn z _ ⟨mem_univ _, hp.1, mem_extChartAt_target z⟩)
        |>.comp_of_preimage_mem_nhdsWithin p hg ?_
      filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
      exact ⟨mem_univ _, hqs.1, (extChartAt 𝓘(ℝ, Fin d → ℂ) z).map_source hq⟩
    refine ((hi.clm_comp hC).clm_comp hF).congr_of_eventuallyEq ?_ (lead_eq_chart hr hp
      (mem_extChartAt_source z))
    filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs using lead_eq_chart hr hqs hq
  have hend : ∀ σ : ℤˣ, HasBoundedDeriv (familyLead r K) (endRegion σ T) := fun σ =>
    (hasBoundedDeriv_of_uniform ((hasUniformDerivBounds_coefficients hr
      (h.tamed (((σ : ℤ) : ℝ) * T)).1).1.mono inter_subset_left (uniqueDiffOn_endRegion σ T)
        uniqueDiffOn_strip)).congr fun p hp =>
      congrArg (fun J => lead r J p) (h.eq_end σ (le_of_lt hp.2))
  exact hasBoundedDeriv_of_ends hs (hend 1) (hend (-1))

/-- **In a gauge the family is a tamed field**, with the limits of its first and last paths. -/
theorem IsTamedJoining.isTamedField (h : IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ) {k : ℤ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG : IsGauge F r x y k G) :
    IsTamedField (F.angle x) (shiftEnd k (F.angle y))
      (fun q => Ring.inverse (G q) * familyLead r K q * G q)
      (endLead (K (-T)) x ((F.frameβ x).restrictScalars ℝ) (F.angle x))
      (endLead (K T) y ((F.frameβ y).restrictScalars ℝ) (shiftEnd k (F.angle y))) := by
  have hb := (h.tamed (-T)).isTamedField hr hG
  have ht := (h.tamed T).isTamedField hr hG
  refine ⟨((contDiffOn_inverse hG.contDiffOn fun p hp => hG.isUnit hp).clm_comp
    (h.hasBoundedDeriv_lead hr).1).clm_comp hG.contDiffOn, hb.left.congr (T₀ := T) fun p _ hT => ?_,
    ht.right.congr (T₀ := T) fun p _ hT => ?_,
    fun p hp => ((h.tamed p.2).isTamedField hr hG).tamed p hp, hb.tamed_left, ht.tamed_right⟩
  · simp only [familyLead, pathInGauge, h.eq_end (-1) hT, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  · simp only [familyLead, pathInGauge, h.eq_end 1 hT, Units.val_one, Int.cast_one, one_mul]

section Complex

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **Scaling keeps tamed joinings.** -/
theorem IsTamedJoining.scaled (h : IsTamedJoining Tα Tβ K T) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsTamedJoining Tα Tβ (fun t => Scaling.scaledPath (fun _ _ => c) (K t)) T := by
  refine ⟨fun t => (h.tamed t).scaled hc,
    fun t ht => congrArg (Scaling.scaledPath fun _ _ => c) (h.eq_bot t ht),
    fun t ht => congrArg (Scaling.scaledPath fun _ _ => c) (h.eq_top t ht), fun z a ha => ?_⟩
  have hu : ∀ b ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target),
      IsUnit (GLUB.flatPath (K b.1) b.2.1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm b.2.2) +
          Scaling.mulI (Fin d → ℂ)) ∧
        IsUnit (1 + c • Scaling.deviation
          (GLUB.flatPath (K b.1) b.2.1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm b.2.2))) := by
    intro b hb
    obtain ⟨β, hβ, -⟩ := (h.tamed b.1).exists_form ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm b.2.2)
    exact (hβ b.2.1 hb.2.1).isUnit hc
  have hval := fun (b : ℝ × (ℝ × (Fin d → ℂ))) (hb : b ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)) =>
    Scaling.coefficients_scaledPath (J := K b.1) (ρ := fun _ _ => c) z (s := b.2.1) hb.2.2
      (hu b hb).1 (hu b hb).2
  refine (ContDiffAt.comp_contDiffWithinAt
    (g := fun w : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Scaling.scaleToI w.1 w.2)
    (f := fun b : ℝ × (ℝ × (Fin d → ℂ)) => (c, coefficients (K b.1) z b.2)) a
    (Scaling.contDiffAt_scaleToI (hval a ha).1 (hval a ha).2.1)
    (contDiffWithinAt_const.prodMk (h.contDiffOn z a ha))).congr
    (fun b hb => (hval b hb).2.2) (hval a ha).2.2

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Scaled by one the family is the family. -/
theorem IsTamedJoining.familyLead_scaled_one (h : IsTamedJoining Tα Tβ K T) (r : StripRep d X)
    {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) :
    familyLead r (fun t => Scaling.scaledPath (fun _ _ => (1 : ℝ)) (K t)) q = familyLead r K q := by
  obtain ⟨β, hβ, -⟩ := (h.tamed q.2).exists_form (r.map q)
  have hs := hβ q.1 hq.1
  simp only [familyLead, lead]
  rw [show GLUB.flatPath (Scaling.scaledPath (fun _ _ => (1 : ℝ)) (K q.2)) q.1 (r.map q) =
    GLUB.flatPath (K q.2) q.1 (r.map q) from
      Scaling.scaleToI_one hs.sq (hs.isUnit (right_mem_Icc.2 zero_le_one)).1]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The operator of a tamed joining is Fredholm.** -/
theorem IsTamedJoining.isFredholm (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally)
    (h : IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ) :
    (TR.linOperator (familyLead r K) r.potential : TR.StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p stripVolume).IsFredholm := by
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  exact isFredholm_of_gauge hp hp' hr hG (h.hasBoundedDeriv_lead hr).uniform
    (hasUniformDerivBounds_coefficients hr (h.tamed T).1).2 (h.isTamedField hr hG)

/-- **The operator of a tamed joining is realised.** -/
theorem IsTamedJoining.realises (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally)
    (h : IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ) :
    (stripRealisation (d := d) hp hp').Realises (fieldOperator (familyLead r K) r.potential)
      (TR.linOperator (familyLead r K) r.potential) := by
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  obtain ⟨c, hc⟩ := exists_edge_bound_of_gauge hr hG (h.isTamedField hr hG)
  exact realises_fieldOperator hp hp' (h.hasBoundedDeriv_lead hr).uniform
    (hasUniformDerivBounds_coefficients hr (h.tamed T).1).2
    (fun q hq v => familyLead_familyLead h hr hq v) hc (h.isFredholm hp hp' hF hr)

/-- **Framings exist.** -/
theorem IsTamedJoining.exists_framing (hF : F.ExtendsLocally) (h : IsTamedJoining Tα Tβ K T)
    (hr : r.IsOver φ) :
    ∃ b : StripBorder d,
      b.IsFraming (fieldOperator (familyLead r K) r.potential) (stripSections d) (stripTargets d)
        (stripForms d) :=
  (realisation d).exists_framing (h.realises two_lt_four four_ne_top hF hr)
    (h.isFredholm two_lt_four four_ne_top hF hr)

variable {P : Type*} [TopologicalSpace P] {S : Set P} {c g : P → ℝ} {r : ℝ → StripRep d X}

/-- Along a continuous family of representatives the scaled family read in the frames varies
continuously, uniformly on the strip. -/
theorem IsTamedJoining.isSupContinuous_scaled (h : IsTamedJoining Tα Tβ K T) (hS : IsCompact S)
    (hcs : ContinuousOn c S) (hcm : MapsTo c S (Icc 0 1)) (hg : ContinuousOn g S)
    (hgm : MapsTo g S (Icc 0 1)) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
    (hc : StripRep.IsContinuousFamily r x y) :
    IsSupContinuous (fun τ => familyLead (r (g τ))
      fun t => Scaling.scaledPath (fun _ _ => c τ) (K t)) S := by
  refine isSupContinuous_of_uniform_ends ?_ fun σ ε hε => ?_
  · have hJ : ∀ z, ContinuousOn (fun a : (P × ℝ) × (ℝ × (Fin d → ℂ)) =>
        coefficients (Scaling.scaledPath (fun _ _ => c a.1.1) (K a.1.2)) z a.2)
          ((S ×ˢ univ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)) := fun z =>
      continuousOn_coefficients_scaled_of_coefficients (P := P × ℝ) (K := S ×ˢ univ)
        (J := fun a => K a.2) (c := fun a => c a.1) (z := z)
        ((h.contDiffOn z).continuousOn.comp
          (f := fun a : (P × ℝ) × (ℝ × (Fin d → ℂ)) => (a.1.2, a.2))
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
          fun a ha => ⟨mem_univ _, ha.2⟩)
        (fun a _ => h.tamed a.2) (hcs.comp (f := Prod.fst) continuous_fst.continuousOn
          fun _ ha => ha.1)
        fun _ ha => hcm ha.1
    have hl := continuousOn_lead_family (P := P × ℝ) (K := S ×ˢ univ) (r := r) (x := x) (y := y)
      (J := fun a : P × ℝ => Scaling.scaledPath (fun _ _ => c a.1) (K a.2))
      (g := fun a : P × ℝ => g a.1)
      (hg.comp (f := Prod.fst) continuous_fst.continuousOn fun _ ha => ha.1) (fun _ ha => hgm ha.1)
      hr hc hJ
    exact hl.comp (f := fun a : P × (ℝ × ℝ) => ((a.1, a.2.2), a.2))
      ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
        continuous_snd).continuousOn fun a ha => ⟨⟨ha.1, mem_univ _⟩, ha.2⟩
  · obtain ⟨R, hR⟩ := exists_uniform_end_lead (J := fun τ =>
        Scaling.scaledPath (fun _ _ => c τ) (K (((σ : ℤ) : ℝ) * T))) hg hgm hr hc
      (fun z => continuousOn_coefficients_scaled continuousOn_const (fun _ _ => h.tamed _) hcs hcm
        z)
      hS σ hε
    refine ⟨max R T, fun τ hτ s hs t t' ht ht' => ?_⟩
    simp only [familyLead, h.eq_end σ ((le_max_right _ _).trans ht),
      h.eq_end σ ((le_max_right _ _).trans ht')]
    exact hR τ hτ s hs t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')

/-- **The scaled family** gives a norm continuous family of realised Fredholm operators. -/
theorem IsTamedJoining.realises_scaled_family (hF : F.ExtendsLocally)
    (h : IsTamedJoining Tα Tβ K T) (hS : IsCompact S)
    (hcs : ContinuousOn c S) (hcm : MapsTo c S (Icc 0 1)) (hg : ContinuousOn g S)
    (hgm : MapsTo g S (Icc 0 1)) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
    (hc : StripRep.IsContinuousFamily r x y) :
    (∀ τ ∈ S, (realisation d).Realises
        (fieldOperator (familyLead (r (g τ)) fun t => Scaling.scaledPath (fun _ _ => c τ) (K t))
          (r (g τ)).potential)
        (TR.linOperator (familyLead (r (g τ)) fun t => Scaling.scaledPath (fun _ _ => c τ) (K t))
          (r (g τ)).potential) ∧
      (TR.linOperator (familyLead (r (g τ)) fun t => Scaling.scaledPath (fun _ _ => c τ) (K t))
        (r (g τ)).potential : StripW d →L[ℝ] StripE d).IsFredholm) ∧
    ContinuousOn (fun τ => (TR.linOperator
      (familyLead (r (g τ)) fun t => Scaling.scaledPath (fun _ _ => c τ) (K t))
        (r (g τ)).potential : StripW d →L[ℝ] StripE d)) S := by
  have hτ' := fun τ (hτ : τ ∈ S) => h.scaled (hcm hτ)
  refine ⟨fun τ hτ => ⟨(hτ' τ hτ).realises two_lt_four four_ne_top hF (hr _ (hgm hτ)),
    (hτ' τ hτ).isFredholm two_lt_four four_ne_top hF (hr _ (hgm hτ))⟩, ?_⟩
  have hA := fun τ (hτ : τ ∈ S) => ((hτ' τ hτ).hasBoundedDeriv_lead (hr _ (hgm hτ))).uniform
  have hB := fun τ (hτ : τ ∈ S) =>
    (hasUniformDerivBounds_coefficients (hr _ (hgm hτ)) (h.tamed T).1).2
  refine continuousOn_linOperator_of_isSupContinuous (fun τ hτ => ((hA τ hτ).1 ()).continuousOn)
    (fun τ hτ => ((hB τ hτ).1 ()).continuousOn) (fun τ hτ => ?_)
    (h.isSupContinuous_scaled hS hcs hcm hg hgm hr hc) (isSupContinuous_potential hg hgm hc)
  obtain ⟨C, -, hC⟩ := (hA τ hτ).exists_norm_le
  obtain ⟨C', -, hC'⟩ := (hB τ hτ).exists_norm_le
  exact ⟨max C C', fun q hq => ⟨(hC () q hq).trans (le_max_left _ _),
    (hC' () q hq).trans (le_max_right _ _)⟩⟩

end Complex

end FloerAnalysis.Orientation

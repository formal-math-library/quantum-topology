/-
The orientation of a glued representative.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GlueBase
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FieldGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticRep

/-!
# The law of gluing

For a system of signs of the normal forms the transported signs multiply under gluing: on the
parts of a common subdivision of the scaling of the two pieces glued borders frame the scaled
glued operator, at the nodes their relative signs multiply, and at the complex structure the
system multiplies.

## Main results

* `FloerAnalysis.Orientation.lead_glue`: the leading coefficient of a glued representative.
* `FloerAnalysis.Orientation.exists_orientationSign_glue`: the law of gluing.
-/

open scoped Manifold ContDiff
open Set Filter HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

section Dimension

/-- In dimension zero a framing has as many equations as unknowns. -/
theorem IsFraming.even_of_dim_zero (hd : d = 0) {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (hD : IsLinearMap ℝ fun u : sectionSubmodule d => D u) {b : StripBorder d}
    (hb : b.IsFraming D (stripSections d) (stripTargets d) (stripForms d)) : Even (b.m + b.n) := by
  subst hd
  let e : StripBorder 0 := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have he : e.IsFraming D (stripSections 0) (stripTargets 0) (stripForms 0) :=
    ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => Subsingleton.elim (α := Fin 0 → ℝ) _ _,
      fun _ _ _ => Subsingleton.elim (α := Fin 0 → ℝ) _ _, fun f _ y =>
        ⟨(0, Fin.elim0), ⟨(sectionSubmodule 0).zero_mem, Subsingleton.elim _ _⟩, fun _ _ =>
          Subsingleton.elim _ _⟩⟩
  have h := Border.IsFraming.index_eq (U0 := sectionSubmodule 0) (T0 := targetSubmodule 0) hD hb he
  exact ⟨b.m, by simp only [e, Border.n, Border.m] at h ⊢; omega⟩

/-- The sign of reordering is the parity of the unknowns of the first times the index of the
second, also in dimension zero when the latter index is even. -/
theorem gluingSign_eq_pow {b b' : StripBorder d} (h : d = 0 → Even (b'.m + b'.n)) (z : ℤ) :
    StripRep.gluingSign b b' z = (-1) ^ (b.m * (b'.m + b'.n)) * z := by
  simp only [StripRep.gluingSign]
  split
  · next hd => rw [((h hd).mul_left _).neg_one_pow, one_mul]
  · rfl

end Dimension

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The leading coefficient of a glued representative is the glued one. -/
theorem lead_glue (r r' : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (T : ℝ) :
    lead (r.glue r' T) J = glueField (lead r J) (lead r' J) T := by
  funext p
  simp only [lead, glueField, StripRep.glue, StripRep.map, StripRep.frame, StripRep.coframe]
  split <;> rfl

/-- The operator of a glued representative is the one of the glued coefficients. -/
theorem operator_glue (r r' : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (T : ℝ) :
    (r.glue r' T).operator J = fieldOperator (glueField (lead r J) (lead r' J) T)
      (glueField r.potential r'.potential T) := by
  rw [operator_eq_fieldOperator, lead_glue]
  rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X}
  {φ : WhitneyClass Tα Tβ x y} {φ' : WhitneyClass Tα Tβ y z} {r r' : StripRep d X} {R : ℝ}

/-- **Where static representatives meet with one frame they have all values in common.** -/
theorem eq_at_seam (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {t t' : ℝ} (ht : |R| ≤ t) (ht' : t' ≤ -|R|) :
    r.map (s, t) = r'.map (s, t') ∧ r.frame (s, t) = r'.frame (s, t') ∧
      r.coframe (s, t) = r'.coframe (s, t') ∧ r.potential (s, t) = r'.potential (s, t') := by
  obtain ⟨R₀, l, hR, -, hm, hf, hp⟩ := exists_rep_end hr hr.2.2.2.2.2.2
  obtain ⟨R₀', l', hR', -, hm', hf', hp'⟩ := exists_rep_end hr' hr'.2.2.2.2.2.1
  have hR0 := abs_nonneg R
  have late : ∀ u u' : ℝ, |R| ≤ ((1 : ℤˣ) : ℤ) * u → |R| ≤ ((1 : ℤˣ) : ℤ) * u' → ∀ s,
      r.map (s, u) = r.map (s, u') ∧ r.frame (s, u) = r.frame (s, u') ∧
        r.potential (s, u) = r.potential (s, u') := by
    intro u u' hu hu' s
    simp only [Units.val_one, Int.cast_one, one_mul] at hu hu'
    exact hst s u u' (mul_nonneg (hR0.trans hu) (hR0.trans hu'))
      ((le_abs_self R).trans (hu.trans (le_abs_self u)))
      ((le_abs_self R).trans (hu'.trans (le_abs_self u')))
  have early : ∀ u u' : ℝ, |R| ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * u → |R| ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * u' →
      ∀ s, r'.map (s, u) = r'.map (s, u') ∧ r'.frame (s, u) = r'.frame (s, u') ∧
        r'.potential (s, u) = r'.potential (s, u') := by
    intro u u' hu hu' s
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hu hu'
    exact hst' s u u' (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      ((le_abs_self R).trans (hu.trans (neg_le_abs u)))
      ((le_abs_self R).trans (hu'.trans (neg_le_abs u')))
  -- the values beyond `R` are the limits
  have atY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, |R| ≤ u → r.map (s, u) = y ∧ r.frameInChart y (s, u) = l s
      ∧ r.potential (s, u) = Ring.inverse (l s) * derivWithin l (Icc 0 1) s := by
    intro s hs u hu
    have hu1 : |R| ≤ (((1 : ℤˣ) : ℤ) : ℝ) * u := by simpa using hu
    refine ⟨?_, hf.eq_of_static hs (fun a a' ha ha' => ?_) hu1,
      hp.eq_of_static hs (fun a a' ha ha' => (late a a' ha ha' s).2.2) hu1⟩
    · have hm1 : |R| ≤ (((1 : ℤˣ) : ℤ) : ℝ) * max |R| R₀ := by simp
      refine (extChartAt 𝓘(ℝ, Fin d → ℂ) y).injOn ?_ (mem_extChartAt_source y)
        (hm.eq_of_static hs (fun a a' ha ha' => by rw [(late a a' ha ha' s).1]) hu1)
      rw [(late u _ hu1 hm1 s).1]
      exact hR _ ⟨hs, mem_univ _⟩ (by simp)
    · rw [frameInChart_eq, frameInChart_eq, (late a a' ha ha' s).1, (late a a' ha ha' s).2.1]
  have atY' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, u ≤ -|R| → r'.map (s, u) = y ∧
      r'.frameInChart y (s, u) = l' s ∧
        r'.potential (s, u) = Ring.inverse (l' s) * derivWithin l' (Icc 0 1) s := by
    intro s hs u hu
    have hu1 : |R| ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * u := by simp; linarith
    refine ⟨?_, hf'.eq_of_static hs (fun a a' ha ha' => ?_) hu1,
      hp'.eq_of_static hs (fun a a' ha ha' => (early a a' ha ha' s).2.2) hu1⟩
    · have hm1 : |R| ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * -max |R| R₀' := by simp
      refine (extChartAt 𝓘(ℝ, Fin d → ℂ) y).injOn ?_ (mem_extChartAt_source y)
        (hm'.eq_of_static hs (fun a a' ha ha' => by rw [(early a a' ha ha' s).1]) hu1)
      rw [(early u _ hu1 hm1 s).1]
      exact hR' _ ⟨hs, mem_univ _⟩ (by simp)
    · rw [frameInChart_eq, frameInChart_eq, (early a a' ha ha' s).1, (early a a' ha ha' s).2.1]
  have hframe : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u u', |R| ≤ u → u' ≤ -|R| →
      r.frame (s, u) = r'.frame (s, u') := fun s hs u u' hu hu' => by
    rw [(late u |R| (by simpa using hu) (by simp) s).2.1, hseam s hs,
      (early u' (-|R|) (by simp; linarith) (by simp) s).2.1]
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, l s = l' s := fun s hs => by
    rw [← (atY s hs |R| le_rfl).2.1, ← (atY' s hs (-|R|) le_rfl).2.1, frameInChart_eq,
      frameInChart_eq, (atY s hs |R| le_rfl).1, (atY' s hs (-|R|) le_rfl).1,
      hframe s hs _ _ le_rfl le_rfl]
  refine ⟨(atY s hs t ht).1.trans (atY' s hs t' ht').1.symm, hframe s hs t t' ht ht', ?_, ?_⟩
  · refine left_inv_eq_right_inv (a := r.frame (s, t)) (hr.2.1 _ ⟨hs, mem_univ _⟩).2 ?_
    rw [hframe s hs t t' ht ht']
    exact (hr'.2.1 _ ⟨hs, mem_univ _⟩).1
  · rw [(atY s hs t ht).2.2, (atY' s hs t' ht').2.2, hl s hs,
      derivWithin_congr hl (hl s hs)]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- The coefficient fields of a tamed path are Fredholm. -/
theorem IsTamedPath.isFredholmField (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (hr : r.IsOver φ) :
    IsFredholmField 4 two_lt_four four_ne_top (lead r J) r.potential := by
  obtain ⟨hA, hB⟩ := hasUniformDerivBounds_coefficients hr hJ.1
  obtain ⟨C, -, hC⟩ := hA.exists_norm_le
  obtain ⟨C', -, hC'⟩ := hB.exists_norm_le
  exact ⟨(hA.1 ()).continuousOn, (hB.1 ()).continuousOn,
    ⟨max C C', fun p hp => ⟨(hC () p hp).trans (le_max_left _ _),
      (hC' () p hp).trans (le_max_right _ _)⟩⟩,
    operator_eq_fieldOperator r J ▸ hJ.realises two_lt_four four_ne_top hF hr,
    hJ.isFredholm two_lt_four four_ne_top hF hr⟩

/-- **The law of gluing.** -/
theorem exists_orientationSign_glue [T2Space X] (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (hsys : IsSignSystem sgn) (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|)) {b b' : StripBorder d}
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ ψ : WhitneyClass Tα Tβ x z, (r.glue r' T).IsOver ψ →
      orientationSign sgn F x z J (r.glue r' T) (gluedBorder b b' T) =
        StripRep.gluingSign b b'
          (orientationSign sgn F x y J r b * orientationSign sgn F y z J r' b') := by
  have hsgn : IsModelSigns sgn := hsys.isModelSign
  obtain ⟨k, k', G, G', f, f', hG, hG', hf, hf', Tb, hbase⟩ :=
    exists_gaugeSign_glue hJ.complex hF hsys hr hr' hst hst' hseam
  set S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun t =>
    Scaling.scaledPath (fun _ _ => t) J with hS
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaling hJ hF hr f b
  obtain ⟨σ', hσ'⟩ := exists_transportSign_scaling hJ hF hr' f' b'
  have hadm : ∀ {u v : X} {χ : WhitneyClass Tα Tβ u v} {q : StripRep d X}, q.IsOver χ →
      ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholmField 4 two_lt_four four_ne_top (lead q (S τ)) q.potential :=
    fun hq τ hτ => (hJ.scaled hτ).isFredholmField hF hq
  have hsup : ∀ {u v : X} {χ : WhitneyClass Tα Tβ u v} {q : StripRep d X}, q.IsOver χ →
      IsSupContinuous (fun τ => lead q (S τ)) (Icc 0 1) ∧
        IsSupContinuous (fun _ : ℝ => q.potential) (Icc 0 1) := fun {_ _ _ q} hq =>
    ⟨isSupContinuous_lead (r := fun _ => q) (g := fun _ : ℝ => (0 : ℝ)) continuousOn_const
      (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hq) (isContinuousFamily_const hq)
      (fun w => continuousOn_coefficients_scaled (J := fun _ : ℝ => J) (c := fun t => t)
        continuousOn_const (fun _ _ => hJ) continuousOn_id (mapsTo_id _) w) isCompact_Icc,
      fun τ₀ _ ε hε => Eventually.of_forall fun τ p _ => by simpa using hε.le⟩
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  have hover : ∀ T, |R| < T → (r.glue r' T).IsOver (juxtapose φ φ') := fun T hT =>
    isOver_glue_juxtapose hxI hyI (mem_inter_of_isOver hr').2 hr hr' hst hst' hT fun s hs =>
      ⟨hseam s hs, (eq_at_seam hr hr' hst hst' hseam hs le_rfl le_rfl).2.2.2⟩
  have h0 : ∀ q : StripRep d X, q.operator (S 0) = q.operator (complexPath d X) :=
    fun q => scalingOperator_zero q J
  have h1 : ∀ q : StripRep d X, q.operator (S 1) = q.operator J := hJ.scalingOperator_one
  have hlead : ∀ T τ, lead (r.glue r' T) (S τ) = glueField (lead r (S τ)) (lead r' (S τ)) T :=
    fun T τ => lead_glue r r' (S τ) T
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (exists_transportSign_gluedBorder (R := R)
    (A := fun τ => lead r (S τ)) (B := fun _ => r.potential) (A' := fun τ => lead r' (S τ))
    (B' := fun _ => r'.potential) (hadm hr) (hadm hr') (hsup hr).1 (hsup hr).2 (hsup hr').1
    (hsup hr').2
    (fun τ _ => ⟨fun s hs t t' ht ht' => by
        obtain ⟨e1, e2, e3, -⟩ := eq_at_seam hr hr' hst hst' hseam hs ht ht'
        simp only [lead, e1, e2, e3],
      fun s hs t t' ht ht' => (eq_at_seam hr hr' hst hst' hseam hs ht ht').2.2.2⟩)
    (fun T hT τ hτ => by
      have h := hadm (hover T hT) τ hτ
      rwa [hlead] at h)
    (f := f) (b := b) (f' := f') (b' := b')
    (by rw [← operator_eq_fieldOperator, h0]; exact hf)
    (by rw [← operator_eq_fieldOperator, h1]; exact hb)
    (by rw [← operator_eq_fieldOperator, h0]; exact hf')
    (by rw [← operator_eq_fieldOperator, h1]; exact hb')
    (transportSign_congr (fun τ _ u _ => by rw [← operator_eq_fieldOperator]) hσ)
    (transportSign_congr (fun τ _ u _ => by rw [← operator_eq_fieldOperator]) hσ'))
  refine ⟨max T₀ Tb, fun T hT ψ hψ => ?_⟩
  obtain ⟨hσg, hfg, -⟩ := hT₀ T ((le_max_left _ _).trans hT)
  obtain ⟨K, hK, hKv⟩ := hbase T ((le_max_right _ _).trans hT)
  have hfg' : (gluedBorder f f' T).IsFraming ((r.glue r' T).operator (complexPath d X))
      (stripSections d) (stripTargets d) (stripForms d) := by
    rw [← h0, operator_glue]
    exact hfg
  rw [orientationSign_eq hJ hF hψ hsgn hK hfg' (transportSign_congr (fun τ _ u _ => by
      show _ = (r.glue r' T).operator (S τ) u
      rw [operator_glue]) hσg),
    orientationSign_eq hJ hF hr hsgn hG hf hσ, orientationSign_eq hJ hF hr' hsgn hG' hf' hσ', hKv,
    pow_add]
  have hlin := (hJ.realises two_lt_four four_ne_top hF hr').isLinearMap
  rw [gluingSign_eq_pow (fun hd => IsFraming.even_of_dim_zero hd hlin hb')]
  rcases neg_one_pow_eq_or ℤ (f.m * (f'.m + f'.n)) with h | h <;> rw [h] <;> ring

end FloerAnalysis.Orientation

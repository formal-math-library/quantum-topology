/-
The orientation of glued tamed joinings.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilySign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Glue
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ReframePotential

/-!
# Gluing tamed joinings

When a joining ends in the path in which a second one starts, the two glue, moved far apart, to a
joining.  Along static representatives with one frame at the seam the orientations multiply, with
the sign of reordering: scaling carries the glued operators to those of the complex structure,
where the system of orientations multiplies.

## Main definitions

* `FloerAnalysis.Orientation.glueJoining`: the glued family.

## Main results

* `FloerAnalysis.Orientation.IsTamedJoining.glue`: it is a tamed joining.
* `FloerAnalysis.Orientation.exists_familySign_glue`: the law of gluing.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The family `K` moved back by `L` up to the time zero, followed by `K'` moved on by `L`. -/
def glueJoining (K K' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (L t : ℝ) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
  if t ≤ 0 then K (t + L) else K' (t - L)

/-- The glued family read in a glued representative is the glued field. -/
theorem familyLead_glueJoining (r r' : StripRep d X)
    (K K' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (L : ℝ) :
    familyLead (r.glue r' L) (glueJoining K K' L) =
      glueField (familyLead r K) (familyLead r' K') L := by
  funext p
  simp only [familyLead, lead, glueJoining, glueField, StripRep.glue, StripRep.map,
    StripRep.frame, StripRep.coframe]
  split <;> rfl

/-- Scaling commutes with gluing. -/
theorem scaled_glueJoining (K K' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (c L : ℝ) :
    (fun t => Scaling.scaledPath (fun _ _ => c) (glueJoining K K' L t)) =
      glueJoining (fun t => Scaling.scaledPath (fun _ _ => c) (K t))
        (fun t => Scaling.scaledPath (fun _ _ => c) (K' t)) L := by
  funext t
  exact apply_ite (Scaling.scaledPath fun _ _ => c) _ _ _

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {K K' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T T' L : ℝ}

/-- **Two joinings glue** when the first ends in the path in which the second starts. -/
theorem IsTamedJoining.glue (h : IsTamedJoining Tα Tβ K T) (h' : IsTamedJoining Tα Tβ K' T')
    (hKK : K T = K' (-T')) (hL : |T| + |T'| < L) :
    IsTamedJoining Tα Tβ (glueJoining K K' L) (L + (|T| + |T'|)) := by
  have h1 := le_abs_self T
  have h2 := le_abs_self T'
  have h3 := abs_nonneg T
  have h4 := abs_nonneg T'
  have hbot : ∀ t, t < L - T' → glueJoining K K' L t = K (t + L) := fun t ht => by
    simp only [glueJoining]
    split
    · rfl
    · rw [h'.eq_bot (t - L) (by linarith), h.eq_top (t + L) (by linarith), hKK]
  have htop : ∀ t, T - L < t → glueJoining K K' L t = K' (t - L) := fun t ht => by
    simp only [glueJoining]
    split
    · rw [h'.eq_bot (t - L) (by linarith), h.eq_top (t + L) (by linarith), hKK]
    · rfl
  refine ⟨fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun z a ha => ?_⟩
  · simp only [glueJoining]
    split
    exacts [h.tamed _, h'.tamed _]
  · rw [hbot t (by linarith), hbot _ (by linarith), h.eq_bot (t + L) (by linarith),
      h.eq_bot (-(L + (|T| + |T'|)) + L) (by linarith)]
  · rw [htop t (by linarith), htop _ (by linarith), h'.eq_top (t - L) (by linarith),
      h'.eq_top (L + (|T| + |T'|) - L) (by linarith)]
  · rcases lt_or_ge a.1 (L - T') with hlt | hge
    · refine ((h.shift (-L)).contDiffOn z a ha).congr_of_eventuallyEq ?_
        (by simp only [hbot _ hlt, sub_neg_eq_add])
      filter_upwards [nhdsWithin_le_nhds
        (continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt))] with b hb
      simp only [hbot _ (show b.1 < L - T' from hb), sub_neg_eq_add]
    · have hgt : T - L < a.1 := by linarith
      refine ((h'.shift L).contDiffOn z a ha).congr_of_eventuallyEq ?_
        (by simp only [htop _ hgt])
      filter_upwards [nhdsWithin_le_nhds
        (continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt))] with b hb
      simp only [htop _ (show T - L < b.1 from hb)]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ}

/-- The coefficient fields of a tamed joining are Fredholm. -/
theorem IsTamedJoining.isFredholmField {x y : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}
    (hK : IsTamedJoining Tα Tβ K T) (hF : F.ExtendsLocally) (hr : r.IsOver φ) :
    IsFredholmField 4 two_lt_four four_ne_top (familyLead r K) r.potential := by
  have hA := (hK.hasBoundedDeriv_lead hr).uniform
  have hB := (hasUniformDerivBounds_coefficients hr (hK.tamed T).1).2
  obtain ⟨C, -, hC⟩ := hA.exists_norm_le
  obtain ⟨C', -, hC'⟩ := hB.exists_norm_le
  exact ⟨(hA.1 ()).continuousOn, (hB.1 ()).continuousOn,
    ⟨max C C', fun p hp => ⟨(hC () p hp).trans (le_max_left _ _),
      (hC' () p hp).trans (le_max_right _ _)⟩⟩,
    hK.realises two_lt_four four_ne_top hF hr, hK.isFredholm two_lt_four four_ne_top hF hr⟩

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {x y z : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {φ' : WhitneyClass Tα Tβ (y : X) z}
  {r r' : StripRep d X} {R : ℝ} {b b' : StripBorder d}

/-- **The law of gluing for joinings.** -/
theorem exists_familySign_glue [T2Space X] (hI : complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hK : IsTamedJoining Tα Tβ K T) (hK' : IsTamedJoining Tα Tβ K' T') (hKK : K T = K' (-T'))
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|))
    (hb : b.IsFraming (fieldOperator (familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (fieldOperator (familyLead r' K') r'.potential) (stripSections d)
      (stripTargets d) (stripForms d)) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ ψ : WhitneyClass Tα Tβ (x : X) z, (r.glue r' L).IsOver ψ →
      familySign o ψ (r.glue r' L) (glueJoining K K' L) (gluedBorder b b' L) =
        StripRep.gluingSign b b' (familySign o φ r K b * familySign o φ' r' K' b') := by
  set R₀ := |R| + |T| + |T'| with hR₀
  have hR0 : |R₀| = R₀ := abs_of_nonneg (by positivity)
  have hI' := (hK.tamed 0).complex
  obtain ⟨f, hf⟩ := hI'.exists_framing hF hr
  obtain ⟨f', hf'⟩ := hI'.exists_framing hF hr'
  obtain ⟨σ, hσ⟩ := hK.exists_transportSign_familyScaling hF hr f b
  obtain ⟨σ', hσ'⟩ := hK'.exists_transportSign_familyScaling hF hr' f' b'
  let A : StripRep d X → (ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) → ℝ → ℝ × ℝ →
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun q J c => familyLead q fun t => Scaling.scaledPath (fun _ _ => c) (J t)
  have hsup : ∀ {u v : X} {χ : WhitneyClass Tα Tβ u v} {q : StripRep d X}
      {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {S : ℝ}, q.IsOver χ →
      IsTamedJoining Tα Tβ J S → IsSupContinuous (A q J) (Icc 0 1) ∧
        IsSupContinuous (fun _ : ℝ => q.potential) (Icc 0 1) := fun {_ _ _ q _ _} hq hJ =>
    ⟨hJ.isSupContinuous_scaled (r := fun _ => q) (c := fun c => c) (g := fun _ : ℝ => (0 : ℝ))
      isCompact_Icc continuousOn_id (mapsTo_id _) continuousOn_const
      (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hq) (isContinuousFamily_const hq),
      fun τ₀ _ ε hε => Eventually.of_forall fun τ p _ => by simpa using hε.le⟩
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  have hover : ∀ L, |R| < L → (r.glue r' L).IsOver (juxtapose φ φ') := fun L hL =>
    isOver_glue_juxtapose hxI hyI (mem_inter_of_isOver hr').2 hr hr' hst hst' hL fun s hs =>
      ⟨hseam s hs, (eq_at_seam hr hr' hst hst' hseam hs le_rfl le_rfl).2.2.2⟩
  have hglue : ∀ L c, A (r.glue r' L) (glueJoining K K' L) c =
      glueField (A r K c) (A r' K' c) L := fun L c =>
    (congrArg (familyLead (r.glue r' L)) (scaled_glueJoining K K' c L)).trans
      (familyLead_glueJoining r r' _ _ L)
  have hmatch : ∀ c : ℝ, IsMatched R₀ (A r K c) (A r' K' c) ∧
      IsMatched R₀ r.potential r'.potential := fun c => by
    have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ, |R₀| ≤ t → t' ≤ -|R₀| →
        A r K c (s, t) = A r' K' c (s, t') ∧ r.potential (s, t) = r'.potential (s, t') := by
      intro s hs t t' ht ht'
      rw [hR0, hR₀] at ht ht'
      have h3 := abs_nonneg T
      have h4 := abs_nonneg T'
      have h5 := abs_nonneg R
      obtain ⟨e1, e2, e3, e4⟩ := eq_at_seam hr hr' hst hst' hseam hs
        (show |R| ≤ t by linarith) (show t' ≤ -|R| by linarith)
      refine ⟨?_, e4⟩
      simp only [A, familyLead, lead, e1, e2, e3,
        hK.eq_top t (by linarith [le_abs_self T]),
        hK'.eq_bot t' (by linarith [le_abs_self T']), hKK]
    exact ⟨fun s hs t t' ht ht' => (key s hs t t' ht ht').1,
      fun s hs t t' ht ht' => (key s hs t t' ht ht').2⟩
  have hlarge : ∀ L, |R₀| < L → |R| < L ∧ |T| + |T'| < L := fun L hL => by
    rw [hR0, hR₀] at hL
    constructor <;> linarith [abs_nonneg T, abs_nonneg T', abs_nonneg R]
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (exists_transportSign_gluedBorder (R := R₀)
    (A := A r K) (B := fun _ => r.potential) (A' := A r' K') (B' := fun _ => r'.potential)
    (fun c hc => (hK.scaled hc).isFredholmField hF hr)
    (fun c hc => (hK'.scaled hc).isFredholmField hF hr') (hsup hr hK).1 (hsup hr hK).2
    (hsup hr' hK').1 (hsup hr' hK').2 (fun c _ => hmatch c)
    (fun L hL c hc => by
      rw [← hglue]
      exact ((hK.glue hK' hKK (hlarge L hL).2).scaled hc).isFredholmField hF
        (hover L (hlarge L hL).1))
    (f := f) (b := b) (f' := f') (b' := b')
    (show f.IsFraming (familyScaling r K 0) _ _ _ by rw [familyScaling_zero]; exact hf)
    (show b.IsFraming (familyScaling r K 1) _ _ _ by rw [hK.familyScaling_one]; exact hb)
    (show f'.IsFraming (familyScaling r' K' 0) _ _ _ by rw [familyScaling_zero]; exact hf')
    (show b'.IsFraming (familyScaling r' K' 1) _ _ _ by rw [hK'.familyScaling_one]; exact hb')
    hσ hσ')
  obtain ⟨L₂, hL₂⟩ := o.sign_glue φ φ' (complexPath d X) r r' f f' R hI hr hr' hst hst' hseam hf
    hf'
  refine ⟨max (max L₁ L₂) (|R₀| + 1), fun L hL ψ hψ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨hσg, hfg, -⟩ := hL₁ L hL.1.1
  have hj := hK.glue hK' hKK (hlarge L (by linarith [hL.2])).2
  have hop : ∀ c, familyScaling (r.glue r' L) (glueJoining K K' L) c =
      fieldOperator (glueField (A r K c) (A r' K' c) L) (glueField r.potential r'.potential L) :=
    fun c => by
      show fieldOperator (A (r.glue r' L) (glueJoining K K' L) c) (r.glue r' L).potential = _
      rw [hglue]
      rfl
  rw [familySign_eq hI hF hj hψ (f := gluedBorder f f' L)
      (by rw [← familyScaling_zero _ (glueJoining K K' L), hop]; exact hfg)
      (transportSign_congr (fun c _ u _ => (congrFun (hop c) u).symm) hσg),
    show o.sign ψ (complexPath d X) (r.glue r' L) (gluedBorder f f' L) = _ from
      hL₂ L hL.1.2 ψ hψ,
    familySign_eq hI hF hK hr hf hσ, familySign_eq hI hF hK' hr' hf' hσ',
    gluingSign_eq_pow (fun hd => IsFraming.even_of_dim_zero hd
      ((hI'.realises two_lt_four four_ne_top hF hr').isLinearMap) hf'),
    gluingSign_eq_pow (fun hd => IsFraming.even_of_dim_zero hd
      ((hK'.realises two_lt_four four_ne_top hF hr').isLinearMap) hb'), pow_add]
  rcases neg_one_pow_eq_or ℤ (f.m * (f'.m + f'.n)) with h | h <;> rw [h] <;> ring

end FloerAnalysis.Orientation

/-
The space of unparametrised disks as the orbit space of the moduli space.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.FloerAnalysis.ModuliTopology
import Canon.Lemmas.FloerAnalysis.CPT.StripPath
import Canon.Lemmas.FloerAnalysis.GLUB.Neighbourhood
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace
import Canon.Lemmas.HeegaardFloer.BigonModuli

/-!
# The orbit space of a moduli space

The space of unparametrised disks is the quotient of the moduli space by the translations.  On
the strip a translation adds to `t`, the ends of a Whitney disk are limits uniform in `s`, the
orbit map is open, and for non-constant disks the quotient is Hausdorff.  It is second countable,
and it has a chart at an orbit as soon as an arc of disks meets all nearby orbits without
repeating one by a small translation.

## Main results

* `FloerAnalysis.GLUB.stripPointIn`: the point of the disk of a point of the strip.
* `FloerAnalysis.GLUB.hasLimits_apply_stripPointIn`: the limits of a Whitney disk.
* `FloerAnalysis.GLUB.exists_eq_shift_of_mk_eq`, `FloerAnalysis.GLUB.exists_mk_eq_shift`: orbits
  are the classes of translates.
* `FloerAnalysis.GLUB.isOpenQuotientMap_mk`, `FloerAnalysis.GLUB.t2Space_unparametrized`,
  `FloerAnalysis.GLUB.secondCountableTopology_unparametrized`.
* `FloerAnalysis.GLUB.exists_chart_of_arc`, `FloerAnalysis.GLUB.exists_chart_of_slice`: the
  charts.
-/

open Metric Set Filter Topology
open scoped Manifold ContDiff

open HeegaardFloer (IsWhitneyDisk WhitneyClass moduliSpace stripMap)

namespace FloerAnalysis.GLUB

/-- The point of the closed disk with the strip coordinates `(s, t)`. -/
noncomputable def stripPointIn (s : Icc (0 : ℝ) 1) (t : ℝ) : closedBall (0 : ℂ) 1 :=
  StripPath.stripPoint (t, s)

/-- The point depends continuously on its coordinates. -/
theorem continuous_stripPointIn :
    Continuous fun p : Icc (0 : ℝ) 1 × ℝ => stripPointIn p.1 p.2 :=
  StripPath.stripPoint.continuous.comp (continuous_snd.prodMk continuous_fst)

section Maps

variable {X : Type*} [TopologicalSpace X]

/-- The value at a point of the strip is the strip form. -/
theorem apply_stripPointIn (u : C(closedBall (0 : ℂ) 1, X)) (s : Icc (0 : ℝ) 1) (t : ℝ) :
    u (stripPointIn s t) = stripForm u ((s : ℝ), t) :=
  (StripDisc.diskExtension_apply (stripPointIn s t).2).symm

/-- A translation adds to the time. -/
theorem translate_stripPointIn (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) (s : Icc (0 : ℝ) 1)
    (t : ℝ) : translate τ u (stripPointIn s t) = u (stripPointIn s (t + τ)) := by
  refine congrArg u (Subtype.ext ?_)
  show HeegaardFloer.diskTranslationFun (-Real.tanh (Real.pi * τ / 2))
    (stripMap ((s : ℝ) + t * Complex.I)) = stripMap ((s : ℝ) + (t + τ : ℝ) * Complex.I)
  rw [← HeegaardFloer.stripMap_add_mul_I τ (by simp [s.2.1]) (by simp [s.2.2])]
  congr 1
  push_cast
  ring

/-- Two maps with one orbit differ by a translation. -/
theorem exists_translate_eq {u v : C(closedBall (0 : ℂ) 1, X)}
    (h : HeegaardFloer.IsTranslate u v) : ∃ τ, translate τ u = v := by
  obtain ⟨c, hc, rfl⟩ := HeegaardFloer.IsTranslate.exists_eq_comp_diskTranslation h
  refine ⟨-(2 / Real.pi) * Real.artanh c, ?_⟩
  rw [translate_eq_comp_diskShift]
  congr 1
  simp only [diskShift, shiftParam_artanh hc]

/-- A translate lies in the orbit. -/
theorem isTranslate_translate (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    HeegaardFloer.IsTranslate u (translate τ u) :=
  HeegaardFloer.isTranslate_comp_diskTranslation u (abs_shiftParam_lt τ)

end Maps

section Limits

variable {X : Type*} [MetricSpace X] {Tα Tβ : Set X} {x y : X}

/-- A Whitney disk has its limits at the ends of the strip, uniformly in `s`. -/
theorem hasLimits_apply_stripPointIn {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) :
    HasLimits (fun s t => u (stripPointIn s t)) x y := by
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu (Metric.ball_mem_nhds x hε)
    refine ⟨-R, fun s t ht => ?_⟩
    have h := hR (x := ((s : ℝ), -t)) ⟨s.2, le_neg.1 ht⟩
    rw [apply_stripPointIn]
    simpa using h
  · obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top hu (Metric.ball_mem_nhds y hε)
    refine ⟨R, fun s t ht => ?_⟩
    rw [apply_stripPointIn]
    exact hR (x := ((s : ℝ), t)) ⟨s.2, ht⟩

end Limits

section Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- The disks of an orbit lie in the moduli space, and the orbit is that of each of them. -/
theorem eq_setOf_isTranslate {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ HeegaardFloer.unparametrizedModuli I J Tα Tβ x y φ)
    {v : C(closedBall (0 : ℂ) 1, X)} (hv : v ∈ O) :
    O = {w | HeegaardFloer.IsTranslate v w} ∧ v ∈ moduliSpace I J Tα Tβ x y φ := by
  obtain ⟨u, hu, rfl⟩ := hO
  refine ⟨(HeegaardFloer.IsTranslate.setOf_eq hv).symm, ?_⟩
  obtain ⟨τ, rfl⟩ := exists_translate_eq hv
  exact translate_mem_moduliSpace hu τ

/-- Two disks have one orbit exactly when they are translates of one another. -/
theorem mk_eq_mk_iff (u v : moduliSpace I J Tα Tβ x y φ) :
    UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u =
        UnparametrizedModuliSpace.mk I J Tα Tβ x y φ v ↔ HeegaardFloer.IsTranslate u.1 v.1 := by
  refine ⟨fun h => ?_, fun h => Subtype.ext h.setOf_eq.symm⟩
  have hv : v.1 ∈ {w | HeegaardFloer.IsTranslate v.1 w} := HeegaardFloer.IsTranslate.refl v.1
  rwa [← show {w | HeegaardFloer.IsTranslate u.1 w} = {w | HeegaardFloer.IsTranslate v.1 w} from
    congrArg Subtype.val h] at hv

/-- The orbit map is an open quotient map. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ) := by
  refine ⟨fun ⟨_, u, hu, hO⟩ => ⟨⟨u, hu⟩, Subtype.ext hO.symm⟩, continuous_coinduced_rng,
    fun U hU => ?_⟩
  show IsOpen (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ ⁻¹'
    (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ '' U))
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro v ⟨u, hu, huv⟩
  obtain ⟨τ, hτ⟩ := exists_translate_eq ((mk_eq_mk_iff v u).1 huv.symm)
  let f : moduliSpace I J Tα Tβ x y φ → moduliSpace I J Tα Tβ x y φ := fun w =>
    ⟨translate τ w.1, translate_mem_moduliSpace w.2 τ⟩
  have hf : Continuous f :=
    (((ContinuousMap.continuous_precomp (diskShift τ)).comp continuous_subtype_val).congr
      fun w => (translate_eq_comp_diskShift τ w.1).symm).subtype_mk _
  refine ⟨f ⁻¹' U, fun w hw => ⟨f w, hw, ?_⟩, hU.preimage hf, ?_⟩
  · exact ((mk_eq_mk_iff _ _).2 (isTranslate_translate τ w.1)).symm
  · rw [mem_preimage, show f v = u from Subtype.ext hτ]
    exact hu

/-- Two disks with one orbit are translates of one another. -/
theorem exists_translate_eq_of_mk_eq {u v : moduliSpace I J Tα Tβ x y φ}
    (h : UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u =
      UnparametrizedModuliSpace.mk I J Tα Tβ x y φ v) : ∃ τ, translate τ u.1 = v.1 :=
  exists_translate_eq ((mk_eq_mk_iff u v).1 h)

/-- Two disks with one orbit differ by a shift of the time on the strip. -/
theorem exists_eq_shift_of_mk_eq {u v : moduliSpace I J Tα Tβ x y φ}
    (h : UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u =
      UnparametrizedModuliSpace.mk I J Tα Tβ x y φ v) :
    ∃ c : ℝ, ∀ (s : Icc (0 : ℝ) 1) (t : ℝ),
      u.1 (stripPointIn s t) = v.1 (stripPointIn s (t + c)) := by
  obtain ⟨τ, hτ⟩ := exists_translate_eq_of_mk_eq h.symm
  exact ⟨τ, fun s t => by rw [← hτ, translate_stripPointIn]⟩

/-- Every shift of a disk is in its orbit. -/
theorem exists_mk_eq_shift (u : moduliSpace I J Tα Tβ x y φ) (c : ℝ) :
    ∃ v, UnparametrizedModuliSpace.mk I J Tα Tβ x y φ v =
        UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u ∧ ∀ (s : Icc (0 : ℝ) 1) (t : ℝ),
      v.1 (stripPointIn s t) = u.1 (stripPointIn s (t + c)) :=
  ⟨⟨translate c u.1, translate_mem_moduliSpace u.2 c⟩,
    ((mk_eq_mk_iff u _).2 (isTranslate_translate c u.1)).symm,
    translate_stripPointIn c u.1⟩

variable [T2Space X]

/-- The translates of nearby non-constant disks which are near each other are translates by
little. -/
theorem exists_nhds_abs_lt (hne : ∀ u ∈ moduliSpace I J Tα Tβ x y φ, ∃ z z', u z ≠ u z')
    (u₀ : moduliSpace I J Tα Tβ x y φ) {η : ℝ} (hη : 0 < η) :
    ∃ W ∈ 𝓝 u₀, ∀ v ∈ W, ∀ w ∈ W, ∀ τ, translate τ v.1 = w.1 → |τ| < η := by
  let F : ℝ × moduliSpace I J Tα Tβ x y φ →
      moduliSpace I J Tα Tβ x y φ × moduliSpace I J Tα Tβ x y φ :=
    fun p => (⟨translate p.1 p.2.1, translate_mem_moduliSpace p.2.2 p.1⟩, p.2)
  have hF : IsClosed (F '' {p | η ≤ |p.1|}) :=
    (isProperMap_translate hne fun τ u hu => translate_mem_moduliSpace hu τ).isClosedMap _
      (isClosed_le continuous_const (continuous_abs.comp continuous_fst))
  have hnot : (u₀, u₀) ∈ (F '' {p | η ≤ |p.1|})ᶜ := by
    rintro ⟨⟨τ, v⟩, hτ, hv⟩
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 hv
    obtain rfl := translate_free (hne _ v.2) (congrArg Subtype.val h1)
    simp only [mem_ofPred_eq, abs_zero] at hτ
    linarith
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hF.isOpen_compl.mem_nhds hnot)
  refine ⟨U ∩ V, inter_mem hU hV, fun v hv w hw τ hτ => ?_⟩
  by_contra hle
  exact hUV (mk_mem_prod hw.1 hv.2) ⟨(τ, v), not_lt.1 hle, Prod.ext (Subtype.ext hτ) rfl⟩

/-- The orbit space of non-constant disks is Hausdorff. -/
theorem t2Space_unparametrized (hne : ∀ u ∈ moduliSpace I J Tα Tβ x y φ, ∃ z z', u z ≠ u z') :
    T2Space (UnparametrizedModuliSpace I J Tα Tβ x y φ) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk]
  convert (isProperMap_translate hne
    fun τ u hu => translate_mem_moduliSpace hu τ).isClosedMap.isClosed_range using 1
  ext ⟨v, w⟩
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨τ, hτ⟩ := exists_translate_eq_of_mk_eq (Eq.symm h)
    exact ⟨(τ, w), Prod.ext (Subtype.ext hτ) rfl⟩
  · rintro ⟨⟨τ, u⟩, hu⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hu
    exact ((mk_eq_mk_iff _ _).2 (isTranslate_translate τ u.1)).symm

omit [T2Space X] in
/-- The orbit space is second countable. -/
theorem secondCountableTopology_unparametrized [SecondCountableTopology X] :
    SecondCountableTopology (UnparametrizedModuliSpace I J Tα Tβ x y φ) :=
  (isOpenQuotientMap_mk (φ := φ) (I := I) (J := J)).isQuotientMap.secondCountableTopology
    isOpenQuotientMap_mk.isOpenMap

end Quotient

/-- An injective arc in a Hausdorff space whose image is a neighbourhood of an inner point gives
a chart at that point. -/
theorem exists_chart_of_arc {M : Type*} [TopologicalSpace M] [T2Space M] {γ : ℝ → M} {a b t : ℝ}
    (ht : t ∈ Ioo a b) (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b))
    (hnhds : γ '' Icc a b ∈ 𝓝 (γ t)) :
    ∃ Φ : OpenPartialHomeomorph M ℝ, γ t ∈ Φ.source := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  let f : Icc a b → M := fun r => γ r
  have hf : Topology.IsClosedEmbedding f :=
    (continuousOn_iff_continuous_domRestrict.1 hγ).isClosedEmbedding fun r r' h =>
      Subtype.ext (hinj r.2 r'.2 h)
  set V : Set M := interior (γ '' Icc a b) \ {γ a, γ b}
  have hab : a ≤ b := (ht.1.trans ht.2).le
  have hV : IsOpen V := isOpen_interior.sdiff (Set.toFinite _).isClosed
  have htV : γ t ∈ V := by
    refine ⟨mem_interior_iff_mem_nhds.2 hnhds, ?_⟩
    rintro (h | h)
    · exact ht.1.ne' (hinj (Ioo_subset_Icc_self ht) (left_mem_Icc.2 hab) h)
    · exact ht.2.ne (hinj (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hab) h)
  set O : Set ℝ := Ioo a b ∩ γ ⁻¹' V
  have hO : IsOpen O := (hγ.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hV
  have : Nonempty O := ⟨⟨t, ht, htV⟩⟩
  let g : O → M := fun r => γ r
  have hgI : IsInducing g :=
    hf.isInducing.comp (IsEmbedding.inclusion fun r (hr : r ∈ O) => Ioo_subset_Icc_self hr.1).1
  have hrange : range g = V := by
    ext p
    refine ⟨fun ⟨r, hr⟩ => hr ▸ r.2.2, fun hp => ?_⟩
    obtain ⟨r, hr, rfl⟩ := interior_subset hp.1
    refine ⟨⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hp⟩, rfl⟩
    · rintro rfl
      exact hp.2 (Or.inl rfl)
    · rintro rfl
      exact hp.2 (Or.inr rfl)
  have hg : IsOpenEmbedding g :=
    ⟨⟨hgI, fun r r' h => Subtype.ext
      (hinj (Ioo_subset_Icc_self r.2.1) (Ioo_subset_Icc_self r'.2.1) h)⟩, hrange ▸ hV⟩
  refine ⟨(hg.toOpenPartialHomeomorph g).symm.trans
    (hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _), ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨⟨⟨t, ht, htV⟩, mem_univ _, rfl⟩, by simp⟩

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- An arc of disks through `g t` which is not repeated by small translations and whose short
pieces about `t` meet all nearby orbits gives a chart of the orbit space at the orbit of `g t`. -/
theorem exists_chart_of_slice (hne : ∀ u ∈ moduliSpace I J Tα Tβ x y φ, ∃ z z', u z ≠ u z')
    {g : ℝ → moduliSpace I J Tα Tβ x y φ} {a b t η : ℝ} (ht : t ∈ Ioo a b) (hη : 0 < η)
    (hg : ContinuousOn g (Icc a b))
    (hslice : ∀ r ∈ Icc a b, ∀ r' ∈ Icc a b, ∀ τ, |τ| < η →
      translate τ (g r).1 = (g r').1 → r = r')
    (hcover : ∀ δ > 0, ∀ᶠ w in 𝓝 (g t), ∃ r, |r - t| ≤ δ ∧
      UnparametrizedModuliSpace.mk I J Tα Tβ x y φ w =
        UnparametrizedModuliSpace.mk I J Tα Tβ x y φ (g r)) :
    ∃ Φ : OpenPartialHomeomorph (UnparametrizedModuliSpace I J Tα Tβ x y φ) ℝ,
      UnparametrizedModuliSpace.mk I J Tα Tβ x y φ (g t) ∈ Φ.source := by
  have := t2Space_unparametrized hne
  obtain ⟨W, hW, hsmall⟩ := exists_nhds_abs_lt hne (g t) hη
  have hWt : Icc a b ∩ g ⁻¹' W ∈ 𝓝 t :=
    inter_mem (Icc_mem_nhds ht.1 ht.2) ((hg.continuousAt (Icc_mem_nhds ht.1 ht.2)) hW)
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hWt
  rw [Real.closedBall_eq_Icc] at hsub
  refine exists_chart_of_arc (γ := fun r => UnparametrizedModuliSpace.mk I J Tα Tβ x y φ (g r))
    (a := t - δ) (b := t + δ)
    ⟨by linarith, by linarith⟩ ?_ ?_ ?_
  · exact isOpenQuotientMap_mk.continuous.comp_continuousOn (hg.mono fun r hr => (hsub hr).1)
  · intro r hr r' hr' h
    obtain ⟨τ, hτ⟩ := exists_translate_eq_of_mk_eq h
    exact hslice r (hsub hr).1 r' (hsub hr').1 τ (hsmall _ (hsub hr).2 _ (hsub hr').2 τ hτ) hτ
  · refine mem_of_superset (isOpenQuotientMap_mk.isOpenMap.image_mem_nhds (hcover δ hδ)) ?_
    rintro _ ⟨w, ⟨r, hr, hw⟩, rfl⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hr
    exact ⟨r, ⟨by linarith, by linarith⟩, hw.symm⟩

end Chart

end FloerAnalysis.GLUB

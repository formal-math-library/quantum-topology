/-
Discs with one chord each at the height zero are an embedded curve of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.BorderedFloer.TriangleCurve
import Canon.Lemmas.BorderedFloer.TrivialStrip.Smooth
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Embedded curves made of discs

On a bordered diagram without `α`-circles, let there be for each `β`-circle a holomorphic disc with
its lower half circle on it and the two quarters of its upper half circle on two arcs, which meet at
the puncture.  Together, all of them mapped to the strip in the same way, the discs are an embedded
curve with one set of chords.

## Main definitions

* `BorderedFloer.DiscCurves.structureFamily`: the complex structure of the surface.

## Main results

* `BorderedFloer.DiscCurves.isEmbeddedCurve_discs`: the discs are an embedded curve.
-/

noncomputable section

open Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real

namespace BorderedFloer.DiscCurves

open Canon.Models FloerTheory.BorderedNice
open TrivialStrip (bottom top strip)
open TriangleCurve (vertex)

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The complex structure of the surface, as a path of almost complex structures. -/
def structureFamily (H : AnalyticBorderedDiagram Z) : H.StructureFamily :=
  fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ)

variable {H : AnalyticBorderedDiagram Z}

/-- The complex structure of the surface is admissible. -/
theorem structureFamily_mem : structureFamily H ∈ H.admissibleStructures :=
  ⟨univ, univ_mem, smul_I_mem_structuresSplitOver H univ⟩

/-- A holomorphic map on an open set of the plane is smooth, with complex linear derivative. -/
theorem contMDiffOn_of_mdifferentiableAt {U : ℂ → H.Surface} {s : Set ℂ} (hs : IsOpen s)
    (hU : ∀ z ∈ s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) U z) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U s ∧ ∀ z ∈ s,
      let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z
      D Complex.I = Complex.I * D 1 := by
  refine ⟨StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn hs
    fun z hz => (hU z hz).mdifferentiableWithinAt, fun z hz => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℂ →L[ℂ] ℂ, M = mfderiv 𝓘(ℂ) 𝓘(ℂ) U z := ⟨_, rfl⟩
  have hd : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) U z M := hM ▸ (hU z hz).hasMFDerivAt
  have hR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (M.restrictScalars ℝ) :=
    ⟨hd.1, hd.2.restrictScalars ℝ⟩
  rw [hR.mfderiv]
  simpa using M.map_smul Complex.I (1 : ℂ)

/-- The chord of a disc is a chord of the family. -/
theorem hasChord_family {ι : Type} {u : ι → CayleyDisc.Surface → H.Surface} {j : ι}
    {q : CayleyDisc.Surface} {c : Fin (4 * k) × Fin (4 * k)} (h : H.HasChord (u j) q c) :
    H.HasChord (fun p : DiscFamily ι => u p.1 p.2) (DiscFamily.mk j q) c := by
  obtain ⟨hc, U, hU, θ, hθ, h1, h2⟩ := h
  have ho := DiscFamily.isOpenEmbedding_mk j
  refine ⟨hc, DiscFamily.mk j '' U, ho.image_mem_nhds.2 hU, fun p => θ p.2, ?_, ?_, ?_⟩
  · refine DiscFamily.continuousOn_of_forall fun i r hr => ?_
    obtain ⟨⟨r', hr', e⟩, hn⟩ := hr
    obtain ⟨rfl, rfl⟩ := DiscFamily.mk_eq_mk.1 e
    refine (hθ r' ⟨hr', fun e => hn (congrArg (DiscFamily.mk j) e)⟩).mono fun r hr => ?_
    obtain ⟨⟨r', hr', e⟩, hn⟩ := hr
    exact ⟨DiscFamily.mk_injective j e ▸ hr', fun e => hn (congrArg (DiscFamily.mk j) e)⟩
  · rintro _ ⟨⟨r, hr, rfl⟩, hn⟩
    exact h1 r ⟨hr, fun e => hn (congrArg (DiscFamily.mk j) e)⟩
  · intro U' hU' a ha
    obtain ⟨r, ⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩, hr⟩ := h2 (DiscFamily.mk j ⁻¹' U')
      (ho.continuous.continuousAt.preimage_mem_nhds hU') a ha
    exact ⟨DiscFamily.mk j r, ⟨⟨⟨hr1, r, hr2, rfl⟩, (DiscFamily.mem_boundary_iff j r).2
      ((CayleyDisc.mem_boundary_iff r).1 hr3)⟩, fun e => hr4 (DiscFamily.mk_injective j e)⟩, hr⟩

/-- **Discs with one chord each**, all at the height zero, are an embedded curve. -/
theorem isEmbeddedCurve_discs [IsEmpty (Fin H.alphaCount)] [Nonempty (Fin H.genus)]
    {x y : H.Generator} {c : Fin H.genus → Fin (4 * k) × Fin (4 * k)}
    {u : Fin H.genus → CayleyDisc.Surface → H.Surface} (hu : ∀ j, Continuous (u j))
    (hd : ∀ j b, ∀ z : ℂ, 0 < z.im → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (u j ∘ (CayleyDisc.chart b).symm ∘ EuclideanHalfSpace.ofComplex) z)
    (hx : x.1 = range fun j => u j (CayleyDisc.pole true))
    (hy : y.1 = range fun j => u j (CayleyDisc.pole false))
    (hα : ∀ j q, ‖CayleyDisc.val q‖ = 1 → 0 ≤ (CayleyDisc.val q).im →
      (0 ≤ (CayleyDisc.val q).re → u j q ∈ range (H.arc (Z.matching (c j).1))) ∧
        ((CayleyDisc.val q).re ≤ 0 → u j q ∈ range (H.arc (Z.matching (c j).2))))
    (hβ : ∀ j q, ‖CayleyDisc.val q‖ = 1 → (CayleyDisc.val q).im ≤ 0 → u j q ∈ range (H.beta j))
    (hp : ∀ j q, u j q = H.puncture ↔ q = vertex)
    (hc : ∀ j, H.HasChord (u j) vertex (c j))
    (h₁ : Function.Injective fun j => Z.matching (c j).1)
    (h₂ : Function.Injective fun j => Z.matching (c j).2)
    (hbase : ∀ j q, u j q ∉ H.baseRegion)
    (hne : ∀ i j q, i ≠ j → ‖CayleyDisc.val q‖ < 1 → u i q ≠ u j q) :
    H.IsEmbeddedCurve (structureFamily H) x y [Finset.univ.image c]
      {p : DiscFamily (Fin H.genus) | p.2 ∈ bottom} {p | p.2 ∈ top} {p | p.2 = vertex}
      (fun p => u p.1 p.2) fun p => strip 1 p.2 := by
  -- away from the puncture a point is on one arc only
  have harc : ∀ {j q} {a b : Fin (2 * k)}, q ≠ vertex → u j q ∈ range (H.arc a) →
      u j q ∈ range (H.arc b) → a = b := fun {j q a b} hq ha hb => by
    by_contra hab
    exact hq ((hp j q).1 (mem_singleton_iff.1 ((H.arc_spec.2 a b hab).subset ⟨ha, hb⟩)))
  have hbeta : ∀ {i j a}, a ∈ range (H.beta i) → a ∈ range (H.beta j) → i = j :=
    fun {i j a} hi hj => by
      by_contra hij
      exact disjoint_left.1 (H.circle_spec.2.2.1 hij) hi hj
  -- at a point of the circle the discs have different values
  have hbd : ∀ {i j q}, ‖CayleyDisc.val q‖ = 1 → q ≠ vertex → u i q = u j q → i = j := by
    intro i j q hq hv h
    rcases le_total 0 (CayleyDisc.val q).im with hi | hi
    · rcases le_total 0 (CayleyDisc.val q).re with hr | hr
      · exact h₁ (harc hv ((hα i q hq hi).1 hr) (h ▸ (hα j q hq hi).1 hr))
      · exact h₂ (harc hv ((hα i q hq hi).2 hr) (h ▸ (hα j q hq hi).2 hr))
    · exact hbeta (hβ i q hq hi) (h ▸ hβ j q hq hi)
  have hpv : ∀ b, CayleyDisc.pole b ≠ vertex := fun b e => by
    have := congrArg Complex.re (congrArg CayleyDisc.val e)
    cases b <;> simp [CayleyDisc.val_pole, CayleyDisc.centre, TriangleCurve.val_vertex] at this
  have hasy : ∀ b, InjOn (fun p : DiscFamily (Fin H.genus) => u p.1 p.2)
      {p | p.2 ∈ ({CayleyDisc.pole b} : Set CayleyDisc.Surface)} ∧
        (fun p : DiscFamily (Fin H.genus) => u p.1 p.2) ''
          {p | p.2 ∈ ({CayleyDisc.pole b} : Set CayleyDisc.Surface)} =
            range fun j => u j (CayleyDisc.pole b) := by
    refine fun b => ⟨?_, subset_antisymm ?_ ?_⟩
    · rintro ⟨i, _⟩ rfl ⟨j, _⟩ rfl h
      have hb : ‖CayleyDisc.val (CayleyDisc.pole b)‖ = 1 := CayleyDisc.norm_centre b
      exact DiscFamily.mk_eq_mk.2 ⟨hbd hb (hpv b) h, rfl⟩
    · rintro _ ⟨⟨i, _⟩, rfl, rfl⟩
      exact ⟨i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨DiscFamily.mk i (CayleyDisc.pole b), rfl, rfl⟩
  have htend : ∀ {P : Set CayleyDisc.Surface} {l : Filter ℝ},
      (∀ q ∈ P, Tendsto (fun r => (strip 1 r).im) (𝓝[≠] q) l) → ∀ p : DiscFamily (Fin H.genus),
        p.2 ∈ P → Tendsto (fun r : DiscFamily (Fin H.genus) => (strip 1 r.2).im) (𝓝[≠] p) l := by
    intro P l h p hp
    obtain ⟨j, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [← DiscFamily.map_nhdsNE, tendsto_map'_iff]
    exact h q hp
  refine {
    source := ⟨inferInstance, inferInstance⟩
    punctures := ⟨?_, ?_, ?_, ?_⟩
    continuous := ⟨DiscFamily.continuous_iff.2 hu,
      DiscFamily.continuousOn_of_forall fun j => TrivialStrip.continuousOn_strip 1⟩
    holomorphic := ?_
    strip := fun p _ => TrivialStrip.strip_re_mem 1 p.2
    boundary := ?_
    eq_puncture_iff := fun p => hp p.1 p.2
    tendsto := ⟨htend (TrivialStrip.tendsto_strip one_pos).1,
      htend (TrivialStrip.tendsto_strip one_pos).2⟩
    asymptotic := ⟨hx ▸ hasy true, hy ▸ hasy false⟩
    branchedCover := ⟨?_, ∅, finite_empty, fun w hw _ => ?_⟩
    monotone := fun t => ⟨?_, fun i => isEmptyElim i, ?_⟩
    avoids := fun p => hbase p.1 p.2
    embedded := ?_
    nonempty_chords := by simp
    chords := ?_ }
  · refine (finite_range fun b : Fin H.genus × Option Bool => DiscFamily.mk b.1
      (b.2.elim vertex CayleyDisc.pole)).subset ?_
    rintro p ((h | h) | h)
    exacts [⟨(p.1, some true), congrArg (DiscFamily.mk p.1) h.symm⟩,
      ⟨(p.1, some false), congrArg (DiscFamily.mk p.1) h.symm⟩,
      ⟨(p.1, none), congrArg (DiscFamily.mk p.1) h.symm⟩]
  · rintro ⟨j, q⟩ h
    refine (DiscFamily.mem_boundary_iff j q).2 ?_
    obtain (rfl | rfl) | rfl := h
    exacts [CayleyDisc.norm_centre _, CayleyDisc.norm_centre _, TriangleCurve.norm_vertex]
  · refine disjoint_left.2 fun p (h : p.2 = _) (h' : p.2 = _) => ?_
    have := congrArg CayleyDisc.val (h.symm.trans h')
    norm_num [CayleyDisc.val_pole, CayleyDisc.centre] at this
  · refine disjoint_left.2 fun p h (h' : p.2 = vertex) => ?_
    rcases h with h | h
    exacts [hpv true (h.symm.trans h'), hpv false (h.symm.trans h')]
  · intro e he
    obtain ⟨j, b, rfl⟩ := DiscFamily.exists_chart he
    obtain ⟨h1, h2⟩ := contMDiffOn_of_mdifferentiableAt
      (isOpen_lt continuous_const Complex.continuous_im) (hd j b)
    exact ⟨h1.mono fun z hz => hz.1,
      fun z hz => (TrivialStrip.holomorphic_strip_one b hz.1).1.differentiableWithinAt,
      fun z hz => ⟨h2 z hz.1, Or.inr (TrivialStrip.holomorphic_strip_one b hz.1).2⟩⟩
  · rintro ⟨j, q⟩ ⟨hb, hq⟩
    replace hb := (DiscFamily.mem_boundary_iff j q).1 hb
    obtain ⟨h1, h2⟩ := TriangleCurve.strip_side hb fun h => hq (Or.inl h)
    refine (TrivialStrip.strip_boundary 1 ((CayleyDisc.mem_boundary_iff q).2 hb)).imp
      (fun h => ⟨h, Or.inr (mem_iUnion.2 ?_)⟩) fun h => ⟨h, mem_iUnion.2 ⟨j, hβ j q hb (h2 h)⟩⟩
    rcases le_total 0 (CayleyDisc.val q).re with hr | hr
    exacts [⟨_, (hα j q hb (h1 h)).1 hr⟩, ⟨_, (hα j q hb (h1 h)).2 hr⟩]
  · rintro ⟨j, q⟩
    exact ⟨DiscFamily.mk j (CayleyDisc.pole true),
      (DiscFamily.connectedComponent_mk j q).symm ▸ mem_range_self _, rfl⟩
  · obtain ⟨q, ⟨hq, hqw⟩, hqu⟩ := TrivialStrip.existsUnique_strip (c := 1) one_ne_zero
      (Ioo_subset_Icc_self hw)
    have h : {p : DiscFamily (Fin H.genus) | p ∉ {p : DiscFamily (Fin H.genus) | p.2 ∈ bottom} ∪
        {p | p.2 ∈ top} ∧ strip 1 p.2 = w} = range fun j => DiscFamily.mk j q := subset_antisymm
          (fun p hp => ⟨p.1, congrArg (DiscFamily.mk p.1) (hqu p.2 hp).symm⟩)
          (range_subset_iff.2 fun j => ⟨hq, hqw⟩)
    exact (congrArg ncard h).trans ((ncard_range_of_injective fun a b e =>
      (DiscFamily.mk_eq_mk.1 e).1).trans (Nat.card_fin _))
  · intro j
    obtain ⟨q, ⟨hq, hqt⟩, hqu⟩ := TrivialStrip.existsUnique_strip (c := 1) one_ne_zero
      (show ((t : ℂ) * Complex.I).re ∈ Icc (0 : ℝ) 1 by simp)
    have he : (strip 1 q).re = 0 := by rw [hqt]; simp
    have hn := TriangleCurve.norm_eq_one_of_edge hq (Or.inr he)
    have hi := (TriangleCurve.strip_side hn hq).2 he
    refine ⟨DiscFamily.mk j q, ⟨hq, hqt, hβ j q hn hi⟩, ?_⟩
    rintro ⟨i, r⟩ ⟨h1, h2, h3⟩
    obtain rfl := hqu r ⟨h1, h2⟩
    exact DiscFamily.mk_eq_mk.2 ⟨hbeta (hβ i r hn hi) h3, rfl⟩
  · rintro i ⟨a, q⟩ ⟨h1, h2, h3⟩ ⟨b, r⟩ ⟨h1', h2', h3'⟩
    obtain rfl : q = r := TrivialStrip.injOn_strip one_ne_zero (fun h => h1 (Or.inl h))
      (fun h => h1' (Or.inl h)) (h2.trans h2'.symm)
    have hq : q ∉ bottom ∪ top := fun h => h1 (Or.inl h)
    have hv : q ≠ vertex := fun h => h1 (Or.inr h)
    have he : (strip 1 q).re = 1 := by rw [h2]; simp
    have hn := TriangleCurve.norm_eq_one_of_edge hq (Or.inl he)
    have hi := (TriangleCurve.strip_side hn hq).1 he
    refine DiscFamily.mk_eq_mk.2 ⟨?_, rfl⟩
    rcases le_total 0 (CayleyDisc.val q).re with hr | hr
    · exact h₁ ((harc hv ((hα a q hn hi).1 hr) h3).trans (harc hv ((hα b q hn hi).1 hr) h3').symm)
    · exact h₂ ((harc hv ((hα a q hn hi).2 hr) h3).trans (harc hv ((hα b q hn hi).2 hr) h3').symm)
  · rintro ⟨a, q⟩ h1 ⟨b, r⟩ h1' h
    obtain rfl : q = r := TrivialStrip.injOn_strip one_ne_zero (fun h => h1 (Or.inl h))
      (fun h => h1' (Or.inl h)) (congrArg Prod.snd h)
    refine DiscFamily.mk_eq_mk.2 ⟨?_, rfl⟩
    rcases (CayleyDisc.norm_val_le q).lt_or_eq with hq | hq
    · by_contra hab
      exact hne a b q hab hq (congrArg Prod.fst h)
    · exact hbd hq (fun e => h1 (Or.inr e)) (congrArg Prod.fst h)
  · have : Subsingleton (Fin [Finset.univ.image c].length) := Fin.subsingleton_iff_le_one.2 le_rfl
    refine ⟨fun _ => 0, fun p => (⟨0, Nat.one_pos⟩, c p.1.1), Subsingleton.strictMono _,
      ⟨fun p _ => ?_, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_image_of_mem c (Finset.mem_univ _)
    · exact fun p _ q _ h => Subtype.ext (DiscFamily.mk_eq_mk.2
        ⟨h₁ (congrArg (fun l => Z.matching l.2.1) h), p.2.trans q.2.symm⟩)
    · rintro ⟨i, l⟩ hl
      obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (show l ∈ Finset.univ.image c from hl)
      exact ⟨⟨DiscFamily.mk j vertex, rfl⟩, trivial, rfl⟩
    · rintro ⟨⟨a, q⟩, hq⟩
      obtain rfl : q = vertex := hq
      exact ⟨by simp [TriangleCurve.strip_vertex], hasChord_family (hc a)⟩

end BorderedFloer.DiscCurves

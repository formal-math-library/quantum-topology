/-
Bicollars of tame walls which near the ends are the bands of the circles.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Marks.EndBand
import Canon.Lemmas.DefectTQFT.RTDefect.Topology.BicollarMotion
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The bicollar of a wall

A closed set of a bordism which inside is flat with a side and near the ends is the middles of
the bands over circles has, off the ends, a bicollar which is those bands at small depths, with
its positive half on the side.

## Main definitions and results

* `FieldTheoryResults.RTDefect.IsEndFlat`: the hypotheses on the wall.
* `FieldTheoryResults.RTDefect.IsEndFlat.exists_bicollar`: the bicollar.
-/

open Set Filter Function Topology BordismB DefectTQFT.RTDefect
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {M N : ClosedOrientedManifold 2} {ι ι' : Type*} {V : BordismB M N}
  {e : ι → Circle × ℝ → M.carrier} {e' : ι' → Circle × ℝ → N.carrier}

/-- The closed set `S` is inside flat with the side `F` and, up to the depth `ε`, the middle of
the bands over the circles, whose positive halves begin on that side. -/
structure IsEndFlat (V : BordismB M N) (e : ι → Circle × ℝ → M.carrier)
    (e' : ι' → Circle × ℝ → N.carrier) (S F : Set V.carrier) (ε : ℝ) : Prop where
  pos : 0 < ε
  isClosed : IsClosed S
  exists_chart : ∀ x ∈ S, x ∈ (𝓡∂ (2 + 1)).interior V.carrier →
    ∃ φ : OpenPartialHomeomorph V.carrier (EuclideanSpace ℝ (Fin 3)),
      x ∈ φ.source ∧ IsSideChart (m := 2) S F φ
  endBand_mem_iff : ∀ q, Manifold.halfLineCoord q.1 < ε → (endBand V e e' q ∈ S ↔ q.2.2 = 0)
  exists_endBand : ∀ x ∈ S, x ∈ endZone V (Iio ε) → ∃ q, endBand V e e' q = x
  front : ∀ u w, Manifold.halfLineCoord u < ε →
    (∀ᶠ r in 𝓝[>] (0 : ℝ), endBand V e e' (u, w, r) ∈ F) ∧
      ∀ᶠ r in 𝓝[<] (0 : ℝ), endBand V e e' (u, w, r) ∉ F

/-- Along the isotopy `g` fixing the wall the two sides of a bicollar keep near it. -/
theorem eventually_side_isotopy {W X : Type*} [TopologicalSpace W] [TopologicalSpace X]
    {d : W × ℝ → X} (hd : IsOpenEmbedding d) {g : I → X ≃ₜ X}
    (hg : Continuous fun p : I × X => g p.1 p.2) (hg0 : ∀ y, g 0 y = y)
    (hfix : ∀ s w, g s (d (w, 0)) = d (w, 0)) (w : W) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∃ q : W × ℝ, d q = g 1 (d (w, r)) ∧ (0 < r → 0 < q.2) ∧ (r < 0 → q.2 < 0) := by
  have : Nonempty (W × ℝ) := ⟨(w, 0)⟩
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ s ∈ (univ : Set I), g s (d (w, r)) ∈ range d := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : Continuous fun q : ℝ × I => g q.2 (d (w, q.1)) :=
      hg.comp (continuous_snd.prodMk
        (hd.continuous.comp (continuous_const.prodMk continuous_fst)))
    exact (hc.tendsto (0, s)).eventually_mem
      (hd.isOpen_range.mem_nhds (by rw [hfix]; exact mem_range_self _))
  filter_upwards [hev] with r hr
  set f := hd.toOpenPartialHomeomorph d
  have hfd : ∀ q, f.symm (d q) = q := fun q =>
    (congrArg f.symm rfl).trans (f.left_inv (mem_univ q))
  let h : I → ℝ := fun s => (f.symm (g s (d (w, r)))).2
  have hh : Continuous h := continuous_snd.comp <|
    f.continuousOn_symm.comp_continuous (hg.comp (continuous_id.prodMk continuous_const))
      fun s => by simpa [f] using hr s (mem_univ s)
  obtain ⟨q, hq⟩ := hr 1 (mem_univ 1)
  have h1 : h 1 = q.2 := by
    show (f.symm (g 1 (d (w, r)))).2 = q.2
    rw [← hq, hfd]
  have h0 : h 0 = r := by
    show (f.symm (g 0 (d (w, r)))).2 = r
    rw [hg0, hfd]
  have hne : r ≠ 0 → ∀ s, h s ≠ 0 := fun hr0 s hs => by
    obtain ⟨p, hp⟩ := hr s (mem_univ s)
    have hp2 : p.2 = 0 := by rw [← hs]; show p.2 = (f.symm _).2; rw [← hp, hfd]
    have hp' : d p = d (p.1, 0) := congrArg d (Prod.ext rfl hp2)
    have := hd.injective ((g s).injective
      ((hfix s p.1).trans (hp'.symm.trans hp)))
    exact hr0 (congrArg Prod.snd this).symm
  refine ⟨q, hq, fun hpos => ?_, fun hneg => ?_⟩ <;> rw [← h1] <;> by_contra hh'
  · obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ (1 : I)) (mem_univ 0)
      hh.continuousOn ⟨not_lt.1 hh', (h0.symm ▸ hpos).le⟩
    exact hne hpos.ne' s hs
  · obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : I)) (mem_univ 1)
      hh.continuousOn ⟨(h0.symm ▸ hneg).le, not_lt.1 hh'⟩
    exact hne hneg.ne s hs

variable [Finite ι] [Finite ι'] [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace ι']
  [DiscreteTopology ι'] {S F : Set V.carrier} {ε : ℝ}

/-- **The bicollar of a wall**: off the ends a wall has a bicollar with positive half on the side,
equal to the bands over a range of small depths, and leading deep points away from the ends. -/
theorem IsEndFlat.exists_bicollar (h : IsEndFlat V e e' S F ε)
    (hb : IsOpenEmbedding (endBand V e e')) :
    ∃ (c : ↥(S \ endZone V (Icc 0 (ε / 5))) × ℝ → V.carrier) (δ : ℝ),
      0 < δ ∧ IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
      (∀ p, c p ∈ (𝓡∂ (2 + 1)).interior V.carrier) ∧
      (∀ x, (∀ᶠ r in 𝓝[>] (0 : ℝ), c (x, r) ∈ F) ∧ ∀ᶠ r in 𝓝[<] (0 : ℝ), c (x, r) ∉ F) ∧
      (∀ (x : ↥(S \ endZone V (Icc 0 (ε / 5)))) u w r, (x : V.carrier) = endBand V e e' (u, w, 0) →
        Manifold.halfLineCoord u ∈ Icc (ε / 5) (3 * ε / 4) → |r| ≤ δ →
          c (x, r) = endBand V e e' (u, w, r)) ∧
      ∀ (x : ↥(S \ endZone V (Icc 0 (ε / 5)))), (x : V.carrier) ∉ endZone V (Iio (3 * ε / 4)) →
        ∀ r, |r| ≤ δ →
        c (x, r) ∉ endZone V (Icc 0 (2 * ε / 3)) := by
  have hε := h.pos
  have hinterior : ∀ {x}, x ∈ (𝓡∂ (2 + 1)).interior V.carrier ↔ x ∉ endZone V {0} := fun {x} => by
    rw [← boundary_eq_endZone, ← ModelWithCorners.compl_interior, notMem_compl_iff]
  obtain ⟨X, _, _, _, _, j, -, hje, hjr⟩ := Canon.exists_interiorManifold_of_equiv
    (𝓡∂ (2 + 1)) V.carrier (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology V.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) _
  have : SecondCountableTopology X := hje.toIsEmbedding.secondCountableTopology
  have hX : Canon.manifoldInterior (2 + 1) X = univ := eq_univ_of_forall fun x =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩
  -- a bicollar in the interior over the part that is not very near the ends
  have hflat : ∀ y ∈ j ⁻¹' S, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)),
      y ∈ φ.source ∧ IsSideChart (m := 2) (j ⁻¹' S) (j ⁻¹' F) φ := fun y hy => by
    obtain ⟨φ, hφ, hφS⟩ := h.exists_chart (j y) hy (hjr ▸ mem_range_self y)
    have : Nonempty X := ⟨y⟩
    refine ⟨(hje.toOpenPartialHomeomorph j).trans φ, by simpa using hφ, fun z hz => ?_⟩
    simpa using hφS (j z) (by simpa using hz)
  have hC : IsCompact (j ⁻¹' (S \ endZone V (Iio (ε / 8)))) :=
    hje.isInducing.isCompact_preimage' (h.isClosed.sdiff (isOpen_endZone isOpen_Iio)).isCompact
      fun x hx => by
        rw [hjr, hinterior]
        exact fun h0 => hx.2
          (endZone_mono (singleton_subset_iff.2 (show (0 : ℝ) ∈ Iio (ε / 8) by simp [hε])) h0)
  obtain ⟨U, c, hU, hCU, hc, hc0, hcF⟩ :=
    FieldTheoryResults.RTDefect.exists_bicollar hX hC (preimage_mono sdiff_subset) hflat
  -- the bands over the zone of depths between `ε / 8` and `ε`
  let z : (((ι ⊕ ι') × Circle) × Ioo (ε / 8) ε) × ℝ → V.carrier := fun q =>
    endBand V e e' (Manifold.halfLineMk q.1.2, q.1.1, q.2)
  have hu : ∀ u : Ioo (ε / 8) ε, Manifold.halfLineCoord (Manifold.halfLineMk u) = u := fun u =>
    Manifold.halfLineCoord_mk_of_nonneg (by linarith [u.2.1])
  have hzj : ∀ q, ∃ y, j y = z q := fun q => by
    have : z q ∈ range j := by
      rw [hjr, hinterior, endBand_mem_endZone, hu]
      exact (by linarith [q.1.2.2.1] : (0 : ℝ) < q.1.2).ne'
    exact this
  choose z' hz' using hzj
  let re : (((ι ⊕ ι') × Circle) × Ioo (ε / 8) ε) × ℝ ≃ₜ
      Ioo (ε / 8) ε × (((ι ⊕ ι') × Circle) × ℝ) :=
    { toFun := fun q => (q.1.2, q.1.1, q.2)
      invFun := fun q => ((q.2.1, q.1), q.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hze : IsOpenEmbedding z := hb.comp (((isOpenEmbedding_halfLineMk (by linarith)).prodMap
    IsOpenEmbedding.id).comp re.isOpenEmbedding)
  have hz'e : IsOpenEmbedding z' := IsOpenEmbedding.of_comp z' hje
    (show IsOpenEmbedding (j ∘ z') by rwa [show j ∘ z' = z from funext hz'])
  have hzS : ∀ q, z' q ∈ j ⁻¹' S ↔ q.2 = 0 := fun q => by
    rw [mem_preimage, hz']
    exact h.endBand_mem_iff _ (by rw [hu]; exact q.1.2.2.2)
  have hmid : ∀ w, ∃ x : U, (x.1 : X) = z' (w, 0) := fun w =>
    ⟨⟨⟨z' (w, 0), (hzS _).2 rfl⟩, hCU _ ⟨(hzS (w, 0)).2 rfl, fun hw => by
      rw [hz', endBand_mem_endZone, hu] at hw
      linarith [w.2.2.1, (show (w.2 : ℝ) < ε / 8 from hw)]⟩⟩, rfl⟩
  choose mid hmid using hmid
  have hmidc : Continuous mid :=
    ((hz'e.continuous.comp (Continuous.prodMk_left 0)).congr fun w => (hmid w).symm).subtype_mk _
      |>.subtype_mk _
  have hmidi : Injective mid := fun v w hvw => congrArg Prod.fst
    (hz'e.injective ((hmid v).symm.trans ((congrArg (fun x : U => (x.1 : X)) hvw).trans (hmid w))))
  have hzone : ∀ x : U, j x.1 ∈ endZone V (Ioo (ε / 8) ε) → ∃ w, mid w = x := fun x hx => by
    obtain ⟨⟨u, a, r⟩, hq⟩ := h.exists_endBand _ x.1.2 (endZone_mono Ioo_subset_Iio_self hx)
    rw [← hq, endBand_mem_endZone] at hx
    obtain rfl : r = 0 := (h.endBand_mem_iff _ hx.2).1 (hq ▸ x.1.2)
    refine ⟨(a, ⟨_, hx⟩), Subtype.ext (Subtype.ext (hje.injective ?_))⟩
    rw [hmid, hz']
    show endBand V e e' (Manifold.halfLineMk (Manifold.halfLineCoord u), a, 0) = _
    rwa [Manifold.halfLineMk_coord]
  have hmide : IsOpenEmbedding mid := by
    have hval : IsEmbedding ((fun x : U => (x.1 : X)) ∘ mid) := by
      rw [show (fun x : U => (x.1 : X)) ∘ mid = fun w => z' (w, 0) from funext hmid]
      exact hz'e.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    refine ⟨IsEmbedding.of_comp hmidc (continuous_subtype_val.comp continuous_subtype_val) hval, ?_⟩
    have : range mid = (fun x : U => j x.1) ⁻¹' endZone V (Ioo (ε / 8) ε) := by
      ext x
      refine ⟨?_, hzone x⟩
      rintro ⟨w, rfl⟩
      show j (mid w).1.1 ∈ endZone V (Ioo (ε / 8) ε)
      rw [hmid, hz', endBand_mem_endZone, hu]
      exact w.2.2
    rw [this]
    exact (isOpen_endZone isOpen_Ioo).preimage
      (hje.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
  let d : (((ι ⊕ ι') × Circle) × Ioo (ε / 8) ε) × ℝ → X := fun q => c (mid q.1, q.2)
  have hde : IsOpenEmbedding d := hc.comp (hmide.prodMap IsOpenEmbedding.id)
  have hd0 : ∀ w, d (w, 0) = z' (w, 0) := fun w => (hc0 _).trans (hmid w)
  -- both have their positive halves on the side
  have hside : ∀ w, ∀ᶠ r in 𝓝[>] (0 : ℝ), z' (w, r) ∈ d '' {p | 0 < p.2} := fun w => by
    have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), z' (w, r) ∈ range d :=
      (((hz'e.continuous.comp (Continuous.prodMk_right w)).tendsto 0).mono_left
        nhdsWithin_le_nhds).eventually_mem
        (hde.isOpen_range.mem_nhds (by simp only [comp_apply, ← hd0]; exact mem_range_self _))
    filter_upwards [hr, (h.front (Manifold.halfLineMk w.2) w.1 (by rw [hu]; exact w.2.2.2)).1,
      self_mem_nhdsWithin] with r ⟨p, hp⟩ hF hpos
    refine ⟨p, ?_, hp⟩
    rcases lt_trichotomy p.2 0 with hn | h0 | hp0
    · exact absurd (show z' (w, r) ∈ j ⁻¹' F by rw [mem_preimage, hz']; exact hF)
        (hp ▸ ((hcF _ _).2 hn).1)
    · refine absurd ((hzS (w, r)).1 ?_) (ne_of_gt hpos)
      rw [← hp, show p = (p.1, 0) from Prod.ext rfl h0, hd0]
      exact (hzS _).2 rfl
    · exact hp0
  -- move one to the other over the middle depths
  let T : C(((ι ⊕ ι') × Circle) × Ioo (ε / 8) ε, I) :=
    ⟨fun w => projIcc 0 1 zero_le_one (min ((w.2 - ε / 6) * (30 / ε)) ((7 * ε / 8 - w.2) * (8 / ε))),
      continuous_projIcc.comp (by fun_prop)⟩
  have hT1 : ∀ w, (w.2 : ℝ) ∈ Icc (ε / 5) (3 * ε / 4) → (T w : ℝ) = 1 := fun w hw => by
    rw [show T w = 1 from projIcc_of_right_le zero_le_one (le_min ?_ ?_)]
    · rfl
    · rw [mul_div_assoc', le_div_iff₀ hε]; linarith [hw.1]
    · rw [mul_div_assoc', le_div_iff₀ hε]; linarith [hw.2]
  have hT0 : ∀ w, (w.2 : ℝ) ∉ Icc (ε / 6) (7 * ε / 8) → (T w : ℝ) = 0 := fun w hw => by
    rw [show T w = 0 from projIcc_of_le_left zero_le_one ?_]
    · rfl
    rcases not_and_or.1 hw with hw | hw <;> rw [not_le] at hw
    · exact (min_le_left _ _).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    · exact (min_le_right _ _).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hIcc : IsCompact ((↑) ⁻¹' Icc (ε / 6) (7 * ε / 8) : Set (Ioo (ε / 8) ε)) :=
    IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc fun x hx => by
      simp only [Subtype.range_coe, mem_Ioo]; constructor <;> linarith [hx.1, hx.2]
  have hTc : HasCompactSupport fun w => (T w : ℝ) :=
    HasCompactSupport.intro (isCompact_univ.prod hIcc) fun w hw =>
      hT0 w fun h' => hw ⟨mem_univ _, h'⟩
  obtain ⟨δ₀, g, hδ₀, hgc, hg0, hgmid, hgout, -, hg1⟩ :=
    exists_bicollar_motion d z' hde hz'e (fun w => (hd0 w).symm) hside T hTc
  have hfix : ∀ s (x : U), g s (c (x, 0)) = c (x, 0) := fun s x => by
    by_cases hx : ∃ w, mid w = x
    · obtain ⟨w, rfl⟩ := hx
      exact hgmid s w
    · refine hgout s _ ?_
      rintro (⟨p, -, hp⟩ | ⟨p, -, hp⟩)
      · exact hx ⟨p.1, congrArg Prod.fst (hc.injective hp)⟩
      · have hp0 : p.2 = 0 := (hzS p).1 (by rw [hp, hc0]; exact x.1.2)
        refine hx ⟨p.1, Subtype.ext (Subtype.ext ?_)⟩
        rw [hmid, show (p.1, (0 : ℝ)) = p from Prod.ext rfl hp0.symm, hp, hc0]
  let G : U × ℝ → V.carrier := fun p => j (g 1 (c p))
  have hG : IsOpenEmbedding G := hje.comp ((g 1).isOpenEmbedding.comp hc)
  have hG0 : ∀ x : U, G (x, 0) = j x.1 := fun x => by
    show j (g 1 (c (x, 0))) = _
    rw [hfix, hc0]
  -- restriction to the part off the ends
  let Y : Set V.carrier := S \ endZone V (Icc 0 (ε / 5))
  have hYj : ∀ y : Y, ∃ x : U, j x.1 = y := fun y => by
    have hy : (y : V.carrier) ∈ range j := by
      rw [hjr, hinterior]
      exact fun h0 => y.2.2 (endZone_mono (singleton_subset_iff.2 (show (0 : ℝ) ∈ Icc 0 (ε / 5) from ⟨le_rfl, by linarith⟩)) h0)
    obtain ⟨x, hx⟩ := hy
    refine ⟨⟨⟨x, ?_⟩, hCU _ ⟨?_, fun h' => ?_⟩⟩, hx⟩
    · rw [mem_preimage, hx]; exact y.2.1
    · show j x ∈ S; rw [hx]; exact y.2.1
    · rw [hx] at h'
      rcases h' with ⟨p, hp, hp'⟩ | ⟨p, hp, hp'⟩
      · exact y.2.2 (.inl ⟨p, ⟨Manifold.halfLineCoord_nonneg _, by
          linarith [(show Manifold.halfLineCoord p.1 < ε / 8 from hp)]⟩, hp'⟩)
      · exact y.2.2 (.inr ⟨p, ⟨Manifold.halfLineCoord_nonneg _, by
          linarith [(show Manifold.halfLineCoord p.1 < ε / 8 from hp)]⟩, hp'⟩)
  choose k hk using hYj
  have hke : IsOpenEmbedding k := by
    have hjx : IsEmbedding fun x : U => j x.1 :=
      hje.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
    have hv : IsEmbedding ((fun x : U => j x.1) ∘ k) := by
      rw [show (fun x : U => j x.1) ∘ k = Subtype.val from funext hk]
      exact IsEmbedding.subtypeVal
    have hkc : Continuous k := hjx.isInducing.continuous_iff.2 hv.continuous
    refine ⟨IsEmbedding.of_comp hkc hjx.continuous hv, ?_⟩
    have : range k = (fun x : U => j x.1) ⁻¹' (endZone V (Icc 0 (ε / 5)))ᶜ := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; show j (k y).1.1 ∈ (endZone V (Icc 0 (ε / 5)))ᶜ; rw [hk]; exact y.2.2,
        fun hx => ⟨⟨j x.1, x.1.2, hx⟩, hjx.injective (hk _)⟩⟩
    rw [this]
    exact (isClosed_endZone isClosed_Icc (fun _ h' => h'.2)).isOpen_compl.preimage hjx.continuous
  let c' : Y × ℝ → V.carrier := fun p => G (k p.1, p.2)
  have hc'e : IsOpenEmbedding c' := hG.comp (hke.prodMap IsOpenEmbedding.id)
  have hc'0 : ∀ y, c' (y, 0) = y := fun y => (hG0 _).trans (hk y)
  -- deep points stay away from the ends
  have hdeep : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ {y : Y | (y : V.carrier) ∉ endZone V (Iio (3 * ε / 4))},
      c' (y, r) ∉ endZone V (Icc 0 (2 * ε / 3)) := by
    refine IsCompact.eventually_forall_of_forall_eventually ?_ fun y hy => ?_
    · refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
      have himg : (Subtype.val '' {y : Y | (y : V.carrier) ∉ endZone V (Iio (3 * ε / 4))}) =
          S \ endZone V (Iio (3 * ε / 4)) := by
        ext x
        refine ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, hy⟩, fun hx => ⟨⟨x, hx.1, fun h' =>
          hx.2 (endZone_mono (fun t ht => show t < _ by linarith [ht.2]) h')⟩, hx.2, rfl⟩⟩
      rw [himg]
      exact (h.isClosed.sdiff (isOpen_endZone isOpen_Iio)).isCompact
    · have hcc : Continuous fun q : ℝ × Y => c' (q.2, q.1) :=
        hc'e.continuous.comp continuous_swap
      exact (hcc.tendsto (0, y)).eventually_mem
        ((isClosed_endZone isClosed_Icc fun _ h' => h'.2).isOpen_compl.mem_nhds <| by
          show c' (y, 0) ∉ _
          rw [hc'0]
          exact fun h' => hy (endZone_mono (fun t ht => show t < _ by linarith [ht.2]) h'))
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := Metric.eventually_nhds_iff.1 hdeep
  refine ⟨c', min δ₀ (δ₁ / 2), lt_min hδ₀ (half_pos hδ₁), hc'e, hc'0,
    fun p => hjr ▸ mem_range_self _, fun y => ?_, fun y u w r hy hu' hr => ?_,
    fun y hy r hr => ?_⟩
  · have hev := eventually_side_isotopy hc hgc hg0 hfix (k y)
    constructor
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r ⟨q, hq, hp, _⟩ hr
      show j (g 1 (c (k y, r))) ∈ F
      rw [← hq]
      exact ((hcF q.1 q.2).1 (hp hr)).1
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r ⟨q, hq, _, hn⟩ hr
      show j (g 1 (c (k y, r))) ∉ F
      rw [← hq]
      exact ((hcF q.1 q.2).2 (hn hr)).1
  · let v : ((ι ⊕ ι') × Circle) × Ioo (ε / 8) ε :=
      (w, ⟨Manifold.halfLineCoord u, by linarith [hu'.1], by linarith [hu'.2]⟩)
    have hkv : k y = mid v := Subtype.ext (Subtype.ext (hje.injective (by
      rw [hk, hmid, hz', hy]
      show _ = endBand V e e' (Manifold.halfLineMk (Manifold.halfLineCoord u), w, 0)
      rw [Manifold.halfLineMk_coord])))
    show j (g 1 (c (k y, r))) = _
    rw [hkv, show c (mid v, r) = d (v, r) from rfl,
      hg1 v r (by rw [hT1 v hu', mul_one]; exact hr.trans (min_le_left _ _)), hz']
    show endBand V e e' (Manifold.halfLineMk (Manifold.halfLineCoord u), w, r) = _
    rw [Manifold.halfLineMk_coord]
  · refine hδ₁s ?_ y hy
    rw [Real.dist_0_eq_abs]
    linarith [hr.trans (min_le_right _ _)]

end FieldTheoryResults.RTDefect

end

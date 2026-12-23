/-
Isotopies of a planar model, read in a chart of a piece of a surface.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarTransport
import Canon.Lemmas.BordismPresentation.Markings.Transport

/-!
# Isotopies pushed into a piece

A chart of a piece maps the rim of its disc with holes off the piece, so an isotopy of the disc
which fixes everything off the open part is, read in the chart, an isotopy of the surface.

## Main results

* `BordismPresentation.Markings.mem_open_of_apply_mem`: only open points go into the piece.
* `BordismPresentation.Markings.exists_pushHomeo`: an isotopy of the model pushed into a piece.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function
open Surface Surface.Planar

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {D : Set (Set S)} {V : Set S} {R : ℝ} {a : Finset ℂ}
  {φ : ℂ → S}

omit [IsManifold I ∞ S] in
/-- A point of a disc with holes is open or lies on one of the circles. -/
theorem mem_openHoledDisc_or_mem_circle {z : ℂ} (hz : z ∈ holedDisc R a) :
    z ∈ openHoledDisc R a ∨ ∃ C ∈ circles R a, z ∈ C := by
  rcases (mem_closedBall.1 hz.1).lt_or_eq with h | h
  · by_cases h' : ∃ c ∈ a, dist z c = 1 / 2
    · obtain ⟨c, hc, e⟩ := h'
      exact Or.inr ⟨_, Or.inr ⟨c, hc, rfl⟩, e⟩
    · refine Or.inl ⟨h, ?_⟩
      simp only [mem_iUnion, mem_closedBall, not_exists, not_le]
      intro c hc
      refine lt_of_le_of_ne (not_lt.1 fun hlt => hz.2 (mem_iUnion₂.2 ⟨c, hc, hlt⟩)) fun e => ?_
      exact h' ⟨c, hc, e.symm⟩
  · exact Or.inr ⟨_, Or.inl rfl, h⟩

/-- A chart maps only open points into its piece. -/
theorem mem_open_of_apply_mem (hφ : IsPieceChart X D V R a φ) {z : ℂ}
    (hz : z ∈ holedDisc R a) (h : φ z ∈ φ '' openHoledDisc R a) :
    z ∈ openHoledDisc R a := by
  refine (mem_openHoledDisc_or_mem_circle hz).resolve_right fun ⟨C, hC, hzC⟩ => ?_
  have hr := mem_region.1 (subset_region hφ.2.2.1 h)
  rcases (hφ.2.2.2.2.1 C hC).2 with hc | ⟨y, -, hy⟩
  · exact hr.2 _ hc (mem_image_of_mem φ hzC)
  · exact hr.1 (connectedComponentIn_subset _ _ (hy ▸ mem_image_of_mem φ hzC))

variable [FiniteDimensional ℝ E] [T2Space S]

/-- An isotopy of the model of an open piece which fixes everything off the open model, read in a
chart, is an isotopy of the surface supported in the piece. -/
theorem exists_pushHomeo_of_isOpen (hUo : IsOpen (φ '' openHoledDisc R a))
    (hφ : IsPieceChart X D V R a φ) {u : ℂ ≃ₜ ℂ}
    (hu : Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc R a)ᶜ) u 1) :
    ∃ h : homeoGroup X.orientation (∅ : Set S), IsIsotopy h ∧
      (∀ x ∉ φ '' openHoledDisc R a, (h : S ≃ₜ S) x = x) ∧
      ∀ z ∈ holedDisc R a, (h : S ≃ₜ S) (φ z) = φ (u z) := by
  classical
  have : CompactSpace S := X.compactSpace
  set O := openHoledDisc R a
  set K := holedDisc R a
  set U := φ '' O with hU
  obtain ⟨F, hF0, hF1, hFt⟩ := Homeomorph.isotopicThrough_iff.1 hu.symm
  choose k hk hkF using hFt
  have hkfix : ∀ t, ∀ z ∉ O, k t z = z := fun t z hz => hk t z hz
  have hkO : ∀ t, MapsTo (k t) O O := fun t z hz => by
    by_contra h
    rw [(k t).injective (hkfix t _ h)] at h
    exact h hz
  have hkK : ∀ t, MapsTo (k t) K K := fun t z hz => by
    by_cases h : z ∈ O
    · exact openHoledDisc_subset R _ (hkO t h)
    · rwa [hkfix t z h]
  let push : (ℂ ≃ₜ ℂ) → S → S := fun v x => if x ∈ U then φ (v (invFunOn φ O x)) else x
  have hout : ∀ v x, x ∉ U → push v x = x := fun v x hx => if_neg hx
  have hval : ∀ v : ℂ ≃ₜ ℂ, (∀ z ∉ O, v z = z) → ∀ z ∈ K, push v (φ z) = φ (v z) := by
    intro v hv z hz
    by_cases h : z ∈ O
    · show (if φ z ∈ U then _ else _) = _
      rw [if_pos (mem_image_of_mem φ h), hφ.2.1.leftInvOn_invFunOn h]
    · rw [hout v _ fun h' => h (mem_open_of_apply_mem hφ hz h'), hv z h]
  have hinv : ∀ v w : ℂ ≃ₜ ℂ, MapsTo v O O → (∀ z, w (v z) = z) → ∀ x,
      push w (push v x) = x := by
    intro v w hv hwv x
    by_cases hx : x ∈ U
    · obtain ⟨z, hz, rfl⟩ := hx
      show (if push v (φ z) ∈ U then _ else _) = _
      have e : push v (φ z) = φ (v z) := by
        show (if φ z ∈ U then _ else _) = _
        rw [if_pos (mem_image_of_mem φ hz), hφ.2.1.leftInvOn_invFunOn hz]
      rw [e, if_pos (mem_image_of_mem φ (hv hz)), hφ.2.1.leftInvOn_invFunOn (hv hz), hwv]
    · rw [hout v x hx, hout w x hx]
  have hkO' : ∀ t, MapsTo (k t).symm O O := fun t z hz => by
    by_contra h
    have := hkfix t _ h
    rw [(k t).apply_symm_apply] at this
    exact h (this ▸ hz)
  have hc : Continuous fun p : unitInterval × S => push (k p.1) p.2 := by
    have hK : IsCompact K := isCompact_holedDisc R _
    have hcov : ((univ : Set unitInterval) ×ˢ (φ '' K)) ∪ ((univ : Set unitInterval) ×ˢ Uᶜ) =
        univ := by
      refine eq_univ_of_forall fun p => ?_
      by_cases h : p.2 ∈ U
      · exact Or.inl ⟨trivial, image_mono (openHoledDisc_subset R _) h⟩
      · exact Or.inr ⟨trivial, h⟩
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_univ.prod (hK.image_of_continuousOn hφ.1).isClosed)
      (isClosed_univ.prod hUo.isClosed_compl)
    · let q : unitInterval × K → ↥((univ : Set unitInterval) ×ˢ (φ '' K)) := fun p =>
        ⟨(p.1, φ p.2), trivial, mem_image_of_mem φ p.2.2⟩
      have : CompactSpace K := isCompact_iff_compactSpace.1 hK
      have hqc : Continuous q :=
        (continuous_fst.prodMk (hφ.1.domRestrict.comp continuous_snd)).subtype_mk _
      have hqs : Surjective q := by
        intro y
        obtain ⟨z, hz, he⟩ := y.2.2
        exact ⟨(y.1.1, ⟨z, hz⟩), Subtype.ext (Prod.ext rfl he)⟩
      refine continuousOn_iff_continuous_domRestrict.2
        ((hqc.isClosedMap.isQuotientMap hqc hqs).continuous_iff.2 ?_)
      have h2 : Continuous fun p : unitInterval × K => φ (k p.1 p.2) := by
        refine hφ.1.comp_continuous ?_ fun p => hkK p.1 p.2.2
        refine (F.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).congr fun p => ?_
        exact (hkF p.1 p.2).symm
      exact h2.congr fun p => (hval _ (hkfix p.1) _ p.2.2).symm
    · exact continuousOn_snd.congr fun p hp => hout _ _ hp.2
  let P : unitInterval → S ≃ₜ S := fun t =>
    Continuous.homeoOfEquivCompactToT2
      (f := ⟨push (k t), push (k t).symm, hinv _ _ (hkO t) (k t).symm_apply_apply,
        hinv _ _ (hkO' t) (k t).apply_symm_apply⟩)
      (hc.comp (continuous_const.prodMk continuous_id))
  have hP0 : P 0 = 1 := Homeomorph.ext fun x => by
    show push (k 0) x = x
    by_cases hx : x ∈ U
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [hval _ (hkfix 0) z (openHoledDisc_subset R _ hz), hkF, hF0]
      rfl
    · exact hout _ x hx
  have hbd : ∀ x ∈ I.boundary S, x ∉ U := fun x hx hxU =>
    (mem_region.1 (subset_region hφ.2.2.1 hxU)).1 hx
  have hiso : Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S)) (P 1) 1 := by
    refine Homeomorph.IsotopicThrough.symm (Homeomorph.isotopicThrough_iff.2
      ⟨⟨fun p => P p.1 p.2, hc⟩, fun x => ?_, fun x => rfl, fun t =>
        ⟨P t, fun x hx => hout _ x (hbd x hx), fun x => rfl⟩⟩)
    show P 0 x = (1 : S ≃ₜ S) x
    rw [hP0]
  refine ⟨⟨P 1, mem_homeoGroup_of_isotopic hiso⟩, hiso, fun x hx => hout _ x hx, fun z hz => ?_⟩
  show push (k 1) (φ z) = _
  rw [hval _ (hkfix 1) z hz, hkF, hF1]

/-- An isotopy of the model of a piece cut along curves of a marking which fixes everything off
the open model, read in a chart, is an isotopy of the surface supported in the piece. -/
theorem exists_pushHomeo {M : Marking X} (hD : D ⊆ M.curves) (hφ : IsPieceChart X D V R a φ)
    {u : ℂ ≃ₜ ℂ} (hu : Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc R a)ᶜ) u 1) :
    ∃ h : homeoGroup X.orientation (∅ : Set S), IsIsotopy h ∧
      (∀ x ∉ φ '' openHoledDisc R a, (h : S ≃ₜ S) x = x) ∧
      ∀ z ∈ holedDisc R a, (h : S ≃ₜ S) (φ z) = φ (u z) :=
  exists_pushHomeo_of_isOpen (isOpen_of_isCutComponent M hD hφ.2.2.1) hφ hu

end BordismPresentation.Markings

/-
Ends which carry the group of the cut manifold fix their edges.
-/
import Canon.Bridge.Proofs.Manifold3.TopSurface.Product
import Canon.Lemmas.Manifold3.Hierarchy.SplittingMap

/-!
# Ends which carry the group of the cut manifold

Let a map cut a compact manifold along a collared surface.  A point near the surface tends to one
of the two points over its foot, so if both ends carry the group of the cut manifold then a loop
off the surface is a loop on it, moved along the collar: stabilisers of the ends of an edge fix
the edge.  This is impossible for the surface of a class that is not fibred.

## Main results

* `Manifold3.IsSplitting.smul_eq_of_smul_side_eq`
* `NormalSurfaces.Haken.Hierarchy.IsTopCutSurface.false_of_ends`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Manifold3.IsSplitting

private theorem conj_cast {Y : Type} [TopologicalSpace Y] {u v x y : Y} (hu : u = x) (hz : v = y)
    (o : Quotient x y) (e : Quotient y y) :
    ((o.cast hu hz).trans (e.cast hz hz)).trans (o.cast hu hz).symm =
      ((o.trans e).trans o.symm).cast hu hu := by
  subst hu hz
  simp

variable {X X' : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace X'] [T2Space X']
  [CompactSpace X'] {q : X' → X} {A B : Set X'} {C : Canon.TwoSidedCut X}
  (hq : IsSplitting q C.surface A B)

include hq

omit [T2Space X] [T2Space X'] [CompactSpace X'] in
/-- Over a point of the surface there is one point in each end. -/
theorem exists_pair_preimage {x : X} (hx : x ∈ C.surface) :
    ∃ u ∈ A, ∃ v ∈ B, q u = x ∧ q v = x ∧ q ⁻¹' {x} ⊆ {u, v} := by
  obtain ⟨u, hu, hux⟩ := hq.image_left.ge hx
  obtain ⟨v, hv, hvx⟩ := hq.image_right.ge hx
  refine ⟨u, hu, v, hv, hux, hvx, fun z hz => ?_⟩
  rcases hq.preimage_eq.le (show q z ∈ C.surface from (mem_singleton_iff.1 hz).symm ▸ hx)
    with h | h
  · exact .inl (hq.injOn_left h hu (hz.trans hux.symm))
  · exact .inr (hq.injOn_right h hv (hz.trans hvx.symm))

omit [T2Space X'] in
/-- Off the surface the map has a continuous inverse. -/
theorem exists_inverse_off :
    ∃ r : C(↥C.surfaceᶜ, X'), ∀ y, q (r y) = y := by
  let f : q ⁻¹' C.surfaceᶜ → ↥C.surfaceᶜ := C.surfaceᶜ.restrictPreimage q
  have hinj : Injective f := fun a b h =>
    Subtype.ext (hq.injOn_compl a.2 b.2 (congrArg Subtype.val h))
  have hsurj : Surjective f := fun y => by
    obtain ⟨z, hz⟩ := hq.surjective y
    exact ⟨⟨z, show q z ∈ _ from hz.symm ▸ y.2⟩, Subtype.ext hz⟩
  have hclosed : IsClosedMap f := hq.continuous.isClosedMap.restrictPreimage _
  let e := (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed
    hq.continuous.restrictPreimage hclosed
  exact ⟨⟨fun y => (e.symm y : X'), continuous_subtype_val.comp e.symm.continuous⟩,
    fun y => congrArg Subtype.val (e.apply_symm_apply y)⟩

/-- A point out along a fibre of the collar is joined in the cut space to a point over its foot by
a path over the fibre. -/
theorem exists_fibre_lift {a : ℝ} (ha : a ≠ 0) (s : C.surface) :
    ∃ (u : X') (z : X') (ρ : Path u z) (hu : q u = s) (hz : q z = C.collar (s, a)),
      u ∈ A ∪ B ∧ z ∉ A ∪ B ∧
        qmk (ρ.map hq.continuous) = (C.out s a).cast hu hz := by
  classical
  obtain ⟨r, hr⟩ := hq.exists_inverse_off
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁x, hu₂x, hsub⟩ := hq.exists_pair_preimage s.2
  let c : Set.Ioc (0 : ℝ) 1 → X' := fun t => r ⟨C.collar (s, a * t), fun h =>
    mul_ne_zero ha t.2.1.ne' (C.collar_mem_surface_iff.1 h)⟩
  have hc : Continuous c := r.continuous.comp (Continuous.subtype_mk
    (C.isOpenEmbedding.continuous.comp (by fun_prop)) _)
  have hqc : ∀ t, q (c t) = C.collar (s, a * t) := fun t => hr _
  have hev : ∀ O : Set X', IsOpen O → u₁ ∈ O → u₂ ∈ O →
      ∃ δ > 0, ∀ t : Set.Ioc (0 : ℝ) 1, (t : ℝ) < δ → c t ∈ O := fun O hO h₁ h₂ => by
    have hT : IsOpen ((q '' Oᶜ)ᶜ) := (hq.continuous.isClosedMap _ hO.isClosed_compl).isOpen_compl
    have hx : (s : X) ∈ (q '' Oᶜ)ᶜ := by
      rintro ⟨z, hz, hzx⟩
      rcases hsub hzx with rfl | rfl
      exacts [hz h₁, hz h₂]
    have hcont : Continuous fun t : ℝ => C.collar (s, a * t) :=
      C.isOpenEmbedding.continuous.comp (by fun_prop)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hT.preimage hcont) 0
      (by simpa [C.collar_zero] using hx)
    refine ⟨δ, hδ, fun t ht => by_contra fun hn => hball ?_ ⟨c t, hn, hqc t⟩⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos t.2.1]
    exact ht
  have hne : u₁ ≠ u₂ := fun h => disjoint_left.1 hq.disjoint hu₁ (h ▸ hu₂)
  obtain ⟨U₁, U₂, hU₁, hU₂, h₁, h₂, hU⟩ := t2_separation hne
  obtain ⟨δ, hδ, hδU⟩ := hev (U₁ ∪ U₂) (hU₁.union hU₂) (.inl h₁) (.inr h₂)
  let J : Set (Set.Ioc (0 : ℝ) 1) := Subtype.val ⁻¹' Iio δ
  have hJ : IsPreconnected J := IsInducing.subtypeVal.isPreconnected_image.1 (by
    rw [Subtype.image_preimage_coe]
    exact (OrdConnected.inter ordConnected_Ioc ordConnected_Iio).isPreconnected)
  obtain ⟨u, hu, hlim⟩ : ∃ u ∈ ({u₁, u₂} : Set X'),
      ∀ O : Set X', IsOpen O → u ∈ O →
        ∃ ε > 0, ∀ t : Set.Ioc (0 : ℝ) 1, (t : ℝ) < ε → c t ∈ O := by
    have hsplit := (hJ.image c hc.continuousOn).subset_or_subset hU₁ hU₂ hU
      (image_subset_iff.2 fun t ht => hδU t ht)
    rcases hsplit with h | h
    · refine ⟨u₁, .inl rfl, fun O hO hu => ?_⟩
      obtain ⟨ε, hε, hεO⟩ := hev (O ∪ U₂) (hO.union hU₂) (.inl hu) (.inr h₂)
      exact ⟨min ε δ, lt_min hε hδ, fun t ht =>
        (hεO t (ht.trans_le (min_le_left _ _))).resolve_right fun h' =>
           disjoint_left.1 hU (h ⟨t, ht.trans_le (min_le_right _ _), rfl⟩) h'⟩
    · refine ⟨u₂, .inr rfl, fun O hO hu => ?_⟩
      obtain ⟨ε, hε, hεO⟩ := hev (O ∪ U₁) (hO.union hU₁) (.inr h₁) (.inl hu)
      exact ⟨min ε δ, lt_min hε hδ, fun t ht =>
        (hεO t (ht.trans_le (min_le_left _ _))).resolve_right fun h' =>
           disjoint_left.1 hU h' (h ⟨t, ht.trans_le (min_le_right _ _), rfl⟩)⟩
  let F : I → X' := fun t => if h : (t : ℝ) = 0 then u else
    c ⟨t, lt_of_le_of_ne t.2.1 (Ne.symm h), t.2.2⟩
  have hF : Continuous F := continuous_iff_continuousAt.2 fun t => by
    by_cases ht : (t : ℝ) = 0
    · rw [ContinuousAt, show F t = u from dif_pos ht]
      refine (nhds_basis_opens u).tendsto_right_iff.2 fun O ⟨hu', hO⟩ => ?_
      obtain ⟨ε, hε, hεO⟩ := hlim O hO hu'
      filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds
        (show (t : ℝ) < ε by rw [ht]; exact hε)] with t' ht'
      by_cases h : (t' : ℝ) = 0
      · rwa [show F t' = u from dif_pos h]
      · rw [show F t' = c _ from dif_neg h]
        exact hεO _ ht'
    · have hopen : IsOpen {t' : I | (t' : ℝ) ≠ 0} := isOpen_ne.preimage continuous_subtype_val
      refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds ht)
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      refine (hc.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
        fun t' => ⟨lt_of_le_of_ne t'.1.2.1 (Ne.symm t'.2), t'.1.2.2⟩)).congr fun t' => ?_
      show _ = F t'.1
      simp only [F, dif_neg (show (t'.1 : ℝ) ≠ 0 from t'.2)]
      rfl
  have hux : q u = s := by rcases hu with rfl | rfl <;> assumption
  have hqF : ∀ t : I, q (F t) = C.collar (s, a * t) := fun t => by
    by_cases h : (t : ℝ) = 0
    · rw [show F t = u from dif_pos h, hux, h, mul_zero, C.collar_zero]
    · rw [show F t = c _ from dif_neg h, hqc]
  refine ⟨u, F 1, ⟨⟨F, hF⟩, dif_pos rfl, rfl⟩, hux, (hqF 1).trans (by simp), ?_, ?_, ?_⟩
  · rcases hu with rfl | rfl
    exacts [.inl hu₁, .inr hu₂]
  · rw [← hq.preimage_eq, mem_preimage, hqF, C.collar_mem_surface_iff]
    simpa using ha
  · rw [Canon.TwoSidedCut.out, ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg qmk (Path.ext (funext fun t => ?_))
    show q (F t) = C.fibrePath s 0 a t
    rw [hqF, C.fibrePath_apply, AffineMap.lineMap_apply_ring']
    congr 2
    ring

/-- **Ends which carry the group fix their edges.** -/
theorem smul_eq_of_smul_side_eq
    (hA : ∀ u : A, Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X')) u))
    (hB : ∀ u : B, Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X')) u))
    {x₀ : X} {a : ℝ} (ha : a ≠ 0) (g : FundamentalGroup X x₀) (e : Canon.Piece x₀ C.surface)
    (h : g • C.side ha e = C.side ha e) : g • e = e := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  obtain ⟨r, hr⟩ := hq.exists_inverse_off
  obtain ⟨u, z, ρ, hu, hz, huAB, hzAB, hρ⟩ := hq.exists_fibre_lift ha ⟨x, hx⟩
  rw [C.side_of, Canon.Piece.smul_of, Canon.Piece.of_eq_of_iff] at h
  obtain ⟨η, hη, heq⟩ := h
  have hzr : ∀ hy : C.collar (⟨x, hx⟩, a) ∈ C.surfaceᶜ, z = r ⟨_, hy⟩ := fun hy => by
    refine hq.injOn_compl ?_ ?_ (hz.trans (hr ⟨_, hy⟩).symm)
    · show q z ∈ C.surfaceᶜ
      rw [hz]; exact hy
    · rw [mem_preimage, hr]; exact hy
  let η' : Path z z :=
    ⟨⟨fun t => r ⟨η t, hη t⟩, r.continuous.comp (η.continuous.subtype_mk hη)⟩,
      (congrArg r (Subtype.ext η.source)).trans (hzr (η.source ▸ hη 0)).symm,
      (congrArg r (Subtype.ext η.target)).trans (hzr (η.source ▸ hη 0)).symm⟩
  have hη' : qmk (η'.map hq.continuous) = (qmk η).cast hz hz := by
    rw [← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun t => hr ⟨η t, hη t⟩))
  -- the loop at the foot lies in an end
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Path u u, (∀ t, ζ t ∈ A ∪ B) ∧
      qmk ((ρ.trans η').trans ρ.symm) = qmk ζ := by
    have key : ∀ (E : Set X') (hE : u ∈ E), Surjective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(E, X')) ⟨u, hE⟩) →
        ∃ ζ : Path u u, (∀ t, ζ t ∈ E) ∧ qmk ((ρ.trans η').trans ρ.symm) = qmk ζ :=
      fun E hE hsurj => by
      obtain ⟨δ, hδ⟩ := hsurj (FundamentalGroup.fromPath (qmk ((ρ.trans η').trans ρ.symm)))
      induction δ using Path.Homotopic.Quotient.ind with | mk l => ?_
      exact ⟨l.map continuous_subtype_val, fun t => (l t).2, hδ.symm⟩
    rcases huAB with h' | h'
    · obtain ⟨ζ, h1, h2⟩ := key A h' (hA _)
      exact ⟨ζ, fun t => .inl (h1 t), h2⟩
    · obtain ⟨ζ, h1, h2⟩ := key B h' (hB _)
      exact ⟨ζ, fun t => .inr (h1 t), h2⟩
  rw [Canon.Piece.smul_of, Canon.Piece.of_eq_of_iff]
  refine ⟨(ζ.map hq.continuous).cast hu.symm hu.symm, fun t => ?_, ?_⟩
  · exact hq.preimage_eq.ge (hζ.1 t)
  · have hpush : qmk (ζ.map hq.continuous) =
        (((C.out ⟨x, hx⟩ a).trans (qmk η)).trans (C.out ⟨x, hx⟩ a).symm).cast hu hu := by
      rw [← conj_cast hu hz, ← hρ, ← hη', ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
      exact ((congrArg (fun w => w.map ⟨q, hq.continuous⟩) hζ.2).symm.trans
        (congrArg qmk (by simp only [Path.map_trans]; rfl)))
    rw [Path.Homotopic.Quotient.mk_cast, hpush, Path.Homotopic.Quotient.cast_cast,
      Path.Homotopic.Quotient.cast_rfl_rfl]
    have := congrArg (fun w => w.trans (C.out ⟨x, hx⟩ a).symm) heq
    simpa [Path.Homotopic.Quotient.trans_assoc] using this

end Manifold3.IsSplitting

namespace NormalSurfaces.Haken.Hierarchy

open Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The two ends of the top cut do not both carry the group of what is left.** -/
theorem IsTopCutSurface.false_of_ends {M' : Type} [TopologicalSpace M'] [T2Space M']
    [CompactSpace M'] {S : Set M} (hS : IsTopCutSurface S) {C : TwoSidedCut M}
    (hC : C.surface = S) {q : M' → M} {A B : Set M'}
    (hq : Manifold3.IsSplitting q C.surface A B)
    (hA : ∀ u : A, Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M')) u))
    (hB : ∀ u : B, Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M')) u)) : False := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  obtain ⟨g, e, hne, h | h⟩ := hS.exists_smul_side_ne C hC x₀
  exacts [hne (hq.smul_eq_of_smul_side_eq hA hB _ g e h),
    hne (hq.smul_eq_of_smul_side_eq hA hB _ g e h)]

end NormalSurfaces.Haken.Hierarchy

end

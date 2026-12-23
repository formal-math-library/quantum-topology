/-
Two open sets that are stretched over a manifold of dimension five.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Compression
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Engulfing
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Skeleta
import Canon.Lemmas.StatementNotions.PLTopology.Embeddings

/-!
# Two open sets that are stretched over a manifold

A compact manifold of dimension five is the union of a set near a skeleton of dimension two and a
set near the dual skeleton.  The first is contained in the image of one open set, the second in the
image of the other one, if points, paths and discs can be moved into these open sets.

## Main results

* `KirbySiebenmann.exists_homeo_covering`: two open sets cover the manifold after one of them is
  moved.
-/

open Set Topology PLBlob PLTopology

namespace KirbySiebenmann

/-- The simplices that are faces of simplices with a given property form a complex. -/
theorem exists_subcomplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (p : Finset E → Prop) :
    ∃ J : Geometry.SimplicialComplex ℝ E, J.faces = {t ∈ K.faces | ∃ s ∈ K.faces, t ⊆ s ∧ p s} :=
  ⟨{ faces := {t ∈ K.faces | ∃ s ∈ K.faces, t ⊆ s ∧ p s}
     isRelLowerSet_faces := fun _ ⟨ht, s, hs, hts, hp⟩ => ⟨K.nonempty_of_mem_faces ht,
      fun _ hut hu => ⟨K.down_closed ht hut hu, s, hs, hut.trans hts, hp⟩⟩
     indep := fun hs => K.indep hs.1
     inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }, rfl⟩

/-- A finite complex of dimension `d` is thin. -/
theorem isThin_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hcard : ∀ s ∈ K.faces, s.card ≤ d + 1) : IsThin d K.space := by
  classical
  refine ⟨hK.toFinset.image fun s : Finset E => affineSpan ℝ (s : Set E), fun a ha => ?_,
    fun x hx => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
    have hs' := hK.mem_toFinset.1 hs
    have h1 := finrank_vectorSpan_image_finset_le ℝ id s (n := s.card - 1)
      (Nat.succ_pred_eq_of_pos (K.nonempty_of_mem_faces hs').card_pos).symm
    rw [Finset.image_id] at h1
    rw [direction_affineSpan]
    exact h1.trans (Nat.sub_le_of_le_add (hcard s hs'))
  · obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.1 hx
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (hK.mem_toFinset.2 hs),
      convexHull_subset_affineSpan _ hxs⟩

/-- A finite complex of dimension two whose simplices lie in `U` or avoid `D` and the boundary is
contained in the image of `U` under a homeomorphism that fixes `D`. -/
theorem exists_homeo_space_subset {W : Manifold 5} {U D : Set W} (hU : IsOpen U) (hD : IsClosed D)
    (hcomp : IsCompressible (D ∪ W.rim)ᶜ U) {m : ℕ} {P : Set (Fin m → ℝ)}
    (e : PLHomeo P W.carrier) (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (hK : K.faces.Finite)
    (hKP : K.space ⊆ P) (hcard : ∀ s ∈ K.faces, s.card ≤ 3)
    (hs : ∀ s ∈ K.faces, (∀ x : P, x.1 ∈ convexHull ℝ (s : Set (Fin m → ℝ)) → e x ∈ U) ∨
      ∀ x : P, x.1 ∈ convexHull ℝ (s : Set (Fin m → ℝ)) → e x ∈ (D ∪ W.rim)ᶜ) :
    ∃ h : W.Homeo W, (∀ x : P, x.1 ∈ K.space → e x ∈ h '' U) ∧
      ∃ C ⊆ (D ∪ W.rim)ᶜ, IsCompact C ∧ ∀ x ∉ C, h x = x := by
  have hrim : IsClosed W.rim := (isCompact_range W.isPL_incl.continuous).isClosed
  have hP : IsCompact P := isCompact_iff_compactSpace.2 e.toHomeomorph.symm.compactSpace
  have hKc : IsCompact K.space := hK.isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have := isCompact_iff_compactSpace.1 hKc
  let f : C(K.space, W) := ⟨fun x => e ⟨x, hKP x.2⟩,
    (map_continuous e).comp (continuous_subtype_val.subtype_mk _)⟩
  have hf {s : Finset (Fin m → ℝ)} {A : Set W}
      (h : ∀ x : P, x.1 ∈ convexHull ℝ (s : Set (Fin m → ℝ)) → e x ∈ A) :
      f '' {x | x.1 ∈ convexHull ℝ (s : Set (Fin m → ℝ))} ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact h _ hx
  obtain ⟨F, hF₀, hF₁, hF⟩ := exists_compression hcomp subset_rfl K hK hcard f
    fun s hsK => (hs s hsK).imp hf hf
  let r : range f → K.space := fun x => ⟨(e.symm x.1).1, by
    obtain ⟨_, y, rfl⟩ := x
    simp [f]⟩
  have hfr (x : range f) : f (r x) = x := by simp [f, r]
  have hr : Continuous r :=
    (continuous_subtype_val.comp ((map_continuous e.symm).comp continuous_subtype_val)).subtype_mk _
  let T : Set (Finset (Fin m → ℝ)) := {s ∈ K.faces | ∀ x : P,
    x.1 ∈ convexHull ℝ (s : Set (Fin m → ℝ)) → e x ∈ (D ∪ W.rim)ᶜ}
  obtain ⟨h, hX, C, hCO, hC, hhC⟩ := exists_homeo_subset_image (W := W) (O := (D ∪ W.rim)ᶜ) (U := U)
    (X := range f) (X₁ := ⋃ s ∈ T, f '' {x | x.1 ∈ convexHull ℝ (s : Set (Fin m → ℝ))})
    (hD.union hrim).isOpen_compl (disjoint_compl_left.mono_right subset_union_right) hU
    hcomp.isPathCompressible (isCompact_range f.continuous) (by
      obtain ⟨e', he'⟩ := exists_extension e
      refine ((isThin_space K hK hcard).image ((isPLOn_of_isCompact hP
        ((isPL_iff_isPLOn he').1 e.isPL)).mono hKP)).mono ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, x.2, he' ⟨x, hKP x.2⟩⟩)
    ((hK.subset (sep_subset _ _)).isCompact_biUnion fun s _ => IsCompact.image (IsClosed.isCompact
      ((s.finite_toSet.isClosed_convexHull (𝕜 := ℝ)).preimage continuous_subtype_val))
      f.continuous)
    (F.comp ⟨fun p => (p.1, r p.2), continuous_fst.prodMk (hr.comp continuous_snd)⟩)
    (fun x => (hF₀ _).trans (hfr x)) (fun x => hF₁ _) (fun t x hx => by
      obtain ⟨s, hsT, y, hy, hyx⟩ := mem_iUnion₂.1 hx
      have hry : r x = y := Subtype.ext (by simp [r, ← hyx, f])
      exact (hF s hsT.1).2 (hf hsT.2) t (r x) (hry ▸ hy)) (fun t x hx => by
      obtain ⟨s, hsK, hxs⟩ := K.mem_space_iff.1 (r x).2
      rcases hs s hsK with h | h
      · exact ((hF s hsK).1 (hf h) t (r x) hxs).trans (hfr x)
      · exact (hx (mem_iUnion₂.2 ⟨s, ⟨hsK, h⟩, r x, hxs, hfr x⟩)).elim)
  exact ⟨h, fun x hx => hX ⟨⟨x, hx⟩, rfl⟩, C, hCO, hC, hhC⟩

/-- A point deep inside a set is not near its complement. -/
theorem notMem_cthickening_compl {Y : Type*} [PseudoMetricSpace Y] {A : Set Y} {x : Y} {r ε : ℝ}
    (hr : 0 < r) (hε : ε < r) (h : Metric.ball x r ⊆ A) : x ∉ Metric.cthickening ε Aᶜ := by
  rw [Metric.mem_cthickening_iff, not_le]
  refine ((ENNReal.ofReal_lt_ofReal_iff hr).2 hε).trans_le (Metric.le_infEDist.2 fun y hy => ?_)
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (not_lt.1 fun hxy => hy (h (Metric.mem_ball'.2 hxy)))

/-- A point that is not near the complement of a set is deep inside it. -/
theorem ball_subset_of_notMem_cthickening {Y : Type*} [PseudoMetricSpace Y] {A : Set Y} {x : Y}
    {ε : ℝ} (h : x ∉ Metric.cthickening ε Aᶜ) : Metric.ball x ε ⊆ A := fun y hy =>
  by_contra fun hyA => h (Metric.mem_cthickening_of_dist_le x y _ _ hyA (Metric.mem_ball'.1 hy).le)

/-- One half of the covering: the part of a fine complex of dimension two that is not deep inside
`D'` is contained in the image of `U`. -/
theorem exists_homeo_near_subset {W : Manifold 5} {U D D' : Set W} (hU : IsOpen U)
    (hD : IsClosed D) (hDU : D ⊆ U) (hcomp : IsCompressible (D ∪ W.rim)ᶜ U) {ε δ : ℝ}
    (hδ : 2 * ε < δ) (hthick : Metric.thickening ε D ⊆ U)
    (hleb : ∀ x ∈ W.rim, Metric.ball x δ ⊆ interior D ∨ Metric.ball x δ ⊆ interior D') {m : ℕ}
    {P : Set (Fin m → ℝ)} (e : PLHomeo P W.carrier)
    (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (hK : K.faces.Finite) (hKP : K.space ⊆ P)
    (hs : ∀ s ∈ K.faces, s.card ≤ 3 ∧ ∀ x y : P, x.1 ∈ convexHull ℝ (s : Set (Fin m → ℝ)) →
      y.1 ∈ convexHull ℝ (s : Set (Fin m → ℝ)) → dist (e x) (e y) < ε) :
    ∃ h : W.Homeo W, (∀ x ∈ Metric.cthickening ε (interior D')ᶜ, (e.symm x).1 ∈ K.space →
      x ∈ h '' U) ∧ ∃ C ⊆ (D ∪ W.rim)ᶜ, IsCompact C ∧ ∀ x ∉ C, h x = x := by
  obtain ⟨J, hJ⟩ := exists_subcomplex K fun s => ∃ x : P,
    x.1 ∈ convexHull ℝ (s : Set (Fin m → ℝ)) ∧ e x ∈ Metric.cthickening ε (interior D')ᶜ
  have hJK : J.faces ⊆ K.faces := hJ.subset.trans (sep_subset _ _)
  have hJP : J.space ⊆ P := (biUnion_subset_biUnion_left hJK).trans hKP
  obtain ⟨h, hh, hC⟩ := exists_homeo_space_subset hU hD hcomp e J (hK.subset hJK) hJP
    (fun s hsJ => (hs s (hJK hsJ)).1) fun t ht => by
      rw [hJ] at ht
      obtain ⟨ht, s, hsK, hts, x₀, hx₀, hx₀D⟩ := ht
      have hmono := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 hts)
      refine or_iff_not_imp_right.2 fun hcon => ?_
      push Not at hcon
      obtain ⟨x₁, hx₁, hx₁D⟩ := hcon
      have hd (x : P) (hx : x.1 ∈ convexHull ℝ (t : Set (Fin m → ℝ))) : dist (e x) (e x₁) < ε :=
        (hs t ht).2 x x₁ hx hx₁
      rcases not_not.1 hx₁D with h | h
      · exact fun x hx => hthick (Metric.mem_thickening_iff.2 ⟨e x₁, h, hd x hx⟩)
      · have hε : 0 ≤ ε := dist_nonneg.trans (hd x₁ hx₁).le
        have hx₀₁ := (hs s hsK).2 x₀ x₁ hx₀ (hmono hx₁)
        refine (hleb _ h).elim (fun h' x hx => hDU (interior_subset (h' ?_))) fun h' => ?_
        · exact Metric.mem_ball.2 ((hd x hx).trans (by linarith))
        · refine absurd hx₀D (notMem_cthickening_compl (r := δ - ε) (by linarith) (by linarith)
            ((Metric.ball_subset_ball' ?_).trans h'))
          linarith
  refine ⟨h, fun x hx hxK => ?_, hC⟩
  obtain ⟨s, hsK, hxs⟩ := K.mem_space_iff.1 hxK
  simpa using hh (e.symm x) (J.mem_space_iff.2 ⟨s, hJ.superset ⟨hsK, s, hsK, subset_rfl, e.symm x,
    hxs, by simpa using hx⟩, hxs⟩)

/-- **Covering.**  Let `D` and `D'` be closed subsets of the open sets `U` and `V` whose interiors
cover the boundary.  If points, paths and discs off `D` can be moved into `U`, and those off `D'`
into `V`, then a piecewise-linear homeomorphism stretches `U` over everything that is not in `V`. -/
theorem exists_homeo_covering {W : Manifold 5} {U V D D' : Set W} (hU : IsOpen U) (hV : IsOpen V)
    (hD : IsClosed D) (hD' : IsClosed D') (hDU : D ⊆ U) (hDV : D' ⊆ V)
    (hrim : W.rim ⊆ interior D ∪ interior D') (hDU' : IsCompressible (D ∪ W.rim)ᶜ U)
    (hDV' : IsCompressible (D' ∪ W.rim)ᶜ V) :
    ∃ h : W.Homeo W, (∀ x, h x ∈ V ∨ x ∈ U) ∧ ∃ Z : Set W, IsCompact Z ∧ Disjoint Z W.rim ∧
      ∀ x ∉ Z, h x = x := by
  obtain ⟨δ, hδ, hleb⟩ : ∃ δ > 0, ∀ x ∈ W.rim,
      Metric.ball x δ ⊆ interior D ∨ Metric.ball x δ ⊆ interior D' := by
    obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (c := fun b : Bool =>
      bif b then interior D else interior D') (isCompact_range W.isPL_incl.continuous)
      (fun b => by cases b <;> exact isOpen_interior)
      fun x hx => mem_iUnion.2 ((hrim hx).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩)
    refine ⟨δ, hδ, fun x hx => ?_⟩
    obtain ⟨b, hb⟩ := h x hx
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  obtain ⟨η, hη, hηU⟩ := hD.isCompact.exists_thickening_subset_open hU hDU
  obtain ⟨η', hη', hηV⟩ := hD'.isCompact.exists_thickening_subset_open hV hDV
  obtain ⟨ε, hε, hεδ, hεη, hεη'⟩ : ∃ ε > 0, 2 * ε < δ ∧ ε ≤ η ∧ ε ≤ η' :=
    ⟨min (δ / 3) (min η η'), lt_min (by linarith) (lt_min hη hη'), by
      have := min_le_left (δ / 3) (min η η')
      linarith, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨m, P, e, K, L, hKL, hj⟩ := exists_skeleta W hε
  obtain ⟨hK, hKP, hKs⟩ := hKL K (Or.inl rfl)
  obtain ⟨hL, hLP, hLs⟩ := hKL L (Or.inr rfl)
  obtain ⟨f, hf, C₁, hC₁D, hC₁, hfC⟩ := exists_homeo_near_subset hU hD hDU hDU' hεδ
    ((Metric.thickening_mono hεη _).trans hηU) hleb e K hK hKP hKs
  obtain ⟨g, hg, C₂, hC₂D, hC₂, hgC⟩ := exists_homeo_near_subset hV hD' hDV hDV' hεδ
    ((Metric.thickening_mono hεη' _).trans hηV) (fun x hx => (hleb x hx).symm) e L hL hLP hLs
  have hDf : D ⊆ f '' U := fun x hx => ⟨x, hDU hx, hfC x fun h => hC₁D h (Or.inl hx)⟩
  have hDg : D' ⊆ g '' V := fun x hx => ⟨x, hDV hx, hgC x fun h => hC₂D h (Or.inl hx)⟩
  obtain ⟨j, hjC, Z, hZ, hZr, hjZ⟩ := hj (g '' V)ᶜ (f '' U)
    ((g.toHomeomorph.isOpenMap V hV).isClosed_compl.isCompact) (f.toHomeomorph.isOpenMap U hU) (by
      intro x hx
      by_cases hb : Metric.ball x ε ⊆ interior D
      · exact Or.inl (hb.trans (interior_subset.trans hDf))
      · have hxV : x ∉ interior D' := fun h => hx (hDg (interior_subset h))
        refine Or.inr ⟨fun hxL => hx (hg x (by_contra fun h =>
          hb (ball_subset_of_notMem_cthickening h)) hxL), ?_, fun y hy hyK => hf y ?_ hyK⟩
        · refine Set.disjoint_left.2 fun r hr hr' => (hleb r hr').elim (fun h => hb ?_) fun h => ?_
          · refine (Metric.ball_subset_ball' ?_).trans h
            have := Metric.mem_ball'.1 hr
            linarith
          · exact hxV (h (Metric.mem_ball'.2 ((Metric.mem_ball.1 hr).trans (by linarith))))
        · exact Metric.mem_cthickening_of_dist_le y x _ _ hxV (Metric.mem_ball.1 hy).le)
  refine ⟨(f.trans j.symm).trans g.symm, fun x => or_iff_not_imp_right.2 fun hx => ?_,
    C₁ ∪ C₂ ∪ Z, (hC₁.union hC₂).union hZ, ?_, fun x hx => ?_⟩
  · by_contra hxV
    have hC : j.symm (f x) ∈ (g '' V)ᶜ := fun ⟨v, hv, h⟩ => hxV (by simpa [← h] using hv)
    obtain ⟨u, hu, h⟩ := hjC (mem_image_of_mem j hC)
    exact hx (EquivLike.injective f (h.trans (j.apply_symm_apply _)) ▸ hu)
  · exact disjoint_union_left.2 ⟨disjoint_union_left.2
      ⟨disjoint_compl_left.mono hC₁D subset_union_right,
        disjoint_compl_left.mono hC₂D subset_union_right⟩, hZr⟩
  · have h₁ : f x = x := hfC x fun h => hx (Or.inl (Or.inl h))
    have h₂ : g.symm x = x := EquivLike.injective g
      ((g.apply_symm_apply x).trans (hgC x fun h => hx (Or.inl (Or.inr h))).symm)
    have h₃ : j.symm x = x := EquivLike.injective j
      ((j.apply_symm_apply x).trans (hjZ x fun h => hx (Or.inr h)).symm)
    simp [h₁, h₂, h₃]

end KirbySiebenmann

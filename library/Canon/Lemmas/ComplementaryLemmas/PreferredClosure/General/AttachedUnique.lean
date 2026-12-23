/-
Uniqueness of the exterior of a knot with a product attached.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.ClosedProduct
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.General.SeifertFraming
import Canon.Lemmas.FurtherTheory.HandleSlide.Regluing
import Canon.Lemmas.Surface.ClosedTypes.Uniqueness

/-!
# Uniqueness of the exterior of a knot with a product attached

In a closed oriented 3-manifold the product of a punctured torus and a circle is attached to the
exterior of a knot along the meridians and along the longitude given by a Seifert surface.  The
space does not depend on the tube, on the punctured torus or on the Seifert surface.

## Main results

* `PreferredClosure.IsProductAttached.exists_homeomorph`: a map of exteriors extends to the spaces.
* `PreferredClosure.IsProductAttached.nonempty_homeomorph`: the space is unique.
-/

open Set Topology Function
open scoped Manifold ContDiff

namespace ComplementaryLemmas.PreferredClosure

open GaugeAnalysis.KnotClosure FurtherProofs.InstantonKnot

/-- A reflection of the punctured torus reverses its boundary circle. -/
theorem exists_reflection : ∃ R : puncturedTorus ≃ₜ puncturedTorus,
    ∀ w, R (puncturedTorusCircle w) = puncturedTorusCircle w⁻¹ := by
  let R : Circle × Circle ≃ₜ Circle × Circle := (Homeomorph.refl _).prodCongr (.inv Circle)
  have h1 (v : ℂ) : R (squareChart v) = squareChart (starRingEnd ℂ v) := by
    have h2 : planeToSquare (starRingEnd ℂ v) = starRingEnd ℂ (planeToSquare v) := by
      simp [planeToSquare, squarePoint, squareRadius, neg_div]
    rw [squareChart, squareChart, h2, Complex.conj_re, Complex.conj_im, mul_neg, Circle.exp_neg]
    rfl
  have h3 (p : Circle × Circle) (hp : R p ∈ squareChart '' Metric.ball 0 1) :
      p ∈ squareChart '' Metric.ball 0 1 := by
    obtain ⟨v, hv, e⟩ := hp
    refine ⟨starRingEnd ℂ v, by simpa using hv, R.injective ?_⟩
    rw [h1, Complex.conj_conj, e]
  have hR (p : Circle × Circle) : R (R p) = p := Prod.ext rfl (inv_inv p.2)
  exact ⟨R.subtype fun p => not_congr ⟨fun h => h3 _ ((hR p).symm ▸ h), h3 p⟩, fun w =>
    Subtype.ext ((h1 w).trans (congrArg squareChart (Circle.coe_inv_eq_conj w).symm))⟩

/-- A surface of genus one with one boundary circle is the punctured torus, with its circle. -/
theorem exists_homeomorph_puncturedTorus {S : Type*} [TopologicalSpace S] {δ : Circle → S}
    (hS : Surface.IsOfType S 1 1 0) (hδ : IsEmbedding δ)
    (hr : range δ = TopManifold.boundary 2 S) :
    ∃ H : S ≃ₜ puncturedTorus, ∀ w, H (δ w) = puncturedTorusCircle w := by
  obtain ⟨H, ε, h⟩ := hS.exists_homeomorph_of_circles isOfType_puncturedTorus (γ := fun _ => δ)
    (δ := fun _ => puncturedTorusCircle) (fun _ => hδ.continuous) (fun _ => hδ.injective)
    (fun _ z => by
      have h1 : δ z ∈ TopManifold.boundary 2 S := hr ▸ mem_range_self z
      rwa [hS.topManifold_boundary_eq_setOf_not_isPlanarAt] at h1)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => isEmbedding_puncturedTorusCircle.continuous)
    (fun _ => isEmbedding_puncturedTorusCircle.injective)
    (fun _ z => not_isPlanarAt_puncturedTorus z)
    fun i j hij => absurd (Subsingleton.elim i j) hij
  obtain ⟨R, hR⟩ := exists_reflection
  rcases Int.units_eq_one_or (ε 0) with e | e
  · exact ⟨H, fun w => by rw [h 0, e, Units.val_one, zpow_one]⟩
  · exact ⟨H.trans R, fun w => by
      rw [Homeomorph.trans_apply, h 0, e, hR, Units.val_neg, Units.val_one, zpow_neg_one, inv_inv]⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {T T' : Knot.Tube K} {Y Y' S S' : Type*} [TopologicalSpace Y]
  [TopologicalSpace Y'] [TopologicalSpace S] [TopologicalSpace S'] [T2Space Y] [T2Space Y']
  {δ : Circle → S} {i : T.exterior → Y} {k : S × Circle → Y} {δ' : Circle → S'}
  {i' : T'.exterior → Y'} {k' : S' × Circle → Y'}

/-- A tube of a knot with one of the two directions of its meridians preserves orientation. -/
theorem exists_preservesOrientation [T2Space M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube K) :
    ∃ (A : Knot.Tube K) (σ : Circle ≃ₜ Circle), A.PreservesOrientation o ∧
      A.exterior = T.exterior ∧ (∀ t, A 0 (t, -1) = T 0 (t, -1)) ∧
        ∀ t (z : Circle), T 0 (t, z) = A 0 (t, σ z) := by
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves o
  refine ⟨T.conjOn c, if c 0 then .inv Circle else .refl _, hc, ?_, fun t => ?_, fun t z => ?_⟩
  · refine congrArg compl (iUnion_congr fun i => T.conjOn_image c i fun w w' hw h => ?_)
    rwa [mem_ball_zero_iff, ← hw, ← mem_ball_zero_iff]
  · rw [Knot.Tube.conjOn_apply]
    cases c 0
    · rfl
    · exact congrArg (fun w => T 0 (t, w)) (by simp : starRingEnd ℂ (-1) = -1)
  · rw [Knot.Tube.conjOn_apply]
    cases c 0
    · rfl
    · change _ = T 0 (t, starRingEnd ℂ (z⁻¹ : Circle))
      rw [Circle.coe_inv_eq_conj, Complex.conj_conj]

namespace IsProductAttached

/-- **A map of exteriors extends**: a homeomorphism of the manifold that carries the exteriors of
two tubes, their meridians and their longitudes to each other extends to the spaces with a product
attached. -/
theorem exists_homeomorph [CompactSpace M] [T2Space M] (h : IsProductAttached T δ i k)
    (h' : IsProductAttached T' δ' i' k') (Ξ : M ≃ₜ M) (σ : Circle ≃ₜ Circle)
    (hΞ : ∀ t (z : Circle), Ξ (T 0 (t, z)) = T' 0 (t, σ z))
    (hex : ∀ x, x ∈ T.exterior ↔ Ξ x ∈ T'.exterior) :
    ∃ (e : Y ≃ₜ Y') (H : S ≃ₜ S'), (∀ w, H (δ w) = δ' w) ∧
      (∀ x : T.exterior, e (i x) = i' ⟨Ξ x, (hex x).1 x.2⟩) ∧
      ∀ p z, e (k (p, z)) = k' (H p, σ z) := by
  obtain ⟨H₁, hH₁⟩ := exists_homeomorph_puncturedTorus h.isOfType h.isEmbedding_boundary
    h.range_boundary
  obtain ⟨H₂, hH₂⟩ := exists_homeomorph_puncturedTorus h'.isOfType h'.isEmbedding_boundary
    h'.range_boundary
  let H : S ≃ₜ S' := H₁.trans H₂.symm
  have hH (w : Circle) : H (δ w) = δ' w := H₂.symm_apply_eq.2 ((hH₁ w).trans (hH₂ w).symm)
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
  have : CompactSpace S := h.isOfType.compactSpace
  let s : C(T.exterior ⊕ S × Circle, Y) := ⟨Sum.elim i k,
    h.isEmbedding_exterior.continuous.sumElim h.isEmbedding_product.continuous⟩
  let s' : C(T.exterior ⊕ S × Circle, Y') := ⟨Sum.elim (fun x => i' ⟨Ξ x, (hex x).1 x.2⟩)
      fun p => k' (H p.1, σ p.2),
    (h'.isEmbedding_exterior.continuous.comp (by fun_prop)).sumElim
      (h'.isEmbedding_product.continuous.comp (by fun_prop))⟩
  have key (x : T.exterior) (p : S × Circle) :
      i x = k p ↔ i' ⟨Ξ x, (hex x).1 x.2⟩ = k' (H p.1, σ p.2) := by
    rw [h.eq_iff, h'.eq_iff]
    refine exists_congr fun t => ?_
    rw [← hH, H.injective.eq_iff, ← hΞ]
    exact and_congr_left' Ξ.injective.eq_iff.symm
  obtain ⟨e, he⟩ := FurtherTheory.HandleSlide.exists_homeomorph_of_fibres s s' (fun z => by
      rcases h.range_union.ge (mem_univ z) with ⟨x, rfl⟩ | ⟨p, rfl⟩
      exacts [⟨.inl x, rfl⟩, ⟨.inr p, rfl⟩])
    (fun z => by
      rcases h'.range_union.ge (mem_univ z) with ⟨y, rfl⟩ | ⟨⟨q, w⟩, rfl⟩
      · obtain ⟨x, hx⟩ := Ξ.surjective y.1
        exact ⟨.inl ⟨x, (hex x).2 (hx ▸ y.2)⟩, congrArg i' (Subtype.ext hx)⟩
      · exact ⟨.inr (H.symm q, σ.symm w), congrArg k' (by simp)⟩)
    (by
      rintro (x | p) (y | q)
      · refine h.isEmbedding_exterior.injective.eq_iff.trans
          (Iff.trans ?_ h'.isEmbedding_exterior.injective.eq_iff.symm)
        exact Subtype.ext_iff.trans (Ξ.injective.eq_iff.symm.trans Subtype.mk_eq_mk.symm)
      · exact key x q
      · exact eq_comm.trans ((key y p).trans eq_comm)
      · refine h.isEmbedding_product.injective.eq_iff.trans
          (Iff.trans ?_ h'.isEmbedding_product.injective.eq_iff.symm)
        rw [Prod.ext_iff, Prod.ext_iff]
        exact and_congr H.injective.eq_iff.symm σ.injective.eq_iff.symm)
  exact ⟨e, H, hH, fun x => he (.inl x), fun p z => he (.inr (p, z))⟩

/-- **The attached product is unique**: in a closed oriented 3-manifold two tubes of a knot whose
longitudes miss Seifert surfaces give the same space up to homeomorphism. -/
theorem nonempty_homeomorph {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [CompactSpace Z] [T2Space Z]
    (o : Manifold.Orientation (𝓡 3) Z) {K : Knot.Link (𝓡 3) Z 1} {T T' : Knot.Tube K} {i : T.exterior → Y} {i' : T'.exterior → Y'}
    (h : IsProductAttached T δ i k) (h' : IsProductAttached T' δ' i' k') {F F' : Set Z}
    (hF : Knot.IsSeifertSurface K F) (hT : ∀ t, T 0 (t, -1) ∉ F)
    (hF' : Knot.IsSeifertSurface K F') (hT' : ∀ t, T' 0 (t, -1) ∉ F') : Nonempty (Y ≃ₜ Y') := by
  obtain ⟨A, σ, hA, hAT, hA1, hσ⟩ := exists_preservesOrientation o T
  obtain ⟨B, τ, hB, hBT, hB1, hτ⟩ := exists_preservesOrientation o T'
  obtain ⟨Ξ, -, hΞ⟩ := exists_diffeomorph_of_isSeifertSurface hA hB hF
    (fun t => (hA1 t).symm ▸ hT t) hF' fun t => (hB1 t).symm ▸ hT' t
  have hex (x) : x ∈ T.exterior ↔ Ξ x ∈ T'.exterior := by
    rw [← hAT, ← hBT]
    refine not_congr (mem_iUnion.trans ((exists_congr fun j => ?_).trans mem_iUnion.symm))
    constructor
    · rintro ⟨⟨t, w⟩, hw, rfl⟩
      exact ⟨(t, w), hw, (hΞ j t w (mem_ball_zero_iff.1 hw.2).le).symm⟩
    · rintro ⟨⟨t, w⟩, hw, e⟩
      exact ⟨(t, w), hw, Ξ.injective ((hΞ j t w (mem_ball_zero_iff.1 hw.2).le).trans e)⟩
  exact ⟨(h.exists_homeomorph h' Ξ.toHomeomorph (σ.trans τ.symm) (fun t z => by
    change Ξ _ = _
    rw [hσ, hΞ _ _ _ (Circle.norm_coe _).le, hτ, Homeomorph.trans_apply,
      Homeomorph.apply_symm_apply]) hex).choose⟩

end IsProductAttached

end ComplementaryLemmas.PreferredClosure

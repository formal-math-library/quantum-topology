/-
Two compact 3-manifolds glued along a surface lying in their boundaries.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamSide
import Canon.Lemmas.HomologyCylinder.CylinderModel
import Canon.Lemmas.HomologyCylinder.Gluing
import Canon.Lemmas.Topology.GluedSpace

/-!
# Gluing along a surface in the boundary

Let `P` be covered by embedded copies of two compact 3-manifolds `A`, `B` which meet exactly in
the points `α x = β x` of surfaces `α`, `β` in their boundaries, the boundary circles of which
have outer collars.  Then `P` is a compact 3-manifold, and its boundary consists of the parts of
`∂A` and `∂B` outside the interior of the seam.

Route: the proof for two homology cylinders, on the coordinates of `IsSeamSide`.

## Main definitions and results

* `FiniteTypeFoundations.IsSeamGluing α β jA jB`: the hypotheses.
* `FiniteTypeFoundations.exists_isSeamGluing`: the glued space exists.
* `FiniteTypeFoundations.IsSeamGluing.exists_homeomorph`: it is unique.
* `FiniteTypeFoundations.IsSeamGluing.isTopologicalManifold`: it is a manifold, with that boundary.
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- An interior point of a surface in the boundary has a chart of the product with the line in
which the coordinate of index `0` is that of the line. -/
theorem IsSeamSide.exists_productChart {F A : Type} [TopologicalSpace F] [TopologicalSpace A]
    {α : C(F, A)} (h : IsSeamSide α) {x : F} (hx : x ∉ boundary 2 F) :
    ∃ Θ : OpenPartialHomeomorph (F × ℝ) (EuclideanSpace ℝ (Fin 3)),
      (∀ t, (x, t) ∈ Θ.source) ∧ ∀ p ∈ Θ.source, p.1 ∉ boundary 2 F ∧ Θ p 0 = p.2 := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), x ∈ Ψ.source := by
    by_contra hc
    exact hx ((h.isTopologicalManifold_surface.mem_boundary_iff x).2 hc)
  refine ⟨((Ψ.restrOpen (boundary 2 F)ᶜ h.isClosed_boundary_surface.isOpen_compl).prod
    (OpenPartialHomeomorph.refl ℝ)).transHomeomorph (consCoord 2), fun t => ⟨⟨hΨ, hx⟩, trivial⟩,
    fun p hp => ⟨hp.1.2, consCoord_apply_zero 2 _⟩⟩

/-- A space covered by embedded copies of two compact 3-manifolds which meet exactly in the
identified points of the surfaces `α`, `β` in their boundaries. -/
structure IsSeamGluing {F A B P : Type} [TopologicalSpace F] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace P] (α : C(F, A)) (β : C(F, B)) (jA : C(A, P))
    (jB : C(B, P)) : Prop where
  /-- The surface in the first piece. -/
  left : IsSeamSide α
  /-- The surface in the second piece. -/
  right : IsSeamSide β
  /-- The space is Hausdorff. -/
  t2Space : T2Space P
  /-- The first piece is embedded. -/
  injective_left : Function.Injective jA
  /-- The second piece is embedded. -/
  injective_right : Function.Injective jB
  /-- The pieces cover. -/
  range_union : range jA ∪ range jB = univ
  /-- The identified points agree. -/
  glue : ∀ x, jA (α x) = jB (β x)
  /-- There are no other common points. -/
  meet : ∀ u v, jA u = jB v → ∃ x, u = α x ∧ v = β x

/-- **The glued space exists.** -/
theorem exists_isSeamGluing {F A B : Type} [TopologicalSpace F] [TopologicalSpace A]
    [TopologicalSpace B] {α : C(F, A)} {β : C(F, B)} (hα : IsSeamSide α) (hβ : IsSeamSide β) :
    ∃ (P : Type) (_ : TopologicalSpace P) (jA : C(A, P)) (jB : C(B, P)),
      IsSeamGluing α β jA jB := by
  have := hα.compactSpace
  have := hβ.compactSpace
  have := hα.compactSpace_surface
  have := hα.isTopologicalManifold.t2Space
  have := hβ.isTopologicalManifold.t2Space
  have ha : IsClosedEmbedding α := α.continuous.isClosedEmbedding hα.isEmbedding.injective
  have hb : IsClosedEmbedding β := β.continuous.isClosedEmbedding hβ.isEmbedding.injective
  exact ⟨GluedSpace α β, inferInstance, ⟨GluedSpace.inl α β, GluedSpace.continuous_inl⟩,
    ⟨GluedSpace.inr α β, GluedSpace.continuous_inr⟩, hα, hβ, GluedSpace.t2Space ha hb,
    GluedSpace.inl_injective ha.injective hb.injective,
    GluedSpace.inr_injective ha.injective hb.injective,
    eq_univ_of_forall fun z => (GluedSpace.exists_inl_or_inr z).imp (fun ⟨p, hp⟩ => ⟨p, hp.symm⟩)
      fun ⟨q, hq⟩ => ⟨q, hq.symm⟩,
    GluedSpace.inl_seam, fun _ _ e => (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 e⟩

namespace IsSeamGluing

variable {F A B P : Type} [TopologicalSpace F] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace P] {α : C(F, A)} {β : C(F, B)} {jA : C(A, P)} {jB : C(B, P)}
  (h : IsSeamGluing α β jA jB)

include h

/-- The first piece is closed and embedded. -/
theorem isClosedEmbedding_left : IsClosedEmbedding jA :=
  have := h.left.compactSpace
  have := h.t2Space
  jA.continuous.isClosedEmbedding h.injective_left

/-- The second piece is closed and embedded. -/
theorem isClosedEmbedding_right : IsClosedEmbedding jB :=
  have := h.right.compactSpace
  have := h.t2Space
  jB.continuous.isClosedEmbedding h.injective_right

/-- The space is compact. -/
theorem compactSpace : CompactSpace P :=
  have := h.left.compactSpace
  have := h.right.compactSpace
  ⟨h.range_union ▸ (isCompact_range jA.continuous).union (isCompact_range jB.continuous)⟩

/-- The two sides can be interchanged. -/
theorem symm : IsSeamGluing β α jB jA where
  left := h.right
  right := h.left
  t2Space := h.t2Space
  injective_left := h.injective_right
  injective_right := h.injective_left
  range_union := (union_comm _ _).trans h.range_union
  glue x := (h.glue x).symm
  meet u v e := (h.meet v u e.symm).imp fun _ hx => hx.symm

/-- **Glued spaces of the same data are homeomorphic** compatibly with the pieces. -/
theorem exists_homeomorph {Q : Type} [TopologicalSpace Q] {kA : C(A, Q)} {kB : C(B, Q)}
    (h' : IsSeamGluing α β kA kB) :
    ∃ e : P ≃ₜ Q, (∀ u, e (jA u) = kA u) ∧ ∀ v, e (jB v) = kB v := by
  have := h.left.compactSpace
  have := h.right.compactSpace
  have := h.t2Space
  have := h'.t2Space
  let e₁ := GluedSpace.homeomorphOfCover h.glue jA.continuous jB.continuous h.injective_left
    h.injective_right h.meet h.range_union
  let e₂ := GluedSpace.homeomorphOfCover h'.glue kA.continuous kB.continuous h'.injective_left
    h'.injective_right h'.meet h'.range_union
  refine ⟨e₁.symm.trans e₂, fun u => ?_, fun v => ?_⟩
  · rw [Homeomorph.trans_apply, show jA u = e₁ (GluedSpace.inl α β u) from rfl,
      e₁.symm_apply_apply]
    rfl
  · rw [Homeomorph.trans_apply, show jB v = e₁ (GluedSpace.inr α β v) from rfl,
      e₁.symm_apply_apply]
    rfl

/-- A set is open when its traces on both pieces are. -/
theorem isOpen_of_preimage {O : Set P} (hA : IsOpen (jA ⁻¹' O)) (hB : IsOpen (jB ⁻¹' O)) :
    IsOpen O := by
  have e : Oᶜ = jA '' (jA ⁻¹' O)ᶜ ∪ jB '' (jB ⁻¹' O)ᶜ := by
    rw [← preimage_compl, ← preimage_compl, image_preimage_eq_inter_range,
      image_preimage_eq_inter_range, ← inter_union_distrib_left, h.range_union, inter_univ]
  rw [← isClosed_compl_iff, e]
  exact (h.isClosedEmbedding_left.isClosedMap _ hA.isClosed_compl).union
    (h.isClosedEmbedding_right.isClosedMap _ hB.isClosed_compl)

/-- A union of images of open sets is open when they contain the same seam points. -/
theorem isOpen_union_image {U : Set A} {V : Set B} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ x, α x ∈ U ↔ β x ∈ V) : IsOpen (jA '' U ∪ jB '' V) := by
  refine h.isOpen_of_preimage ?_ ?_
  · convert hU using 1
    ext u
    refine ⟨?_, fun hu => Or.inl ⟨u, hu, rfl⟩⟩
    rintro (⟨u', hu', e⟩ | ⟨v, hv, e⟩)
    · exact h.injective_left e ▸ hu'
    · obtain ⟨x, rfl, rfl⟩ := h.meet u v e.symm
      exact (hUV x).2 hv
  · convert hV using 1
    ext v
    refine ⟨?_, fun hv => Or.inr ⟨v, hv, rfl⟩⟩
    rintro (⟨u, hu, e⟩ | ⟨v', hv', e⟩)
    · obtain ⟨x, rfl, rfl⟩ := h.meet u v e
      exact (hUV x).1 hu
    · exact h.injective_right e ▸ hv'

/-- A point of the seam over the interior of the surface has a chart avoiding the bounding
plane. -/
theorem exists_chart_seam {x : F} (hx : x ∉ boundary 2 F) :
    ∃ Φ : OpenPartialHomeomorph P (EuclideanHalfSpace 3),
      jA (α x) ∈ Φ.source ∧ (Φ (jA (α x))).1 0 ≠ 0 := by
  classical
  have := h.t2Space
  have := h.left.compactSpace_surface
  obtain ⟨H, hH, hH0, hHi, hHo⟩ := h.left.exists_sideCollar
  obtain ⟨H', hH', hH'0, hH'i, hH'o⟩ := h.right.exists_sideCollar
  let pos : Icc (-1 / 2 : ℝ) (1 / 2) → I := fun t => projIcc 0 1 zero_le_one |(t : ℝ)|
  have hposc : Continuous pos :=
    continuous_projIcc.comp (continuous_abs.comp continuous_subtype_val)
  have hpos : ∀ t, (pos t : ℝ) = |(t : ℝ)| := fun t => by
    show ((projIcc 0 1 zero_le_one |(t : ℝ)| : I) : ℝ) = _
    rw [projIcc_of_mem _ ⟨abs_nonneg _, abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩]
  let E : C(F × Icc (-1 / 2 : ℝ) (1 / 2), P) :=
    ⟨fun p => if (p.2 : ℝ) ≤ 0 then jA (H (p.1, pos p.2)) else jB (H' (p.1, pos p.2)),
      continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
        (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
        fun p hp => by
          have : pos p.2 = 0 := Subtype.ext (by rw [hpos, hp, abs_zero]; rfl)
          rw [this, hH0, hH'0]
          exact h.glue p.1⟩
  have hEi : Function.Injective E := by
    have hcross : ∀ (p q : F × Icc (-1 / 2 : ℝ) (1 / 2)), (p.2 : ℝ) ≤ 0 →
        ¬(q.2 : ℝ) ≤ 0 → E p ≠ E q := fun p q hp hq e => by
      simp only [E, ContinuousMap.coe_mk, if_pos hp, if_neg hq] at e
      obtain ⟨y, -, e₂⟩ := h.meet _ _ e
      have := congrArg Subtype.val (hH'i _ y e₂)
      simp only [hpos, Icc.coe_zero, abs_eq_zero] at this
      exact hq this.le
    intro p q e
    by_cases hp : (p.2 : ℝ) ≤ 0 <;> by_cases hq : (q.2 : ℝ) ≤ 0
    · simp only [E, ContinuousMap.coe_mk, if_pos hp, if_pos hq] at e
      obtain ⟨e₁, e₂⟩ := Prod.mk_inj.1 (hH.injective (h.injective_left e))
      have e₃ := congrArg Subtype.val e₂
      rw [hpos, hpos, abs_of_nonpos hp, abs_of_nonpos hq, neg_inj] at e₃
      exact Prod.ext e₁ (Subtype.ext e₃)
    · exact absurd e (hcross p q hp hq)
    · exact absurd e.symm (hcross q p hq hp)
    · simp only [E, ContinuousMap.coe_mk, if_neg hp, if_neg hq] at e
      obtain ⟨e₁, e₂⟩ := Prod.mk_inj.1 (hH'.injective (h.injective_right e))
      have e₃ := congrArg Subtype.val e₂
      rw [hpos, hpos, abs_of_pos (not_le.1 hp), abs_of_pos (not_le.1 hq)] at e₃
      exact Prod.ext e₁ (Subtype.ext e₃)
  let W : Set (F × ℝ) := {p | p.1 ∉ boundary 2 F ∧ |p.2| < 1 / 2}
  let ι : W → F × Icc (-1 / 2 : ℝ) (1 / 2) := fun p =>
    (p.1.1, ⟨p.1.2, by linarith [(abs_lt.1 p.2.2).1], (abs_lt.1 p.2.2).2.le⟩)
  have hι : IsEmbedding ι := by
    refine IsEmbedding.of_comp (g := fun q => (q.1, (q.2 : ℝ))) ?_ (by fun_prop)
      IsEmbedding.subtypeVal
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  have he : IsOpenEmbedding (E ∘ ι) := by
    refine ⟨(E.continuous.isClosedEmbedding hEi).isEmbedding.comp hι, ?_⟩
    let A : Set (F × I) := {q | q.1 ∉ boundary 2 F ∧ (q.2 : ℝ) < 1 / 2}
    have hA : IsOpen A := (h.left.isClosed_boundary_surface.isOpen_compl.preimage continuous_fst).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    have hsub : A ⊆ {q | q.1 ∉ boundary 2 F ∧ (q.2 : ℝ) < 1} := fun q hq =>
      ⟨hq.1, hq.2.trans (by norm_num)⟩
    have key := h.isOpen_union_image (isOpen_image_of_subset_of_isClosedEmbedding hH hHo hA hsub)
      (isOpen_image_of_subset_of_isClosedEmbedding hH' hH'o hA hsub) fun y => by
        constructor <;> rintro ⟨⟨z, t⟩, ht, e⟩
        · obtain rfl : t = 0 := hHi (z, t) y e
          rw [hH0] at e
          exact ⟨(z, 0), ht, (hH'0 z).trans (h.left.isEmbedding.injective e ▸ rfl)⟩
        · obtain rfl : t = 0 := hH'i (z, t) y e
          rw [hH'0] at e
          exact ⟨(z, 0), ht, (hH0 z).trans (h.right.isEmbedding.injective e ▸ rfl)⟩
    convert key using 1
    ext z
    constructor
    · rintro ⟨⟨⟨y, t⟩, hy, ht⟩, rfl⟩
      have hm : (y, pos (ι ⟨(y, t), hy, ht⟩).2) ∈ A := ⟨hy, by rw [hpos]; exact ht⟩
      by_cases h0 : t ≤ 0
      · exact Or.inl ⟨_, ⟨_, hm, rfl⟩, (if_pos h0).symm⟩
      · exact Or.inr ⟨_, ⟨_, hm, rfl⟩, (if_neg h0).symm⟩
    · rintro (⟨_, ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩, rfl⟩)
      · refine ⟨⟨(y, -(t : ℝ)), hy, by rwa [abs_neg, abs_of_nonneg t.2.1]⟩, ?_⟩
        refine (if_pos (neg_nonpos.2 t.2.1)).trans ?_
        exact congrArg (fun r => jA (H (y, r))) (Subtype.ext (by
          rw [hpos]; exact (abs_neg _).trans (abs_of_nonneg t.2.1)))
      · refine ⟨⟨(y, (t : ℝ)), hy, by rwa [abs_of_nonneg t.2.1]⟩, ?_⟩
        rcases t.2.1.lt_or_eq with ht0 | ht0
        · refine (if_neg (not_le.2 ht0)).trans ?_
          exact congrArg (fun r => jB (H' (y, r))) (Subtype.ext (by
            rw [hpos]; exact abs_of_nonneg t.2.1))
        · obtain rfl : t = 0 := Subtype.ext ht0.symm
          refine (if_pos le_rfl).trans ?_
          rw [hH'0, ← h.glue, ← hH0]
          exact congrArg (fun r => jA (H (y, r))) (Subtype.ext (by
            rw [hpos]; exact abs_zero))
  let w₀ : W := ⟨(x, 0), hx, by norm_num⟩
  have hw₀ : E (ι w₀) = jA (α x) := by
    refine (if_pos le_rfl).trans ?_
    rw [show pos (ι w₀).2 = 0 from Subtype.ext (by rw [hpos]; exact abs_zero), hH0]
  obtain ⟨Θ, hΘ, hΘ0⟩ := h.left.exists_productChart hx
  let T : (F × ℝ) ≃ₜ (F × ℝ) :=
    (Homeomorph.refl _).prodCongr (Homeomorph.addRight 1)
  obtain ⟨Φ, hΦ, hΦ0⟩ := exists_halfSpace_chart_of_ambient
    ((T.toOpenPartialHomeomorph.trans Θ).restrOpen {p | |p.2| < 1 / 2}
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)) W
    (fun p hp => by
      have h0 := hΘ0 (p.1, p.2 + 1) hp.1.2
      show p ∈ W ↔ 0 ≤ Θ (p.1, p.2 + 1) 0
      rw [h0.2]
      exact ⟨fun _ => by linarith [(abs_lt.1 (show |p.2| < 1 / 2 from hp.2)).1], fun _ => ⟨h0.1, hp.2⟩⟩) w₀
    ⟨⟨trivial, hΘ 1 |> fun a => by simpa [T, w₀] using a⟩, show |(0 : ℝ)| < 1 / 2 by norm_num⟩
  have : Nonempty W := ⟨w₀⟩
  refine ⟨(he.toOpenPartialHomeomorph _).symm.trans Φ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨w₀, trivial, hw₀⟩, ?_⟩
    rw [mem_preimage, ← hw₀, show E (ι w₀) = (E ∘ ι) w₀ from rfl,
      he.toOpenPartialHomeomorph_left_inv]
    exact hΦ
  · rw [← hw₀, show E (ι w₀) = (E ∘ ι) w₀ from rfl, OpenPartialHomeomorph.trans_apply,
      he.toOpenPartialHomeomorph_left_inv, hΦ0]
    show Θ (x, (0 : ℝ) + 1) 0 ≠ 0
    rw [(hΘ0 _ (hΘ _)).2, zero_add]
    exact one_ne_zero

/-- A point of the boundary of the seam has a chart sending it to the bounding plane. -/
theorem exists_chart_corner {x : F} (hx : x ∈ boundary 2 F) :
    ∃ Φ : OpenPartialHomeomorph P (EuclideanHalfSpace 3),
      jA (α x) ∈ Φ.source ∧ (Φ (jA (α x))).1 0 = 0 := by
  classical
  have := h.t2Space
  have := h.left.compactSpace_surface
  obtain ⟨c, hc, hc0, hcY, hcop⟩ := exists_boundaryCollar h.left.isTopologicalManifold_surface
  obtain ⟨G, hG, hG0, hGi, hGo⟩ := h.left.exists_cornerCollar hc hc0
  obtain ⟨G', hG', hG'0, hG'i, hG'o⟩ := h.right.exists_cornerCollar hc hc0
  let K : Type := ↥(boundary 2 F) × (Icc (-1 / 2 : ℝ) (1 / 2) × Icc (0 : ℝ) (1 / 2))
  have : CompactSpace ↥(boundary 2 F) := isCompact_iff_compactSpace.1 h.left.isClosed_boundary_surface.isCompact
  -- corner coordinates of the point with abscissa `s` and height `u`
  let co : K → (↥(boundary 2 F) × Icc (-1 : ℝ) 1) × I := fun p =>
    ((p.1, projIcc (-1 : ℝ) 1 (by norm_num) ((p.2.2 : ℝ) - |(p.2.1 : ℝ)|)),
      projIcc 0 1 zero_le_one (min (p.2.2 : ℝ) |(p.2.1 : ℝ)|))
  have hcoc : Continuous co := by
    refine (continuous_fst.prodMk ?_).prodMk ?_ <;>
      exact continuous_projIcc.comp (by fun_prop)
  have hcob : ∀ p : K, ((co p).1.2 : ℝ) = (p.2.2 : ℝ) - |(p.2.1 : ℝ)| ∧
      ((co p).2 : ℝ) = min (p.2.2 : ℝ) |(p.2.1 : ℝ)| := fun p => by
    have h1 : |(p.2.1 : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith [p.2.1.2.1], p.2.1.2.2⟩
    constructor
    · simp only [co]
      rw [projIcc_of_mem _ ⟨by linarith [p.2.2.2.1], by linarith [p.2.2.2.2, abs_nonneg (p.2.1 : ℝ)]⟩]
    · simp only [co]
      rw [projIcc_of_mem _ ⟨le_min p.2.2.2.1 (abs_nonneg _),
        (min_le_left _ _).trans (by linarith [p.2.2.2.2])⟩]
  let E : C(K, P) :=
    ⟨fun p => if (p.2.1 : ℝ) ≤ 0 then jA (G (co p)) else jB (G' (co p)),
      continuous_if_le (by fun_prop) continuous_const
        (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
        fun p hp => by
          have h2 : (co p).2 = 0 := Subtype.ext (by
            rw [(hcob p).2, hp, abs_zero, min_eq_right p.2.2.2.1]; rfl)
          have h1 : (0 : ℝ) ≤ (co p).1.2 := by rw [(hcob p).1, hp, abs_zero, sub_zero]; exact p.2.2.2.1
          rw [show co p = (((co p).1.1, (co p).1.2), 0) from Prod.ext rfl h2, hG0 _ _ h1,
            hG'0 _ _ h1]
          exact h.glue _⟩
  have hsame : ∀ p q : K, co p = co q → p.1 = q.1 ∧ (p.2.2 : ℝ) = q.2.2 ∧
      |(p.2.1 : ℝ)| = |(q.2.1 : ℝ)| := fun p q e => by
    have e1 : ((co p).1.2 : ℝ) = (co q).1.2 := by rw [e]
    have e2 : ((co p).2 : ℝ) = (co q).2 := by rw [e]
    rw [(hcob p).1, (hcob q).1] at e1
    rw [(hcob p).2, (hcob q).2] at e2
    have hu : (p.2.2 : ℝ) = q.2.2 := by
      rcases le_total (p.2.2 : ℝ) |(p.2.1 : ℝ)| with a | a <;>
        rcases le_total (q.2.2 : ℝ) |(q.2.1 : ℝ)| with b | b <;>
        simp only [min_eq_left, min_eq_right, a, b] at e2 <;> linarith
    exact ⟨congrArg (fun z => z.1.1) e, hu, by linarith⟩
  have hEi : Function.Injective E := by
    have hcross : ∀ p q : K, (p.2.1 : ℝ) ≤ 0 → ¬(q.2.1 : ℝ) ≤ 0 → E p ≠ E q := fun p q hp hq e => by
      simp only [E, ContinuousMap.coe_mk, if_pos hp, if_neg hq] at e
      obtain ⟨y, -, e₂⟩ := h.meet _ _ e
      obtain ⟨ht, hb⟩ := hG'i _ y e₂
      have ht' : ((co q).2 : ℝ) = 0 := by rw [ht]; rfl
      rw [(hcob q).2] at ht'
      rw [(hcob q).1] at hb
      rw [min_eq_right (by linarith), abs_eq_zero] at ht'
      exact hq ht'.le
    intro p q e
    by_cases hp : (p.2.1 : ℝ) ≤ 0 <;> by_cases hq : (q.2.1 : ℝ) ≤ 0
    · simp only [E, ContinuousMap.coe_mk, if_pos hp, if_pos hq] at e
      obtain ⟨e₁, e₂, e₃⟩ := hsame p q (hG.injective (h.injective_left e))
      rw [abs_of_nonpos hp, abs_of_nonpos hq, neg_inj] at e₃
      exact Prod.ext e₁ (Prod.ext (Subtype.ext e₃) (Subtype.ext e₂))
    · exact absurd e (hcross p q hp hq)
    · exact absurd e.symm (hcross q p hq hp)
    · simp only [E, ContinuousMap.coe_mk, if_neg hp, if_neg hq] at e
      obtain ⟨e₁, e₂, e₃⟩ := hsame p q (hG'.injective (h.injective_right e))
      rw [abs_of_pos (not_le.1 hp), abs_of_pos (not_le.1 hq)] at e₃
      exact Prod.ext e₁ (Prod.ext (Subtype.ext e₃) (Subtype.ext e₂))
  let W : Set (↥(boundary 2 F) × (ℝ × ℝ)) := {p | |p.2.1| < 1 / 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 < 1 / 2}
  let ι : W → K := fun p =>
    (p.1.1, (⟨p.1.2.1, by linarith [(abs_lt.1 p.2.1).1], (abs_lt.1 p.2.1).2.le⟩,
      ⟨p.1.2.2, p.2.2.1, p.2.2.2.le⟩))
  have hι : IsEmbedding ι := by
    refine IsEmbedding.of_comp (g := fun q : K => (q.1, ((q.2.1 : ℝ), (q.2.2 : ℝ)))) ?_ ?_
      IsEmbedding.subtypeVal
    · exact (continuous_fst.comp continuous_subtype_val).prodMk
        (((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
    · exact continuous_fst.prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have he : IsOpenEmbedding (E ∘ ι) := by
    refine ⟨(E.continuous.isClosedEmbedding hEi).isEmbedding.comp hι, ?_⟩
    let A : Set ((↥(boundary 2 F) × Icc (-1 : ℝ) 1) × I) :=
      {q | max (q.1.2 : ℝ) 0 + q.2 < 1 / 2 ∧ (q.2 : ℝ) - min (q.1.2 : ℝ) 0 < 1 / 2}
    have hA : IsOpen A :=
      IsOpen.and (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const)
    have hsub : A ⊆ {q | |(q.1.2 : ℝ)| < 1 ∧ (q.2 : ℝ) < 1} := fun q hq => by
      refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_⟩ <;>
        linarith [hq.1, hq.2, q.2.2.1, le_max_left (q.1.2 : ℝ) 0, le_max_right (q.1.2 : ℝ) 0,
          min_le_left (q.1.2 : ℝ) 0, min_le_right (q.1.2 : ℝ) 0]
    have key := h.isOpen_union_image (isOpen_image_of_subset_of_isClosedEmbedding hG hGo hA hsub)
      (isOpen_image_of_subset_of_isClosedEmbedding hG' hG'o hA hsub) fun y => by
        constructor <;> rintro ⟨⟨⟨z, b⟩, t⟩, ht, e⟩
        · obtain ⟨ht0, hb⟩ := hGi _ y e
          obtain rfl : t = 0 := ht0
          rw [hG0 z b hb] at e
          exact ⟨((z, b), 0), ht, (hG'0 z b hb).trans (h.left.isEmbedding.injective e ▸ rfl)⟩
        · obtain ⟨ht0, hb⟩ := hG'i _ y e
          obtain rfl : t = 0 := ht0
          rw [hG'0 z b hb] at e
          exact ⟨((z, b), 0), ht, (hG0 z b hb).trans (h.right.isEmbedding.injective e ▸ rfl)⟩
    convert key using 1
    ext z
    constructor
    · rintro ⟨⟨⟨y, s, u⟩, hs, hu0, hu⟩, rfl⟩
      have hm : co (ι ⟨(y, s, u), hs, hu0, hu⟩) ∈ A := by
        obtain ⟨e1, e2⟩ := hcob (ι ⟨(y, s, u), hs, hu0, hu⟩)
        show max _ 0 + _ < _ ∧ _ - min _ 0 < _
        rw [e1, e2]
        show max (u - |s|) 0 + min u |s| < 1 / 2 ∧ min u |s| - min (u - |s|) 0 < 1 / 2
        rcases le_total u |s| with a | a
        · rw [min_eq_left a, max_eq_right (sub_nonpos.2 a), min_eq_left (sub_nonpos.2 a)]
          exact ⟨by linarith, by linarith⟩
        · rw [min_eq_right a, max_eq_left (sub_nonneg.2 a), min_eq_right (sub_nonneg.2 a)]
          exact ⟨by linarith, by linarith⟩
      by_cases h0 : s ≤ 0
      · exact Or.inl ⟨_, ⟨_, hm, rfl⟩, (if_pos h0).symm⟩
      · exact Or.inr ⟨_, ⟨_, hm, rfl⟩, (if_neg h0).symm⟩
    · have mk : ∀ q ∈ A, ∀ s : ℝ, |s| = (q.2 : ℝ) - min (q.1.2 : ℝ) 0 →
          ∃ w : W, co (ι w) = q ∧ w.1.2.1 = s := by
        rintro ⟨⟨y, b⟩, t⟩ ⟨hq1, hq2⟩ s hs
        dsimp only at hq1 hq2 hs
        have hu : (0 : ℝ) ≤ max (b : ℝ) 0 + t := add_nonneg (le_max_right _ _) t.2.1
        refine ⟨⟨(y, s, max (b : ℝ) 0 + t), hs ▸ hq2, hu, hq1⟩, ?_, rfl⟩
        obtain ⟨e1, e2⟩ := hcob (ι ⟨(y, s, max (b : ℝ) 0 + t), hs ▸ hq2, hu, hq1⟩)
        refine Prod.ext (Prod.ext rfl (Subtype.ext (e1.trans ?_))) (Subtype.ext (e2.trans ?_))
        · show max (b : ℝ) 0 + t - |s| = b
          rw [hs]; linarith [max_add_min (b : ℝ) 0]
        · show min (max (b : ℝ) 0 + t) |s| = t
          rw [hs]
          rcases le_total (b : ℝ) 0 with a | a
          · rw [max_eq_right a, min_eq_left a, zero_add, min_eq_left (by linarith)]
          · rw [max_eq_left a, min_eq_right a, sub_zero, min_eq_right (by linarith)]
      have hd : ∀ q : (↥(boundary 2 F) × Icc (-1 : ℝ) 1) × I, 0 ≤ (q.2 : ℝ) - min (q.1.2 : ℝ) 0 :=
        fun q => sub_nonneg.2 ((min_le_right _ _).trans q.2.2.1)
      rintro (⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
      · obtain ⟨w, hw, hws⟩ := mk q hq (-((q.2 : ℝ) - min (q.1.2 : ℝ) 0))
          (by rw [abs_neg, abs_of_nonneg (hd q)])
        refine ⟨w, (if_pos ?_).trans (by rw [hw])⟩
        show w.1.2.1 ≤ 0
        rw [hws]; linarith [hd q]
      · obtain ⟨w, hw, hws⟩ := mk q hq _ (abs_of_nonneg (hd q))
        refine ⟨w, ?_⟩
        by_cases hs0 : w.1.2.1 ≤ 0
        · refine (if_pos hs0).trans ?_
          rw [hw]
          have hz : (q.2 : ℝ) - min (q.1.2 : ℝ) 0 = 0 := le_antisymm (hws ▸ hs0) (hd q)
          have ht : q.2 = 0 := Subtype.ext (by
            show (q.2 : ℝ) = 0
            linarith [q.2.2.1, min_le_right (q.1.2 : ℝ) 0])
          have hb : (0 : ℝ) ≤ q.1.2 := by
            linarith [q.2.2.1, min_le_left (q.1.2 : ℝ) 0]
          rw [show q = ((q.1.1, q.1.2), 0) from Prod.ext rfl ht, hG0 _ _ hb, hG'0 _ _ hb]
          exact h.glue _
        · exact (if_neg hs0).trans (by rw [hw])
  let w₀ : W := ⟨(⟨x, hx⟩, 0, 0), by norm_num, le_rfl, by norm_num⟩
  have hw₀ : E (ι w₀) = jA (α x) := by
    refine (if_pos le_rfl).trans ?_
    obtain ⟨e1, e2⟩ := hcob (ι w₀)
    have e1' : ((co (ι w₀)).1.2 : ℝ) = 0 := e1.trans (by simp [ι, w₀])
    have e2' : (co (ι w₀)).2 = 0 := Subtype.ext (e2.trans (by simp [ι, w₀]))
    rw [show co (ι w₀) = (((⟨x, hx⟩ : ↥(boundary 2 F)), (co (ι w₀)).1.2), 0) from Prod.ext rfl e2',
      hG0 _ _ e1'.ge, e1', projIcc_left]
    exact congrArg (fun z => jA (α z)) (hc0 ⟨x, hx⟩)
  obtain ⟨χ, hχ⟩ := exists_chart_boundary (n := 1) (X := F) (⟨x, hx⟩ : ↥(boundary 2 F))
  let Θ : OpenPartialHomeomorph (↥(boundary 2 F) × (ℝ × ℝ)) (EuclideanSpace ℝ (Fin 3)) :=
    (((χ.prod (OpenPartialHomeomorph.refl (ℝ × ℝ))).restrOpen
      {p | |p.2.1| < 1 / 2 ∧ p.2.2 < 1 / 2}
      (IsOpen.and (isOpen_lt (by fun_prop) continuous_const)
        (isOpen_lt (by fun_prop) continuous_const))).transHomeomorph
      ((Homeomorph.prodAssoc _ _ _).symm.trans
        (((consCoord 1).prodCongr (Homeomorph.refl ℝ)).trans (consCoord 2))))
  have hΘ0 : ∀ p, Θ p 0 = p.2.2 := fun p => consCoord_apply_zero 2 _
  obtain ⟨Φ, hΦ, hΦ0⟩ := exists_halfSpace_chart_of_ambient Θ W (fun p hp => by
      rw [hΘ0]
      exact ⟨fun a => a.2.1, fun a => ⟨hp.2.1, a, hp.2.2⟩⟩) w₀
    ⟨⟨hχ, trivial⟩, show |(0 : ℝ)| < 1 / 2 by norm_num, show (0 : ℝ) < 1 / 2 by norm_num⟩
  have : Nonempty W := ⟨w₀⟩
  refine ⟨(he.toOpenPartialHomeomorph _).symm.trans Φ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨w₀, trivial, hw₀⟩, ?_⟩
    rw [mem_preimage, ← hw₀, show E (ι w₀) = (E ∘ ι) w₀ from rfl,
      he.toOpenPartialHomeomorph_left_inv]
    exact hΦ
  · rw [← hw₀, show E (ι w₀) = (E ∘ ι) w₀ from rfl, OpenPartialHomeomorph.trans_apply,
      he.toOpenPartialHomeomorph_left_inv, hΦ0, hΘ0]

/-- The boundary of the glued space: the parts of the boundaries of the pieces outside the
interior of the seam. -/
private theorem mem_outside_left_iff (u : A) (hu : u ∉ range α) :
    jA u ∈ jA '' (boundary 3 A \ α '' (boundary 2 F)ᶜ) ∪
        jB '' (boundary 3 B \ β '' (boundary 2 F)ᶜ) ↔ u ∈ boundary 3 A := by
  constructor
  · rintro (⟨u', ⟨hu', -⟩, e⟩ | ⟨v, -, e⟩)
    · exact h.injective_left e ▸ hu'
    · obtain ⟨y, rfl, -⟩ := h.meet u v e.symm
      exact absurd ⟨y, rfl⟩ hu
  · exact fun h' => Or.inl ⟨u, ⟨h', fun hm => hu (image_subset_range _ _ hm)⟩, rfl⟩

/-- Near a point of the first piece there is a chart of the glued space which sends it to the
bounding plane exactly when it lies outside the interior of the seam in the boundary of a piece. -/
private theorem exists_chart_left (u : A) :
    ∃ Φ : OpenPartialHomeomorph P (EuclideanHalfSpace 3), jA u ∈ Φ.source ∧
      ((Φ (jA u)).1 0 = 0 ↔ jA u ∈ jA '' (boundary 3 A \ α '' (boundary 2 F)ᶜ) ∪
        jB '' (boundary 3 B \ β '' (boundary 2 F)ᶜ)) := by
  have := h.t2Space
  have := h.left.compactSpace_surface
  by_cases hu : u ∈ range α
  · obtain ⟨x, rfl⟩ := hu
    by_cases hx : x ∈ boundary 2 F
    · obtain ⟨Φ, hΦ, h0⟩ := h.exists_chart_corner hx
      refine ⟨Φ, hΦ, iff_of_true h0 (Or.inl ⟨α x, ⟨h.left.range_subset ⟨x, rfl⟩, ?_⟩, rfl⟩)⟩
      rintro ⟨y, hy, e⟩
      exact hy (h.left.isEmbedding.injective e ▸ hx)
    · obtain ⟨Φ, hΦ, h0⟩ := h.exists_chart_seam hx
      refine ⟨Φ, hΦ, iff_of_false h0 ?_⟩
      rintro (⟨u', ⟨-, hu'⟩, e⟩ | ⟨v, ⟨-, hv⟩, e⟩)
      · exact hu' ⟨x, hx, (h.injective_left e).symm⟩
      · exact hv ⟨x, hx, h.injective_right ((h.glue x).symm.trans e.symm)⟩
  · have := h.left.isTopologicalManifold.t2Space
    obtain ⟨Φ, hΦ⟩ := h.left.isTopologicalManifold.exists_halfSpace_chart u
    have hO : IsOpen (range α)ᶜ := (isCompact_range α.continuous).isClosed.isOpen_compl
    have hjO : IsOpen (jA '' (range α)ᶜ) := by
      have := h.isOpen_union_image hO (isOpen_empty (X := B)) fun x =>
        iff_of_false (fun a => a ⟨x, rfl⟩) (notMem_empty _)
      rwa [image_empty, union_empty] at this
    obtain ⟨Ψ, hΨ, hΨ0⟩ :=
      exists_chart_of_isOpen_image h.isClosedEmbedding_left.isEmbedding Φ hO hjO hu hΦ
    refine ⟨Ψ, hΨ, ?_⟩
    rw [hΨ0, h.mem_outside_left_iff u hu]
    exact (mem_boundary_iff_of_mem_source Φ hΦ).symm

/-- **Two manifolds glued along surfaces in their boundaries form a 3-manifold**, bounded by the
parts of their boundaries outside the interior of the seam. -/
theorem isTopologicalManifold : IsTopologicalManifold 3 P ∧
    boundary 3 P = jA '' (boundary 3 A \ α '' (boundary 2 F)ᶜ) ∪
        jB '' (boundary 3 B \ β '' (boundary 2 F)ᶜ) := by
  have := h.t2Space
  have := h.compactSpace
  have hchart : ∀ z : P, ∃ Φ : OpenPartialHomeomorph P (EuclideanHalfSpace 3), z ∈ Φ.source ∧
      ((Φ z).1 0 = 0 ↔ z ∈ jA '' (boundary 3 A \ α '' (boundary 2 F)ᶜ) ∪
        jB '' (boundary 3 B \ β '' (boundary 2 F)ᶜ)) := by
    intro z
    rcases h.range_union.symm.subset (mem_univ z) with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · exact h.exists_chart_left u
    · obtain ⟨Φ, hΦ, hΦ0⟩ := h.symm.exists_chart_left v
      exact ⟨Φ, hΦ, by rw [union_comm]; exact hΦ0⟩
  refine ⟨isTopologicalManifold_of_compactSpace fun z =>
    ⟨(hchart z).choose, (hchart z).choose_spec.1⟩, Set.ext fun z => ?_⟩
  obtain ⟨Φ, hΦ, hΦ0⟩ := hchart z
  exact (mem_boundary_iff_of_mem_source Φ hΦ).trans hΦ0

end IsSeamGluing

end FiniteTypeFoundations

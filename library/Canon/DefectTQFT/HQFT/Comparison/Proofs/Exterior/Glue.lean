/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Union
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.GluingExists

/-!
# Exteriors of glued fillings

Gluing a cobordism to a filling keeps the thickened graph in the interior of the filling.  So a
gluing of the cobordism to an exterior of the graph is an exterior of the graph in the glued
filling, and a homotopy of the map of the exterior extends to it by the constant one.

## Main definitions

* `FurtherProofs.HQFTComparison.ExteriorData.glue`: exteriors of glued fillings.
* `FurtherProofs.HQFTComparison.ExteriorData.glueHomotopy`: the homotopy of their maps.
-/

open Set Topology Function Filter CategoryTheory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
  FieldTheoryResults.HQFTUnique HQFTExterior
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

section Open

variable {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z] {a : A → Z} {T : Set Z}
  {s : Set A} (ha : IsClosedEmbedding a) (hT : IsClosed T) (hi : range a ∩ T = a '' s)
  (hu : range a ∪ T = univ)

include ha hT hi hu in
/-- An embedded piece of a space is open away from where it meets the rest. -/
theorem isOpen_image_of_cover {U : Set A} (hU : IsOpen U) (hd : Disjoint U s) :
    IsOpen (a '' U) := by
  obtain ⟨V, hV, rfl⟩ := ha.isInducing.isOpen_iff.1 hU
  convert hV.inter hT.isOpen_compl using 1
  ext z
  refine ⟨?_, fun ⟨hzV, hzT⟩ => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨hp, fun h => ?_⟩
    obtain ⟨q, hq, e⟩ : a p ∈ a '' s := hi ▸ ⟨mem_range_self p, h⟩
    exact disjoint_left.1 hd hp (ha.injective e ▸ hq)
  · obtain ⟨p, rfl⟩ | h := (hu.ge (mem_univ z) : z ∈ range a ∪ T)
    exacts [⟨p, hzV, rfl⟩, (hzT h).elim]

include ha hT hi hu in
/-- The interior of an embedded set away from the rest. -/
theorem interior_image_of_cover {K : Set A} (hd : Disjoint K s) :
    interior (a '' K) = a '' interior K := by
  refine Subset.antisymm (fun z hz => ?_) (interior_maximal (image_mono interior_subset)
    (isOpen_image_of_cover ha hT hi hu isOpen_interior (hd.mono_left interior_subset)))
  obtain ⟨p, -, rfl⟩ := interior_subset hz
  refine ⟨p, interior_maximal ?_ (isOpen_interior.preimage ha.continuous) hz, rfl⟩
  exact fun q hq => ha.injective.mem_set_image.1 (interior_subset (mem_preimage.1 hq))

include ha hT hi hu in
/-- The frontier of a closed embedded set away from the rest. -/
theorem frontier_image_of_cover {K : Set A} (hK : IsClosed K) (hd : Disjoint K s) :
    frontier (a '' K) = a '' frontier K := by
  rw [(ha.isClosedMap K hK).frontier_eq, hK.frontier_eq, interior_image_of_cover ha hT hi hu hd,
    image_sdiff ha.injective]

end Open

/-- Where a map is smooth and orientation preserving at an interior point, so is one that
continues it along orientation preserving maps that are open on the interior. -/
theorem orientation_eq_extend {A A' B B' : HQFT.Cobordism.{0} 2} {a : A.W → A'.W}
    (hac : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ a)
    (hap : A.orientation.IsPreserving A'.orientation a)
    (hao : ∀ U, IsOpen U → U ⊆ (𝓡∂ (2 + 1)).interior A.W → IsOpen (a '' U))
    {i : B.W → B'.W} (hic : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ i)
    (hip : B.orientation.IsPreserving B'.orientation i)
    {f₁ : A.W → B.W} {f : A'.W → B'.W} (hf : ∀ w, f (a w) = i (f₁ w)) {w : A.W}
    (h : ∃ w' ∈ connectedComponent w, (𝓡∂ (2 + 1)).IsInteriorPoint w' ∧
      (∀ᶠ y in 𝓝 w', ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f₁ y) ∧
      A.orientation.toOrientation.PreservesAt B.orientation.toOrientation f₁ w') :
    ∃ w' ∈ connectedComponent (a w), (𝓡∂ (2 + 1)).IsInteriorPoint w' ∧
      (∀ᶠ y in 𝓝 w', ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f y) ∧
      A'.orientation.toOrientation.PreservesAt B'.orientation.toOrientation f w' := by
  obtain ⟨w', hw', hint, hsm, hor⟩ := h
  have hfa : f ∘ a = i ∘ f₁ := funext hf
  have hsm' : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y →
      ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f₁ y →
      ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f (a y) := fun y hy hy' =>
    (((A.orientation.preservesAt_toOrientation_iff A'.orientation y).2 (hap y)
      ).isLocalDiffeomorphAt hy (Eventually.of_forall fun z => hac z)).contMDiffAt_comp_iff.1
        (hfa ▸ (hic _).comp y hy')
  refine ⟨a w', hac.continuous.image_connectedComponent_subset w (mem_image_of_mem a hw'),
    mapsTo_interior hac hap hint, ?_, ?_⟩
  · obtain ⟨U, hU, hUo, hw'U⟩ := mem_nhds_iff.1 hsm
    refine mem_of_superset ((hao _ (hUo.inter
      ((𝓡∂ (2 + 1)).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)))
      inter_subset_right).mem_nhds ⟨w', ⟨hw'U, hint⟩, rfl⟩) ?_
    rintro _ ⟨y, ⟨hy, hyi⟩, rfl⟩
    exact hsm' y hyi (hU hy)
  · refine Manifold.Orientation.PreservesAt.of_comp_right
      ((A.orientation.preservesAt_toOrientation_iff A'.orientation w').2 (hap w')) ?_
      ((hsm' w' hint hsm.self_of_nhds).mdifferentiableAt (by simp))
      ((hac w').mdifferentiableAt (by simp))
    rw [hfa]
    exact Manifold.Orientation.PreservesAt.comp
      ((B.orientation.preservesAt_toOrientation_iff B'.orientation _).2 (hip _)) hor
      ((hic _).mdifferentiableAt (by simp)) (hsm.self_of_nhds.mdifferentiableAt (by simp))

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The pieces of the image of a graph with all coupons are the images of the pieces. -/
theorem boxPieces_eq_image {P Q : Filling S φ} {i : P.bare.W → Q.bare.W} (F : P.GraphImage Q i)
    (hF : Surjective F.index) {s t : Set (ℝ × ℝ × ℝ)} (hs : s ⊆ box) (ht : t ⊆ box) :
    boxPieces Q.graph s t = i '' boxPieces P.graph s t := by
  have hC : ∀ c, Q.graph.coupon (F.index c) '' s = i '' (P.graph.coupon c '' s) := fun c => by
    rw [image_image]
    exact image_congr fun p hp => F.coupon_eq c p (hs hp)
  have hA : ∀ a, Q.graph.arc (arcImage F a) '' t = i '' (P.graph.arc a '' t) := fun a => by
    rw [image_image]
    exact image_congr fun p hp => F.arc_eq a p (ht hp)
  have hsA : Surjective (arcImage F) := fun a => exists_arcImage F a (hF a.1)
  simp only [boxPieces, image_union, image_iUnion, ← hC, ← hA]
  rw [hF.iUnion_comp fun c => Q.graph.coupon c '' s, hsA.iUnion_comp fun a => Q.graph.arc a '' t]

namespace ExteriorData

variable {P Q : Filling S φ} (D : ExteriorData P) {W : XCobordism.{0} X x 2}
  {f : P.surface.XHomeomorph W.xBase₀}
  (g : XCobordism.Gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare
    (P.attachIso W f))
  {f' : D.cob.xBase₁.XHomeomorph W.xBase₀}
  (hf' : ∀ m, f'.toDiffeomorph m = f.toDiffeomorph (D.toSurface.toDiffeomorph m))
  {E : XCobordism.{0} X x 2} (G : XCobordism.Gluing D.cob W E f')

include hf' in
/-- The two maps of the parts of a glued exterior agree where the parts meet. -/
theorem glue_compatible {p : D.cob.W} {q : W.W} (h : G.j₀ p = G.j₁ q) :
    g.j₀ (D.place p) = g.j₁ q := by
  obtain ⟨m, hm⟩ : G.j₀ p ∈ range (G.j₀ ∘ D.cob.incl₁) :=
    G.range_inter ▸ ⟨⟨p, rfl⟩, ⟨q, h.symm⟩⟩
  obtain rfl : D.cob.incl₁ m = p := G.isClosedEmbedding₀.injective hm
  obtain rfl : W.incl₀ (f'.toDiffeomorph m) = q :=
    G.isClosedEmbedding₁.injective ((G.glue m).symm.trans h)
  exact ((congrArg g.j₀ (D.apply_incl₁ m)).trans (g.glue _)).trans
    (congrArg (fun y => g.j₁ (W.incl₀ y)) (hf' m).symm)

/-- The map of a glued exterior into the glued filling. -/
def gluePlace : C(E.W, Q.bare.W) :=
  (exists_continuousMap_of_cover G.isClosedEmbedding₀.continuous G.isClosedEmbedding₁.continuous
    G.isClosedEmbedding₀.injective G.isClosedEmbedding₁.injective G.range_union
    ⟨g.j₀ ∘ D.place, g.isClosedEmbedding₀.continuous.comp D.place.continuous⟩
    ⟨g.j₁, g.isClosedEmbedding₁.continuous⟩ fun _ _ => D.glue_compatible g hf' G).choose

/-- The map of a glued exterior on the exterior. -/
theorem gluePlace_left (p : D.cob.W) : D.gluePlace g hf' G (G.j₀ p) = g.j₀ (D.place p) :=
  (exists_continuousMap_of_cover G.isClosedEmbedding₀.continuous G.isClosedEmbedding₁.continuous
    G.isClosedEmbedding₀.injective G.isClosedEmbedding₁.injective G.range_union
    ⟨g.j₀ ∘ D.place, g.isClosedEmbedding₀.continuous.comp D.place.continuous⟩
    ⟨g.j₁, g.isClosedEmbedding₁.continuous⟩ fun _ _ => D.glue_compatible g hf' G).choose_spec.1 p

/-- The map of a glued exterior on the cobordism glued to it. -/
theorem gluePlace_right (q : W.W) : D.gluePlace g hf' G (G.j₁ q) = g.j₁ q :=
  (exists_continuousMap_of_cover G.isClosedEmbedding₀.continuous G.isClosedEmbedding₁.continuous
    G.isClosedEmbedding₀.injective G.isClosedEmbedding₁.injective G.range_union
    ⟨g.j₀ ∘ D.place, g.isClosedEmbedding₀.continuous.comp D.place.continuous⟩
    ⟨g.j₁, g.isClosedEmbedding₁.continuous⟩ fun _ _ => D.glue_compatible g hf' G).choose_spec.2 q

/-- The outgoing end of a filling is off the thickened graph. -/
theorem disjoint_graphBody_incl₁ (P : Filling S φ) :
    Disjoint (graphBody P.graph) (range P.bare.incl₁) :=
  disjoint_left.2 fun _ hq hq' =>
    disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := P.bare.W))
      (graphBody_subset_interior P.graph hq) (P.bare.range_union ▸ Or.inr hq')

variable (F : P.GraphImage Q g.j₀) (hF : Bijective F.index)

include F hF in
/-- The points of a glued exterior off the graph, on the exterior. -/
theorem gluePlace_left_mem (p : D.cob.W) :
    G.j₀ p ∈ supportFree Q (D.gluePlace g hf' G) ↔ p ∈ supportFree P D.place := by
  show D.gluePlace g hf' G (G.j₀ p) ∈ Q.graph.supportᶜ ↔ D.place p ∈ P.graph.supportᶜ
  rw [gluePlace_left, mem_compl_iff, mem_compl_iff,
    show Q.graph.support = g.j₀ '' P.graph.support from boxPieces_eq_image F hF.2
      (prod_mono subset_rfl (prod_mono subset_rfl (singleton_subset_iff.2 (by norm_num))))
      (prod_mono (singleton_subset_iff.2 (by norm_num))
        (prod_mono subset_rfl (singleton_subset_iff.2 (by norm_num)))),
    g.isClosedEmbedding₀.injective.mem_set_image]

variable (hmap : ∀ w h, Q.map ⟨g.j₁ w, h⟩ = W.charMap w)

open scoped Classical in
/-- The function of the glued homotopy: the given one on the exterior, constant on the glued
cobordism. -/
def glueFun (H : (D.cob.charMap.restrict (supportFree P D.place)).HomotopyRel
    (pulledMap P D.place) (Subtype.val ⁻¹' range D.cob.incl₁))
    (v : unitInterval × supportFree Q (D.gluePlace g hf' G)) : X :=
  if h : (v.2 : E.W) ∈ range G.j₀ then
    H (v.1, ⟨h.choose, (D.gluePlace_left_mem g hf' G F hF h.choose).1
      (h.choose_spec.symm ▸ v.2.2)⟩)
  else E.charMap v.2

/-- The glued function on the exterior. -/
theorem glueFun_left (H : (D.cob.charMap.restrict (supportFree P D.place)).HomotopyRel
    (pulledMap P D.place) (Subtype.val ⁻¹' range D.cob.incl₁)) (t : unitInterval)
    (p : supportFree P D.place) :
    D.glueFun g hf' G F hF H (t, ⟨G.j₀ p, (D.gluePlace_left_mem g hf' G F hF p).2 p.2⟩) =
      H (t, p) := by
  have h : G.j₀ (p : D.cob.W) ∈ range G.j₀ := mem_range_self _
  rw [glueFun, dif_pos h]
  exact congrArg (fun r => H (t, r))
    (Subtype.ext (G.isClosedEmbedding₀.injective h.choose_spec))

/-- The glued function on the glued cobordism is constant. -/
theorem glueFun_right (H : (D.cob.charMap.restrict (supportFree P D.place)).HomotopyRel
    (pulledMap P D.place) (Subtype.val ⁻¹' range D.cob.incl₁)) (t : unitInterval)
    (v : supportFree Q (D.gluePlace g hf' G)) (hv : (v : E.W) ∈ range G.j₁) :
    D.glueFun g hf' G F hF H (t, v) = E.charMap v := by
  unfold glueFun
  split_ifs with h
  · refine (H.eq_fst t ?_).trans ?_
    · obtain ⟨m, hm⟩ : (v : E.W) ∈ range (G.j₀ ∘ D.cob.incl₁) := G.range_inter ▸ ⟨h, hv⟩
      exact ⟨m, G.isClosedEmbedding₀.injective (hm.trans h.choose_spec.symm)⟩
    · exact (G.charMap₀ h.choose).symm.trans (congrArg E.charMap h.choose_spec)
  · rfl

/-- The glued function is continuous. -/
theorem continuous_glueFun (H : (D.cob.charMap.restrict (supportFree P D.place)).HomotopyRel
    (pulledMap P D.place) (Subtype.val ⁻¹' range D.cob.incl₁)) :
    Continuous (D.glueFun g hf' G F hF H) := by
  have hval : Continuous fun v : unitInterval × supportFree Q (D.gluePlace g hf' G) =>
      (v.2 : E.W) := continuous_subtype_val.comp continuous_snd
  set A : Set (unitInterval × supportFree Q (D.gluePlace g hf' G)) :=
    {v | (v.2 : E.W) ∈ range G.j₀}
  set B : Set (unitInterval × supportFree Q (D.gluePlace g hf' G)) :=
    {v | (v.2 : E.W) ∈ range G.j₁}
  have hcover : A ∪ B = univ :=
    eq_univ_of_forall fun v => (G.range_union.ge (mem_univ (v.2 : E.W)) :)
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (G.isClosedEmbedding₀.isClosed_range.preimage hval)
    (G.isClosedEmbedding₁.isClosed_range.preimage hval)
  · rw [continuousOn_iff_continuous_domRestrict]
    let e := G.isClosedEmbedding₀.isEmbedding.toHomeomorph
    have hp : ∀ v : A, G.j₀ (e.symm ⟨(v.1.2 : E.W), v.2⟩) = (v.1.2 : E.W) := fun v =>
      congrArg Subtype.val (e.apply_symm_apply ⟨(v.1.2 : E.W), v.2⟩)
    have hmem : ∀ v : A, e.symm ⟨(v.1.2 : E.W), v.2⟩ ∈ supportFree P D.place := fun v =>
      (D.gluePlace_left_mem g hf' G F hF _).1 ((hp v).symm ▸ v.1.2.2)
    refine (H.continuous.comp (f := fun v : A => (v.1.1, (⟨_, hmem v⟩ : supportFree P D.place)))
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((e.symm.continuous.comp ((hval.comp continuous_subtype_val).subtype_mk
          fun v => v.2)).subtype_mk _))).congr fun v => ?_
    refine (D.glueFun_left g hf' G F hF H v.1.1 ⟨_, hmem v⟩).symm.trans ?_
    exact congrArg (fun y => D.glueFun g hf' G F hF H (v.1.1, y)) (Subtype.ext (hp v))
  · exact (E.charMap.continuous.comp hval).continuousOn.congr fun v hv =>
      D.glueFun_right g hf' G F hF H v.1 v.2 hv

include hmap in
/-- **The glued homotopy**: the given one on the exterior, constant on the glued cobordism. -/
def glueHomotopy (H : (D.cob.charMap.restrict (supportFree P D.place)).HomotopyRel
    (pulledMap P D.place) (Subtype.val ⁻¹' range D.cob.incl₁)) :
    (E.charMap.restrict (supportFree Q (D.gluePlace g hf' G))).HomotopyRel
      (pulledMap Q (D.gluePlace g hf' G)) (Subtype.val ⁻¹' range E.incl₁) where
  toFun := D.glueFun g hf' G F hF H
  continuous_toFun := D.continuous_glueFun g hf' G F hF H
  map_zero_left v := by
    obtain ⟨v, hv⟩ := v
    obtain ⟨p, rfl⟩ | h : v ∈ range G.j₀ ∪ range G.j₁ := G.range_union.ge (mem_univ _)
    · exact ((D.glueFun_left g hf' G F hF H 0
        ⟨p, (D.gluePlace_left_mem g hf' G F hF p).1 hv⟩).trans (H.apply_zero _)).trans
          (G.charMap₀ p).symm
    · exact D.glueFun_right g hf' G F hF H 0 ⟨v, hv⟩ h
  map_one_left v := by
    obtain ⟨v, hv⟩ := v
    obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ : v ∈ range G.j₀ ∪ range G.j₁ :=
      G.range_union.ge (mem_univ _)
    · refine ((D.glueFun_left g hf' G F hF H 1
        ⟨p, (D.gluePlace_left_mem g hf' G F hF p).1 hv⟩).trans (H.apply_one _)).trans ?_
      have e := D.gluePlace_left g hf' G p
      have h : g.j₀ (D.place p) ∈ Q.graph.supportᶜ := e ▸ hv
      exact ((congrArg Q.map (Subtype.ext e :
        (⟨D.gluePlace g hf' G (G.j₀ p), hv⟩ : ↥Q.graph.supportᶜ) =
          ⟨g.j₀ (D.place p), h⟩)).trans (F.map_eq _ _ h)).symm
    · refine (D.glueFun_right g hf' G F hF H 1 ⟨_, hv⟩ ⟨q, rfl⟩).trans ?_
      have e := D.gluePlace_right g hf' G q
      have h : g.j₁ q ∈ Q.graph.supportᶜ := e ▸ hv
      exact (G.charMap₁ q).trans ((congrArg Q.map (Subtype.ext e :
        (⟨D.gluePlace g hf' G (G.j₁ q), hv⟩ : ↥Q.graph.supportᶜ) =
          ⟨g.j₁ q, h⟩)).trans (hmap q h)).symm
  prop' t v := fun ⟨m, hm⟩ => by
    refine D.glueFun_right g hf' G F hF H t v ⟨W.incl₁ (G.base₁.toDiffeomorph.symm m), ?_⟩
    exact ((G.incl₁_comp _).trans
      (congrArg E.incl₁ (G.base₁.toDiffeomorph.apply_symm_apply m))).trans hm

/-- The glued homotopy on the exterior. -/
theorem glueHomotopy_left (H : (D.cob.charMap.restrict (supportFree P D.place)).HomotopyRel
    (pulledMap P D.place) (Subtype.val ⁻¹' range D.cob.incl₁)) (t : unitInterval)
    (p : supportFree P D.place) :
    D.glueHomotopy g hf' G F hF hmap H
        (t, ⟨G.j₀ p, (D.gluePlace_left_mem g hf' G F hF p).2 p.2⟩) = H (t, p) :=
  D.glueFun_left g hf' G F hF H t p

variable (e : W.xBase₁.XHomeomorph Q.surface)
  (he : ∀ m, e.toDiffeomorph m = g.base₁.toDiffeomorph m)

include hF hmap he in
/-- **An exterior glued to a cobordism is an exterior of the glued filling.** -/
def glue : ExteriorData Q where
  cob := E
  toSurface := G.base₁.symm.trans e
  place := D.gluePlace g hf' G
  isClosedEmbedding := by
    refine (D.gluePlace g hf' G).continuous.isClosedEmbedding fun y z h => ?_
    have hmix : ∀ p q, D.gluePlace g hf' G (G.j₀ p) = D.gluePlace g hf' G (G.j₁ q) →
        G.j₀ p = G.j₁ q := fun p q h => by
      rw [gluePlace_left, gluePlace_right] at h
      obtain ⟨m, hm⟩ : g.j₀ (D.place p) ∈ range (g.j₀ ∘ P.bare.incl₁) :=
        g.range_inter ▸ ⟨⟨_, rfl⟩, ⟨q, h.symm⟩⟩
      obtain ⟨m', rfl⟩ := D.toSurface.toDiffeomorph.surjective m
      obtain rfl : D.cob.incl₁ m' = p := D.isClosedEmbedding.injective
        ((D.apply_incl₁ m').trans (g.isClosedEmbedding₀.injective hm))
      refine (G.glue m').trans (congrArg G.j₁ (g.isClosedEmbedding₁.injective ?_))
      exact (congrArg (fun y => g.j₁ (W.incl₀ y)) (hf' m')).trans
        (((g.glue _).symm.trans (congrArg g.j₀ (D.apply_incl₁ m')).symm).trans h)
    obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := (G.range_union.ge (mem_univ y) : y ∈ range _ ∪ range _) <;>
      obtain ⟨p', rfl⟩ | ⟨q', rfl⟩ := (G.range_union.ge (mem_univ z) : z ∈ range _ ∪ range _)
    · rw [gluePlace_left, gluePlace_left] at h
      rw [D.isClosedEmbedding.injective (g.isClosedEmbedding₀.injective h)]
    · exact hmix _ _ h
    · exact (hmix _ _ h.symm).symm
    · rw [gluePlace_right, gluePlace_right] at h
      rw [g.isClosedEmbedding₁.injective h]
  range_eq := by
    have hbody : graphBody Q.graph = g.j₀ '' graphBody P.graph :=
      boxPieces_eq_image F hF.2 subset_rfl subset_rfl
    have hd := disjoint_graphBody_incl₁ P
    rw [hbody, interior_image_of_cover g.isClosedEmbedding₀
      g.isClosedEmbedding₁.isClosed_range (g.range_inter.trans (range_comp _ _)) g.range_union hd]
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := (G.range_union.ge (mem_univ v) : v ∈ range _ ∪ range _)
      · rw [gluePlace_left, mem_compl_iff, g.isClosedEmbedding₀.injective.mem_set_image,
          ← mem_compl_iff, ← D.range_eq]
        exact mem_range_self p
      · rw [gluePlace_right]
        rintro ⟨p, hp, e'⟩
        obtain ⟨m, hm⟩ : g.j₀ p ∈ range (g.j₀ ∘ P.bare.incl₁) :=
          g.range_inter ▸ ⟨⟨p, rfl⟩, ⟨q, e'.symm⟩⟩
        exact disjoint_left.1 hd (interior_subset hp)
          ⟨m, g.isClosedEmbedding₀.injective hm⟩
    · intro hy
      obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := (g.range_union.ge (mem_univ y) : y ∈ range _ ∪ range _)
      · obtain ⟨r, rfl⟩ : p ∈ range D.place := by
          rw [D.range_eq]
          exact fun h => hy (mem_image_of_mem _ h)
        exact ⟨G.j₀ r, D.gluePlace_left g hf' G r⟩
      · exact ⟨G.j₁ q, D.gluePlace_right g hf' G q⟩
  apply_incl₁ m :=
    ((congrArg (D.gluePlace g hf' G) ((G.incl₁_comp (G.base₁.toDiffeomorph.symm m)).trans
      (congrArg E.incl₁ (G.base₁.toDiffeomorph.apply_symm_apply m))).symm).trans
        (D.gluePlace_right g hf' G _)).trans
      ((g.incl₁_comp _).trans (congrArg Q.bare.incl₁ (he _).symm))
  image_incl₀ := by
    have hbody : graphBody Q.graph = g.j₀ '' graphBody P.graph :=
      boxPieces_eq_image F hF.2 subset_rfl subset_rfl
    rw [hbody, frontier_image_of_cover g.isClosedEmbedding₀
      g.isClosedEmbedding₁.isClosed_range (g.range_inter.trans (range_comp _ _)) g.range_union
      (isCompact_graphBody P.graph).isClosed (disjoint_graphBody_incl₁ P), ← D.image_incl₀]
    ext y
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨_, mem_image_of_mem _ (mem_range_self (G.base₀.toDiffeomorph.symm m)), ?_⟩
      exact ((D.gluePlace_left g hf' G _).symm.trans (congrArg _ (G.incl₀_comp _))).trans
        (congrArg (fun y => D.gluePlace g hf' G (E.incl₀ y))
          (G.base₀.toDiffeomorph.apply_symm_apply m))
    · rintro ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨G.j₀ (D.cob.incl₀ n), ⟨_, (G.incl₀_comp n).symm⟩, D.gluePlace_left g hf' G _⟩
  orientation_eq v := by
    obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := (G.range_union.ge (mem_univ v) : v ∈ range _ ∪ range _)
    · refine orientation_eq_extend G.contMDiff₀ G.isPreserving₀ (fun U hU hUi => ?_)
        g.contMDiff₀ g.isPreserving₀ (D.gluePlace_left g hf' G) (D.orientation_eq p)
      exact isOpen_image_of_cover G.isClosedEmbedding₀ G.isClosedEmbedding₁.isClosed_range
        (G.range_inter.trans (range_comp _ _)) G.range_union hU
        (((𝓡∂ (2 + 1)).disjoint_interior_boundary).mono hUi
          (D.cob.range_union ▸ subset_union_right))
    · have : LocallyConnectedSpace W.W :=
        ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) W.W
      obtain ⟨q', hq', hint⟩ := ((𝓡∂ (2 + 1)).dense_interior (M := W.W)).exists_mem_open
        isOpen_connectedComponent ⟨q, mem_connectedComponent⟩
      refine orientation_eq_extend G.contMDiff₁ G.isPreserving₁ (fun U hU hUi => ?_)
        g.contMDiff₁ g.isPreserving₁ (f₁ := id) (D.gluePlace_right g hf' G)
        ⟨q', hint, hq', Eventually.of_forall fun y => contMDiffAt_id,
          Manifold.Orientation.preservesAt_id _ q'⟩
      have hi : range G.j₁ ∩ range G.j₀ = G.j₁ '' range W.incl₀ := by
        rw [inter_comm, G.range_inter, show G.j₀ ∘ D.cob.incl₁ =
          (G.j₁ ∘ W.incl₀) ∘ f'.toDiffeomorph from funext G.glue]
        exact (f'.toDiffeomorph.surjective.range_comp _).trans (range_comp _ _)
      exact isOpen_image_of_cover G.isClosedEmbedding₁ G.isClosedEmbedding₀.isClosed_range hi
        ((union_comm _ _).trans G.range_union) hU
        (((𝓡∂ (2 + 1)).disjoint_interior_boundary).mono hUi
          (W.range_union ▸ subset_union_left))
  charMap_homotopic :=
    let ⟨H⟩ := D.charMap_homotopic
    ⟨D.glueHomotopy g hf' G F hF hmap H⟩

/-- The identification of the outgoing end of a glued exterior. -/
theorem glue_toSurface_apply (m : W.base₁.M) :
    (D.glue g hf' G F hF hmap e he).toSurface.toDiffeomorph (G.base₁.toDiffeomorph m) =
      e.toDiffeomorph m :=
  congrArg e.toDiffeomorph (G.base₁.toDiffeomorph.symm_apply_apply m)

end ExteriorData

end FurtherProofs.HQFTComparison

end

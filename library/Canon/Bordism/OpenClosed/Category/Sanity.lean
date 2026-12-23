/-
Tests for the open-closed cobordism category.
-/
import Canon.Bordism.OpenClosed.Category
import Canon.Bordism.OpenClosed.DisjointUnion
import Canon.Bordism.OpenClosed.Relabel
import Canon.Bordism.OpenClosed.Cylinder
import Canon.Bordism.OpenClosed.Collared.Sanity
import Canon.Bordism.OpenClosed.Cylinder.Sanity
import Canon.Bordism.OpenClosed.Generators.Sanity
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.OpenClosedBordism.GluingComponents
import Canon.Lemmas.OpenClosedBordism.WordObjects
import Canon.Lemmas.OpenClosedTFT.Euler.Gluing
import Canon.Lemmas.OpenClosedTFT.Marked.DatumCylinder
import Canon.Lemmas.OpenClosedTFT.Marked.GeneratorEuler

/-!
# Tests for the open-closed cobordism category

Equivalent cobordisms give the same morphism, the identity is the cylinder, composition is gluing,
and the exchange of two circles or of two intervals is a morphism other than the identity.
Composites are computed: permutations of three circles compose in the order of gluing, an
exchange is its own inverse, the zipper followed by its reverse has a window, and the co-pants
followed by the pants has a handle, so that neither is the identity of the circle.

Every object is isomorphic to the one-manifold of a sequence, so the category on sequences is a
skeleton of this one.
-/

noncomputable section

namespace OpenClosedBordism.CategorySanity

open scoped Manifold ContDiff Topology
open CategoryTheory Set CompactOrientedCurve
open OpenClosedBordism.GeneratorsSanity (zipper_freeBoundary_mid)

theorem comp_eq_mk_glue {X Y Z : CompactOrientedCurve} (W₁ : OpenClosedBordism X Y)
    (W₂ : OpenClosedBordism Y Z) :
    CategoryStruct.comp (X := X) (Y := Y) (Z := Z) (Hom.mk W₁) (Hom.mk W₂) =
      Hom.mk (glue W₁ W₂) :=
  Hom.mk_comp_mk (isGluing_glue W₁ W₂)

theorem id_eq_mk_cylinder (X : CompactOrientedCurve) : 𝟙 X = Hom.mk (cylinder X) :=
  rfl

theorem cylinder_comp {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y) :
    CategoryStruct.comp (X := X) (Y := X) (Z := Y) (Hom.mk (cylinder X)) (Hom.mk W) =
      Hom.mk W :=
  Hom.id_comp (Hom.mk W)

theorem mk_eq_of_equiv {X Y : CompactOrientedCurve} {W W' : OpenClosedBordism X Y}
    (h : W.Equiv W') : Hom.mk W = Hom.mk W' :=
  Hom.mk_eq_mk_iff.2 h

theorem mk_glue_cylinder {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y) :
    Hom.mk (glue W (cylinder Y)) = Hom.mk W :=
  (Hom.mk_comp_mk (isGluing_glue W (cylinder Y))).symm.trans (Hom.comp_id (Hom.mk W))

theorem equiv_cylinder_ofDiffeo_refl (X : CompactOrientedCurve) :
    (cylinder X).Equiv (OpenClosedBordism.ofDiffeo (Diffeomorph.refl (𝓡∂ 1) X.carrier ∞)
      (Manifold.Orientation.preserves_diffeomorph_refl X.orientation)) :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => rfl,
    fun _ => rfl⟩

theorem not_joined_sum {X Y : CompactOrientedCurve} (x : X.carrier) (y : Y.carrier) :
    ¬ Joined (Sum.inl x : (X.sum Y).carrier) (Sum.inr y) := fun j => by
  obtain ⟨z, hz⟩ := (isPreconnected_range j.somePath.continuous).subset_isClopen
    (⟨isClosed_range_inl, isOpen_range_inl⟩ :
      IsClopen (range (Sum.inl : X.carrier → X.carrier ⊕ Y.carrier)))
    ⟨Sum.inl x, ⟨0, j.somePath.source⟩, ⟨x, rfl⟩⟩ ⟨1, j.somePath.target⟩
  exact Sum.inl_ne_inr hz

theorem exchange_ne_id {X : CompactOrientedCurve} (x : X.carrier) :
    Hom.mk (OpenClosedBordism.ofDiffeo (sumComm X X) (preserves_sumComm X X)) ≠
      Hom.mk (cylinder (X.sum X)) := fun h =>
  not_equiv_ofDiffeo_of_not_joined (preserves_sumComm X X)
    (Manifold.Orientation.preserves_diffeomorph_refl (X.sum X).orientation)
    (x := Sum.inl x) (fun j => not_joined_sum x x j.symm)
    ((Hom.mk_eq_mk_iff.1 h).trans (equiv_cylinder_ofDiffeo_refl (X.sum X)))

theorem interval_exchange_ne_id :
    Hom.mk (OpenClosedBordism.ofDiffeo (sumComm interval interval)
        (preserves_sumComm interval interval)) ≠
      Hom.mk (cylinder (interval.sum interval)) :=
  exchange_ne_id (⟨0, by simp⟩ : Icc (0 : ℝ) 1)

theorem not_subsingleton_hom :
    ¬ Subsingleton (Hom (circle.sum circle) (circle.sum circle)) := fun h =>
  exchange_ne_id (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1) (h.elim _ _)

theorem not_subsingleton_arrows :
    ¬ Subsingleton (circle.sum circle ⟶ circle.sum circle) :=
  not_subsingleton_hom

/-- The cylinders with relabelled ends compose as the diffeomorphisms do, also between different
objects: `(τ ∘ σ)` is `σ` followed by `τ`. -/
theorem diffeomorphisms_compose_in_order {X Y Z : CompactOrientedCurve}
    (a : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier) (ha : X.orientation.Preserves Y.orientation a)
    (b : Y.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Z.carrier) (hb : Y.orientation.Preserves Z.orientation b) :
    CategoryStruct.comp (X := X) (Y := Y) (Z := Z) (Hom.mk (OpenClosedBordism.ofDiffeo a ha))
        (Hom.mk (OpenClosedBordism.ofDiffeo b hb)) =
      Hom.mk (OpenClosedBordism.ofDiffeo (a.trans b) (ha.diffeomorph_trans hb)) := by
  obtain ⟨j₁, j₂, h, hin, hout⟩ :=
    exists_isGluing_self_cylinder (OpenClosedBordism.ofDiffeo a ha)
  exact Hom.mk_comp_mk (W₂ := OpenClosedBordism.ofDiffeo b hb)
    (V := (OpenClosedBordism.ofDiffeo a ha).relabelOut b hb) (j₁ := j₁) (j₂ := j₂)
    ⟨h, hin, fun y => hout (b.symm y)⟩

theorem endomorphisms_compose_in_order {X : CompactOrientedCurve}
    (a b : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier) (ha : X.orientation.Preserves X.orientation a)
    (hb : X.orientation.Preserves X.orientation b) :
    CategoryStruct.comp (X := X) (Y := X) (Z := X) (Hom.mk (OpenClosedBordism.ofDiffeo a ha))
        (Hom.mk (OpenClosedBordism.ofDiffeo b hb)) =
      Hom.mk (OpenClosedBordism.ofDiffeo (a.trans b) (ha.diffeomorph_trans hb)) :=
  diffeomorphisms_compose_in_order a ha b hb

theorem exchange_comp_exchange (X : CompactOrientedCurve) :
    CategoryStruct.comp (X := X.sum X) (Y := X.sum X) (Z := X.sum X)
        (Hom.mk (OpenClosedBordism.ofDiffeo (sumComm X X) (preserves_sumComm X X)))
        (Hom.mk (OpenClosedBordism.ofDiffeo (sumComm X X) (preserves_sumComm X X))) =
      𝟙 (X.sum X) :=
  (endomorphisms_compose_in_order (sumComm X X) (sumComm X X) (preserves_sumComm X X)
    (preserves_sumComm X X)).trans (Hom.mk_eq_mk_iff.2
      ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => rfl,
        fun y => by rcases y with y | y <;> rfl⟩)

theorem exists_noncommuting_endomorphisms :
    ∃ (a b : ((circle.sum circle).sum circle).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯
        ((circle.sum circle).sum circle).carrier)
      (ha : ((circle.sum circle).sum circle).orientation.Preserves
        ((circle.sum circle).sum circle).orientation a)
      (hb : ((circle.sum circle).sum circle).orientation.Preserves
        ((circle.sum circle).sum circle).orientation b),
      CategoryStruct.comp (X := (circle.sum circle).sum circle)
          (Y := (circle.sum circle).sum circle) (Z := (circle.sum circle).sum circle)
          (Hom.mk (OpenClosedBordism.ofDiffeo a ha)) (Hom.mk (OpenClosedBordism.ofDiffeo b hb)) ≠
        CategoryStruct.comp (X := (circle.sum circle).sum circle)
          (Y := (circle.sum circle).sum circle) (Z := (circle.sum circle).sum circle)
          (Hom.mk (OpenClosedBordism.ofDiffeo b hb))
          (Hom.mk (OpenClosedBordism.ofDiffeo a ha)) := by
  let T := (circle.sum circle).sum circle
  let a : T.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ T.carrier :=
    sumCongr (sumComm circle circle) (Diffeomorph.refl (𝓡∂ 1) circle.carrier ∞)
  let b : T.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ T.carrier :=
    ((sumAssoc circle circle circle).trans
      (sumCongr (Diffeomorph.refl (𝓡∂ 1) circle.carrier ∞) (sumComm circle circle))).trans
      (sumAssoc circle circle circle).symm
  have ha : T.orientation.Preserves T.orientation a :=
    Manifold.Orientation.Preserves.sumMap (preserves_sumComm circle circle)
      (Manifold.Orientation.preserves_diffeomorph_refl circle.orientation)
  have hb : T.orientation.Preserves T.orientation b :=
    ((preserves_sumAssoc circle circle circle).diffeomorph_trans
      (show (circle.sum (circle.sum circle)).orientation.Preserves
          (circle.sum (circle.sum circle)).orientation
          (sumCongr (Diffeomorph.refl (𝓡∂ 1) circle.carrier ∞) (sumComm circle circle)) from
        Manifold.Orientation.Preserves.sumMap
          (Manifold.Orientation.preserves_diffeomorph_refl circle.orientation)
          (preserves_sumComm circle circle))).diffeomorph_trans
      (preserves_sumAssoc_symm circle circle circle)
  refine ⟨a, b, ha, hb, fun h => ?_⟩
  rw [endomorphisms_compose_in_order, endomorphisms_compose_in_order] at h
  let c : circle.carrier := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1
  exact not_equiv_ofDiffeo_of_not_joined (ha.diffeomorph_trans hb) (hb.diffeomorph_trans ha)
    (x := Sum.inl (Sum.inl c))
    (fun j => not_joined_sum (X := circle.sum circle) (Y := circle) (Sum.inr c) c j.symm)
    (Hom.mk_eq_mk_iff.1 h)

theorem halfDiscCap_comp_halfDisc_ne_id :
    CategoryStruct.comp (X := interval) (Y := CompactOrientedCurve.empty) (Z := interval)
        (Hom.mk halfDiscCap) (Hom.mk halfDisc) ≠ 𝟙 interval := by
  intro h
  let x : interval.carrier := (⟨0, by simp⟩ : Icc (0 : ℝ) 1)
  have he := Hom.mk_eq_mk_iff.1 ((Hom.mk_comp_mk (isGluing_glue halfDiscCap halfDisc)).symm.trans h)
  exact not_joined_glue_empty halfDiscCap halfDisc x x
    ((he.joined_iff x x).2 (CylinderSanity.joined_inEnd_outEnd interval x))

theorem zipper_comp_cozipper_ne_id :
    CategoryStruct.comp (X := circle) (Y := interval) (Z := circle)
        (Hom.mk zipper) (Hom.mk cozipper) ≠ 𝟙 circle := by
  intro h
  have he := Hom.mk_eq_mk_iff.1 ((Hom.mk_comp_mk (isGluing_glue zipper cozipper)).symm.trans h)
  obtain ⟨w, hw, hne⟩ := zipper_freeBoundary_mid
  exact (he.freeBoundary_nonempty
    ⟨_, glueInl_mem_freeBoundary zipper cozipper hw hne⟩).ne_empty
      CylinderSanity.freeBoundary_annulus

/-- The merging strip as a morphism from two intervals to one differs from the half-disc cap next
to the cylinder. -/
theorem merge_ne_halfDiscCap_sum_id :
    Hom.mk merge ≠ Hom.mk ((halfDiscCap.sum (cylinder interval)).relabelOut
      (emptySum interval) (preserves_emptySum interval)) :=
  fun h => GeneratorsSanity.merge_not_equiv_halfDiscCap_sum_cylinder (Hom.mk_eq_mk_iff.1 h)

/-- The zipper as a morphism from the circle to the interval differs from the cap next to the half
disc. -/
theorem zipper_ne_cap_sum_halfDisc :
    Hom.mk zipper ≠ Hom.mk (((cap.sum halfDisc).relabelOut (emptySum interval)
      (preserves_emptySum interval)).relabelIn (sumEmpty circle).symm
        (preserves_sumEmpty circle).diffeomorph_symm) :=
  fun h => GeneratorsSanity.zipper_not_equiv_cap_sum_halfDisc (Hom.mk_eq_mk_iff.1 h)

open AlgebraicTopology in
theorem euler_two_circles :
    (∃ n, IsHomologyFinite (circle.sum circle).carrier n) ∧
      eulerCharacteristic (circle.sum circle).carrier = 0 := by
  have h0 : eulerCharacteristic circle.carrier = 0 :=
    (eulerCharacteristic_eq_of_homeomorph
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.toHomeomorph).trans
      BordismB.eulerCharacteristic_circle
  obtain ⟨n, f⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 1) circle.carrier
  exact ⟨⟨n + 1, (f.sum f).1⟩, (f.sum f).2.trans (by rw [h0]; rfl)⟩

open AlgebraicTopology in
theorem copants_comp_pants_ne_id :
    CategoryStruct.comp (X := circle) (Y := circle.sum circle) (Z := circle)
        (Hom.mk copants) (Hom.mk pants) ≠ 𝟙 circle := by
  intro h
  obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1 ((Hom.mk_comp_mk (isGluing_glue copants pants)).symm.trans h)
  have hcyl : eulerCharacteristic (cylinder circle).carrier = 0 :=
    (OpenClosedTFT.MarkedSurface.eulerCharacteristic_icc_prod circle.carrier).trans
      ((eulerCharacteristic_eq_of_homeomorph
        (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.toHomeomorph).trans
        BordismB.eulerCharacteristic_circle)
  have hp : eulerCharacteristic pants.carrier = -1 := connected_euler_pants.2
  have hc : eulerCharacteristic copants.carrier = -1 := connected_euler_pants.2
  obtain ⟨n₁, f₁⟩ := exists_isHomologyFinite_of_compactSpace Manifold.quarterPlane copants.carrier
  obtain ⟨n₂, f₂⟩ := exists_isHomologyFinite_of_compactSpace Manifold.quarterPlane pants.carrier
  obtain ⟨⟨n₃, f₃⟩, hF⟩ := euler_two_circles
  have hglue := eulerCharacteristic_add_of_collars (X := (glue copants pants).carrier)
    (c₁ := copants.outCollar) (c₂ := pants.inCollar)
    (copants.isLocalDiffeomorph_outCollar.isLocalHomeomorph.isOpenEmbedding_of_injective
      copants.injective_outCollar)
    (pants.isLocalDiffeomorph_inCollar.isLocalHomeomorph.isOpenEmbedding_of_injective
      pants.injective_inCollar)
    (j₁ := glueInl copants pants) (j₂ := glueInr copants pants)
    GluedSpace.continuous_inl GluedSpace.continuous_inr
    (injective_glueInl copants pants) (injective_glueInr copants pants)
    (range_glueInl_union copants pants) (glueInl_eq_glueInr_iff copants pants) f₁ f₂ f₃
  rw [eulerCharacteristic_eq_of_homeomorph ψ.toHomeomorph, hcyl, hF, hc, hp] at hglue
  norm_num at hglue

/-- Every object is isomorphic in the category to the standard one-manifold of a sequence of
circles and intervals. -/
theorem exists_iso_ofSeq (X : CompactOrientedCurve) :
    ∃ l : List (Fin 2), Nonempty (ofSeq l ≅ X) :=
  X.nonempty_iso_ofSeq

/-- A closed component is remembered: the disc followed by the cap, a sphere, is not the identity
of the empty curve. -/
theorem disc_comp_cap_ne_id :
    CategoryStruct.comp (X := CompactOrientedCurve.empty) (Y := circle)
        (Z := CompactOrientedCurve.empty) (Hom.mk disc) (Hom.mk cap) ≠
      𝟙 CompactOrientedCurve.empty := by
  intro h
  obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1
    ((Hom.mk_comp_mk (isGluing_glue disc cap)).symm.trans h)
  obtain ⟨c⟩ : Nonempty circle.carrier := ⟨Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1⟩
  obtain ⟨-, p⟩ := ψ (glueInl disc cap (disc.outEnd c))
  exact p.elim

end OpenClosedBordism.CategorySanity

end

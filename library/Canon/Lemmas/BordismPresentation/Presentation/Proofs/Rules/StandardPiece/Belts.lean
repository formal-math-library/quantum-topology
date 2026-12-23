/-
From the middle circle of a marked cell to a belt, and the diffeomorphisms of structural cells.
-/
import Canon.Bordism.BordismBicat
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Slab
import Canon.Lemmas.BordismPresentation.Generation.Translation.Laws
import Canon.Lemmas.BordismPresentation.Generation.Translation.Surjective
import Canon.Lemmas.BordismPresentation.Model.TimeReverseLaws
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Standardise
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.UpperDisc
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.Cells

/-!
# Belts of marked cells and structural isomorphisms in bordisms

In the bordism bicategory isomorphisms made of associators,
unitors and whiskering are mapping cylinders of the isomorphisms glued and composed alike.

## Main results

* `BordismPresentation.StandardPiece.exists_isBeltAt_of_hasMarkedCell`: the same from a marked
  cell, keeping the feet.
* `IsCylinderOf.trans`, `IsCylinderOf.whiskerLeft`, `IsCylinderOf.whiskerRight`,
  `IsCylinderOf.symm`: the calculus of mapping cylinders.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric Topology BordismB BordismB.TwoBordism
open CategoryTheory Bicategory
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery

/-- The boundary circle runs over all points of length one. -/
theorem exists_discBoundary_eq (z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hz : ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1) : ∃ u, discBoundary u = z := by
  let w : ℂ := Complex.orthonormalBasisOneI.repr.symm (z : EuclideanSpace ℝ (Fin 2))
  have hw : ‖w‖ = 1 :=
    (Complex.orthonormalBasisOneI.repr.symm.norm_map (z : EuclideanSpace ℝ (Fin 2))).trans hz
  have he : Complex.orthonormalBasisOneI.repr w = (z : EuclideanSpace ℝ (Fin 2)) :=
    Complex.orthonormalBasisOneI.repr.apply_symm_apply _
  exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, Subtype.ext he⟩

section Belts

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}

/-- The middle circle of the side of a solid cylinder whose image is a set of the outgoing
surface is an embedded circle of that surface. -/
theorem exists_middle_curve {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
    (hc : Continuous h) (hi : Injective h) {c : Set M.carrier}
    (he : W.outEnd '' c = h '' beltSet) :
    ∃ γ : C(Circle, M.carrier), IsEmbedding γ ∧ range γ = c ∧
      ∀ u, W.outEnd (γ u) = h (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u) := by
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm : ∀ u, ∃ y ∈ c, W.outEnd y = h (m, discBoundary u) := fun u => by
    have hmem : h (m, discBoundary u) ∈ h '' beltSet :=
      mem_image_of_mem h (show (m, discBoundary u) ∈ beltSet from ⟨rfl, norm_discBoundary u⟩)
    rw [← he] at hmem
    exact hmem
  choose γ hγc hγ using hm
  have hout := W.outEnd.continuous.isClosedEmbedding (Handle.injective_outEnd W)
  have hcont : Continuous γ := hout.isEmbedding.continuous_iff.2
    ((hc.comp (continuous_const.prodMk continuous_discBoundary)).congr fun u => (hγ u).symm)
  refine ⟨⟨γ, hcont⟩, (hcont.isClosedEmbedding fun u v huv => ?_).isEmbedding, ?_, hγ⟩
  · have e := hi ((hγ u).symm.trans ((congrArg W.outEnd huv).trans (hγ v)))
    exact Circle.ext (Complex.orthonormalBasisOneI.repr.injective
      (congrArg (fun q => (q.2 : EuclideanSpace ℝ (Fin 2))) e))
  · refine Subset.antisymm (range_subset_iff.2 hγc) fun y hy => ?_
    obtain ⟨⟨t, z⟩, ⟨ht, hz⟩, e⟩ := he.le (mem_image_of_mem _ hy)
    obtain rfl : t = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext ht
    obtain ⟨u, rfl⟩ := exists_discBoundary_eq z hz
    exact ⟨u, Handle.injective_outEnd W ((hγ u).trans e)⟩

variable {M₁ N₁ : ClosedOrientedManifold 1} [IsEmpty M₁.carrier] [IsEmpty N₁.carrier]
  {S T : BordismB M₁ N₁}

/-- **A marked cell gives a belt on its feet.**  A bordism of surfaces whose translation is a slab
with a solid cylinder whose middle circle is `C` is a handle on these feet with belt `C`. -/
theorem exists_isBeltAt_of_hasMarkedCell {W : BordismB (toSurface S) (toSurface T)}
    {d : Bool → EuclideanSpace ℝ (Fin 2) → S.carrier} {C : Set T.carrier}
    (h : HasMarkedCell (toClass (Hom.mk W)) handleEnds (footMap d) beltSet C)
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡∂ (1 + 1)) ∞ (d i)) (hdi : Injective (uncurry d)) :
    ∃ γ, Handle.IsBeltAt W (fun i => surfaceEquiv S ∘ d i) γ ∧ IsEmbedding γ ∧
      range γ = surfaceEquiv T '' C := by
  obtain ⟨c, b, hc, hb, hbi, hu, ha, hm, hC⟩ := h.exists_endCylinder
  obtain ⟨γ, hγ, hr, hout⟩ := exists_middle_curve hb hbi hC
  refine ⟨γ, ⟨⟨fun i => (Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff (surfaceEquiv S)).2
    (hd i), fun _ _ e => hdi ((surfaceEquiv S).injective e)⟩, c, b, hc, hb, hbi, hu,
    fun z => ?_, fun z => ?_, hm, hout⟩, hγ, hr⟩
  · refine (ha ⟨(0, z), .inl rfl⟩).trans ?_
    simp [footMap]
  · refine (ha ⟨(1, z), .inr rfl⟩).trans ?_
    simp [footMap]

end Belts

section Cylinders

variable {a b c : (BordismBicat 1).carrier} {f g h : a ⟶ b}

/-- The isomorphism `i` of bordisms is the mapping cylinder of `p`. -/
def IsCylinderOf (i : f ≅ g) (p : CollarDiffeo (M := a.as) (N := b.as) f g) : Prop :=
  i.hom = Class.ofDiffeo p

/-- The inverse is the mapping cylinder of the inverse. -/
theorem IsCylinderOf.symm {i : f ≅ g} {p} (hi : IsCylinderOf i p) : IsCylinderOf i.symm p.symm := by
  have e : Class.vcomp i.inv (Class.ofDiffeo p) = Class.id _ := hi ▸ i.inv_hom_id
  exact (Class.vcomp_id _).symm.trans ((congrArg (Class.vcomp _)
    (Class.vcomp_ofDiffeo_symm p).symm).trans ((Class.vcomp_assoc _ _ _).symm.trans
      ((congrArg (fun c => Class.vcomp c (Class.ofDiffeo p.symm)) e).trans (Class.id_vcomp _))))

/-- One mapping cylinder after another. -/
theorem IsCylinderOf.trans {i : f ≅ g} {j : g ≅ h} {p q} (hi : IsCylinderOf i p)
    (hj : IsCylinderOf j q) : IsCylinderOf (i ≪≫ j) (p.trans q) :=
  (congrArg₂ Class.vcomp hi hj).trans (Class.vcomp_ofDiffeo p q)

/-- A bordism before a mapping cylinder. -/
theorem IsCylinderOf.whiskerLeft (l : c ⟶ a) {i : f ≅ g} {p} (hi : IsCylinderOf i p) :
    IsCylinderOf (whiskerLeftIso l i)
      (glueDiffeo (CollarDiffeo.refl (l : BordismB c.as a.as)) p) :=
  (congrArg₂ Class.hglue (Class.ofDiffeo_refl _).symm hi).trans (Class.hglue_ofDiffeo _ _)

/-- A bordism after a mapping cylinder. -/
theorem IsCylinderOf.whiskerRight {i : f ≅ g} {p} (hi : IsCylinderOf i p) (l : b ⟶ c) :
    IsCylinderOf (whiskerRightIso i l)
      (glueDiffeo p (CollarDiffeo.refl (l : BordismB b.as c.as))) :=
  (congrArg₂ Class.hglue hi (Class.ofDiffeo_refl _).symm).trans (Class.hglue_ofDiffeo _ _)

/-- The identity is the mapping cylinder of the identity. -/
theorem isCylinderOf_refl (f : a ⟶ b) : IsCylinderOf (Iso.refl f) (CollarDiffeo.refl _) :=
  (Class.ofDiffeo_refl _).symm

/-- The associator is a mapping cylinder. -/
theorem isCylinderOf_associator {d : (BordismBicat 1).carrier} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) :
    IsCylinderOf (α_ f g h) (assocDiffeo (f : BordismB a.as b.as) (g : BordismB b.as c.as)
      (h : BordismB c.as d.as)) :=
  rfl

/-- The left unitor is a mapping cylinder. -/
theorem isCylinderOf_leftUnitor (f : a ⟶ b) :
    IsCylinderOf (λ_ f) (leftUnitDiffeo (f : BordismB a.as b.as) 1 one_pos) :=
  rfl

/-- The right unitor is a mapping cylinder. -/
theorem isCylinderOf_rightUnitor (f : a ⟶ b) :
    IsCylinderOf (ρ_ f) (rightUnitDiffeo (f : BordismB a.as b.as) 1 one_pos) :=
  rfl

/-- The inverse of an isomorphism which is a mapping cylinder. -/
theorem IsCylinderOf.inv_eq {i : f ≅ g} {p} (hi : IsCylinderOf i p) :
    i.inv = Class.ofDiffeo p.symm :=
  hi.symm

end Cylinders

/-- A class between mapping cylinders, reversed. -/
theorem classTimeReverse_between {M N : ClosedOrientedManifold 1} {S S' T' T : BordismB M N}
    (p : CollarDiffeo S S') (q : CollarDiffeo T' T) (x : Class S' T') :
    classTimeReverse (Class.vcomp (Class.ofDiffeo p) (Class.vcomp x (Class.ofDiffeo q))) =
      Class.vcomp (Class.ofDiffeo q.symm)
        (Class.vcomp (classTimeReverse x) (Class.ofDiffeo p.symm)) := by
  rw [classTimeReverse_vcomp, classTimeReverse_vcomp, Class.vcomp_assoc,
    classTimeReverse_ofDiffeo, classTimeReverse_ofDiffeo]

/-- A class whiskered by two bordisms, reversed. -/
theorem classTimeReverse_whiskered {M N P Q : ClosedOrientedManifold 1} {S T : BordismB N P}
    (h : BordismB M N) (l : BordismB P Q) (x : Class S T) :
    classTimeReverse (Class.hglue (Class.hglue (Class.id h) x) (Class.id l)) =
      Class.hglue (Class.hglue (Class.id h) (classTimeReverse x)) (Class.id l) := by
  rw [classTimeReverse_hglue, classTimeReverse_hglue, classTimeReverse_id, classTimeReverse_id]

/-- **A marked cell between mapping cylinders gives a handle.**  If a class is a marked cell with
feet `d` between mapping cylinders, it is the class of a handle on the feet moved back, whose belt
is the mark moved on; the class reversed is that of the reversed handle. -/
theorem exists_handle_of_markedCell {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier]
    [IsEmpty N.carrier] {R S' T' U : BordismB M N} (p : CollarDiffeo R S')
    (q : CollarDiffeo T' U) {x : Class S' T'} {x' : Class T' S'}
    (hx' : classTimeReverse x = x') {d : Bool → EuclideanSpace ℝ (Fin 2) → S'.carrier}
    {C : Set T'.carrier} (h : HasMarkedCell x handleEnds (footMap d) beltSet C)
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡∂ (1 + 1)) ∞ (d i)) (hdi : Injective (uncurry d))
    {y : Class R U} {y' : Class U R}
    (hy : y = Class.vcomp (Class.ofDiffeo p) (Class.vcomp x (Class.ofDiffeo q)))
    (hy' : y' = Class.vcomp (Class.ofDiffeo q.symm)
      (Class.vcomp x' (Class.ofDiffeo p.symm))) :
    ∃ (W : BordismB (toSurface R) (toSurface U)) (γ : C(Circle, (toSurface U).carrier)),
      toClass (Hom.mk W) = y ∧ toClass (Hom.reverse (Hom.mk W)) = y' ∧
      Handle.IsBeltAt W (fun i => surfaceEquiv R ∘ fun z => p.symm (d i z)) γ ∧ IsEmbedding γ ∧
      range γ = surfaceEquiv U '' ((fun v => q v) '' C) := by
  subst hy hy' hx'
  obtain ⟨z, hz⟩ :=
    toClass_surjective (Class.vcomp (Class.ofDiffeo p) (Class.vcomp x (Class.ofDiffeo q)))
  obtain ⟨W, rfl⟩ := z.exists_rep
  obtain ⟨γ, hγ, hγe, hγr⟩ := exists_isBeltAt_of_hasMarkedCell
    (d := fun i z => p.symm (d i z)) (hz ▸ (h.vcomp_ofDiffeo q).ofDiffeo_vcomp p)
    (fun i => (Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff p.symm.toDiffeomorph).2 (hd i))
    fun a b e => hdi (p.symm.toDiffeomorph.injective e)
  refine ⟨W, γ, hz, ?_, hγ, hγe, hγr⟩
  rw [toClass_reverse, hz, classTimeReverse_between]

end BordismPresentation.StandardPiece

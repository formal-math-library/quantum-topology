import Canon.Lemmas.CoendAlgebra.CrossedLegs
import Canon.Lemmas.CoendAlgebra.Crossing

/-!
# The crossings of the coend of crossed sets

For the coend `F` of the braided category of crossed `G`-sets and relations, whose points are the
pairs `(s, c)` of elements of `G`, an automorphism of `F ⊗ F` whose legs are the linked braids,
or the nested braids, is an explicit bijection of pairs of points.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory.CrossedRel

variable {G : Type} [Group G]

/-- The linked braid of four strands, for crossed sets. -/
theorem rel_linkedBraid (a b c d : CrossedRel G) (x₁ : a.α) (x₂ : b.α) (x₃ : c.α) (x₄ : d.α)
    (q : (c.α × d.α) × (a.α × b.α)) :
    Hom.rel (linkedBraid a b c d).hom (((x₁, x₂), (x₃, x₄)) : (a.α × b.α) × (c.α × d.α)) q ↔
      ((((a.deg x₁ * b.deg x₂) • x₃, b.deg x₂ • x₄),
        ((d.deg (b.deg x₂ • x₄))⁻¹ • x₁, x₂)) : (c.α × d.α) × (a.α × b.α)) = q := by
  simp only [linkedBraid, tensorμ, tensorδ, rel_comp, rel_tensorHom, rel_whiskerLeft,
    rel_whiskerRight, rel_associator_hom, rel_associator_inv, rel_braiding_hom,
    rel_braiding_inv, exists_tensor, exists_eq_left', and_assoc, exists_and_left, mul_smul]

/-- The nested braid of four strands, for crossed sets. -/
theorem rel_nestedBraid (a b c d : CrossedRel G) (x₁ : a.α) (x₂ : b.α) (x₃ : c.α) (x₄ : d.α)
    (q : (c.α × d.α) × (a.α × b.α)) :
    Hom.rel (nestedBraid a b c d).hom (((x₁, x₂), (x₃, x₄)) : (a.α × b.α) × (c.α × d.α)) q ↔
      ((((a.deg x₁ * b.deg x₂) • x₃, x₄),
        ((d.deg x₄)⁻¹ • x₁, (d.deg x₄)⁻¹ • x₂)) : (c.α × d.α) × (a.α × b.α)) = q := by
  simp only [nestedBraid, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom, rel_associator_inv,
    rel_braiding_hom, rel_braiding_inv, exists_tensor, exists_eq_left', deg_tensorObj,
    and_assoc, exists_and_left]
  exact Iff.rfl

/-- An automorphism of `F ⊗ F`, for the coend `F` of crossed sets, whose legs are the linked
braids is the bijection `linkedPt`. -/
theorem rel_of_isLinkedCrossing {L : coend G ⊗ coend G ≅ coend G ⊗ coend G}
    (hL : ∀ (V W : CrossedRel G) [HasRightDual V] [HasRightDual W],
      (coendι W ⊗ₘ coendι V) ≫ L.hom =
        (linkedBraid (Wᘁ : CrossedRel G) W (Vᘁ : CrossedRel G) V).hom ≫ (coendι V ⊗ₘ coendι W))
    (p₁ p₂ : CoendPt G) (q : CoendPt G × CoendPt G) :
    Hom.rel L.hom ((p₁, p₂) : CoendPt G × CoendPt G) q ↔ q = linkedPt p₁ p₂ := by
  obtain ⟨s₁, c₁⟩ := p₁
  obtain ⟨s₂, c₂⟩ := p₂
  rw [rel_of_legs L.hom _ (hL (orbit s₂) (orbit s₁)) c₁ c₂ _
    fun y' => rel_linkedBraid _ _ _ _ _ _ _ _ y']
  have e : ∀ q' : CoendPt G × CoendPt G, q' = linkedPt ⟨s₁, c₁⟩ ⟨s₂, c₂⟩ → (q = q' ↔
      q = linkedPt ⟨s₁, c₁⟩ ⟨s₂, c₂⟩) := fun q' hq' => by rw [hq']
  refine e _ (_root_.Prod.ext (CoendPt.ext ?_ ?_) (CoendPt.ext ?_ ?_)) <;>
    simp only [linkedPt, CoendPt.twist, CoendPt.target, deg_rightDual, smul_eq_mul] <;>
    group

/-- An automorphism of `F ⊗ F`, for the coend `F` of crossed sets, whose legs are the nested
braids is the bijection `nestedPt`. -/
theorem rel_of_isNestedCrossing {N : coend G ⊗ coend G ≅ coend G ⊗ coend G}
    (hN : ∀ (V W : CrossedRel G) [HasRightDual V] [HasRightDual W],
      (coendι W ⊗ₘ coendι V) ≫ N.hom =
        (nestedBraid (Wᘁ : CrossedRel G) W (Vᘁ : CrossedRel G) V).hom ≫ (coendι V ⊗ₘ coendι W))
    (p₁ p₂ : CoendPt G) (q : CoendPt G × CoendPt G) :
    Hom.rel N.hom ((p₁, p₂) : CoendPt G × CoendPt G) q ↔ q = nestedPt p₁ p₂ := by
  obtain ⟨s₁, c₁⟩ := p₁
  obtain ⟨s₂, c₂⟩ := p₂
  rw [rel_of_legs N.hom _ (hN (orbit s₂) (orbit s₁)) c₁ c₂ _
    fun y' => rel_nestedBraid _ _ _ _ _ _ _ _ y']
  have e : ∀ q' : CoendPt G × CoendPt G, q' = nestedPt ⟨s₁, c₁⟩ ⟨s₂, c₂⟩ → (q = q' ↔
      q = nestedPt ⟨s₁, c₁⟩ ⟨s₂, c₂⟩) := fun q' hq' => by rw [hq']
  refine e _ (_root_.Prod.ext (CoendPt.ext ?_ ?_) (CoendPt.ext ?_ ?_)) <;>
    simp only [nestedPt, CoendPt.twist, CoendPt.target, deg_rightDual, smul_eq_mul] <;>
    group

section Transport

variable (A : CoendAlgebra (CrossedRel G)) (e : coend G ≅ A.X)
  (he : ∀ (V : CrossedRel G) [HasRightDual V], coendι V ≫ e.hom = A.ι V)

include he

/-- For a coend algebra of crossed sets, identified with the pairs `(s, c)` by an isomorphism
that respects the coend maps, the linked crossing is the bijection `linkedPt`. -/
theorem rel_linkedCrossing_of_iso (p₁ p₂ : CoendPt G) (q : CoendPt G × CoendPt G) :
    Hom.rel ((e.hom ⊗ₘ e.hom) ≫ A.linkedCrossing.hom ≫ (e.inv ⊗ₘ e.inv))
        ((p₁, p₂) : CoendPt G × CoendPt G) q ↔ q = linkedPt p₁ p₂ := by
  have he' : ∀ (V : CrossedRel G) [HasRightDual V], A.ι V ≫ e.inv = coendι V := fun V _ => by
    rw [← he V, Category.assoc, e.hom_inv_id, Category.comp_id]
  refine rel_of_isLinkedCrossing
    (L := (tensorIso e e) ≪≫ A.linkedCrossing ≪≫ (tensorIso e e).symm) (fun V W _ _ => ?_) p₁ p₂ q
  change (coendι W ⊗ₘ coendι V) ≫ (e.hom ⊗ₘ e.hom) ≫ A.linkedCrossing.hom ≫ (e.inv ⊗ₘ e.inv) = _
  rw [tensorHom_comp_tensorHom_assoc, he, he,
    reassoc_of% A.ι_linkedCrossing_hom V W, tensorHom_comp_tensorHom, he', he']

/-- For a coend algebra of crossed sets, identified with the pairs `(s, c)` by an isomorphism
that respects the coend maps, the nested crossing is the bijection `nestedPt`. -/
theorem rel_nestedCrossing_of_iso (p₁ p₂ : CoendPt G) (q : CoendPt G × CoendPt G) :
    Hom.rel ((e.hom ⊗ₘ e.hom) ≫ A.nestedCrossing.hom ≫ (e.inv ⊗ₘ e.inv))
        ((p₁, p₂) : CoendPt G × CoendPt G) q ↔ q = nestedPt p₁ p₂ := by
  have he' : ∀ (V : CrossedRel G) [HasRightDual V], A.ι V ≫ e.inv = coendι V := fun V _ => by
    rw [← he V, Category.assoc, e.hom_inv_id, Category.comp_id]
  refine rel_of_isNestedCrossing
    (N := (tensorIso e e) ≪≫ A.nestedCrossing ≪≫ (tensorIso e e).symm) (fun V W _ _ => ?_) p₁ p₂ q
  change (coendι W ⊗ₘ coendι V) ≫ (e.hom ⊗ₘ e.hom) ≫ A.nestedCrossing.hom ≫ (e.inv ⊗ₘ e.inv) = _
  rw [tensorHom_comp_tensorHom_assoc, he, he,
    reassoc_of% A.ι_nestedCrossing_hom V W, tensorHom_comp_tensorHom, he', he']

end Transport

end CategoryTheory.CrossedRel

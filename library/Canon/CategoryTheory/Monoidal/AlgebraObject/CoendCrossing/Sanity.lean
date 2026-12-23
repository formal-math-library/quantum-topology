import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendCrossing
import Canon.Lemmas.CoendAlgebra.Crossing
import Canon.Lemmas.CoendAlgebra.CrossedCrossing
import Canon.Lemmas.BraidLine
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra.Sanity

/-!
# Tests for the crossing morphisms of the coend algebra

* The linked and nested braids of four strands are computed in `BraidLine`, the braided category
  of integers in which the braiding of `a` and `b` is the automorphism labelled `a * b`: there
  they differ from each other, from the braiding and from their inverses.
* The crossings are the only automorphisms with the prescribed legs, and in a monoidal closed
  braided category the hypothesis on the tensor product is automatic.
* In a symmetric category both crossings are the braiding; for finite-dimensional vector spaces,
  where the coend algebra is the unit object, both are the identity.
* The unit of the coend algebra passes both crossings, and their inverses have the inverse braids
  as legs.
* For the crossed sets of a group `G`, a braided category that is not symmetric, every coend
  algebra is identified with the set of pairs `(s, c)` of elements of `G`, and both crossings
  are then explicit bijections of pairs of points; for the symmetric group `S₃` the linked
  crossing, the nested crossing and the braiding are pairwise different, and neither crossing
  is its own inverse.
-/

namespace CoendCrossingSanity

open CategoryTheory MonoidalCategory BraidedCategory

section BraidLine

open CategoryTheory.EnrichedSanity BraidLine

/-- The label of a tensor product of morphisms of `BraidLine`. -/
theorem lab_tensorHom {a b c d : BraidLine} (f : a ⟶ b) (g : c ⟶ d) :
    lab (f ⊗ₘ g) = if a.val + c.val = b.val + d.val then lab f + lab g else 0 := rfl

/-- The braiding of `BraidLine` is labelled by the product. -/
theorem lab_braiding_hom (a b : BraidLine) : lab (β_ a b).hom = a.val * b.val := rfl

/-- The inverse braiding of `BraidLine` is labelled by minus the product. -/
theorem lab_braiding_inv (a b : BraidLine) : lab (β_ a b).inv = -(a.val * b.val) := rfl

/-- In `BraidLine` the linked braid of `a, b, c, d` is the automorphism labelled
`b c + a c + b d - d a`: three positive crossings and the negative crossing of `a` with `d`. -/
theorem lab_linkedBraid (a b c d : BraidLine) :
    lab (linkedBraid a b c d).hom = b.val * c.val + a.val * c.val + b.val * d.val -
      d.val * a.val := by
  simp only [linkedBraid, tensorμ, tensorδ, lab_comp, lab_whiskerLeft, lab_whiskerRight,
    lab_tensorHom, lab_braiding_hom, lab_braiding_inv, lab_assoc_hom, lab_assoc_inv]
  split_ifs <;> first | ring1 | (exfalso; simp only [tensorObj_val] at *; omega)

/-- In `BraidLine` the nested braid of `a, b, c, d` is the automorphism labelled
`(a + b) c - d (a + b)`: the pair `a ⊗ b` crosses `c` positively and `d` negatively. -/
theorem lab_nestedBraid (a b c d : BraidLine) :
    lab (nestedBraid a b c d).hom = (a.val + b.val) * c.val - d.val * (a.val + b.val) := by
  simp only [nestedBraid, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    lab_comp, lab_whiskerLeft, lab_whiskerRight, lab_braiding_hom, lab_braiding_inv,
    lab_assoc_hom, lab_assoc_inv]
  split_ifs <;> first | (simp only [tensorObj_val]; ring1) | ring1 |
    (exfalso; simp only [tensorObj_val] at *; omega)

/-- The object `k` of the braided line. -/
def line (k : ℤ) : BraidLine := ⟨k⟩

/-- The linked braid of the strands `1, 2, 3, 5` of the braided line is labelled
`2 * 3 + 1 * 3 + 2 * 5 - 5 * 1 = 14`, and its inverse `-14`. -/
theorem linkedBraid_label :
    lab (linkedBraid (line 1) (line 2) (line 3) (line 5)).hom = 14 ∧
      lab (linkedBraid (line 1) (line 2) (line 3) (line 5)).inv = -14 := by
  decide

/-- The nested braid of the strands `1, 2, 3, 5` of the braided line is labelled
`(1 + 2) * 3 - 5 * (1 + 2) = -6`, and its inverse `6`. -/
theorem nestedBraid_label :
    lab (nestedBraid (line 1) (line 2) (line 3) (line 5)).hom = -6 ∧
      lab (nestedBraid (line 1) (line 2) (line 3) (line 5)).inv = 6 := by
  decide

/-- The braid that is the leg of the nested crossing: on the strands `1, 2, 3, 5` of the braided
line the first pair crosses the second as a block, over `3` and under `5`, so its label is
`(1 + 2) * 3 - 5 * (1 + 2) = -6`. -/
theorem nestedCrossing_leg_label :
    (∀ {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] (A : CoendAlgebra C)
        [∀ X : C, (tensorLeft X).IsLeftAdjoint] (V W : C) [HasRightDual V] [HasRightDual W],
        (A.ι W ⊗ₘ A.ι V) ≫ A.nestedCrossing.hom =
          (nestedBraid (Wᘁ) W (Vᘁ) V).hom ≫ (A.ι V ⊗ₘ A.ι W)) ∧
      lab (nestedBraid (line 1) (line 2) (line 3) (line 5)).hom = -6 :=
  ⟨fun A _ V W _ _ => A.ι_nestedCrossing_hom V W, nestedBraid_label.1⟩

/-- The inverse of the nested braid, out of the outer handle's strands `1 = a`, `2 = b` and the
inner one's `3 = c`, `4 = d`, has the value (7.2) `r^{12,34} - 2 t^{13} - 2 t^{14}` of the
quasi-classical limit, read in `BraidLine`, where `r` and `t` both pair the integers by the
product. -/
theorem lab_nestedBraid_inv (a b c d : BraidLine) :
    lab (nestedBraid c d a b).inv =
      (a.val + b.val) * (c.val + d.val) - 2 * (a.val * c.val) - 2 * (a.val * d.val) := by
  simp only [nestedBraid, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    lab_comp, lab_whiskerLeft, lab_whiskerRight, lab_braiding_hom, lab_braiding_inv,
    lab_assoc_hom, lab_assoc_inv]
  split_ifs <;> first | (simp only [tensorObj_val]; ring1) | ring1 |
    (exfalso; simp only [tensorObj_val] at *; omega)

/-- The quasi-classical limit (7.2) for nested handles: the inverse of the nested crossing, out of
the outer handle `V* ⊗ V` and the inner one `W* ⊗ W`, has the inverse of the nested braid as leg,
and on the strands `1 = a`, `2 = b`, `3 = c`, `4 = d` of `BraidLine` this has the value
`r^{12,34} - 2 t^{13} - 2 t^{14}`. -/
theorem nestedCrossing_inv_limit :
    (∀ {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] (A : CoendAlgebra C)
        [∀ X : C, (tensorLeft X).IsLeftAdjoint] (V W : C) [HasRightDual V] [HasRightDual W],
        (A.ι V ⊗ₘ A.ι W) ≫ A.nestedCrossing.inv =
          (nestedBraid (Wᘁ) W (Vᘁ) V).inv ≫ (A.ι W ⊗ₘ A.ι V)) ∧
      ∀ a b c d : BraidLine, lab (nestedBraid c d a b).inv =
        (a.val + b.val) * (c.val + d.val) - 2 * (a.val * c.val) - 2 * (a.val * d.val) :=
  ⟨fun A _ V W _ _ => A.ι_nestedCrossing_inv V W, lab_nestedBraid_inv⟩

/-- With the two ends of the outer handle exchanged, as in (7.1) as printed, the limit would be
`r^{12,34} - 2 t^{23} - 2 t^{24}`; on the strands `1, 2, 3, 5` that is `-8`, and the nested braid
gives `8`. -/
theorem nestedBraid_inv_ne_exchanged :
    lab (nestedBraid (line 3) (line 5) (line 1) (line 2)).inv ≠
      (1 + 2) * (3 + 5) - 2 * (2 * 3) - 2 * (2 * 5) := by
  rw [lab_nestedBraid_inv]
  decide

/-- The linked braid is not the nested braid: on the strands `0, 1, 0, 1` of `BraidLine` the
first is labelled `1` and the second `-1`. -/
theorem linkedBraid_ne_nestedBraid (z o : BraidLine) (hz : z.val = 0) (ho : o.val = 1) :
    (linkedBraid z o z o).hom ≠ (nestedBraid z o z o).hom := fun h => by
  have := congrArg lab h
  rw [lab_linkedBraid, lab_nestedBraid, hz, ho] at this
  norm_num at this

/-- Neither braid is the braiding: on the strands `1, 0, 0, 1` of `BraidLine` both are labelled
`-1` and the braiding of `1 ⊗ 0` with `0 ⊗ 1` is labelled `1`. -/
theorem linkedBraid_ne_braiding (z o : BraidLine) (hz : z.val = 0) (ho : o.val = 1) :
    (linkedBraid o z z o).hom ≠ (β_ (o ⊗ z) (z ⊗ o)).hom ∧
      (nestedBraid o z z o).hom ≠ (β_ (o ⊗ z) (z ⊗ o)).hom := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> have := congrArg lab h
  · rw [lab_linkedBraid, lab_braiding_hom] at this
    norm_num [tensorObj_val, hz, ho] at this
  · rw [lab_nestedBraid, lab_braiding_hom] at this
    norm_num [tensorObj_val, hz, ho] at this

/-- The linked braid is not its own inverse read backwards: on the strands `0, 1, 0, 1` of
`BraidLine` the linked braid is labelled `1` and the inverse of the linked braid of the exchanged
pairs is labelled `-1`. -/
theorem linkedBraid_hom_ne_inv (z o : BraidLine) (hz : z.val = 0) (ho : o.val = 1) :
    (linkedBraid z o z o).hom ≠ (linkedBraid z o z o).inv := fun h => by
  have h1 := lab_linkedBraid z o z o
  have h2 : lab ((linkedBraid z o z o).hom ≫ (linkedBraid z o z o).hom) =
      lab ((linkedBraid z o z o).hom ≫ (linkedBraid z o z o).inv) := by rw [← h]
  have h3 : lab (𝟙 ((z ⊗ o) ⊗ (z ⊗ o))) = 0 := rfl
  rw [Iso.hom_inv_id, h3, lab_comp, if_pos rfl, h1, hz, ho] at h2
  norm_num at h2

end BraidLine

section Braided

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] (A : CoendAlgebra C)
  [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The linked crossing is the only automorphism of `F ⊗ F`, and the only map of `F ⊗ F` to
itself, with the braids `(id ⊗ σ ⊗ id)⁻¹ ∘ (σ ⊗ σ) ∘ (id ⊗ σ ⊗ id)` of `W*, W, V*, V` as legs. -/
theorem linkedCrossing_induced (f : A.X ⊗ A.X ⟶ A.X ⊗ A.X) :
    f = A.linkedCrossing.hom ↔ ∀ (V W : C) [HasRightDual V] [HasRightDual W],
      (A.ι W ⊗ₘ A.ι V) ≫ f =
        tensorμ (Wᘁ) W (Vᘁ) V ≫ ((β_ (Wᘁ) (Vᘁ)).hom ⊗ₘ (β_ W V).hom) ≫ tensorδ (Vᘁ) V (Wᘁ) W ≫
          (A.ι V ⊗ₘ A.ι W) := by
  refine ⟨fun h V W _ _ => ?_, fun h => A.tensor_hom_ext fun V W _ _ => ?_⟩
  · rw [h, A.ι_linkedCrossing_hom V W]
    simp only [linkedBraid, Category.assoc]
  · rw [h V W, A.ι_linkedCrossing_hom V W]
    simp only [linkedBraid, Category.assoc]

/-- The nested crossing is the only map of `F ⊗ F` to itself with the braids in which `W* ⊗ W`
crosses `V*` by `σ` and then `V` by `σ⁻¹` as legs. -/
theorem nestedCrossing_induced (f : A.X ⊗ A.X ⟶ A.X ⊗ A.X) :
    f = A.nestedCrossing.hom ↔ ∀ (V W : C) [HasRightDual V] [HasRightDual W],
      (A.ι W ⊗ₘ A.ι V) ≫ f =
        (α_ (Wᘁ ⊗ W) (Vᘁ) V).inv ≫ (β_ (Wᘁ ⊗ W) (Vᘁ)).hom ▷ V ≫ (α_ (Vᘁ) (Wᘁ ⊗ W) V).hom ≫
          Vᘁ ◁ (β_ V (Wᘁ ⊗ W)).inv ≫ (α_ (Vᘁ) V (Wᘁ ⊗ W)).inv ≫ (A.ι V ⊗ₘ A.ι W) := by
  refine ⟨fun h V W _ _ => ?_, fun h => A.tensor_hom_ext fun V W _ _ => ?_⟩
  · rw [h, A.ι_nestedCrossing_hom V W]
    simp only [nestedBraid, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc]
  · rw [h V W, A.ι_nestedCrossing_hom V W]
    simp only [nestedBraid, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc]

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- In a monoidal closed braided category, as in the locally presentable categories with a
cocontinuous tensor product, the hypothesis of the crossings holds, so each of
them exists and is unique with no further hypothesis. -/
theorem existsUnique_crossings [MonoidalClosed C] :
    (∃! L : A.X ⊗ A.X ≅ A.X ⊗ A.X, ∀ (V W : C) [HasRightDual V] [HasRightDual W],
        (A.ι W ⊗ₘ A.ι V) ≫ L.hom = (linkedBraid (Wᘁ) W (Vᘁ) V).hom ≫ (A.ι V ⊗ₘ A.ι W)) ∧
      ∃! N : A.X ⊗ A.X ≅ A.X ⊗ A.X, ∀ (V W : C) [HasRightDual V] [HasRightDual W],
        (A.ι W ⊗ₘ A.ι V) ≫ N.hom = (nestedBraid (Wᘁ) W (Vᘁ) V).hom ≫ (A.ι V ⊗ₘ A.ι W) :=
  ⟨⟨A.linkedCrossing, fun V W _ _ => A.ι_linkedCrossing_hom V W, A.eq_linkedCrossing⟩,
    ⟨A.nestedCrossing, fun V W _ _ => A.ι_nestedCrossing_hom V W, A.eq_nestedCrossing⟩⟩

/-- The inverse of `linkedCrossing` has the inverse braids as legs:
`(id ⊗ σ ⊗ id)⁻¹ ∘ (σ⁻¹ ⊗ σ⁻¹) ∘ (id ⊗ σ ⊗ id)` from `V*, V, W*, W`. -/
theorem linkedCrossing_inv_legs (V W : C) [HasRightDual V] [HasRightDual W] :
    (A.ι V ⊗ₘ A.ι W) ≫ A.linkedCrossing.inv =
      tensorμ (Vᘁ) V (Wᘁ) W ≫ ((β_ (Wᘁ) (Vᘁ)).inv ⊗ₘ (β_ W V).inv) ≫ tensorδ (Wᘁ) W (Vᘁ) V ≫
        (A.ι W ⊗ₘ A.ι V) := by
  rw [A.ι_linkedCrossing_inv V W]
  simp only [linkedBraid, Category.assoc]

/-- The inverse of `nestedCrossing` has the inverse braids as legs: `V` crosses `W* ⊗ W` by `σ`,
then `V*` crosses it by `σ⁻¹`. -/
theorem nestedCrossing_inv_legs (V W : C) [HasRightDual V] [HasRightDual W] :
    (A.ι V ⊗ₘ A.ι W) ≫ A.nestedCrossing.inv =
      (α_ (Vᘁ) V (Wᘁ ⊗ W)).hom ≫ Vᘁ ◁ (β_ V (Wᘁ ⊗ W)).hom ≫ (α_ (Vᘁ) (Wᘁ ⊗ W) V).inv ≫
        (β_ (Wᘁ ⊗ W) (Vᘁ)).inv ▷ V ≫ (α_ (Wᘁ ⊗ W) (Vᘁ) V).hom ≫ (A.ι W ⊗ₘ A.ι V) := by
  rw [A.ι_nestedCrossing_inv V W]
  simp only [nestedBraid, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    Category.assoc]

/-- The unit of the coend algebra passes the linked crossing on both sides. -/
theorem linkedCrossing_unit :
    (A.one ▷ A.X) ≫ A.linkedCrossing.hom = (λ_ A.X).hom ≫ (ρ_ A.X).inv ≫ (A.X ◁ A.one) ∧
      (A.X ◁ A.one) ≫ A.linkedCrossing.hom = (ρ_ A.X).hom ≫ (λ_ A.X).inv ≫ (A.one ▷ A.X) :=
  A.linkedCrossing_unit

/-- The unit of the coend algebra passes the nested crossing on both sides. -/
theorem nestedCrossing_unit :
    (A.one ▷ A.X) ≫ A.nestedCrossing.hom = (λ_ A.X).hom ≫ (ρ_ A.X).inv ≫ (A.X ◁ A.one) ∧
      (A.X ◁ A.one) ≫ A.nestedCrossing.hom = (ρ_ A.X).hom ≫ (λ_ A.X).inv ≫ (A.one ▷ A.X) :=
  A.nestedCrossing_unit

end Braided

section Symmetric

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] (A : CoendAlgebra C)
  [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- In a symmetric category the linked, the nested and the unlinked crossing agree: all three are
the symmetry of `F ⊗ F`. -/
theorem crossings_eq_braiding_of_symmetric :
    A.linkedCrossing = β_ A.X A.X ∧ A.nestedCrossing = β_ A.X A.X :=
  ⟨A.linkedCrossing_eq_braiding, A.nestedCrossing_eq_braiding⟩

end Symmetric

section FGModuleCat

/-- The coend algebra `ℚ` of the rational vector spaces of finite dimension. -/
noncomputable def coendAlgebraRat : CoendAlgebra (FGModuleCat.{0} ℚ) :=
  CoendAlgebraSanity.coendAlgebraFGModuleCat ℚ

/-- For finite-dimensional vector spaces over `ℚ` the coend algebra is the unit object `ℚ`, and
the linked and the nested crossing are the identity of `ℚ ⊗ ℚ`. -/
theorem crossings_coendAlgebraRat :
    coendAlgebraRat.linkedCrossing.hom = 𝟙 _ ∧ coendAlgebraRat.nestedCrossing.hom = 𝟙 _ := by
  have h : (β_ (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ))).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  exact ⟨by rw [coendAlgebraRat.linkedCrossing_eq_braiding]; exact h,
    by rw [coendAlgebraRat.nestedCrossing_eq_braiding]; exact h⟩

end FGModuleCat

section CrossedSets

open CategoryTheory.CrossedRel CoendAlgebraSanity

variable {G : Type} [Group G]

/-- Every coend algebra of the crossed sets of a group is identified with the pairs `(s, c)`
(with `ι_V` relating `(v, c • v)` to `(|v|, c)`) by an isomorphism that respects the coend
maps, and then its linked crossing is a bijection of pairs of points: writing
`γ = s₁⁻¹ c₁ s₁ c₁⁻¹` (`CoendPt.twist`) and `tᵢ = cᵢ sᵢ cᵢ⁻¹` (`CoendPt.target`), it carries
`(s₁, c₁), (s₂, c₂)` to `(γ s₂ γ⁻¹, t₁ c₂ γ⁻¹), (k s₁ k⁻¹, c₁ k⁻¹)` with `k = t₁ t₂⁻¹ t₁⁻¹`. -/
theorem crossed_linkedCrossing (A : CoendAlgebra (CrossedRel G)) :
    ∃ e : coend G ≅ A.X, (∀ (V : CrossedRel G) [HasRightDual V], coendι V ≫ e.hom = A.ι V) ∧
      ∀ (p₁ p₂ : CoendPt G) (q : CoendPt G × CoendPt G),
        CrossedRel.Hom.rel ((e.hom ⊗ₘ e.hom) ≫ A.linkedCrossing.hom ≫ (e.inv ⊗ₘ e.inv))
            ((p₁, p₂) : CoendPt G × CoendPt G) q ↔
          q = (⟨p₁.twist * p₂.base * p₁.twist⁻¹, p₁.target * p₂.move * p₁.twist⁻¹⟩,
            ⟨p₁.target * p₂.target⁻¹ * p₁.target⁻¹ * p₁.base *
              (p₁.target * p₂.target * p₁.target⁻¹),
              p₁.move * (p₁.target * p₂.target * p₁.target⁻¹)⟩) := by
  obtain ⟨e, he, -⟩ := exists_iso_crossed G A
  exact ⟨e, he, rel_linkedCrossing_of_iso A e he⟩

/-- Under the same identification the nested crossing of a coend algebra of crossed sets
carries `(s₁, c₁), (s₂, c₂)` to `(γ s₂ γ⁻¹, c₂ γ⁻¹), (t₂⁻¹ s₁ t₂, t₂⁻¹ c₁ t₂)`, with
`γ = s₁⁻¹ c₁ s₁ c₁⁻¹` and `t₂ = c₂ s₂ c₂⁻¹`. -/
theorem crossed_nestedCrossing (A : CoendAlgebra (CrossedRel G)) :
    ∃ e : coend G ≅ A.X, (∀ (V : CrossedRel G) [HasRightDual V], coendι V ≫ e.hom = A.ι V) ∧
      ∀ (p₁ p₂ : CoendPt G) (q : CoendPt G × CoendPt G),
        CrossedRel.Hom.rel ((e.hom ⊗ₘ e.hom) ≫ A.nestedCrossing.hom ≫ (e.inv ⊗ₘ e.inv))
            ((p₁, p₂) : CoendPt G × CoendPt G) q ↔
          q = (⟨p₁.twist * p₂.base * p₁.twist⁻¹, p₂.move * p₁.twist⁻¹⟩,
            ⟨p₂.target⁻¹ * p₁.base * p₂.target, p₂.target⁻¹ * p₁.move * p₂.target⟩) := by
  obtain ⟨e, he, -⟩ := exists_iso_crossed G A
  exact ⟨e, he, rel_nestedCrossing_of_iso A e he⟩

/-- The point `((0 1), (1 2))` of the coend of the crossed sets of `S₃`. -/
def pt₁ : CoendPt (Equiv.Perm (Fin 3)) := ⟨Equiv.swap 0 1, Equiv.swap 1 2⟩

/-- The point `((0 1), 1)` of the coend of the crossed sets of `S₃`. -/
def pt₂ : CoendPt (Equiv.Perm (Fin 3)) := ⟨Equiv.swap 0 1, 1⟩

/-- For every coend algebra of the crossed sets of the symmetric group `S₃` the linked crossing
is not the nested crossing: they differ on the points `((0 1), (1 2))` and `((0 1), 1)`. -/
theorem crossed_linkedCrossing_ne_nestedCrossing
    (A : CoendAlgebra (CrossedRel (Equiv.Perm (Fin 3)))) :
    A.linkedCrossing ≠ A.nestedCrossing := fun h => by
  obtain ⟨e, he, -⟩ := exists_iso_crossed _ A
  have h₁ := (rel_linkedCrossing_of_iso A e he pt₁ pt₂ _).2 rfl
  rw [h] at h₁
  exact absurd ((rel_nestedCrossing_of_iso A e he pt₁ pt₂ _).1 h₁) (by decide)

/-- For every coend algebra of the crossed sets of `S₃` neither the linked nor the nested
crossing is the braiding of `F ⊗ F`. -/
theorem crossed_crossings_ne_braiding (A : CoendAlgebra (CrossedRel (Equiv.Perm (Fin 3)))) :
    A.linkedCrossing ≠ β_ A.X A.X ∧ A.nestedCrossing ≠ β_ A.X A.X := by
  obtain ⟨e, he, -⟩ := exists_iso_crossed _ A
  have hb : (e.hom ⊗ₘ e.hom) ≫ (β_ A.X A.X).hom ≫ (e.inv ⊗ₘ e.inv) =
      (β_ (coend (Equiv.Perm (Fin 3))) (coend (Equiv.Perm (Fin 3)))).hom := by
    rw [braiding_naturality_assoc, tensorHom_comp_tensorHom, e.hom_inv_id, id_tensorHom_id,
      Category.comp_id]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ := (rel_linkedCrossing_of_iso A e he pt₁ pt₂ _).2 rfl
    rw [h, hb] at h₁
    exact absurd ((rel_braiding_coend pt₁ pt₂ _).1 h₁) (by decide)
  · have h₁ := (rel_nestedCrossing_of_iso A e he pt₁ pt₂ _).2 rfl
    rw [h, hb] at h₁
    exact absurd ((rel_braiding_coend pt₁ pt₂ _).1 h₁) (by decide)

/-- For every coend algebra of the crossed sets of `S₃` neither crossing is its own inverse:
applied twice to the points `((0 1), (1 2))` and `((0 1), 1)`, neither gives them back. -/
theorem crossed_crossings_hom_ne_inv (A : CoendAlgebra (CrossedRel (Equiv.Perm (Fin 3)))) :
    A.linkedCrossing.hom ≠ A.linkedCrossing.inv ∧ A.nestedCrossing.hom ≠ A.nestedCrossing.inv := by
  obtain ⟨e, he, -⟩ := exists_iso_crossed _ A
  have key : ∀ L : A.X ⊗ A.X ≅ A.X ⊗ A.X, L.hom = L.inv →
      ((e.hom ⊗ₘ e.hom) ≫ L.hom ≫ (e.inv ⊗ₘ e.inv)) ≫
        ((e.hom ⊗ₘ e.hom) ≫ L.hom ≫ (e.inv ⊗ₘ e.inv)) = 𝟙 _ := fun L hL => by
    have h2 : L.hom ≫ L.hom = 𝟙 _ := by
      nth_rewrite 2 [hL]
      exact L.hom_inv_id
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, e.inv_hom_id, id_tensorHom_id,
      Category.id_comp, reassoc_of% h2, tensorHom_comp_tensorHom, e.hom_inv_id]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ : CrossedRel.Hom.rel
        (((e.hom ⊗ₘ e.hom) ≫ A.linkedCrossing.hom ≫ (e.inv ⊗ₘ e.inv)) ≫
          ((e.hom ⊗ₘ e.hom) ≫ A.linkedCrossing.hom ≫ (e.inv ⊗ₘ e.inv)))
        ((pt₁, pt₂) : CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3)))
        (linkedPt (linkedPt pt₁ pt₂).1 (linkedPt pt₁ pt₂).2) :=
      ⟨linkedPt pt₁ pt₂, (rel_linkedCrossing_of_iso A e he _ _ _).2 rfl,
        (rel_linkedCrossing_of_iso A e he _ _ _).2 rfl⟩
    rw [key _ h] at h₁
    have h₃ : ((pt₁, pt₂) : CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3))) =
        linkedPt (linkedPt pt₁ pt₂).1 (linkedPt pt₁ pt₂).2 := h₁
    exact absurd h₃ (by decide +kernel)
  · have h₁ : CrossedRel.Hom.rel
        (((e.hom ⊗ₘ e.hom) ≫ A.nestedCrossing.hom ≫ (e.inv ⊗ₘ e.inv)) ≫
          ((e.hom ⊗ₘ e.hom) ≫ A.nestedCrossing.hom ≫ (e.inv ⊗ₘ e.inv)))
        ((pt₁, pt₂) : CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3)))
        (nestedPt (nestedPt pt₁ pt₂).1 (nestedPt pt₁ pt₂).2) :=
      ⟨nestedPt pt₁ pt₂, (rel_nestedCrossing_of_iso A e he _ _ _).2 rfl,
        (rel_nestedCrossing_of_iso A e he _ _ _).2 rfl⟩
    rw [key _ h] at h₁
    have h₃ : ((pt₁, pt₂) : CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3))) =
        nestedPt (nestedPt pt₁ pt₂).1 (nestedPt pt₁ pt₂).2 := h₁
    exact absurd h₃ (by decide +kernel)

/-- At the coend algebra of the crossed sets of a group `G` that the tests of the coend algebra
build, the pairs `(s, c)` with the coend maps relating `(v, c • v)` to `(|v|, c)`, the linked
and the nested crossing are the two bijections of pairs of points above, with no
identification: the tests for all coend algebras of crossed sets have an instance. -/
theorem coendAlgebraCrossed_crossings (p₁ p₂ : CoendPt G) (q : CoendPt G × CoendPt G) :
    (CrossedRel.Hom.rel (coendAlgebraCrossed G).linkedCrossing.hom
        ((p₁, p₂) : CoendPt G × CoendPt G) q ↔
      q = (⟨p₁.twist * p₂.base * p₁.twist⁻¹, p₁.target * p₂.move * p₁.twist⁻¹⟩,
        ⟨p₁.target * p₂.target⁻¹ * p₁.target⁻¹ * p₁.base *
          (p₁.target * p₂.target * p₁.target⁻¹),
          p₁.move * (p₁.target * p₂.target * p₁.target⁻¹)⟩)) ∧
    (CrossedRel.Hom.rel (coendAlgebraCrossed G).nestedCrossing.hom
        ((p₁, p₂) : CoendPt G × CoendPt G) q ↔
      q = (⟨p₁.twist * p₂.base * p₁.twist⁻¹, p₂.move * p₁.twist⁻¹⟩,
        ⟨p₂.target⁻¹ * p₁.base * p₂.target, p₂.target⁻¹ * p₁.move * p₂.target⟩)) :=
  ⟨rel_of_isLinkedCrossing (L := (coendAlgebraCrossed G).linkedCrossing)
      (fun V W _ _ => (coendAlgebraCrossed G).ι_linkedCrossing_hom V W) p₁ p₂ q,
    rel_of_isNestedCrossing (N := (coendAlgebraCrossed G).nestedCrossing)
      (fun V W _ _ => (coendAlgebraCrossed G).ι_nestedCrossing_hom V W) p₁ p₂ q⟩

/-- At the built coend algebra of the crossed sets of the symmetric group `S₃`, on the points
`((0 1), (1 2))` and `((0 1), 1)`: the linked crossing gives `((0 2), (0 1))`, `((0 2), 1)` and
the nested crossing gives `((0 2), (0 1)(1 2))`, `((0 1), (0 2))`. -/
theorem coendAlgebraCrossed_crossings_perm :
    CrossedRel.Hom.rel (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.hom
        ((pt₁, pt₂) : CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3)))
        ((⟨Equiv.swap 0 2, Equiv.swap 0 1⟩, ⟨Equiv.swap 0 2, 1⟩) :
          CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3))) ∧
      CrossedRel.Hom.rel (coendAlgebraCrossed (Equiv.Perm (Fin 3))).nestedCrossing.hom
        ((pt₁, pt₂) : CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3)))
        ((⟨Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2⟩, ⟨Equiv.swap 0 1, Equiv.swap 0 2⟩) :
          CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3))) := by
  have h₁ : ((⟨Equiv.swap 0 2, Equiv.swap 0 1⟩, ⟨Equiv.swap 0 2, 1⟩) :
      CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3))) = linkedPt pt₁ pt₂ := by
    decide +kernel
  have h₂ : ((⟨Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2⟩,
      ⟨Equiv.swap 0 1, Equiv.swap 0 2⟩) :
      CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3))) = nestedPt pt₁ pt₂ := by
    decide +kernel
  exact ⟨((coendAlgebraCrossed_crossings pt₁ pt₂ _).1).2 h₁,
    ((coendAlgebraCrossed_crossings pt₁ pt₂ _).2).2 h₂⟩

/-- At the built coend algebra of the crossed sets of `S₃` the linked crossing, the nested
crossing and the braiding of `F ⊗ F` are pairwise different, and neither crossing is its own
inverse. -/
theorem coendAlgebraCrossed_crossings_ne :
    (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing ≠
        (coendAlgebraCrossed (Equiv.Perm (Fin 3))).nestedCrossing ∧
      (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing ≠ β_ _ _ ∧
      (coendAlgebraCrossed (Equiv.Perm (Fin 3))).nestedCrossing ≠ β_ _ _ ∧
      (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.hom ≠
        (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.inv ∧
      (coendAlgebraCrossed (Equiv.Perm (Fin 3))).nestedCrossing.hom ≠
        (coendAlgebraCrossed (Equiv.Perm (Fin 3))).nestedCrossing.inv :=
  ⟨crossed_linkedCrossing_ne_nestedCrossing _, (crossed_crossings_ne_braiding _).1,
    (crossed_crossings_ne_braiding _).2, (crossed_crossings_hom_ne_inv _).1,
    (crossed_crossings_hom_ne_inv _).2⟩

end CrossedSets

end CoendCrossingSanity

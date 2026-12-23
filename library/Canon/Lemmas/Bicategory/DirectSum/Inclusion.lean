/-
The inclusions of a direct sum of objects are left adjoint to the projections.
-/
import Canon.Lemmas.Bicategory.DirectSum.Family

/-!
# Inclusions of a direct sum

The inclusions of a direct sum of a finite family of objects of a bicategory are left adjoint to the
projections, and the summands of the identity are seen by the counits. So an object is covered
through adjunctions by the objects which cover its summands.

## Main definitions and results

* `CategoryTheory.Bicategory.FamilyDirectSum.exists_adjunction`: the adjunctions.
* `CategoryTheory.Bicategory.FamilyDirectSum.binary`: a direct sum of two objects, as such.
* `CategoryTheory.Bicategory.exists_adjunctions_comp`: covers are carried along adjunctions.
-/

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The inverse of an isomorphism with the identity passes its source. -/
theorem inv_whiskerRight_self {a : B} {p : a ⟶ a} (u : p ≅ 𝟙 a) :
    u.inv ▷ p = (λ_ p).hom ≫ (ρ_ p).inv ≫ p ◁ u.inv := by
  rw [← cancel_epi (𝟙 a ◁ u.inv), whisker_exchange]
  simp [unitors_equal]

variable [∀ a b : B, Preadditive (a ⟶ b)] [IsLocallyAdditive B] {J : Type} [Fintype J] {x : J → B}

namespace FamilyDirectSum

/-- The right adjoint of an inclusion is the projection. -/
theorem exists_adjunction (S : FamilyDirectSum x) (j : J) :
    ∃ (adj : S.incl j ⊣ S.π j) (s : 𝟙 S.pt ⟶ S.π j ≫ S.incl j),
      s ≫ adj.counit = S.split j ≫ S.merge j := by
  have hr : rightZigzag (S.unit j).inv ((S.projIso j).hom ▷ S.incl j ≫ S.merge j) =
      (ρ_ (S.π j)).hom ≫ (λ_ (S.π j)).inv := by
    calc _ = 𝟙 _ ⊗≫ (S.π j ◁ (S.unit j).inv ≫ (S.projIso j).hom ▷ (S.incl j ≫ S.π j)) ⊗≫
          S.merge j ▷ S.π j ⊗≫ 𝟙 _ := by
          simp only [rightZigzag]
          bicategory
      _ = (ρ_ (S.π j)).hom ≫ ((S.projIso j).hom ≫ (S.projIso j).inv) ≫ (λ_ (S.π j)).inv := by
          rw [whisker_exchange]
          generalize (S.projIso j).hom = f
          simp only [projIso]
          bicategory
      _ = _ := by simp
  refine ⟨{ unit := (S.unit j).inv
            counit := (S.projIso j).hom ▷ S.incl j ≫ S.merge j
            left_triangle := ?_
            right_triangle := hr }, S.split j ≫ (S.projIso j).inv ▷ S.incl j, ?_⟩
  · refine S.eq_of_whiskerRight fun i => ?_
    by_cases h : j = i
    · subst h
      generalize (S.projIso j).hom ▷ S.incl j ≫ S.merge j = ε at hr ⊢
      calc _ = 𝟙 _ ⊗≫ (S.unit j).inv ▷ (S.incl j ≫ S.π j) ⊗≫ S.incl j ◁ (ε ▷ S.π j) ⊗≫ 𝟙 _ := by
            simp only [leftZigzag]
            bicategory
        _ = 𝟙 _ ⊗≫ S.incl j ◁ rightZigzag (S.unit j).inv ε ⊗≫ 𝟙 _ := by
            rw [inv_whiskerRight_self]
            simp only [rightZigzag]
            bicategory
        _ = _ := by
            rw [hr]
            bicategory
    · exact ((S.orth h).of_iso (whiskerRightIso (λ_ _) _)).eq_of_src _ _
  · simp [← comp_whiskerRight_assoc]

/-- Different summands of the identity are orthogonal. -/
theorem merge_comp_split (S : FamilyDirectSum x) {i j : J} (h : i ≠ j) :
    S.merge i ≫ S.split j = 0 := by
  have h0 {a b : J} (h : a ≠ b) : IsZero ((S.π a ≫ S.incl a) ≫ S.π b) :=
    (isZero_comp_of_right _ (S.orth h)).of_iso (α_ _ _ _)
  refine S.eq_of_whiskerRight fun l => ?_
  by_cases hl : l = i
  · subst hl
    exact (h0 h.symm).eq_of_tgt _ _
  · exact (h0 (Ne.symm hl)).eq_of_src _ _

/-- The direct sum of a family of two objects is one of two objects. -/
def binary {x : Bool → B} (S : FamilyDirectSum x) : BinaryDirectSum (x true) (x false) where
  pt := S.pt
  ι₁ := S.incl true
  ι₂ := S.incl false
  π₁ := S.π true
  π₂ := S.π false
  ιπ₁ := S.unit true
  ιπ₂ := S.unit false
  isZero_ι₁_π₂ := S.orth (by simp)
  isZero_ι₂_π₁ := S.orth (by simp)
  bicone :=
    { pt := 𝟙 S.pt
      fst := S.split true
      snd := S.split false
      inl := S.merge true
      inr := S.merge false
      inl_fst := S.merge_split true
      inl_snd := S.merge_comp_split (by simp)
      inr_fst := S.merge_comp_split (by simp)
      inr_snd := S.merge_split false }
  isBilimit := isBinaryBilimitOfTotal _ ((Fintype.sum_bool _).symm.trans S.total)
  biconeIso := Iso.refl _

end FamilyDirectSum

/-- **A cover through adjunctions is carried along an adjunction**: its objects cover the summand of
the identity of the target which the adjunction reaches. -/
theorem exists_adjunctions_comp {b c : B} {f : ∀ j, x j ⟶ b} {g : ∀ j, b ⟶ x j}
    (adj : ∀ j, f j ⊣ g j) {s : ∀ j, 𝟙 b ⟶ g j ≫ f j} (hs : ∑ j, s j ≫ (adj j).counit = 𝟙 (𝟙 b))
    {f' : b ⟶ c} {g' : c ⟶ b} (adj' : f' ⊣ g') (s' : 𝟙 c ⟶ g' ≫ f') :
    ∃ (adj'' : ∀ j, f j ≫ f' ⊣ g' ≫ g j) (s'' : ∀ j, 𝟙 c ⟶ (g' ≫ g j) ≫ f j ≫ f'),
      ∑ j, s'' j ≫ (adj'' j).counit = s' ≫ adj'.counit := by
  refine ⟨fun j => (adj j).comp adj', fun j => s' ⊗≫ g' ◁ s j ▷ f' ⊗≫ 𝟙 _, ?_⟩
  have h1 (j : J) : (s' ⊗≫ g' ◁ s j ▷ f' ⊗≫ 𝟙 _) ≫ ((adj j).comp adj').counit =
      (s' ≫ g' ◁ (λ_ f').inv) ≫ g' ◁ ((s j ≫ (adj j).counit) ▷ f') ≫
        g' ◁ (λ_ f').hom ≫ adj'.counit := by
    change _ ≫ Adjunction.compCounit (adj j) adj' = _
    simp only [Adjunction.compCounit]
    bicategory
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← whiskerLeft_sum, ← sum_whiskerRight, hs]
  simp [← whiskerLeft_comp_assoc]

end CategoryTheory.Bicategory

/-
Elementary two-dimensional cobordisms: generation of all cobordisms.
-/
import Canon.Bordism.TwoDim.ElementaryCobordism
import Canon.Lemmas.Bordism.Generation

/-!
# Elementary cobordisms generate the two-dimensional bordism category

Every morphism of the two-dimensional oriented bordism category is a composite of elementary
cobordisms and of classes of mapping cylinders of orientation-preserving diffeomorphisms, the
permutation cobordisms.

## Main results

* `BordismB.Hom.IsElementary.tensorHom_id`, `BordismB.Hom.IsElementary.id_tensorHom`: the
  disjoint union of an elementary cobordism with an identity is elementary.
* `BordismB.Hom.induction_isElementary`: a class of morphisms which contains the elementary
  cobordisms and the classes of the diffeomorphisms and is closed under composition contains
  every morphism.
-/

open CategoryTheory MonoidalCategory

namespace BordismB

open ClosedOrientedManifold

namespace Hom

variable {X Y : ClosedOrientedManifold 1}

/-- The disjoint union of an elementary cobordism with an identity on the right is
elementary. -/
theorem IsElementary.tensorHom_id {f : X ⟶ Y} (hf : IsElementary f)
    (Q : ClosedOrientedManifold 1) : IsElementary (f ⊗ₘ 𝟙 Q) := by
  rw [MonoidalCategory.tensorHom_id]
  exact hf.whiskerRight Q

/-- The disjoint union of an identity with an elementary cobordism on the right is
elementary. -/
theorem IsElementary.id_tensorHom (P : ClosedOrientedManifold 1) {f : X ⟶ Y}
    (hf : IsElementary f) : IsElementary (𝟙 P ⊗ₘ f) := by
  rw [MonoidalCategory.id_tensorHom]
  exact hf.whiskerLeft P

section OfDiffeo

open scoped Manifold ContDiff

/-- The disjoint union of the class of a diffeomorphism with an identity on the right is the
class of a diffeomorphism. -/
theorem ofDiffeo_whiskerRight (φ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
    (hφ : X.orientation.Preserves Y.orientation φ) (Q : ClosedOrientedManifold 1) :
    (ofDiffeo φ hφ : X ⟶ Y) ▷ Q =
      ofDiffeo (sumCongr φ (Diffeomorph.refl (𝓡 1) Q.carrier ∞))
        (preserves_sumCongr hφ (preserves_refl Q)) :=
  ofDiffeo_tensor_ofDiffeo φ hφ _ (preserves_refl Q)

/-- The disjoint union of an identity with the class of a diffeomorphism on the right is the
class of a diffeomorphism. -/
theorem whiskerLeft_ofDiffeo (P : ClosedOrientedManifold 1)
    (φ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier) (hφ : X.orientation.Preserves Y.orientation φ) :
    P ◁ (ofDiffeo φ hφ : X ⟶ Y) =
      ofDiffeo (sumCongr (Diffeomorph.refl (𝓡 1) P.carrier ∞) φ)
        (preserves_sumCongr (preserves_refl P) hφ) :=
  ofDiffeo_tensor_ofDiffeo _ (preserves_refl P) φ hφ

end OfDiffeo

section Generation

variable {p : ∀ {X Y : ClosedOrientedManifold 1}, (X ⟶ Y) → Prop}

/-- A class of morphisms that contains the classes of the diffeomorphisms contains the
associativity isomorphisms, their inverses, and their disjoint unions with an identity on the
right. -/
theorem assoc_mem
    (hdiff : ∀ {X Y : ClosedOrientedManifold 1} (φ hφ), p (ofDiffeo φ hφ : X ⟶ Y))
    (A B C Q : ClosedOrientedManifold 1) :
    p (α_ A B C).hom ∧ p (α_ A B C).inv ∧ p ((α_ A B C).hom ▷ Q) ∧ p ((α_ A B C).inv ▷ Q) := by
  rw [associator_eq, isoOfDiffeo_hom, isoOfDiffeo_inv, ofDiffeo_whiskerRight,
    ofDiffeo_whiskerRight]
  exact ⟨hdiff _ _, hdiff _ _, hdiff _ _, hdiff _ _⟩

/-- **Elementary cobordisms generate.**  A class of morphisms of the two-dimensional oriented
bordism category which contains the elementary cobordisms and the classes of the
orientation-preserving diffeomorphisms, and which is closed under composition, contains every
morphism: every cobordism is a composite of elementary cobordisms and of permutation
cobordisms. -/
theorem induction_isElementary
    (hel : ∀ {X Y : ClosedOrientedManifold 1} (f : X ⟶ Y), IsElementary f → p f)
    (hdiff : ∀ {X Y : ClosedOrientedManifold 1} (φ hφ), p (ofDiffeo φ hφ : X ⟶ Y))
    (hcomp : ∀ {X Y Z : ClosedOrientedManifold 1} (f : X ⟶ Y) (g : Y ⟶ Z),
      p f → p g → p (f ≫ g))
    (f : X ⟶ Y) : p f := by
  -- the statement for the disjoint union with identities on both sides
  have key : ∀ {X Y : ClosedOrientedManifold 1} (W : BordismB X Y), Generated W →
      ∀ P Q : ClosedOrientedManifold 1, p ((P ◁ (Hom.mk W : X ⟶ Y)) ▷ Q) := by
    intro X Y W hW
    induction hW with
    | equiv h _ ih => exact fun P Q => mk_eq_mk h ▸ ih P Q
    | @glue M N L W₁ W₂ X' j₁ j₂ h _ _ ih₁ ih₂ =>
      intro P Q
      have e : (Hom.mk W₁ ≫ Hom.mk W₂ : M ⟶ L) = Hom.mk X' := mk_comp_mk_eq_of_isGluing h
      rw [← e, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
      exact hcomp _ _ (ih₁ P Q) (ih₂ P Q)
    | @sum M N M' N' W W' _ _ ih ih' =>
      intro P Q
      have e : ((Hom.mk W : M ⟶ N) ▷ M') ≫ (N ◁ (Hom.mk W' : M' ⟶ N')) = Hom.mk (W.sum W') :=
        (tensorHom_def _ _).symm.trans (mk_tensorHom_mk W W')
      have e₁ : (P ◁ ((Hom.mk W : M ⟶ N) ▷ M')) ▷ Q =
          ((α_ P M M').inv ▷ Q) ≫ ((α_ (P ⊗ M) M' Q).hom ≫
            (((P ◁ (Hom.mk W : M ⟶ N)) ▷ (M' ⊗ Q)) ≫
              ((α_ (P ⊗ N) M' Q).inv ≫ ((α_ P N M').hom ▷ Q)))) := by
        simp
      have e₂ : (P ◁ (N ◁ (Hom.mk W' : M' ⟶ N'))) ▷ Q =
          ((α_ P N M').inv ▷ Q) ≫
            ((((P ⊗ N) ◁ (Hom.mk W' : M' ⟶ N')) ▷ Q) ≫ ((α_ P N N').hom ▷ Q)) := by
        simp
      rw [← e, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, e₁, e₂]
      refine hcomp _ _ ?_ ?_
      · exact hcomp _ _ (assoc_mem hdiff P M M' Q).2.2.2
          (hcomp _ _ (assoc_mem hdiff (P ⊗ M) M' Q Q).1
            (hcomp _ _ (ih P (M' ⊗ Q))
              (hcomp _ _ (assoc_mem hdiff (P ⊗ N) M' Q Q).2.1 (assoc_mem hdiff P N M' Q).2.2.1)))
      · exact hcomp _ _ (assoc_mem hdiff P N M' Q).2.2.2
          (hcomp _ _ (ih' (P ⊗ N) Q) (assoc_mem hdiff P N N' Q).2.2.1)
    | ofDiffeo φ hφ =>
      intro P Q
      rw [← ofDiffeo_eq_mk, whiskerLeft_ofDiffeo, ofDiffeo_whiskerRight]
      exact hdiff _ _
    | disc => exact fun P Q => hel _ ((IsElementary.disc.whiskerLeft P).whiskerRight Q)
    | cap => exact fun P Q => hel _ ((IsElementary.cap.whiskerLeft P).whiskerRight Q)
    | pants => exact fun P Q => hel _ ((IsElementary.pants.whiskerLeft P).whiskerRight Q)
    | copants => exact fun P Q => hel _ ((IsElementary.copants.whiskerLeft P).whiskerRight Q)
  obtain ⟨W, rfl⟩ := f.exists_rep
  have h := key W (generated W) (𝟙_ _) (𝟙_ _)
  have e : (ρ_ X).inv ≫ (((λ_ X).inv ▷ 𝟙_ _) ≫ (((𝟙_ _ ◁ (Hom.mk W : X ⟶ Y)) ▷ 𝟙_ _) ≫
      (((λ_ Y).hom ▷ 𝟙_ _) ≫ (ρ_ Y).hom))) = Hom.mk W := by
    simp
  rw [← e]
  have hr : p (ρ_ X).inv ∧ p (ρ_ Y).hom := by
    rw [rightUnitor_eq, rightUnitor_eq, isoOfDiffeo_hom, isoOfDiffeo_inv]
    exact ⟨hdiff _ _, hdiff _ _⟩
  have hl : p ((λ_ X).inv ▷ 𝟙_ _) ∧ p ((λ_ Y).hom ▷ 𝟙_ _) := by
    rw [leftUnitor_eq, leftUnitor_eq, isoOfDiffeo_hom, isoOfDiffeo_inv, ofDiffeo_whiskerRight,
      ofDiffeo_whiskerRight]
    exact ⟨hdiff _ _, hdiff _ _⟩
  exact hcomp _ _ hr.1 (hcomp _ _ hl.1 (hcomp _ _ h (hcomp _ _ hl.2 hr.2)))

end Generation

end Hom

end BordismB

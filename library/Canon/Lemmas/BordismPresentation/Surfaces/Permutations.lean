/-
Classes of diffeomorphisms between disjoint unions of circles lie in every closed family.
-/
import Canon.Lemmas.BordismPresentation.Surfaces.Words

/-!
# Diffeomorphisms between disjoint unions of circles

An orientation-preserving diffeomorphism between unions of circles is, up to the class it has in
the bordism category, a composite of exchanges of neighbouring circles: a circle is brought to the
front, the diffeomorphism then splits, and on one circle the class is the identity.

## Main results

* `BordismPresentation.Surfaces.IsClosedFamily.of_isGeometric`: geometric isomorphisms between
  values of
  words lie in a closed family.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB

open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Surfaces

open ClosedOrientedManifold

variable {S : ∀ a b : FreeMonoidalCategory PUnit.{1}, (circles a ⟶ circles b) → Prop}

/-- The exchange of the first two circles lies in a closed family. -/
theorem IsClosedFamily.braidFirst (hS : IsClosedFamily S) (l : ℕ) :
    S (circlesWord (l + 2)) (circlesWord (l + 2))
      (BordismB.Hom.ofDiffeo (braidFirstDiffeo circle (circles (circlesWord l)))
        (preserves_braidFirstDiffeo circle (circles (circlesWord l)))) := by
  have e := (BraidRep.braidFirst_hom circle (circles (circlesWord l))).symm.trans
    (braidFirst_hom_eq circle (circles (circlesWord l)))
  have h := hS.comp (hS.assocInv (.of PUnit.unit) (.of PUnit.unit) (circlesWord l))
    (hS.comp (hS.tensor (hS.braiding (.of PUnit.unit) (.of PUnit.unit)) (hS.id (circlesWord l)))
      (hS.assoc (.of PUnit.unit) (.of PUnit.unit) (circlesWord l)))
  exact Eq.mp (congrArg (S (circlesWord (l + 2)) (circlesWord (l + 2))) e) h

/-- Every point of a union of circles is brought to the first circle by a diffeomorphism whose
class lies in a closed family. -/
theorem IsClosedFamily.exists_moveToFront (hS : IsClosedFamily S) (l : ℕ)
    (p : (circles (circlesWord (l + 1))).carrier) :
    ∃ (π : (circles (circlesWord (l + 1))).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        (circles (circlesWord (l + 1))).carrier)
      (hπ : (circles (circlesWord (l + 1))).orientation.Preserves
        (circles (circlesWord (l + 1))).orientation π),
      (∃ x : circle.carrier, π.symm p = (Sum.inl x :
        circle.carrier ⊕ (circles (circlesWord l)).carrier)) ∧
      S _ _ (BordismB.Hom.ofDiffeo π hπ) := by
  induction l with
  | zero =>
    refine ⟨Diffeomorph.refl (𝓡 1) _ ∞, preserves_refl _, ?_, hS.id _⟩
    rcases p with x | q
    · exact ⟨x, rfl⟩
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) q
  | succ l ih =>
    rcases p with x | q
    · exact ⟨Diffeomorph.refl (𝓡 1) _ ∞, preserves_refl _, ⟨x, rfl⟩, hS.id _⟩
    · obtain ⟨π', hπ', ⟨y, hy⟩, hI⟩ := ih q
      refine ⟨(braidFirstDiffeo circle (circles (circlesWord l))).trans
          (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) π'),
        preserves_trans (preserves_braidFirstDiffeo circle (circles (circlesWord l)))
          (preserves_sumCongr (preserves_refl circle) hπ'), ⟨y, ?_⟩, ?_⟩
      · change (braidFirstDiffeo circle (circles (circlesWord l))).symm
          (Sum.inr (π'.symm q)) = _
        rw [hy]
        exact braidFirstDiffeo_symm_inr_inl circle (circles (circlesWord l)) y
      · have h := hS.comp (hS.braidFirst l) (hS.tensor (hS.id (.of PUnit.unit)) hI)
        have e : (BordismB.Hom.ofDiffeo (braidFirstDiffeo circle (circles (circlesWord l)))
            (preserves_braidFirstDiffeo circle (circles (circlesWord l)))).comp
              ((BordismB.Hom.ofDiffeo (Diffeomorph.refl (𝓡 1) circle.carrier ∞)
                (preserves_refl circle)).tensor (BordismB.Hom.ofDiffeo π' hπ')) =
            BordismB.Hom.ofDiffeo ((braidFirstDiffeo circle (circles (circlesWord l))).trans
              (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) π'))
              (preserves_trans (preserves_braidFirstDiffeo circle (circles (circlesWord l)))
                (preserves_sumCongr (preserves_refl circle) hπ')) :=
          (congrArg (BordismB.Hom.comp _) (BordismB.Hom.ofDiffeo_tensor_ofDiffeo _ _ _ _)).trans
            (BordismB.Hom.ofDiffeo_comp_ofDiffeo _ _ _ _)
        exact Eq.mp (congrArg (S (circlesWord (l + 2)) (circlesWord (l + 2))) e) h

/-- The class of every orientation-preserving diffeomorphism between right-nested unions of
circles lies in a closed family. -/
theorem IsClosedFamily.ofDiffeo_circlesWord (hS : IsClosedFamily S) : ∀ (k l : ℕ)
    (d : (circles (circlesWord k)).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circles (circlesWord l)).carrier)
    (hd : (circles (circlesWord k)).orientation.Preserves (circles (circlesWord l)).orientation d),
    S _ _ (BordismB.Hom.ofDiffeo d hd) := by
  intro k
  induction k with
  | zero =>
    intro l d hd
    cases l with
    | zero =>
      have e : BordismB.Hom.ofDiffeo d hd = 𝟙 (circles (circlesWord 0)) :=
        BordismB.Hom.ofDiffeo_congr hd (preserves_refl _)
          fun x => isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x
      exact e ▸ hS.id _
    | succ l =>
      exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier)
        (d.symm (Sum.inl (1 : Circle)))
  | succ k ih =>
    intro l d hd
    cases l with
    | zero =>
      exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier)
        (d (Sum.inl (1 : Circle)))
    | succ l =>
      have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
      obtain ⟨π, hπ, ⟨x, hx⟩, hI⟩ := hS.exists_moveToFront l (d (Sum.inl (1 : Circle)))
      have hd' : (circles (circlesWord (k + 1))).orientation.Preserves
          (circles (circlesWord (l + 1))).orientation (d.trans π.symm) :=
        preserves_trans hd (preserves_symm π hπ)
      obtain ⟨f₁, f₂, hf₁, hf₂, hsplit⟩ := exists_sumCongr_of_mem_range_inl
        (M := circle) (M' := circle) (d.trans π.symm) hd' (x₀ := (1 : Circle)) ⟨x, hx.symm⟩
      have e₁ : (BordismB.Hom.id circle).tensor (BordismB.Hom.ofDiffeo f₂ hf₂) =
          BordismB.Hom.ofDiffeo (d.trans π.symm) hd' := by
        refine (congrArg (fun φ => BordismB.Hom.tensor φ (BordismB.Hom.ofDiffeo f₂ hf₂))
          (BordismB.Hom.ofDiffeo_circle f₁ hf₁).symm).trans ?_
        refine (BordismB.Hom.ofDiffeo_tensor_ofDiffeo f₁ hf₁ f₂ hf₂).trans ?_
        exact BordismB.Hom.ofDiffeo_congr _ _ fun z => DFunLike.congr_fun hsplit.symm z
      have e₂ : (BordismB.Hom.ofDiffeo (d.trans π.symm) hd').comp (BordismB.Hom.ofDiffeo π hπ) =
          BordismB.Hom.ofDiffeo d hd :=
        (BordismB.Hom.ofDiffeo_comp_ofDiffeo _ hd' π hπ).trans
          (BordismB.Hom.ofDiffeo_congr _ hd fun y => π.apply_symm_apply (d y))
      have h₁ : S (circlesWord (k + 1)) (circlesWord (l + 1))
          (BordismB.Hom.ofDiffeo (d.trans π.symm) hd') :=
        Eq.mp (congrArg (S (circlesWord (k + 1)) (circlesWord (l + 1))) e₁)
          (hS.tensor (hS.id (.of PUnit.unit)) (ih l f₂ hf₂))
      exact Eq.mp (congrArg (S (circlesWord (k + 1)) (circlesWord (l + 1))) e₂) (hS.comp h₁ hI)

/-- Geometric isomorphisms between the manifolds of two words lie in a closed family. -/
theorem IsClosedFamily.of_isGeometric (hS : IsClosedFamily S)
    {a b : FreeMonoidalCategory PUnit.{1}} {φ : circles a ≅ circles b} (hφ : IsGeometric φ) :
    S a b φ.hom := by
  obtain ⟨k, χ, hχ, hχ₁, -⟩ := hS.exists_normalForm a
  obtain ⟨l, ψ, hψ, -, hψ₂⟩ := hS.exists_normalForm b
  obtain ⟨d, hd, he⟩ := (hχ.symm.trans (hφ.trans hψ))
  have h : S (circlesWord k) (circlesWord l) (χ.symm ≪≫ φ ≪≫ ψ).hom := by
    rw [he]
    exact hS.ofDiffeo_circlesWord k l d hd
  have h' := hS.comp hχ₁ (hS.comp h hψ₂)
  simpa using h'

end BordismPresentation.Surfaces

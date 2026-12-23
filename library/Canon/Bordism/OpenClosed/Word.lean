/-
The symmetric monoidal structure of 2Cob^ext.
-/
import Canon.Bordism.OpenClosed.WordCategory
import Canon.Lemmas.OpenClosedBordism.WordTensor
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Concatenation of sequences of circles and intervals

The category `2Cob^ext` is symmetric monoidal under concatenation of sequences and disjoint union
of cobordisms, and its inclusion into all compact oriented one-manifolds is symmetric monoidal.

## Main definitions

* `OpenClosedWord.monoidalCategory`, `OpenClosedWord.symmetricCategory`: the symmetric monoidal
  structure.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace OpenClosedWord

/-- The comparison of the disjoint union of two standard one-manifolds with that of the
concatenation. -/
def tensorIso (v w : OpenClosedWord) :
    v.toCurve ⊗ w.toCurve ≅ toCurve ⟨v.seq ++ w.seq⟩ :=
  CompactOrientedCurve.ofSeqTensorIso v.seq w.seq

/-- Concatenation, with the disjoint union of cobordisms. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct OpenClosedWord where
  tensorObj v w := ⟨v.seq ++ w.seq⟩
  whiskerLeft u v w f :=
    homMk ((tensorIso u v).inv ≫ u.toCurve ◁ forget.map f ≫ (tensorIso u w).hom)
  whiskerRight {v w} f u :=
    homMk ((tensorIso v u).inv ≫ forget.map f ▷ u.toCurve ≫ (tensorIso w u).hom)
  tensorHom {v v' w w'} f g :=
    homMk ((tensorIso v w).inv ≫ (forget.map f ⊗ₘ forget.map g) ≫ (tensorIso v' w').hom)
  tensorUnit := ⟨[]⟩
  associator u v w := eqToIso (OpenClosedWord.ext (List.append_assoc u.seq v.seq w.seq))
  leftUnitor v := eqToIso (OpenClosedWord.ext (List.nil_append v.seq))
  rightUnitor v := eqToIso (OpenClosedWord.ext (List.append_nil v.seq))

/-- The associator of concatenations is carried to that of disjoint unions. -/
theorem forget_associator (u v w : OpenClosedWord) :
    forget.map (α_ u v w).hom =
      (((tensorIso (u ⊗ v) w).symm ≪≫ ((tensorIso u v).symm ⊗ᵢ Iso.refl _)) ≪≫
        α_ u.toCurve v.toCurve w.toCurve ≪≫
        ((Iso.refl _ ⊗ᵢ tensorIso v w) ≪≫ tensorIso u (v ⊗ w))).hom := by
  rw [show (α_ u v w).hom =
    eqToHom (OpenClosedWord.ext (List.append_assoc u.seq v.seq w.seq)) from rfl, eqToHom_map]
  simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id, Category.assoc]
  refine (Iso.eq_inv_comp _).2 ((Iso.eq_inv_comp (whiskerRightIso (tensorIso u v) _)).2 ?_)
  exact CompactOrientedCurve.ofSeqTensorIso_assoc u.seq v.seq w.seq

/-- The left unitor of concatenations is carried to that of disjoint unions. -/
theorem forget_leftUnitor (v : OpenClosedWord) :
    forget.map (λ_ v).hom =
      (((tensorIso (𝟙_ OpenClosedWord) v).symm ≪≫
        ((Iso.refl (𝟙_ CompactOrientedCurve)).symm ⊗ᵢ Iso.refl _)) ≪≫ λ_ v.toCurve).hom := by
  rw [show (λ_ v).hom = eqToHom (OpenClosedWord.ext (List.nil_append v.seq)) from rfl,
    eqToHom_map]
  show 𝟙 v.toCurve = ((λ_ v.toCurve).inv ≫ (𝟙 (𝟙_ CompactOrientedCurve) ⊗ₘ 𝟙 v.toCurve)) ≫
    (λ_ v.toCurve).hom
  simp

/-- The right unitor of concatenations is carried to that of disjoint unions. -/
theorem forget_rightUnitor (v : OpenClosedWord) :
    forget.map (ρ_ v).hom =
      (((tensorIso v (𝟙_ OpenClosedWord)).symm ≪≫
        (Iso.refl _ ⊗ᵢ (Iso.refl (𝟙_ CompactOrientedCurve)).symm)) ≪≫ ρ_ v.toCurve).hom := by
  rw [show (ρ_ v).hom = eqToHom (OpenClosedWord.ext (List.append_nil v.seq)) from rfl,
    eqToHom_map]
  show eqToHom (congrArg CompactOrientedCurve.ofSeq (List.append_nil v.seq)) =
    ((CompactOrientedCurve.ofSeqTensorIso v.seq []).inv ≫
      (𝟙 (CompactOrientedCurve.ofSeq v.seq) ⊗ₘ 𝟙 (CompactOrientedCurve.ofSeq []))) ≫
      (ρ_ (CompactOrientedCurve.ofSeq v.seq)).hom
  have key : ∀ {A B : CompactOrientedCurve} (e : A ⊗ 𝟙_ CompactOrientedCurve ≅ B) (h : B = A),
      e.hom ≫ eqToHom h = (ρ_ A).hom →
        eqToHom h = (e.inv ≫ (𝟙 A ⊗ₘ 𝟙 (𝟙_ CompactOrientedCurve))) ≫ (ρ_ A).hom :=
    fun e h he => by rw [id_tensorHom_id, Category.comp_id, ← he, Iso.inv_hom_id_assoc]
  exact key _ _ (CompactOrientedCurve.ofSeqTensorIso_nil_right v.seq)

/-- The inclusion into all one-manifolds respects concatenation. -/
def inducingFunctorData : Monoidal.InducingFunctorData forget where
  μIso v w := tensorIso v w
  εIso := Iso.refl _
  whiskerLeft_eq _ _ _ _ := fullyFaithfulForget.map_preimage _
  whiskerRight_eq _ _ := fullyFaithfulForget.map_preimage _
  tensorHom_eq _ _ := fullyFaithfulForget.map_preimage _
  associator_eq := forget_associator
  leftUnitor_eq := forget_leftUnitor
  rightUnitor_eq := forget_rightUnitor

/-- The monoidal structure of `2Cob^ext`: the tensor product is concatenation of sequences and
disjoint union of cobordisms, the unit is the empty sequence, and the associator and the unitors
are identities.

See more: lauda-pfeiffer-open-closed-strings p.16 -/
instance monoidalCategory : MonoidalCategory OpenClosedWord :=
  Monoidal.induced forget inducingFunctorData

/-- The inclusion into all one-manifolds is monoidal. -/
instance : forget.Monoidal := Monoidal.fromInducedMonoidal forget inducingFunctorData

/-- The exchange of the two parts of a concatenation: the cylinder whose outgoing boundary
components are listed in the other order. -/
def symmetricCategory.exchange (v w : OpenClosedWord) : v ⊗ w ≅ w ⊗ v :=
  fullyFaithfulForget.preimageIso
    ((tensorIso v w).symm ≪≫ β_ v.toCurve w.toCurve ≪≫ tensorIso w v)

/-- The inclusion carries the exchange to that of disjoint unions. -/
theorem forget_exchange (v w : OpenClosedWord) :
    forget.map (symmetricCategory.exchange v w).hom =
      (tensorIso v w).inv ≫ (β_ v.toCurve w.toCurve).hom ≫ (tensorIso w v).hom :=
  fullyFaithfulForget.map_preimage _

/-- The symmetric braiding of `2Cob^ext`: the exchange of the two parts of a concatenation.

See more: lauda-pfeiffer-open-closed-strings p.16 -/
instance symmetricCategory : SymmetricCategory OpenClosedWord where
  toBraidedCategory := BraidedCategory.ofFaithful forget symmetricCategory.exchange fun v w =>
    ((congrArg _ (forget_exchange v w)).trans (Iso.hom_inv_id_assoc (tensorIso v w) _))
  symmetry v w := by
    apply forget.map_injective
    change forget.map ((symmetricCategory.exchange v w).hom ≫
      (symmetricCategory.exchange w v).hom) = forget.map (𝟙 _)
    rw [forget.map_comp, forget_exchange, forget_exchange, forget.map_id]
    have key : ∀ {A B P Q : CompactOrientedCurve} (μ : A ≅ P) (ν : B ≅ Q) (b : A ⟶ B)
        (b' : B ⟶ A),
        b ≫ b' = 𝟙 A → (μ.inv ≫ b ≫ ν.hom) ≫ ν.inv ≫ b' ≫ μ.hom = 𝟙 P :=
      fun μ ν b b' h => by simp [reassoc_of% h]
    exact key (tensorIso v w) (tensorIso w v) _ _ (SymmetricCategory.symmetry _ _)

end OpenClosedWord

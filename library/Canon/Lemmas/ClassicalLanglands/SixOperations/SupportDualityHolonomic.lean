import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.SupportDualityConjugate
import Canon.Lemmas.ClassicalLanglands.SixOperations.SupportDualitySheaf

/-!
# The left adjoint to a support, on holonomic complexes

On a separated smooth scheme over a field of characteristic zero, sections with support outside a
quasi-compact open `W` keep bounded complexes with holonomic cohomology, and so give a right
adjoint to the inclusion among them of those vanishing on `W`. Duality, an involution of these
complexes which keeps the class, turns it into a left adjoint.

## Main results

* `CategoryTheory.exists_rightAdjoint_ι_inverseImage`
* `ClassicalLanglands.exists_leftAdjoint_supportOutside_holonomic`
-/

universe w w' v₁ u₁ u

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry

namespace CategoryTheory

/-- A right adjoint of the inclusion of a class `P` which keeps a class `H` restricts to `H`. -/
theorem exists_rightAdjoint_ι_inverseImage {C : Type u₁} [Category.{v₁} C] (H P : ObjectProperty C)
    {Γ : C ⥤ P.FullSubcategory} (adj : P.ι ⊣ Γ) (hΓ : ∀ X, H X → H (Γ.obj X).obj) :
    ∃ Γ' : H.FullSubcategory ⥤ (P.inverseImage H.ι).FullSubcategory,
      Nonempty ((P.inverseImage H.ι).ι ⊣ Γ') := by
  let Γ' : H.FullSubcategory ⥤ (P.inverseImage H.ι).FullSubcategory :=
    (P.inverseImage H.ι).lift (H.lift (H.ι ⋙ Γ ⋙ P.ι) fun X => hΓ _ X.property)
      fun X => (Γ.obj X.obj).property
  refine ⟨Γ', ⟨adj.restrictFullyFaithful
    (iC := P.lift ((P.inverseImage H.ι).ι ⋙ H.ι) fun A => A.property) (iD := H.ι)
    (Functor.FullyFaithful.ofCompFaithful (G := P.ι) ?_) H.fullyFaithfulι
    (Iso.refl _) (Iso.refl _)⟩⟩
  exact ((P.inverseImage H.ι).fullyFaithfulι.comp H.fullyFaithfulι)

end CategoryTheory

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] (W : X.left.Opens)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (restrictSheafRing W (differentialOperatorSheaf X)))]

/-- **The left adjoint to a support.** Among bounded complexes with holonomic cohomology, on which
duality is an involution, the inclusion of those vanishing on a quasi-compact open has a left
adjoint. -/
theorem exists_leftAdjoint_supportOutside_holonomic [QuasiCompact W.ι]
    (hW : IsCompact (W : Set X.left))
    (DH : (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).FullSubcategoryᵒᵖ ⥤
      (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).FullSubcategory)
    (hDH : ∀ A, Nonempty ((DH.obj A).obj ≅ (duality X).obj (op A.unop.obj)))
    (e : 𝟭 _ ≅ DH.rightOp ⋙ DH) :
    ∃ (L : (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).FullSubcategory ⥤
        ((supportOutside W (differentialOperatorSheaf X)).inverseImage
          (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).ι).FullSubcategory),
      Nonempty (L ⊣ ((supportOutside W (differentialOperatorSheaf X)).inverseImage
        (DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := X))).ι).ι) := by
  obtain ⟨J, adj, Γ, adj', -, -, hT⟩ :=
    exists_supportOutside_adjunction W (differentialOperatorSheaf X)
  obtain ⟨Γ', ⟨a⟩⟩ := exists_rightAdjoint_ι_inverseImage _ _ adj' fun N hN =>
    boundedHomologyIn_of_distTriang_unit W adj hW (hT N).choose_spec hN
  obtain ⟨L, aL, -⟩ := exists_leftAdjoint_ι_of_duality DH e _ (fun A hA =>
    (supportOutside_duality X W hA).of_iso
      ((restrictModules W (differentialOperatorSheaf X)).mapDerivedCategory.mapIso
        (hDH (op A)).some)) a
  exact ⟨L, ⟨aL⟩⟩

end ClassicalLanglands

import Canon.Lemmas.DGGPR.Bichrome.Unions
import Canon.Lemmas.DGGPR.Universal.GraphCategory

/-!
# Disjoint unions of bichrome cofillings

The closed composite of two fillings side by side with the disjoint union of two bichrome cofillings
is the composite of the two closed composites.

## Main results

* `DGGPR.DecoratedSurface.blue_empty`: the empty surface has no marked points to be made blue.
* `DGGPR.BichromeCobordism.exists_union`: **the disjoint union of two cofillings.**
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

universe v u

noncomputable section

namespace DGGPR

/-- The empty surface has no marked points to be made blue. -/
theorem DecoratedSurface.blue_empty {C : Type u} [Category.{v} C] :
    (DecoratedSurface.empty : DecoratedSurface C).blue = DecoratedSurface.empty := by
  have h : ∀ S S' : DecoratedSurface (BichromeColour C),
      S.toExtendedSurface = S'.toExtendedSurface → HEq S.marks S'.marks → S = S' := by
    rintro ⟨S, m, _, _⟩ ⟨S', m', _, _⟩ rfl h
    obtain rfl := eq_of_heq h
    rfl
  exact h _ _ rfl (heq_of_eq (image_empty _))

section

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]

open SkeinStructure.GraphBasis GraphCob

/-- A cobordism with its ends read through isomorphisms is a composite with their cylinders. -/
theorem homMk_relabel {R S T U : GraphCob K} (M : DecoratedCobordism S.surface T.surface)
    (g : SurfaceIso R.surface S.surface) (g' : SurfaceIso T.surface U.surface) :
    homMk (S := R) (T := U) ((M.relabelIn g).relabelOut g') = ofIso g ≫ homMk M ≫ ofIso g' := by
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder g
  obtain ⟨B, -, hB⟩ := DecoratedCobordism.exists_isMappingCylinder g'
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M B
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing A X
  rw [ofIso_eq_homMk g hA, ofIso_eq_homMk g' hB, homMk_comp hX, homMk_comp hY]
  exact (homMk_congr ((hA.gluing_left hY).trans ((hB.gluing_right hX).relabelIn g))).symm

/-- The disjoint union of two closed cobordisms is their composite. -/
theorem DecoratedCobordism.IsDisjointUnion.isDiffeomorphic_relabel {O : DecoratedSurface K}
    (hO : O = DecoratedSurface.empty) {P Q R : DecoratedCobordism O O}
    {Z : DecoratedCobordism (O.sum O) (O.sum O)} (h : P.IsDisjointUnion Q Z) (hR : P.IsGluing Q R)
    (g : SurfaceIso O (O.sum O)) (g' : SurfaceIso (O.sum O) O) :
    ((Z.relabelIn g).relabelOut g').IsDiffeomorphic R := by
  subst hO
  let I : GraphCob K := 𝟙_ (GraphCob K)
  have hg : ofIso (S := I) (T := I ⊗ I) g = (λ_ I).inv :=
    congrArg ofIso (SurfaceIso.ext_apply fun x => isEmptyElim x)
  have hg' : ofIso (S := I ⊗ I) (T := I) g' = (λ_ I).hom :=
    congrArg ofIso (SurfaceIso.ext_apply fun x => isEmptyElim (g'.toDiffeomorph x))
  refine Quotient.exact
    ((homMk_relabel (R := I) (S := I ⊗ I) (T := I ⊗ I) (U := I) Z g g').trans ?_)
  have h₁ : homMk (S := I) (T := I) P ⊗ₘ homMk (S := I) (T := I) Q =
    homMk (S := I ⊗ I) (T := I ⊗ I) Z := homMk_tensor h
  have h₂ : homMk (S := I) (T := I) P ≫ homMk (S := I) (T := I) Q = homMk (S := I) (T := I) R :=
    homMk_comp hR
  rw [hg, hg', ← h₁]
  refine Eq.trans ?_ h₂
  rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {S T : DecoratedSurface C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- **The disjoint union of two cofillings.** Its composite with two fillings side by side is the
composite of the two closed composites. -/
theorem BichromeCobordism.exists_union (M : BichromeCobordism i S DecoratedSurface.empty)
    (N : BichromeCobordism i T DecoratedSurface.empty) (hM : M.IsAdmissible) (hN : N.IsAdmissible) :
    ∃ U : BichromeCobordism i (S.sum T) DecoratedSurface.empty, U.IsAdmissible ∧
      ∀ {A : DecoratedCobordism DecoratedSurface.empty S}
        {B : DecoratedCobordism DecoratedSurface.empty T} {V} (_ : A.IsDisjointUnion B V)
        {P Q R W : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty},
        A.blue.IsGluing M.toDecorated P.toDecorated → B.blue.IsGluing N.toDecorated Q.toDecorated →
        P.toDecorated.IsGluing Q.toDecorated R.toDecorated →
        (V.relabelIn (SurfaceIso.emptySum DecoratedSurface.empty).symm).blue.IsGluing U.toDecorated
          W.toDecorated → W.toDecorated.IsDiffeomorphic R.toDecorated := by
  obtain ⟨U, hU, hMN⟩ := M.exists_isDisjointUnion N
  let e := SurfaceIso.sumEmpty (DecoratedSurface.empty : DecoratedSurface C)
  let e' := SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C)
  let b := SurfaceIso.blueSum (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty
  refine ⟨⟨U.toDecorated.relabelOut e.blue, U.isBichrome⟩, hU hM hN,
    fun {A B V} hV {P Q R W} hP hQ hR hW => ?_⟩
  obtain ⟨Z, -, hZ⟩ := P.toDecorated.exists_isDisjointUnion Q.toDecorated
  have h := ((hP.disjointUnion hQ hV.blue hMN hZ).relabelIn (e'.symm.blue.trans b)).relabelOut
    (b.symm.trans e.blue)
  exact ((hW.relabel_middle (SurfaceIso.blueSum S T).symm).isDiffeomorphic h).trans
    (hZ.isDiffeomorphic_relabel DecoratedSurface.blue_empty hR _ _)

end DGGPR

end

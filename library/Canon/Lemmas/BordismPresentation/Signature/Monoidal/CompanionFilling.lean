/-
The comparisons of companions extend over the bounding 3-manifolds.
-/
import Canon.Lemmas.Bordism.BordismBicatCells
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Structural
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Companions
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Segmented

/-!
# The comparisons of companions are structural

Companions, their composites and their disjoint unions are segmented, and the comparisons of
companions with identities, composites and disjoint unions carry segments to segments.  So these
comparisons extend over the bounding 3-manifolds, and their lifts of weight zero are structural.

## Main results

* `GluingData.isClosedCompanion`.
-/

open scoped Manifold ContDiff
open Set Function
open Oriented.CobBicat (companionComp companionSum companionSumDiffeo isCompanionComp_squeeze)

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

variable {A A' B B' C : Obj}

/-- A product over the cylinder read through a diffeomorphism is segmented by the segments of
the cylinder. -/
theorem isSegmented_ofDiffeo {u : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ B.manifold.carrier}
    {hu : A.manifold.orientation.Preserves B.manifold.orientation u}
    {d : HomOver A B (BordismB.ofDiffeo u hu)}
    (Φ : A.bounding.carrier ≃ₜ B.bounding.carrier) (hd : d.toHom.IsProductOver Φ) :
    IsSegmented d.toHom Φ fun x => A.bounding.outEnd (cylinderDiffeomorph A.manifold x).2 := by
  obtain ⟨φ, c, hc, h⟩ := isSegmented_of_isProductOver Φ hd
  obtain ⟨rfl, rfl⟩ := hc.unique (isProduct_ofDiffeoChart u hu)
  exact h

/-- The diffeomorphism of the bounding surfaces carries end to end. -/
theorem TightMap.bound_outEnd (φ : TightMap A B) (y : A.manifold.carrier) :
    φ.bound (A.bounding.outEnd y) = B.bounding.outEnd (φ.under.1 y) := by
  obtain ⟨-, ε, hε, -, hb⟩ := φ.isOver
  exact hb (Manifold.halfLineMk 0, y) (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε y)

namespace GluingData

variable (G : GluingData)

/-- The lifts of the mapping cylinder of an extending diffeomorphism and of its inverse are
structural. -/
theorem hasStructuralLifts {f g : CSig.Hom A B}
    {e : CategoryTheory.Iso
      (C := Oriented.CobBicat.of A.manifold ⟶ Oriented.CobBicat.of B.manifold) f.bordism g.bordism}
    {p : CollarDiffeo f.bordism g.bordism} (he : e.hom = Class.ofDiffeo p)
    (hi : e.inv = Class.ofDiffeo p.symm) (hp : ExtendsOverBounding (f := f) (g := g) p) :
    HasStructuralLifts G.operations (fun _ _ _ _ a => IsStructuralCell a) f g e :=
  ⟨he ▸ G.isStructuralCell_cyl hp, hi ▸ G.isStructuralCell_cyl hp.symm⟩

variable (T : CompanionData G.operations)

/-- The comparison of an identity with a companion is structural. -/
theorem hasStructuralLifts_unit (A : Obj) :
    HasStructuralLifts G.operations (fun _ _ _ _ a => IsStructuralCell a) (G.idData A).toHom
      (T.data (TightMap.refl A)).toHom
      (CategoryTheory.Iso.refl (CategoryTheory.CategoryStruct.id
        (Oriented.CobBicat.of A.manifold))) := by
  have hid : (G.idData A).toHom.IsProductOver (Homeomorph.refl A.bounding.carrier) :=
    G.isProductOver_idData A
  obtain ⟨φ, c, hc, h₁⟩ := isSegmented_of_isProductOver _ hid
  obtain ⟨rfl, rfl⟩ := hc.unique (isProduct_cylinderChart A.manifold)
  have h₂ := isSegmented_ofDiffeo (Homeomorph.refl A.bounding.carrier)
    (T.isProductOver_data (TightMap.refl A))
  exact G.hasStructuralLifts (p := CollarDiffeo.refl (BordismB.cylinder A.manifold))
    (Class.ofDiffeo_refl _).symm (Class.ofDiffeo_refl _).symm
    (h₁.extendsOverBounding h₂ _ fun _ => rfl)

/-- The comparison of a composite of companions with a companion is structural. -/
theorem hasStructuralLifts_comp (φ : TightMap A B) (ψ : TightMap B C) :
    HasStructuralLifts G.operations (fun _ _ _ _ a => IsStructuralCell a)
      (G.compData (T.data φ).toHom (T.data ψ).toHom).toHom (T.data (φ.trans ψ)).toHom
      (companionComp (X := Oriented.CobBicat.of A.manifold) (Y := Oriented.CobBicat.of B.manifold)
        (Z := Oriented.CobBicat.of C.manifold) φ.under ψ.under) := by
  have hp := isCompanionComp_squeeze (X := Oriented.CobBicat.of A.manifold)
    (Y := Oriented.CobBicat.of B.manifold) (Z := Oriented.CobBicat.of C.manifold) φ.under ψ.under
  refine G.hasStructuralLifts (congrArg CategoryTheory.Iso.hom hp.companionComp_eq)
    (congrArg CategoryTheory.Iso.inv hp.companionComp_eq) ?_
  have h₁ := isSegmented_ofDiffeo φ.bound.toHomeomorph (T.isProductOver_data φ)
  have h₂ := isSegmented_ofDiffeo ψ.bound.toHomeomorph (T.isProductOver_data ψ)
  have h₃ := isSegmented_ofDiffeo (φ.bound.toHomeomorph.trans ψ.bound.toHomeomorph)
    (T.isProductOver_data (φ.trans ψ))
  refine IsSegmented.extendsOverBounding (IsSegmented.glue
    (G.isCollaredGluing (T.data φ).toHom (T.data ψ).toHom).isGluing h₁ h₂ (σ := fun x =>
      A.bounding.outEnd (cylinderDiffeomorph A.manifold
        ((rightUnitDiffeo _ 1 one_pos).relabelOut ψ.under x)).2) (fun x => ?_) fun x => ?_)
    h₃ _ fun _ => rfl
  · exact congrArg A.bounding.outEnd (hp.1 x)
  · refine (φ.bound.toHomeomorph.symm_apply_eq.2 ?_).symm
    exact (congrArg B.bounding.outEnd (hp.2 x).symm).trans (φ.bound_outEnd _).symm

/-- The comparison of a disjoint union of companions with a companion is structural. -/
theorem hasStructuralLifts_sum (φ : TightMap A A') (ψ : TightMap B B') :
    HasStructuralLifts G.operations (fun _ _ _ _ a => IsStructuralCell a)
      ((T.data φ).toHom.sum (T.data ψ).toHom) (T.data (φ.sum ψ)).toHom
      (companionSum (X := Oriented.CobBicat.of A.manifold)
        (X' := Oriented.CobBicat.of A'.manifold) (Y := Oriented.CobBicat.of B.manifold)
        (Y' := Oriented.CobBicat.of B'.manifold) φ.under ψ.under) := by
  have e := Oriented.CobBicat.companionSum_eq_mapCyl (X := Oriented.CobBicat.of A.manifold)
    (X' := Oriented.CobBicat.of A'.manifold) (Y := Oriented.CobBicat.of B.manifold)
    (Y' := Oriented.CobBicat.of B'.manifold) φ.under ψ.under
  refine G.hasStructuralLifts (congrArg CategoryTheory.Iso.hom e)
    (congrArg CategoryTheory.Iso.inv e) ?_
  have h₁ := isSegmented_ofDiffeo φ.bound.toHomeomorph (T.isProductOver_data φ)
  have h₂ := isSegmented_ofDiffeo ψ.bound.toHomeomorph (T.isProductOver_data ψ)
  have hb : ⇑(φ.sum ψ).bound = ⇑(φ.bound.toHomeomorph.sumCongr ψ.bound.toHomeomorph) :=
    funext fun x => by rcases x with x | x <;> rfl
  have h₃ := isSegmented_ofDiffeo (φ.bound.toHomeomorph.sumCongr ψ.bound.toHomeomorph)
    (d := T.data (φ.sum ψ)) (hb ▸ T.isProductOver_data (φ.sum ψ))
  exact (h₁.sum h₂).extendsOverBounding h₃ _ fun x => by rcases x with x | x <;> rfl

/-- **The comparisons of companions are structural.** -/
theorem isClosedCompanion
    (h : IsClosedMonoidal G.operations fun _ _ _ _ a => IsStructuralCell a) :
    IsClosedCompanion G.operations T fun _ _ _ _ a => IsStructuralCell a :=
  { h with
    unit := G.hasStructuralLifts_unit T
    comp := G.hasStructuralLifts_comp T
    sum := G.hasStructuralLifts_sum T }

end GluingData

end BordismPresentation.Signature

end

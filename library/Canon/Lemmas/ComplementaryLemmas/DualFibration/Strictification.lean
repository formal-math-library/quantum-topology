import Canon.Lemmas.ComplementaryLemmas.DualFibration.RelativeNerveDiagram
import Canon.Lemmas.ComplementaryLemmas.DualFibration.SectionDiagram
import Canon.Lemmas.InfinityCat.CatElements.TransportLifts
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration

/-!
# CoCartesian fibrations over the nerve of a category are relative nerves

Every coCartesian fibration over the nerve of a category is equivalent over it to the relative nerve
of a strict diagram of infinity-categories (Lurie, *Higher topos theory*, Section 3.2.5).

## Main results

* `ComplementaryLemmas.exists_isEquivalenceOver_relativeNerve`
* `ComplementaryLemmas.exists_isEquivalenceOver_relativeNerve_of_small`: with small values.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open Export (relativeNerve)

attribute [local instance] uliftCategory

noncomputable section

namespace ComplementaryLemmas

variable {C : Type} [SmallCategory C]

variable (C) in
/-- The small form of a category and its lifted form have the same objects and arrows. -/
abbrev smallToLifted : AsSmall.{u} C ⥤ ULift.{u} C :=
  AsSmall.down ⋙ ULift.upFunctor

variable (C) in
/-- The inverse of `smallToLifted`. -/
abbrev liftedToSmall : ULift.{u} C ⥤ AsSmall.{u} C :=
  ULift.downFunctor ⋙ AsSmall.up

variable (C) in
/-- The two forms of a category have the same nerve. -/
def nerveSmallIso : nerve (AsSmall.{u} C) ≅ (nerve (ULift.{u} C) : SSet.{u}) where
  hom := { app _ := ↾fun c => c ⋙ smallToLifted C }
  inv := { app _ := ↾fun c => c ⋙ liftedToSmall C }

/-- The values of a diagram of infinity-categories on the lifted form of a category. -/
def smallValues (G : ULift.{u} C ⥤ CatObj.{u}) : AsSmall.{u} C ⥤ SSet.{u} where
  obj i := (G.obj ((smallToLifted C).obj i)).carrier
  map f := G.map ((smallToLifted C).map f)
  map_id i := G.map_id ((smallToLifted C).obj i)
  map_comp f g := G.map_comp ((smallToLifted C).map f) ((smallToLifted C).map g)

/-- A coCartesian fibration stays one after an isomorphism of the base. -/
theorem isCoCartesianFibration_comp_isIso {X S T : SSet.{u}} {q : X ⟶ S}
    (hq : IsCoCartesianFibration q) (ψ : S ⟶ T) [IsIso ψ] : IsCoCartesianFibration (q ≫ ψ) :=
  hq.of_isPullback (t := 𝟙 X) (g := inv ψ) (.of_horiz_isIso ⟨by simp⟩)

/-- **Every small coCartesian fibration over the nerve of a category is equivalent over it to a
relative nerve** of a diagram of small infinity-categories. -/
theorem exists_isEquivalenceOver_relativeNerve_of_small {X S : SSet.{u}}
    (φ : nerve (AsSmall.{u} C) ⟶ S) [IsIso φ] {q : X ⟶ S} (hq : IsCoCartesianFibration q)
    (hX : ∀ n, Small.{w} (X.obj n)) :
    ∃ (F : AsSmall.{u} C ⥤ SSet.{u}) (e : X ⟶ relativeNerve F),
      (∀ i, Quasicategory (F.obj i)) ∧ (∀ i n, Small.{w} ((F.obj i).obj n)) ∧
        IsEquivalenceOver q (relativeNerve.proj F ≫ φ) e := by
  let q' : X ⟶ (nerve (ULift.{u} C) : SSet.{u}) := q ≫ inv φ ≫ (nerveSmallIso C).hom
  have hq' : IsCoCartesianFibration q' := isCoCartesianFibration_comp_isIso hq _
  have := hq'.1
  let G := sectionDiagram q'
  have hF (i : AsSmall.{u} C) : Quasicategory ((smallValues G).obj i) :=
    (G.obj ((smallToLifted C).obj i)).toQCat.property
  obtain ⟨f₁, -, h₁⟩ := exists_isClassifyingEquivalence_sectionDiagram hq'
  obtain ⟨f₂, -, h₂⟩ := exists_isClassifyingEquivalence_valuesAlong
    (U := liftedToSmall C) (smallValues G) hF (e := (nerveSmallIso C).hom) (fun _ => rfl)
  obtain ⟨g, hg, -, -⟩ := h₁.exists_inverse (isCoCartesianFibration_catElementsProj _)
  have h := hg.comp h₂ hq'
  have hr : IsCoCartesianFibration (relativeNerve.proj (smallValues G) ≫ φ) :=
    Monadicity.isCoCartesianFibration_proj_comp hF φ
  have := hq.1
  have := hr.1
  have : InnerFibration (inv φ) := innerFibration_of_isIso _
  have : Quasicategory S := quasicategory_of_innerFibration (inv φ)
  have : Quasicategory X := quasicategory_of_innerFibration q
  have : Quasicategory (relativeNerve (smallValues G)) :=
    quasicategory_of_innerFibration (relativeNerve.proj (smallValues G) ≫ φ)
  refine ⟨smallValues G, g ≫ f₂, hF, fun i => small_sectionDiagram q' hX _,
    h.isEquivalence.isEquivalenceOver hq hr ?_⟩
  have h' : (g ≫ f₂) ≫ relativeNerve.proj (smallValues G) = q ≫ inv φ := by
    rw [← cancel_mono (nerveSmallIso C).hom, Category.assoc, h.1, Category.assoc]
  rw [← Category.assoc, h', Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **Every coCartesian fibration over the nerve of a category is equivalent over it to a relative
nerve** of a diagram of infinity-categories. -/
theorem exists_isEquivalenceOver_relativeNerve {X S : SSet.{u}} (φ : nerve (AsSmall.{u} C) ⟶ S)
    [IsIso φ] {q : X ⟶ S} (hq : IsCoCartesianFibration q) :
    ∃ (F : AsSmall.{u} C ⥤ SSet.{u}) (e : X ⟶ relativeNerve F),
      (∀ i, Quasicategory (F.obj i)) ∧ IsEquivalenceOver q (relativeNerve.proj F ≫ φ) e := by
  obtain ⟨F, e, hF, -, he⟩ :=
    exists_isEquivalenceOver_relativeNerve_of_small.{u} φ hq fun _ => small_self _
  exact ⟨F, e, hF, he⟩

end ComplementaryLemmas

end

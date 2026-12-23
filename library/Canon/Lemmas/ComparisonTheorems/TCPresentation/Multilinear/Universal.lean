/-
Universal functors of several variables between finitely cocomplete linear categories.
-/
import Canon.TensorCat.TC.Presentation.Rex

/-!
# Universal functors of several variables

Let `C i` be `k`-linear categories.  A functor `T` of several variables from the product of the
`C i` to `P`, right exact and linear in each variable, is universal if composition with `T` is an
equivalence from the category of right exact linear functors on `P` to the category of functors of
several variables on the product of the `C i`, for every essentially small target with finite
colimits.

* `IsUniversalMultilinear k T`: the universal property.
* `IsRightExactMultilinear.of_iso`, `IsUniversalMultilinear.of_iso`: both notions are invariant
  under isomorphisms of functors.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.TCPresentation

open TensorCat (rexFunctors rexFunctors_comp)

/-- A functor isomorphic to a right exact linear functor is right exact and linear. -/
theorem rexFunctors_of_iso (k : Type w) [CommRing k] {P : Type u} [Category.{v} P] [Preadditive P]
    [Linear k P] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] {F G : P ⥤ E}
    (e : F ≅ G) (hF : rexFunctors k P E F) : rexFunctors k P E G := by
  obtain ⟨_, _, _⟩ := hF
  exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesFiniteColimits_of_natIso e⟩

variable {I : Type} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  {P : Type u} [Category.{v} P] (k : Type w) [CommRing k] [∀ i, Preadditive (C i)]
  [∀ i, Linear k (C i)] [Preadditive P] [Linear k P]

variable {k} in
/-- A functor of several variables isomorphic to one that is right exact and linear in each variable
has this property. -/
theorem IsRightExactMultilinear.of_iso {F G : (∀ i, C i) ⥤ P} (e : F ≅ G)
    (hF : IsRightExactMultilinear k F) : IsRightExactMultilinear k G := fun i x =>
  rexFunctors_of_iso k (Functor.isoWhiskerLeft (PrTensor.single x i) e) (hF i x)

/-- A functor `T` of several variables is *universal* if it is right exact and linear in each
variable, and every such functor to an essentially small linear category with finite colimits
factors through `T`, with all natural transformations, in essentially one way. -/
structure IsUniversalMultilinear (T : (∀ i, C i) ⥤ P) : Prop where
  isRightExactMultilinear : IsRightExactMultilinear k T
  exists_comp_iso (E : RexCat.{w, v, u} k) (F : (∀ i, C i) ⥤ E) :
    IsRightExactMultilinear k F → ∃ G : P ⥤ E, rexFunctors k P E G ∧ Nonempty (T ⋙ G ≅ F)
  bijective_whiskerLeft (E : RexCat.{w, v, u} k) (G G' : P ⥤ E) :
    rexFunctors k P E G → rexFunctors k P E G' →
      Function.Bijective fun θ : G ⟶ G' => Functor.whiskerLeft T θ

variable {k}

/-- Whiskering with isomorphic functors is bijective on the same transformations. -/
theorem bijective_whiskerLeft_of_iso {A B D : Type*} [Category A] [Category B] [Category D]
    {T T' : A ⥤ B} (e : T ≅ T') {G G' : B ⥤ D}
    (h : Function.Bijective fun θ : G ⟶ G' => Functor.whiskerLeft T θ) :
    Function.Bijective fun θ : G ⟶ G' => Functor.whiskerLeft T' θ := by
  have key : (fun θ : G ⟶ G' => Functor.whiskerLeft T' θ) =
      (Iso.homCongr (Functor.isoWhiskerRight e G) (Functor.isoWhiskerRight e G')) ∘
        fun θ : G ⟶ G' => Functor.whiskerLeft T θ := by
    funext θ
    ext x
    simp
  rw [key]
  exact (Equiv.bijective _).comp h

namespace IsUniversalMultilinear

variable {T : (∀ i, C i) ⥤ P} (hT : IsUniversalMultilinear k T)
include hT

/-- A functor of several variables isomorphic to a universal one is universal. -/
theorem of_iso {T' : (∀ i, C i) ⥤ P} (e : T ≅ T') : IsUniversalMultilinear k T' where
  isRightExactMultilinear := hT.isRightExactMultilinear.of_iso e
  exists_comp_iso E F hF := by
    obtain ⟨G, hG, ⟨i⟩⟩ := hT.exists_comp_iso E F hF
    exact ⟨G, hG, ⟨Functor.isoWhiskerRight e.symm G ≪≫ i⟩⟩
  bijective_whiskerLeft E G G' hG hG' :=
    bijective_whiskerLeft_of_iso e (hT.bijective_whiskerLeft E G G' hG hG')

end IsUniversalMultilinear

end ComparisonTheorems.TCPresentation

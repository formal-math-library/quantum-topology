import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Affine parts of simplicial sets equivalent to the affine points of a scheme

A part of a quasicategory equivalent to the nerve of a category is affine if the objects that map
to it have an initial object; the affine points of a scheme in an affine open have one.

## Main results

* `DerivedGeometry.isAffineSubprestack_of_isInitial`;
* `DerivedGeometry.exists_isInitial_of_isAffineOpen`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

/-- Let a nerve be equivalent to `Y`.  A part of `Y` closed under isomorphisms is affine if the
objects that map to it have an initial object. -/
theorem isAffineSubprestack_of_isInitial {C : Type (u + 1)} [Category.{u} C] {Y : SSet.{u + 1}}
    {t : nerve C ⟶ Y} (ht : InfinityCat.IsEquivalence t) {D : Set (Y _⦋0⦌)}
    (hD : ∀ a b, Y.VertexIso a b → a ∈ D → b ∈ D) {P : ObjectProperty C}
    (hP : ∀ x, P x ↔ t.app (op ⦋0⦌) (nerveEquiv.symm x) ∈ D) {o : P.FullSubcategory} (ho : IsInitial o) :
    IsAffineSubprestack D := by
  obtain ⟨F, -, hF⟩ := exists_isEquivalence_restrict_of_iff ht (P := nerveVertices P) (Q := D)
    (fun x => (hP (nerveEquiv x)).trans (iff_of_eq (congrArg (fun y => t.app (op ⦋0⦌) y ∈ D)
      (nerveEquiv.symm_apply_apply x)))) hD
  have : IsIso (nerveToFull P) :=
    ⟨fullToNerve P, nerveToFull_fullToNerve P, fullToNerve_nerveToFull P⟩
  exact ⟨_, ((isEquivalence_of_isIso (nerveToFull P)).comp hF).isStronglyInitial_app
    (isStronglyInitial_of_isHomInitial ((isHomInitial_nerve_iff_isInitial o).2 ⟨ho⟩))⟩

/-- The affine points of a scheme that land in an affine open have an initial object. -/
theorem exists_isInitial_of_isAffineOpen {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens} (hU : IsAffineOpen U)
    {P : ObjectProperty ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements}
    (hP : ∀ x, P x ↔ x.2.left ⁻¹ᵁ U = ⊤) : ∃ o : P.FullSubcategory, Nonempty (IsInitial o) := by
  obtain ⟨B, j, hj, hrange⟩ := Scheme.exists_algSpec_range_eq (S := X) hU
  have hr : ∀ x : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements,
      x.2.left ⁻¹ᵁ U = ⊤ ↔ Set.range x.2.left ⊆ (U : Set X.left) := fun x => by
    rw [Set.range_subset_iff, ← SetLike.coe_set_eq, TopologicalSpace.Opens.coe_top,
      Set.eq_univ_iff_forall]
    rfl
  let o : P.FullSubcategory :=
    ⟨((Scheme.schemePoints (CommRingCat.of k)).obj X).elementsMk B j, (hP _).2 ((hr _).2 hrange.le)⟩
  have h : ∀ a : P.FullSubcategory,
      ∃! g : B ⟶ a.obj.1, (algSpec (CommRingCat.of k)).map g.op ≫ j = a.obj.2 := fun a =>
    Scheme.existsUnique_algSpec_lift j a.obj.2 (((hr _).1 ((hP _).1 a.property)).trans hrange.ge)
  exact ⟨o, ⟨IsInitial.ofUniqueHom
    (fun a => ObjectProperty.homMk (CategoryOfElements.homMk o.obj a.obj (h a).choose
      (h a).choose_spec.1))
    fun a g => ObjectProperty.hom_ext _ (CategoryOfElements.ext _ _ _
      ((h a).choose_spec.2 g.hom.1 g.hom.2))⟩⟩

end DerivedGeometry

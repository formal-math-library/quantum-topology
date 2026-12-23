/-
Tests for the maps of classifying spaces that classify a graded extension.
-/
import Canon.Lemmas.FurtherTheorems.ExtensionMap.GroupExtension
import Canon.Lemmas.FurtherTheorems.ExtensionMap.SignTwist
import Canon.Lemmas.FurtherNotions.GradedExtension.IsClassifyingClass
import Canon.Lemmas.TensorCat.GradedExtension.Equivalence
import Canon.FurtherTheorems.ExtensionMap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the classifying maps of a graded extension

* A loop of the nerve of `G` goes to a component, a triangle to the tensor product of two components
  in the order in which the loops are composed, and a tetrahedron to the associator. The trivial
  loop goes to `C`. For the extension of `Vec((ℤ/2)³)` by the permutations of the three factors, a
  transposition goes to a bimodule category that is not `C`.
* Every extension is classified by exactly one class of maps, every class classifies an extension,
  and two extensions have the same class exactly when they are equivalent.
* The class of that extension by permutations is not the class of the extension in which the
  degrees are conjugated by a transposition.
* The map of the vector spaces graded by `ℤ/2` is not homotopic to that of their twist by the sign,
  which has the same components and tensor products and another associator.
-/

noncomputable section

namespace FurtherTheorems.ExtensionMapSanity

open AlgebraicTopology CategoryTheory MonoidalCategory Opposite Simplicial TensorCat

universe w

section Values

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type (w + 2)} [Group G]
  (E : GradedExtension C G)

/-- The image of the loop of the nerve labelled by `g`. -/
abbrev loopImage (g : G) : (brauerPicardClass k C).Simplex (Fin 2) :=
  (extensionMap E).app (op ⦋1⦌) (ComposableArrows.mk₁ (X₀ := SingleObj.star G)
    (X₁ := SingleObj.star G) g)

/-- The image of the triangle of the nerve with the loop `g` followed by the loop `h`. -/
abbrev triangleImage (g h : G) : (brauerPicardClass k C).Simplex (Fin 3) :=
  (extensionMap E).app (op ⦋2⦌) (ComposableArrows.mk₂ (X₀ := SingleObj.star G)
    (X₁ := SingleObj.star G) (X₂ := SingleObj.star G) g h)

/-- The image of the tetrahedron of the nerve with the loops `g`, `h` and `l` in turn. -/
abbrev tetrahedronImage (g h l : G) : (brauerPicardClass k C).Simplex (Fin 4) :=
  (extensionMap E).app (op ⦋3⦌) (ComposableArrows.mk₃ (X₀ := SingleObj.star G)
    (X₁ := SingleObj.star G) (X₂ := SingleObj.star G) (X₃ := SingleObj.star G) g h l)

/-- The category on the image of a loop. -/
abbrev loopCategory (g : G) : FinBimodCat k C C :=
  ((loopImage E g).edge 0 1 (Fin.zero_le 1)).1

/-- The objects on the image of a loop `g` are the homogeneous ones of degree `g⁻¹`. -/
theorem exists_loopCategory_iff (g : G) (x : E.total.carrier) :
    (∃ y : (loopCategory E g).carrier, (show (E.component g⁻¹).carrier from y).obj = x) ↔
      E.grading.component g⁻¹ x :=
  ⟨fun ⟨y, hy⟩ => hy ▸ (show (E.component g⁻¹).carrier from y).property, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- The trivial loop goes to `C`. -/
theorem loopCategory_one : (loopCategory E 1).IsEquivalent (FinBimodCat.regular C) := by
  obtain ⟨U, hU, -⟩ := (loopImage E 1).exists_unit 0
  exact ⟨U, hU⟩

/-- A triangle goes to the tensor product of the extension: the objects of degree `g⁻¹` on the left,
as the loop `g` comes first. -/
theorem triangleImage_obj (g h : G) (x : (E.component g⁻¹).carrier)
    (y : (E.component h⁻¹).carrier) :
    (show (E.component (h * g)⁻¹).carrier from
      (((triangleImage E g h).triangle (i := 0) (j := 1) (l := 2) (by decide)
        (by decide)).functor.functor.obj x).obj y).obj = x.obj ⊗ y.obj :=
  rfl

/-- A tetrahedron goes to the associator of the extension. -/
theorem tetrahedronImage_iso (g h l : G) (x : (E.component g⁻¹).carrier)
    (y : (E.component h⁻¹).carrier) (z : (E.component l⁻¹).carrier) :
    (((tetrahedronImage E g h l).tetrahedron (i := 0) (j := 1) (l := 2) (m := 3) (by decide)
      (by decide) (by decide)).iso x y z).hom.hom = (α_ x.obj y.obj z.obj).hom :=
  rfl

/-- **A twisted component**: for the extension of the graded vector spaces by permutations, the
image of a transposition is not `C`. -/
theorem not_isEquivalent_loopCategory :
    ¬ (loopCategory (signExtension.{2} ℂ) (ULift.up (Equiv.swap 0 1))).IsEquivalent
      (FinBimodCat.regular (gradedVect ℂ (Fin 3 → ℤˣ))) :=
  not_isEquivalent_component_signExtension ℂ

end Values

section Classification

variable {k : Type w} [Field k] [IsAlgClosed k] {C : FinTensorCat.{w, w, w + 1} k}
  {G : Type (w + 2)} [Group G] [Finite G]

/-- Every extension is classified by exactly one class. -/
theorem existsUnique_isClassifyingClass (hC : IsFusion k C.carrier) (E : GradedExtension C G) :
    ∃! c, IsClassifyingClass E c := by
  obtain ⟨e, he⟩ := FurtherNotions.GradedExtension.exists_equiv_isClassifyingClass (G := G) hC
  exact ⟨_, (he E _).1 rfl, fun c hc => ((he E c).2 hc).symm⟩

/-- Every class classifies an extension. -/
theorem exists_extension (hC : IsFusion k C.carrier)
    (c : PointedHomotopyClasses (nerveClassifyingSpace G) (brauerPicardSpace C)) :
    ∃ E : GradedExtension C G, IsClassifyingClass E c := by
  obtain ⟨e, he⟩ := FurtherNotions.GradedExtension.exists_equiv_isClassifyingClass (G := G) hC
  obtain ⟨E, hE⟩ := Quot.exists_rep (e.symm c)
  exact ⟨E, (he E c).1 (by rw [hE, e.apply_symm_apply])⟩

/-- An extension has the class of another one exactly when the two are equivalent. -/
theorem isClassifyingClass_iff_isEquivalent (hC : IsFusion k C.carrier) {E E' : GradedExtension C G}
    {c : PointedHomotopyClasses (nerveClassifyingSpace G) (brauerPicardSpace C)}
    (h : IsClassifyingClass E c) : IsClassifyingClass E' c ↔ E.IsEquivalent E' := by
  obtain ⟨e, he⟩ := FurtherNotions.GradedExtension.exists_equiv_isClassifyingClass (G := G) hC
  have hr : Equivalence (GradedExtension.IsEquivalent (C := C) (G := G)) :=
    ⟨fun E => ⟨𝟭 _, inferInstance, IsTensorFunctor.id k _, inferInstance, fun _ _ h => h,
      E.incl.rightUnitor, inferInstance⟩, fun h => h.symm, fun h h' => h.trans h'⟩
  rw [← he] at h ⊢
  rw [← h, e.apply_eq_iff_eq, eq_comm]
  exact ⟨fun h => hr.eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

/-- **The base point counts**: no class classifies both the extension by permutations and the one
with conjugated degrees, although their maps of classifying spaces are freely homotopic. -/
theorem not_isClassifyingClass_both (c : PointedHomotopyClasses
      (nerveClassifyingSpace (ULift.{2} (Equiv.Perm (Fin 3))))
      (brauerPicardSpace (gradedVect ℂ (Fin 3 → ℤˣ)))) :
    ¬ (IsClassifyingClass (signExtension ℂ) c ∧ IsClassifyingClass (signExtensionConj ℂ) c) :=
  fun h => not_isEquivalent_signExtensionConj ℂ
    ((isClassifyingClass_iff_isEquivalent VecG.isFusion h.1).1 h.2)

/-- No class classifies both the vector spaces graded by `ℤ/2` and their twist by the sign. -/
theorem not_isClassifyingClass_parityTwist (c : PointedHomotopyClasses
      (nerveClassifyingSpace (ULift.{2} (Multiplicative (ZMod 2))))
      (brauerPicardSpace (gradedVect ℂ PUnit))) :
    ¬ (IsClassifyingClass (parityExtension ℂ) c ∧ IsClassifyingClass (parityTwist ℂ) c) :=
  fun h => not_isEquivalent_parityTwist
    ((isClassifyingClass_iff_isEquivalent VecG.isFusion h.2).1 h.1)

/-- The map of nerves `φ` is homotopic to the based map `f` of classifying spaces by a homotopy that
moves the base point along an edge that carries `C`. -/
def IsHomotopicTo {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type (w + 2)}
    [Group G] (φ : nerve (SingleObj G) ⟶ brauerPicardSSet C)
    (f : nerveClassifyingSpace G ⟶ brauerPicardSpace C) : Prop :=
  let ψ : (nerveClassifyingSpace G).right ⟶ (brauerPicardSpace C).right := SSet.toTop.map φ
  ∃ (H : ψ.hom.Homotopy f.right.hom) (e : (brauerPicardSSet C) _⦋1⦌),
    (e.edge 0 1 (Fin.zero_le 1)).1.IsEquivalent (FinBimodCat.regular C) ∧
      ∀ t, H (t, (nerveClassifyingSpace G).pt) =
        SSet.simplexMap e (stdSimplexHomeomorphUnitInterval.symm t)

/-- **The associators count**: the maps built from the vector spaces graded by `ℤ/2` and from their
twist by the sign are not homotopic, although the two extensions have the same components and the
same tensor products. -/
theorem not_isHomotopicTo_extensionMap_parityTwist
    (f : nerveClassifyingSpace (ULift.{2} (Multiplicative (ZMod 2))) ⟶
      brauerPicardSpace (gradedVect ℂ PUnit)) :
    ¬ (IsHomotopicTo (extensionMap (parityExtension ℂ)) f ∧
      IsHomotopicTo (extensionMap (parityTwist ℂ)) f) :=
  fun ⟨⟨H, e, h⟩, H', e', h'⟩ => not_isClassifyingClass_parityTwist
    ((Quotient.functor PointedTopCat.homotopic).map f) ⟨⟨f, H, e, rfl, h⟩, f, H', e', rfl, h'⟩

end Classification

end FurtherTheorems.ExtensionMapSanity

end

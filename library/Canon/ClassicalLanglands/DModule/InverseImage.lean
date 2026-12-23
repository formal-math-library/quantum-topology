import Canon.ClassicalLanglands.DModule.ComponentShift
import Canon.ClassicalLanglands.DModule.Constants
import Canon.ClassicalLanglands.DModule.Transfer
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived

/-!
# Inverse image of D-modules

For a map `f : X ⟶ Y` of smooth schemes, the derived inverse image of a complex of left
`D_Y`-modules is `D_{X→Y} ⊗^L_{f⁻¹D_Y} f⁻¹M`, whose underlying complex of `O_X`-modules is the
derived pullback. The extraordinary inverse image `f^!` is its shift by `dim X − dim Y`, taken on
each part of `X` where both dimensions are constant.

## Main definitions

* `ClassicalLanglands.derivedInverseImage`: the functor `Lf^*`.
* `ClassicalLanglands.shriekPullback`: the functor `f^!`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The derived inverse image `D_{X→Y} ⊗^L_{f⁻¹D_Y} f⁻¹M` of complexes of left D-modules along
`f : X ⟶ Y`, with `D_X` acting through the transfer bimodule.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities (lecture notes, Math 732, Winter 2023), Definition 6.4;
Section 6.6 (before Proposition 6.60); Löh, Group Cohomology & Bounded Cohomology; Schnell,
Algebraic D-modules
Convention: defined for all schemes over a field; it is the O-module pullback with its connection when both are smooth in characteristic zero. -/
def derivedInverseImage (f : X ⟶ Y) :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  RelativeBimodule.derivedTensor (constantsHom Y) (transferBimodule f)

/-- The part of `X` of dimension `n` lying over the part of `Y` of dimension `m`. -/
def dimensionPairLocus (f : X ⟶ Y) (p : ℕ × ℕ) : X.left.Opens :=
  dimensionLocus X p.1 ⊓ f.left ⁻¹ᵁ dimensionLocus Y p.2

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
lemma pairwise_disjoint_dimensionPairLocus (f : X ⟶ Y) :
    Pairwise fun p q => dimensionPairLocus f p ⊓ dimensionPairLocus f q = ⊥ := fun p q h =>
  eq_bot_iff.2 fun x ⟨⟨hp, hp'⟩, hq, hq'⟩ => by
    rcases Decidable.not_and_iff_or_not.1 (fun e => h (Prod.ext e.1 e.2)) with h₁ | h₂
    · exact (pairwise_disjoint_dimensionLocus X h₁).le
        (show x ∈ dimensionLocus X p.1 ⊓ dimensionLocus X q.1 from ⟨hp, hq⟩)
    · exact ((pairwise_disjoint_dimensionLocus Y h₂).le
        (show f.left x ∈ dimensionLocus Y p.2 ⊓ dimensionLocus Y q.2 from ⟨hp', hq'⟩)).elim

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
lemma iSup_dimensionPairLocus (f : X ⟶ Y) [Smooth X.hom] [Smooth Y.hom] :
    ⨆ p, dimensionPairLocus f p = ⊤ :=
  eq_top_iff.2 fun x _ => by
    obtain ⟨n, hn⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus X).ge (trivial : x ∈ (⊤ : X.left.Opens)))
    obtain ⟨m, hm⟩ := Opens.mem_iSup.1
      ((iSup_dimensionLocus Y).ge (trivial : f.left x ∈ (⊤ : Y.left.Opens)))
    exact Opens.mem_iSup.2 ⟨(n, m), hn, hm⟩

/-- The extraordinary inverse image `f^! = Lf^*[dim X − dim Y]` along a map `f : X ⟶ Y` of smooth
schemes: the derived inverse image, shifted by the difference of the dimensions on each part of
`X` where both are constant.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities (lecture notes, Math 732, Winter 2023), Definition 6.4;
Section 6.6 (before Proposition 6.60); Löh, Group Cohomology & Bounded Cohomology; Schnell,
Algebraic D-modules
Convention: `X` is quasi-compact, so it has finitely many parts of constant dimension. -/
def shriekPullback (f : X ⟶ Y) [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  derivedInverseImage f ⋙
    componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus f)
      (iSup_dimensionPairLocus f) fun p => (p.1 : ℤ) - p.2

end ClassicalLanglands

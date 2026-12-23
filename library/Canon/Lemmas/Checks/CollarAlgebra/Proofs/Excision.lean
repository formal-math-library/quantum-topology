/-
Excision of functors on manifolds with structures, and the two-sided bar construction.
-/
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.Proofs.BarMorphism
import Canon.Lemmas.Checks.CollarAlgebra.Proofs.AssocAlgebra
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# Excision and the two-sided bar construction

A collar-gluing of a `B`-manifold `M` with the pieces `M₋` and `M₊` and the level set `M₀` gives an
algebra `(M₀; M₊, M₋)` over `AssocRL` in the `B`-manifolds.  A symmetric monoidal functor `F`
takes it to an algebra with two modules, and the inclusions in `M` to a morphism from the two-sided
bar construction `F(M₋) ⊗_{F(M₀)} F(M₊)` to `F(M)`.  Excision says that this is an equivalence.

## Main definition and results

* `Checks.CollarAlgebra.IsExcisionMorphism`: this morphism.
* `Checks.CollarAlgebra.isExcisive_iff_isExcisionMorphism`: excision.
* `Checks.CollarAlgebra.isExcisive_iff_forall_isInvertibleEdge`: excision if all relative tensor
  products exist.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet InfinityCat
  Set BManifold
open ComparisonTheorems.IntervalAlgebra (IsAlgebraOf assocRL)
open ComparisonTheorems.IntervalModules (IsBarMorphism exists_isBarConstruction exists_isBarMorphism
  isColimitCocone_iff_isBarMorphism valueDiagram)

noncomputable section

namespace Checks.CollarAlgebra

attribute [local instance] isSymmetricMonoidal_mfldTensor

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  [IsManifoldProperty P] {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌}
  {f : C(Points M, ℝ)} {V : SSet.{1}} {q : V ⟶ NFin.{1}} {F : mfldTensor B P ⟶ V}

variable (M f) in
/-- Let `f` be a collar-gluing of `M` with the pieces `M₋` and `M₊` and the level set `M₀`.  The
morphism `u` from `X` to `F(M)` is *the canonical morphism* `F(M₋) ⊗_{F(M₀)} F(M₊) ⟶ F(M)`:

* `S` is the algebra `(M₀; M₊, M₋)` over `AssocRL` in the `B`-manifolds.  On `[-1, 1]` it gives the
  algebra `T` of the collar-gluing, whose values are preimages under `f`, with their inclusions `d`
  in `M`;
* `u` is the morphism that the values `c` of `F` on the inclusions give on the two-sided bar
  construction of the algebra with two modules `S ≫ F`. -/
def IsExcisionMorphism (hF : F ≫ q = mfldTensor.proj B P)
    {X : (underlying q : SSet.{1}) _⦋0⦌} (u : Edge X ((underlyingMap F hF).app _ M)) : Prop :=
  ∃ S T d c, IsAlgebraOf (Icc (-1) 1) (mfldTensor.proj B P) S T ∧ IsCollarAlgebra M f T d ∧
    c ≫ (underlying q).ι =
      (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫ F ∧
    IsBarMorphism q (S ≫ F) c u

variable [IsSymmetricMonoidal q] (hF : IsSymMonFunctor (mfldTensor.proj B P) q F)

include hF

section

variable (hf : IsCollarGluing M f) {S : assocRL.{1}.1 ⟶ mfldTensor B P}
  {T : (FactorizationHomology.IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ mfldTensor B P}
  {d : nerve (FactorizationHomology.IntervalOp.Disc.{0} (Icc (-1 : ℝ) 1)) ⟶
    altSliceOver (SSet.yonedaEquiv.symm M)}
  (hS : IsAlgebraOf (Icc (-1) 1) (mfldTensor.proj B P) S T) (hd : IsCollarAlgebra M f T d)

include hf hS hd

/-- A symmetric monoidal functor takes the algebra of a collar-gluing to an algebra with two
modules. -/
theorem isAlgebraOf_comp : IsAlgebraOf (Icc (-1) 1) q (S ≫ F) (T ≫ F) := by
  have : InnerFibration q := (inferInstance : IsSymmetricMonoidal q).isCoCartesianFibration.1
  have h := isAlgebra_collarAlgebra_comp hF hd (isInvertibleEdge_map_inclEdge hf hd)
  refine ⟨⟨by rw [Category.assoc, hF.1, hS.1.1], fun e he => ⟨?_, hF.2 _ (hS.1.2 e he).2⟩⟩, h.2.1,
    h.2.2, CatTransfer.areNaturallyEquivalentOver_comp_right F hF.1 hS.2.2.2⟩
  exact (congrArg NFin.IsInertEdge (ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 (op ⦋1⦌))
    _)).mpr (hS.1.2 e he).1

/-- The values of a symmetric monoidal functor on the inclusions of the preimages are a cocone under
the values on the preimages.  It is a colimit cocone exactly when the functor takes the algebra of
the collar-gluing to a relative tensor product. -/
theorem exists_cocone : ∃ c, c ≫ (underlying q).ι =
      (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫ F ∧
    ι₀ ≫ c = valueDiagram (isAlgebraOf_comp hF hf hS hd).2.1 ∧
    ι₁ ≫ c = SSet.const ((underlyingMap F hF.1).app _ M) ∧
    ((∃ E : (FactorizationHomology.IntervalOp.{0} Set.univ).1 ⟶ V,
        FactorizationHomology.IsRelativeTensorProduct q E (T ≫ F)
          ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫ F)) ↔
      IsColimitCocone c ((underlyingMap F hF.1).app _ M)) := by
  let G := underlyingMap F hF.1
  have h : ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ G) ≫ (underlying q).ι =
      (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫ F := by
    simp only [G, Category.assoc, underlyingMap_ι]
  have h₀ : ι₀ ≫ ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ G) ≫ (underlying q).ι =
      nerveMap (FactorizationHomology.IntervalOp.Disc.single (Icc (-1 : ℝ) 1)) ≫ T ≫ F := by
    rw [h, ι₀_comp_assoc, reassoc_of% (altSliceOver.ι₀_cocone M)]
    exact congrArg (· ≫ F) (isPreimages_of_isCollarAlgebra hd).comp_forget
  have h₁ : ι₁ ≫ (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ G = SSet.const (G.app _ M) := by
    rw [ι₁_comp_assoc, reassoc_of% (altSliceOver.ι₁_cocone M), SSet.const_comp, SSet.comp_const]
  refine ⟨_, h, (cancel_mono (underlying q).ι).1 ((Category.assoc _ _ _).trans
    (h₀.trans (Subcomplex.lift_ι _ _).symm)), h₁, ⟨fun ⟨E, hE⟩ => ?_, fun hc => ?_⟩⟩
  · exact (FurtherNotions.GluedExcision.isRelativeTensorProduct_iff hE.1 h₀ h₁).1 (h ▸ hE)
  · obtain ⟨-, j, X₀, φ, ψ, -⟩ := id hf
    exact ⟨_, h ▸ (FurtherNotions.GluedExcision.isRelativeTensorProduct_iff
      (isModulePair_collarAlgebra_comp hF hd (isInvertibleEdge_map_inclEdge hf hd) ψ) h₀ h₁).2 hc⟩

end

/-- **⊗-excision, as Ayala, Francis and Tanaka define it.**  For every collar-gluing of a
`B`-manifold `M` the canonical morphism `F(M₋) ⊗_{F(M₀)} F(M₊) ⟶ F(M)` from the two-sided bar
construction is an equivalence.  No colimits are asked of `V`, so that the existence of the relative
tensor product is a part of the condition. -/
theorem isExcisive_iff_isExcisionMorphism : IsExcisive B q F ↔
    ∀ (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) (f : C(Points M, ℝ)),
      IsCollarGluing M f → (∃ X, ∃ u : Edge X _, IsExcisionMorphism M f hF.1 u) ∧
        ∀ X (u : Edge X _), IsExcisionMorphism M f hF.1 u → IsInvertibleEdge u := by
  refine ⟨fun h M f hf => ?_, fun h => isExcisive_iff_exists.2 ⟨hF, fun M f hf => ?_⟩⟩
  · obtain ⟨S, hS, -⟩ := exists_isAlgebraOf_of_isCollarGluing hf
    obtain ⟨T, d, hd⟩ := exists_isCollarAlgebra M f hf
    obtain ⟨c, hc, h₀, h₁, h₂⟩ := exists_cocone hF hf (hS T d hd) hd
    obtain ⟨⟨X, u, hu⟩, -⟩ := (isColimitCocone_iff_isBarMorphism
      (isAlgebraOf_comp hF hf (hS T d hd) hd) h₀ h₁).1 (h₂.1 (h.2 M f hf T d hd))
    refine ⟨⟨X, u, S, T, d, c, hS T d hd, hd, hc, hu⟩, ?_⟩
    rintro X u ⟨S, T, d, c, hS, hd, hc, hu⟩
    obtain ⟨c', hc', h₀, h₁, h₂⟩ := exists_cocone hF hf hS hd
    obtain rfl : c = c' := (cancel_mono (underlying q).ι).1 (hc.trans hc'.symm)
    exact (hu.isInvertibleEdge_iff (isAlgebraOf_comp hF hf hS hd) h₀ h₁).2
      (h₂.1 (h.2 M f hf T d hd))
  · obtain ⟨⟨X, u, S, T, d, c, hS, hd, hc, hu⟩, H⟩ := h M f hf
    obtain ⟨c', hc', h₀, h₁, h₂⟩ := exists_cocone hF hf hS hd
    obtain rfl : c = c' := (cancel_mono (underlying q).ι).1 (hc.trans hc'.symm)
    exact ⟨T, d, hd, h₂.2 ((hu.isInvertibleEdge_iff (isAlgebraOf_comp hF hf hS hd) h₀ h₁).1
      (H X u ⟨S, T, d, c, hS, hd, hc, hu⟩))⟩

/-- **Excision when relative tensor products exist**, as they do if all colimits exist in `V`. -/
theorem isExcisive_iff_forall_isInvertibleEdge
    (hV : HasColimitsOfShape (nerve (AsSmall.{1} SimplexCategoryᵒᵖ)) (underlying q)) :
    IsExcisive B q F ↔
      ∀ (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) (f : C(Points M, ℝ)),
        IsCollarGluing M f → ∀ X (u : Edge X _), IsExcisionMorphism M f hF.1 u →
          IsInvertibleEdge u := by
  refine (isExcisive_iff_isExcisionMorphism hF).trans (forall₃_congr fun M f hf =>
    and_iff_right ?_)
  obtain ⟨S, hS, -⟩ := exists_isAlgebraOf_of_isCollarGluing hf
  obtain ⟨T, d, hd⟩ := exists_isCollarAlgebra M f hf
  obtain ⟨c, hc, h₀, h₁, -⟩ := exists_cocone hF hf (hS T d hd) hd
  have hE := isAlgebraOf_comp hF hf (hS T d hd) hd
  obtain ⟨R, hR⟩ := exists_isBarConstruction ‹_› hE.1
  obtain ⟨b, X, hb⟩ := hV R
  obtain ⟨u, hu⟩ := exists_isBarMorphism hE h₀ h₁ ⟨R, hR, b, hb⟩
  exact ⟨X, u, S, T, d, c, hS T d hd, hd, hc, hu⟩

end Checks.CollarAlgebra

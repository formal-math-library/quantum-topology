import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectFibreProduct
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Pushforward
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.DetectionGenerates
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleAction
import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RelativeTensor.CompactDualisable
import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback

/-!
# Exterior products of sheaves are universal among all cocomplete infinity-categories

For maps `f : X ⟶ Y` and `g : X' ⟶ Y` let `U` be the path replacement of `g`, and let `Y`, `X`,
`U` and the fibre product be perfect.  If tensor products of modules preserve small colimits, the
square of pullbacks satisfies base change and exterior products of detecting families of dualisable
sheaves detect zero sheaves, every exterior product is balanced and universal among the balanced
functors into infinity-categories with small colimits (Ben-Zvi, Francis and Nadler, Theorem 4.7).

## Main results

* `DerivedGeometry.Prestack.isEquivalence_balancedRestriction_of_baseChange`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  {X X' Y : Prestack k} (f : X ⟶ Y) (g : X' ⟶ Y)

/-- **An exterior product of sheaves on a fibre product is universal among balanced functors.** -/
theorem isEquivalence_balancedRestriction_of_isExteriorProduct_qc (hY : IsPerfectQC Y)
    (hX : IsPerfectQC X) (hU : IsPerfectQC (pathReplacement g))
    (hT : IsPerfectQC (fibreProduct f g))
    (hYp : (qcMonoidal hq Y).IsPresentablySymmetricMonoidal.{u})
    (hUp : (qcMonoidal hq (pathReplacement g)).IsPresentablySymmetricMonoidal.{u})
    (hTp : (qcMonoidal hq (fibreProduct f g)).IsPresentablySymmetricMonoidal.{u})
    (hXs : IsStableCategory (underlyingSSet (qcMonoidal hq X)))
    (hTs : IsStableCategory (underlyingSSet (qcMonoidal hq (fibreProduct f g))))
    (hbc : SSet.PreservesSmallColimits.{u} (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))).hom)
    (hcc : SSet.PreservesSmallColimits.{u} (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))).hom)
    {G : underlyingQCat (qcMonoidal hq (pathReplacement g)) ⟶ underlyingQCat (qcMonoidal hq Y)}
    (adj : Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g))) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom)
    {P : functorBar (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1})}
    (hP : InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
      (associativeMonoidal (qcProj (pathReplacement g)))
      (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
      (qcMonoidalPullback (pathReplacement.proj g))
      (qcMonoidalPullback (fibreProduct.fst f g))
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
      (associativeMonoidal (qcProj Y)) P)
    (hgen : GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      {s | ∃ (v : (functorBar (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g))) _⦋0⦌)
        (e : Edge (P.app _ v) s), IsInvertibleEdge e})
    {g'} (adjg : entryColours (D := qcMonoidal hq (pathReplacement g))
      (qcMonoidalPullback_proj (pathReplacement.proj g)) ⊣ g')
    {p'} (adjp : colourMap (C := qcMonoidal hq X) (D := qcMonoidal hq (fibreProduct f g))
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g)) ⊣ p')
    (he : entryColours (D := qcMonoidal hq X) (qcMonoidalPullback_proj f) ⋙
        colourMap (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g)) =
      entryColours (D := qcMonoidal hq (pathReplacement g))
          (qcMonoidalPullback_proj (pathReplacement.proj g)) ⋙
        colourMap (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g)))
    [∀ Z, IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp (eqToHom he) Z)]
    [∀ Z W, IsIso (adjp.projectionMap Z W)] :
    ∃ hbal : IsBalancedCocontinuous.{u} (associativeMonoidal (qcProj Y))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj g))) P,
      ∀ (E : SSet.{u + 1}) [SSet.Quasicategory E],
        (∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) → HasColimitsOfShape K E) →
          InfinityCat.IsEquivalence (balancedRestriction hbal E) :=
  InfinityCat.IsExteriorProduct.isEquivalence_balancedRestriction_of_compact_dualisable
    (𝒜 := qcMonoidal hq Y) (B := qcMonoidal hq X) (C := qcMonoidal hq (pathReplacement g))
    (E := qcMonoidal hq (fibreProduct f g)) hP
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (Limits.pullback.lift_fst _ _ _)
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))
    (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g))
    hYp hY.compact.1 (fun x hx => (hY.compact.2 x).1 hx) hX.compact.1 hXs
    (fun x hx => (hX.compact.2 x).1 hx)
    hUp hU.compact.1 (fun x hx => (hU.compact.2 x).1 hx) hTp hT.compact.1 hTs
    (fun x hx => (hT.compact.2 x).2 hx)
    hbc hcc adj hG hgen adjg adjp he

/-- **Base change and detection give the theorem on fibre products.**  When tensor products of
modules preserve small colimits, the square of pullbacks has invertible exchange maps and exterior
products of detecting families of dualisable sheaves detect zero objects, every exterior product
on a perfect fibre product is balanced and universal. -/
theorem isEquivalence_balancedRestriction_of_baseChange
    (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
      (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
        IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
          (familyFibreProj (simplicialModuleFamilyProj k) A))
    (hY : IsPerfectQC Y) (hX : IsPerfectQC X) (hU : IsPerfectQC (pathReplacement g))
    (hT : IsPerfectQC (fibreProduct f g))
    (hexch : ∀ {g'} (adjg : entryColours (D := qcMonoidal hq (pathReplacement g))
        (qcMonoidalPullback_proj (pathReplacement.proj g)) ⊣ g')
      {p'} (adjp : colourMap (C := qcMonoidal hq X) (D := qcMonoidal hq (fibreProduct f g))
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g)) ⊣ p')
      (h : entryColours (D := qcMonoidal hq X) (qcMonoidalPullback_proj f) ⋙
          colourMap (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g)) =
        entryColours (D := qcMonoidal hq (pathReplacement g))
            (qcMonoidalPullback_proj (pathReplacement.proj g)) ⋙
          colourMap (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.toPathReplacement f g))) Z,
      IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp (eqToHom h) Z))
    (hdet : ∀ {ι κ : Type u}
      (m : ι → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X)))
      (n : κ → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (pathReplacement g)))),
      (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) → (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
      (∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z) →
      (∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z) →
      ∀ Z, (∀ i j, Subsingleton
        ((colourMap (C := qcMonoidal hq X) (D := qcMonoidal hq (fibreProduct f g))
            (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))).obj (m i) ⊗
          (colourMap (C := qcMonoidal hq (pathReplacement g))
            (D := qcMonoidal hq (fibreProduct f g))
            (isSymmetricMonoidalFunctor_qcPullback hq
              (fibreProduct.toPathReplacement f g))).obj (n j) ⟶ Z)) →
          Limits.IsZero Z)
    {P : functorBar (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1})}
    (hP : InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
      (associativeMonoidal (qcProj (pathReplacement g)))
      (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
      (qcMonoidalPullback (pathReplacement.proj g))
      (qcMonoidalPullback (fibreProduct.fst f g))
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
      (associativeMonoidal (qcProj Y)) P) :
    ∃ hbal : IsBalancedCocontinuous.{u} (associativeMonoidal (qcProj Y))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj g))) P,
      ∀ (E : SSet.{u + 1}) [SSet.Quasicategory E],
        (∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) → HasColimitsOfShape K E) →
          InfinityCat.IsEquivalence (balancedRestriction hbal E) := by
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have := (qcMonoidal hq Y).isSymmetricMonoidal
  have hTC := preservesColimitsInEachVariable_qc hq hmod
  obtain ⟨ι, m, hm, hmdet⟩ := qc_exists_dualisable_detecting hq hTC hX.compact
  obtain ⟨κ, n, hn, hndet⟩ := qc_exists_dualisable_detecting hq hTC hU.compact
  let p₁ := fibreProduct.fst f g
  let p₂ := fibreProduct.toPathReplacement f g
  have hsq : qcMonoidalPullback f ≫ qcMonoidalPullback p₁ =
      qcMonoidalPullback (pathReplacement.proj g) ≫ qcMonoidalPullback p₂ := by
    rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, fibreProduct.toPathReplacement_proj]
  have he : entryColours (D := qcMonoidal hq X) (qcMonoidalPullback_proj f) ⋙
        colourMap (isSymmetricMonoidalFunctor_qcPullback hq p₁) =
      entryColours (D := qcMonoidal hq (pathReplacement g))
          (qcMonoidalPullback_proj (pathReplacement.proj g)) ⋙
        colourMap (isSymmetricMonoidalFunctor_qcPullback hq p₂) := by
    have h₀ : (qcMonoidalPullback f ≫ qcMonoidalPullback p₁) ≫
        associativeMonoidal (qcProj (fibreProduct f g)) = associativeMonoidal (qcProj Y) := by
      rw [Category.assoc, qcMonoidalPullback_proj, qcMonoidalPullback_proj]
    exact (entryColours_comp_colourFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq p₁) (qcMonoidalPullback_proj p₁)
      (Limits.pullback.lift_fst _ _ _) _ h₀ rfl).trans
        (entryColours_comp_colourFunctor
          (isSymmetricMonoidalFunctor_qcPullback hq p₂) (qcMonoidalPullback_proj p₂)
          (Limits.pullback.lift_fst _ _ _) _ h₀ hsq.symm).symm
  obtain ⟨G, adj, hG, -⟩ := exists_qcPushforward hq hmod (pathReplacement.proj g) hU hY
  obtain ⟨G', adj', -, hpf⟩ := exists_qcPushforward hq hmod p₁ hT hX
  have := isLeftAdjoint_colourFunctor (isSymmetricMonoidalFunctor_qcPullback hq p₁) adj'
  have : (entryColours (D := qcMonoidal hq (pathReplacement g))
      (qcMonoidalPullback_proj (pathReplacement.proj g))).IsLeftAdjoint := by
    have := isLeftAdjoint_colourFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)) adj
    have : (assocColours (qcMonoidal hq Y)).IsEquivalence :=
      functorBar.isEquivalence_assocColours _
    exact (congrArg CategoryTheory.Functor.IsLeftAdjoint
      (assocColours_comp_colourFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g))
        (qcMonoidalPullback_proj _) (Limits.pullback.lift_fst _ _ _))).mp
      (inferInstanceAs (assocColours (qcMonoidal hq Y) ⋙ colourMap
        (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g))).IsLeftAdjoint)
  let adjg := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (entryColours (D := qcMonoidal hq (pathReplacement g))
      (qcMonoidalPullback_proj (pathReplacement.proj g)))
  let adjp := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (colourMap (C := qcMonoidal hq X) (D := qcMonoidal hq (fibreProduct f g))
      (isSymmetricMonoidalFunctor_qcPullback hq p₁))
  have hex : ∀ Z, IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp (eqToHom he) Z) :=
    hexch adjg adjp he
  have hproj : ∀ Z W, IsIso (adjp.projectionMap Z W) := fun Z W =>
    isIso_projectionMap (isSymmetricMonoidalFunctor_qcPullback hq p₁) adj' hpf adjp Z W
  exact isEquivalence_balancedRestriction_of_isExteriorProduct_qc hq f g hY hX hU hT
    (isPresentablySymmetricMonoidal_qc hq hmod hY.compact.1)
    (isPresentablySymmetricMonoidal_qc hq hmod hU.compact.1)
    (isPresentablySymmetricMonoidal_qc hq hmod hT.compact.1)
    (qc_stable_cocomplete hq X).1 (qc_stable_cocomplete hq (fibreProduct f g)).1
    (preservesSmallColimits_qcPullback_of_commRing p₁)
    (preservesSmallColimits_qcPullback_of_commRing p₂) adj hG hP
    (InfinityCat.IsExteriorProduct.generatesUnderColimits_values_of_detection
      (B := qcMonoidal hq X) (C := qcMonoidal hq (pathReplacement g))
      (E := qcMonoidal hq (fibreProduct f g))
      (isDeltaMonoidal_associativeMonoidal (qcProj Y)) hP
      (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
      (isSymmetricMonoidalFunctor_qcPullback hq p₁) (isSymmetricMonoidalFunctor_qcPullback hq p₂)
      hT.compact.1 (qc_stable_cocomplete hq (fibreProduct f g)).1
      (fun x hx => (hT.compact.2 x).2 hx) m n hm hn
      (fun Z hZ => hdet m n hm hn hmdet hndet Z hZ)) adjg adjp he

end DerivedGeometry.Prestack

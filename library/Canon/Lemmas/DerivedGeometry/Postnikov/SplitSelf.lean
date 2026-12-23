import Canon.Lemmas.DerivedGeometry.BaseChange.ResolvedPushout
import Canon.Lemmas.DerivedGeometry.Postnikov.LevelUnits
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitLevels
import Canon.Lemmas.InfinityCat.LocalAlongTransformation

/-!
# The square of a split extension as a member of a family

For a module `N` over an algebra `T` the square of `T ⊕ N[m]` maps, bijectively on homology at
every level, to the member at the initial object of the family of squares over the semifree
algebras under a resolution of `T`.  Locality along cones moves along such maps.

## Main results

* `DerivedGeometry.ExtendedModule.bijective_oneTmul`: extension along a bijection.
* `DerivedGeometry.exists_splitFamily_comparison`: the map.
* `DerivedGeometry.isLocalAlong_resolvedDiagram_iff`: the invariance.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry

/-- Extension of a module along a bijection changes nothing. -/
theorem ExtendedModule.bijective_oneTmul {k T A : Type u} [CommRing k] [CommRing T] [Algebra k T]
    [CommRing A] [Algebra k A] {φ : T →ₐ[k] A} (hφ : Function.Bijective φ) (N : Type u)
    [AddCommGroup N] [Module T N] : Function.Bijective (ExtendedModule.oneTmul φ N) := by
  let _ := φ.toRingHom.toAlgebra
  let e : T ≃ₗ[T] A := LinearEquiv.ofBijective (Algebra.linearMap T A) hφ
  have h : ⇑(ExtendedModule.oneTmul φ N) =
      ⇑((TensorProduct.lid T N).symm.trans (LinearEquiv.rTensor N e)) := funext fun n => by
    show (1 : A) ⊗ₜ[T] n = e 1 ⊗ₜ[T] n
    exact congrArg (· ⊗ₜ[T] n) (map_one (algebraMap T A)).symm
  rw [h]
  exact LinearEquiv.bijective _

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The square of a split extension is a member of a family**, up to maps bijective on
homology. -/
theorem exists_splitFamily_comparison (T : Type u) [CommRing T] [Algebra k T] (N : Type u)
    [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
    [IsScalarTower k T N] (m : ℕ) :
    ∃ (S₀ : StrictSemifree k) (e : S₀.obj.zeroHomology ≃ₐ[k] T)
      (α : coneFunctor (splitSquareZero k T N (m : ℤ)).squareCone ⟶
        (splitFamily e N m).obj (Under.mk (𝟙 S₀))), ∀ l, IsHomologyBijective (α.app l) := by
  let A₀ := CommAlgCat.of k T
  let S₀ : StrictSemifree k := ⟨(resolvedObj k A₀).1, (resolvedObj k A₀).2⟩
  let e : S₀.obj.zeroHomology ≃ₐ[k] T :=
    AlgEquiv.ofBijective (resolvedZeroProj A₀) (bijective_resolvedZeroProj A₀)
  let c : Under S₀ := Under.mk (𝟙 S₀)
  have hφ : Function.Bijective (underZeroMap e c) :=
    (show Function.Bijective (zeroHomologyMap (𝟙 S₀.obj)) by
      rw [zeroHomologyMap_id]; exact Function.bijective_id).comp e.symm.bijective
  exact ⟨S₀, e, splitConeNat (underZeroMap e c)
      (ExtendedModule.oneTmul (underZeroMap e c) N).toAddMonoidHom
      (fun t n => (ExtendedModule.oneTmul (underZeroMap e c) N).map_smulₛₗ t n) m,
    isHomologyBijective_splitConeNat _ _ _ hφ (ExtendedModule.bijective_oneTmul hφ N) _⟩

/-- **Locality along resolved cones is invariant under maps bijective on homology.** -/
theorem isLocalAlong_resolvedDiagram_iff {J : Type} [SmallCategory J]
    {X Y : WithInitial J ⥤ CommDGAlgCat.{u} k} (α : X ⟶ Y)
    (hX : ∀ l, ∀ i < 0, (X.obj l).obj.deg i = ⊥) (hY : ∀ l, ∀ i < 0, (Y.obj l).obj.deg i = ⊥)
    (hα : ∀ l, IsHomologyBijective (α.app l))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : SSet.leftFibrations W.hom) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram X) ⟶
          Over.mk (resolvedDiagram X)) W ↔
      SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram Y) ⟶
          Over.mk (resolvedDiagram Y)) W := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  let A := AsSmall.down.{0, 0, u + 1} (C := WithInitial J)
  let η : A ⋙ X ⋙ resolveFunctor ⟶ A ⋙ Y ⋙ resolveFunctor :=
    Functor.whiskerLeft A (Functor.whiskerRight α resolveFunctor)
  have h := CoherentNerve.areNaturallyEquivalent_nerveFunctor η fun l =>
    exists_invertibleEdge_homOfMap (isHomologyBijective_resolutionMap (hX _) (hY _) (hα _))
  obtain ⟨H, H₀, H₁, hH⟩ := h.comp_right (toAnimated k)
  have e₀ : CoherentNerve.nerveFunctor (A ⋙ X ⋙ resolveFunctor) ≫ toAnimated k =
      resolvedDiagram X := rfl
  have e₁ : CoherentNerve.nerveFunctor (A ⋙ Y ⋙ resolveFunctor) ≫ toAnimated k =
      resolvedDiagram Y := rfl
  exact (show ∀ a b, SSet.ι₀ ≫ H = a → SSet.ι₁ ≫ H = b →
      (SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
          Over.mk (nerveMap (shapeIncl.{u} J) ≫ a) ⟶ Over.mk a) W ↔
        SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
          Over.mk (nerveMap (shapeIncl.{u} J) ≫ b) ⟶ Over.mk b) W) from
    fun a b ha hb => by
      subst ha hb
      exact SSet.isLocalAlong_iff_of_isInvertibleTransformation hW _ H hH)
    _ _ (H₀.trans e₀) (H₁.trans e₁)

end DerivedGeometry

end

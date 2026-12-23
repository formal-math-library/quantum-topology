import Canon.Bridge.Proofs.InfinityCat.Rigid.DiagramMonoidal
import Canon.InfinityCat.Rigid
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Proofs.TensorInvariance
import Canon.Lemmas.InfinityCat.TensorExchange
import Canon.Lemmas.InfinityCat.TwoTriangles

/-!
# Tensor squares from diagrams on two triangles

A diagram on pointed finite sets times two triangles with a common side, constant along the long
sides and equal to `A` at the end, gives maps `A ⟶ B ⟵ A` and `B ⟶ A` with composites the
identity.  If the value at the middle is Segal, presentable and stable, and the two first sides
followed by its binary functor form a stable tensor product, this is a multiplication of `A`.

See more: Lurie, *Higher algebra*, Proposition 3.2.4.7.

## Main results

* `InfinityCat.DiagramFibrations.exists_isMultiplication`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite Limits
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable (F : SSet.uliftFunctor.{u + 1, u}.obj (NFin.{u} ⊗ twoTriangles) ⟶ CatInfty.{u})

/-- The values of a diagram are infinity-categories. -/
theorem quasicategory_slotValue (k : twoTriangles.{u} _⦋0⦌) (n : ℕ) :
    (slotValue F k n).Quasicategory :=
  (CatInfty.obj _).property

attribute [local instance] quasicategory_slotValue

namespace DiagramFibrations

variable {F}

open SymmetricMonoidalInfinityCategory twoTriangles in
/-- **A diagram on two triangles gives a tensor square with a multiplication.** -/
theorem exists_isMultiplication {A : SymmetricMonoidalInfinityCategory.{u}}
    (hA : A.IsPresentablyStableSymmetricMonoidal.{w}) (D : DiagramFibrations F)
    {e : A.total ⟶ D.total (corner 0 2)}
    (he : IsEquivalenceOver A.proj (D.proj (corner 0 2)) e)
    (hlong : ∀ k s, IsEquivalence
      (CatInfty.functor ((liftedEdge (productSliceEdge s (long k))).map F)).hom)
    (hseg : ∀ n, IsEquivalence (Pi.lift fun i => slotFunctor F (corner 0 1) (NFin.rho n i)))
    {Λ : slotValue F (corner 0 1) 1 ⊗ slotValue F (corner 0 1) 1 ⟶ slotValue F (corner 0 1) 1}
    (hV : IsPresentable.{w} (slotValue F (corner 0 1) 1))
    (hVs : SSet.IsStableCategory (slotValue F (corner 0 1) 1))
    (hΛc : PreservesColimitsInEachVariable.{w} Λ)
    (hΛ : AreNaturallyEquivalent
      (lift (slotFunctor F (corner 0 1) (NFin.rho 2 0))
        (slotFunctor F (corner 0 1) (NFin.rho 2 1)) ≫ Λ)
      (slotFunctor F (corner 0 1) (NFin.fold 2)))
    (hext : IsStableTensorProduct.{w}
      (((CatInfty.functor ((liftedEdge (productSliceEdge (NFin.pt.{u} 1) (leg 0))).map F)).hom ⊗ₘ
        (CatInfty.functor ((liftedEdge (productSliceEdge (NFin.pt.{u} 1) (leg 1))).map F)).hom) ≫
          Λ))
    (hback : SSet.PreservesSmallColimits.{w}
      (CatInfty.functor ((liftedEdge (productSliceEdge (NFin.pt.{u} 1) base)).map F)).hom) :
    ∃ (B : SymmetricMonoidalInfinityCategory.{u}) (i : Fin 2 → (A.total ⟶ B.total))
      (m : B.total ⟶ A.total), A.IsMultiplication.{w} i m := by
  have hAp := A.isSymmetricMonoidal.isCoCartesianFibration
  obtain ⟨-, -, g, hg, hgc, heg, hge⟩ :=
    CatTransfer.exists_inverse_preserving hAp (D.isCoCartesianFibration _) he
  have hge' : IsEquivalenceOver (D.proj (corner 0 2)) A.proj g :=
    ⟨hg, e, he.1, CatTransfer.areNaturallyEquivalentOver_symm (D.isCoCartesianFibration _) hge,
      CatTransfer.areNaturallyEquivalentOver_symm hAp heg⟩
  choose j hj hjs hjc hjm using fun k : Fin 2 =>
    D.exists_section_of_compStruct (twoTriangles.comp k) (hlong k) he hg
      (CatTransfer.areNaturallyEquivalentOver_symm hAp heg)
  let B := D.monoidalCategory (corner 0 1) hseg
  let ε := D.value (NFin.pt 1) (corner 0 1)
  have hε : IsEquivalence ε := D.isEquivalence_value _ _
  have hm : IsSymMonFunctor B.proj A.proj (D.map base ≫ g) :=
    ⟨by rw [Category.assoc, hg, D.map_proj],
      fun x hx => hgc _ (D.map_preserves base x hx)⟩
  refine ⟨B, fun k => j k ≫ D.map (leg k), D.map base ≫ g,
    ⟨D.isPresentablyStableSymmetricMonoidal hseg hΛ hV hVs hΛc, hjs, ?_⟩, hm, ?_, hjm⟩
  · obtain ⟨T, hT⟩ := Operators.exists_tensorProduct B
    refine ⟨T, hT, ?_⟩
    have := hAp.1
    have : ∀ c, InnerFibration (D.proj c) := fun c => (D.isCoCartesianFibration c).1
    have hqA : Quasicategory (underlying A.proj : SSet.{u}) := quasicategory_fibre _ _
    have : ∀ c, Quasicategory (underlying (D.proj c) : SSet.{u}) := fun c => quasicategory_fibre _ _
    -- an inclusion is an equivalence followed by a first side
    have hincl : ∀ k, ∃ φ : (underlying A.proj : SSet.{u}) ⟶ slotValue F (corner k 0) 1,
        IsEquivalence φ ∧ AreNaturallyEquivalent (underlyingMap (j k ≫ D.map (leg k)) (hjs k).1)
          (φ ≫ (CatInfty.functor
            ((liftedEdge (productSliceEdge (NFin.pt.{u} 1) (leg k))).map F)).hom ≫ ε) := fun k => by
      obtain ⟨-, -, v', hv₁, hv₂⟩ := id (D.isEquivalence_value (NFin.pt 1) (corner k 0))
      have hj1 : IsEquivalence (underlyingMap (j k) (hj k).1) :=
        (hj k).isEquivalence_fibreMap (NFin.pt 1)
      have hv' : IsEquivalence v' := ⟨inferInstance, inferInstance, _, hv₂.symm, hv₁.symm⟩
      refine ⟨underlyingMap (j k) (hj k).1 ≫ v', hj1.comp hv', ?_⟩
      have h := ((D.areNaturallyEquivalent_underlyingMap (leg k)).comp_left
        (underlyingMap (j k) (hj k).1 ≫ v'))
      have hc : underlyingMap (j k ≫ D.map (leg k)) (hjs k).1 =
          underlyingMap (j k) (hj k).1 ≫ underlyingMap (D.map (leg k)) (D.map_proj _) := by
        ext d x
        rfl
      rw [hc]
      simp only [Category.assoc] at h ⊢
      refine AreNaturallyEquivalent.trans ?_ h
      have := ((hv₂.comp_right (underlyingMap (D.map (leg k)) (D.map_proj _))).comp_left
        (underlyingMap (j k) (hj k).1)).symm
      simpa only [Category.assoc, Category.id_comp] using this
    choose φ hφ hiφ using hincl
    have hten := D.areNaturallyEquivalent_tensor hseg hΛ hT
    have h := (((hext.precomp_equivalence (hφ 0)).precomp_equivalence_right (hφ 1)).comp_equivalence
      (hε.isPresentable_iff.1 hV) (isStableCategory_of_isEquivalence hε hVs) hε)
    refine h.of_areNaturallyEquivalent (AreNaturallyEquivalent.symm ?_)
    refine (((hiφ 0).tensorHom (hiφ 1)).comp_right T).trans ?_
    refine Eq.subst (motive := fun q => AreNaturallyEquivalent q _) ?_
      (Eq.subst (motive := fun q => AreNaturallyEquivalent _ q) ?_
        (hten.comp_left ((φ 0 ≫ (CatInfty.functor
          ((liftedEdge (productSliceEdge (NFin.pt.{u} 1) (leg 0))).map F)).hom) ⊗ₘ
          (φ 1 ≫ (CatInfty.functor
            ((liftedEdge (productSliceEdge (NFin.pt.{u} 1) (leg 1))).map F)).hom))))
    · simp only [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
      rfl
    · simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
      rfl
  · have := hAp.1
    have := (D.isCoCartesianFibration (corner 0 2)).1
    have := (D.isCoCartesianFibration (corner 0 1)).1
    have hqA : Quasicategory (underlying A.proj : SSet.{u}) := quasicategory_fibre _ _
    have : ∀ c, Quasicategory (underlying (D.proj c) : SSet.{u}) := fun c => by
      have := (D.isCoCartesianFibration c).1
      exact quasicategory_fibre _ _
    obtain ⟨-, -, ε', hε₁, hε₂⟩ := id hε
    have hε' : IsEquivalence ε' := ⟨inferInstance, inferInstance, ε, hε₂.symm, hε₁.symm⟩
    let κ := D.value (NFin.pt 1) (corner 0 2) ≫ underlyingMap g hg
    have hκ : IsEquivalence κ :=
      (D.isEquivalence_value _ _).comp (hge'.isEquivalence_fibreMap (NFin.pt 1))
    have h := ((D.areNaturallyEquivalent_underlyingMap base).comp_right
      (underlyingMap g hg)).comp_left ε'
    simp only [Category.assoc] at h
    have h₀ := (hε₂.comp_right
      (underlyingMap (D.map base) (D.map_proj _) ≫ underlyingMap g hg)).symm
    simp only [Category.assoc, Category.id_comp] at h₀
    refine preservesSmallColimits_of_areNaturallyEquivalent
      (fun K hK => hA.1.1.choose_spec.hasColimitsOfShape hK) ?_ (h₀.trans h).symm
    exact PresentableObj.preservesSmallColimits_comp (IsEquivalence.preservesSmallColimits hε')
      (PresentableObj.preservesSmallColimits_comp hback (IsEquivalence.preservesSmallColimits hκ))

end DiagramFibrations

end InfinityCat

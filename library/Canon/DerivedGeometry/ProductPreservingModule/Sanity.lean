import Canon.DerivedGeometry.ProductPreservingModule
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.DerivationAlgebra
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteComponents
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroVertex
import Canon.Lemmas.DerivedGeometry.EtaleLift.ConnectedModules
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic

/-!
# Tests of product-preserving functors on pairs

The points of an ordinary algebra and an ordinary module are an example, and they are the only one
with discrete values; the line over the rational numbers in degree one is an example with others.  A
functor with no point at the zero pair is not one, nor is one whose value at two basis vectors is
not the square of its value at one; unordered pairs of points over the field of two elements are of
the second kind though they have one point at the zero pair.  Pairs form an infinity-category, which
is fibred over animated algebras.
-/

namespace DerivedGeometry.ProductPreservingModuleSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MvPolynomial

/-- **An example.**  The points of an ordinary algebra and an ordinary module preserve finite
products. -/
theorem isProductPreservingModule_points (k : Type) [CommRing k] (A : Type) [CommRing A]
    [Algebra k A] (M : Type) [AddCommGroup M] [Module A M] :
    IsProductPreservingModule k (spacesOfFunctor (modulePointsFunctor (k := k) A M)) :=
  ⟨takesToPoint_modulePointsFunctor A M, takesToProduct_modulePointsFunctor A M⟩

/-- A functor to sets without a point at the zero pair does not preserve finite products. -/
theorem not_isProductPreservingModule_of_isEmpty (k : Type) [CommRing k]
    (G : (PolynomialModuleCat k)ᵒᵖ ⥤ Type) (hG : IsEmpty (G.obj (op ⟨⟨0⟩, 0⟩))) :
    ¬ IsProductPreservingModule k (spacesOfFunctor (G ⋙ discreteKanComplex)) := by
  rintro ⟨⟨g, -⟩, -⟩
  exact hG.elim (g.app (op ⦋0⦌) PUnit.unit)

/-- A functor to sets whose value at two basis vectors is not the square of its value at one does
not preserve finite products. -/
theorem not_isProductPreservingModule_of_not_square (k : Type) [CommRing k]
    (G : (PolynomialModuleCat k)ᵒᵖ ⥤ Type)
    (hG : IsEmpty (G.obj (op ⟨⟨0⟩, 2⟩) ≃ G.obj (op ⟨⟨0⟩, 1⟩) × G.obj (op ⟨⟨0⟩, 1⟩))) :
    ¬ IsProductPreservingModule k (spacesOfFunctor (G ⋙ discreteKanComplex)) := by
  rintro ⟨-, h⟩
  let c : SimplexCategoryᵒᵖ := op ⦋0⦌
  let S := fun n : ℕ => G.obj (op (⟨⟨0⟩, n⟩ : PolynomialModuleCat k))
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := h ⟨⟨0⟩, 1⟩ ⟨⟨0⟩, 1⟩
  let f : S 2 → S 1 × S 1 :=
    fun x => (lift (spaceMap (spacesOfFunctor (G ⋙ discreteKanComplex))
        (PolynomialModuleCat.inl ⟨⟨0⟩, 1⟩ ⟨⟨0⟩, 1⟩))
      (spaceMap (spacesOfFunctor (G ⋙ discreteKanComplex))
        (PolynomialModuleCat.inr ⟨⟨0⟩, 1⟩ ⟨⟨0⟩, 1⟩))).app c x
  refine hG.false ⟨f, fun y => g.app c y, fun x => ?_, fun y => ?_⟩
  · exact congrArg (fun w => (show S 2 from SSet.yonedaEquiv w))
      (SSet.vertex_comp_eq_of_homotopy_const
        (X := (Functor.const SimplexCategoryᵒᵖ).obj (S 2)) (T := S 2)
        ((SSet.yonedaEquiv (n := ⦋0⦌)).symm x) H₁)
  · exact congrArg (fun w => (show S 1 × S 1 from SSet.yonedaEquiv w))
      (SSet.vertex_comp_eq_of_homotopy_const
        (X := (Functor.const SimplexCategoryᵒᵖ).obj (S 1 × S 1)) (T := S 1 × S 1)
        ((SSet.yonedaEquiv (n := ⦋0⦌)).symm y) H₂)

/-- Unordered pairs of points of the field of two elements and the line over it. -/
noncomputable def unorderedPairs : (PolynomialModuleCat (ZMod 2))ᵒᵖ ⥤ Type :=
  PolynomialModuleCat.points (ZMod 2) (ZMod 2) ⋙
    { obj := fun X => Sym2 X
      map := fun f => ↾(Sym2.map f)
      map_id := fun X => by
        apply ConcreteCategory.hom_ext
        intro x
        show Sym2.map (fun a => a) x = x
        exact congrFun Sym2.map_id x
      map_comp := fun f g => by
        apply ConcreteCategory.hom_ext
        intro x
        show Sym2.map (fun a => g (f a)) x = Sym2.map g (Sym2.map f x)
        rw [Sym2.map_map]
        rfl }

/-- **A failing example.**  Unordered pairs of points do not preserve finite products: at two
basis vectors there are ten and at one three. -/
theorem not_isProductPreservingModule_unorderedPairs :
    ¬ IsProductPreservingModule (ZMod 2) (spacesOfFunctor (unorderedPairs ⋙ discreteKanComplex)) := by
  refine not_isProductPreservingModule_of_not_square (ZMod 2) unorderedPairs ⟨fun e => ?_⟩
  let p : ∀ n, (MvPolynomial (Fin 0) (ZMod 2) →ₐ[ZMod 2] ZMod 2) × (Fin n → ZMod 2) ≃
      (Fin n → ZMod 2) := fun n =>
    { toFun := fun x => x.2
      invFun := fun v => (aeval Fin.elim0, v)
      left_inv := fun x => Prod.ext (MvPolynomial.algHom_ext fun i => i.elim0) rfl
      right_inv := fun _ => rfl }
  let u : ∀ n, Sym2 ((MvPolynomial (Fin 0) (ZMod 2) →ₐ[ZMod 2] ZMod 2) × (Fin n → ZMod 2)) ≃
      Sym2 (Fin n → ZMod 2) := fun n => ⟨Sym2.map (p n), Sym2.map (p n).symm,
      fun x => by simp [Sym2.map_map], fun x => by simp [Sym2.map_map]⟩
  have := Fintype.card_congr ((u 2).symm.trans (e.trans ((u 1).prodCongr (u 1))))
  simp [Sym2.card] at this
  exact absurd this (by decide)

/-- The functor underlying a pair takes the zero pair to a contractible space and coproducts to
products: the inclusion into all functors has product-preserving functors as values. -/
theorem isProductPreservingModule_underlying (k : Type) [CommRing k]
    (X : (animatedModules k) _⦋0⦌) :
    IsProductPreservingModule k (SSet.homOfVertex ((animatedModules.ι k).app (op ⦋0⦌) X)) := by
  have h := X.2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id_apply] at h
  exact h

/-- The functor underlying a pair has one point up to homotopy at the zero pair. -/
theorem takesToPoint_underlying (k : Type) [CommRing k] (X : (animatedModules k) _⦋0⦌) :
    InfinityCat.IsHomotopyEquivalence
      (toUnit (spaceAt (SSet.homOfVertex ((animatedModules.ι k).app (op ⦋0⦌) X))
        (⟨⟨0⟩, 0⟩ : PolynomialModuleCat k))) :=
  (isProductPreservingModule_underlying k X).1

/-- The constant functor at one point preserves finite products. -/
theorem isProductPreservingModule_point (k : Type) [CommRing k] :
    IsProductPreservingModule k
      (spacesOfFunctor ((Functor.const (PolynomialModuleCat k)ᵒᵖ).obj PUnit ⋙ discreteKanComplex)) := by
  refine ⟨?_, fun P Q => ?_⟩
  · refine @isHomotopyEquivalence_of_isIso _ _ _ ?_
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨fun _ _ _ => rfl, fun y => ⟨PUnit.unit, Subsingleton.elim (α := PUnit) _ _⟩⟩
  · refine @isHomotopyEquivalence_of_isIso _ _ _ ?_
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨fun _ _ _ => rfl, fun y => ⟨PUnit.unit, Prod.ext rfl rfl⟩⟩

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces in
/-- Pairs form an infinity-category. -/
theorem quasicategory_animatedModules (k : Type) [CommRing k] :
    (animatedModules k).Quasicategory :=
  InfinityCat.quasicategory_fullSubcomplex _

/-- A presheaf of sets that takes coproducts of pairs to products gives a functor to discrete
spaces that preserves finite products. -/
theorem isProductPreservingModule_of_isProductive {k : Type} [CommRing k]
    {G : (PolynomialModuleCat k)ᵒᵖ ⥤ Type} (hG : PolynomialModuleCat.IsProductive G) :
    IsProductPreservingModule k (spacesOfFunctor (G ⋙ discreteKanComplex)) := by
  refine ⟨?_, fun P Q => ?_⟩
  · obtain ⟨u⟩ := hG.point
    refine @isHomotopyEquivalence_of_isIso _ _ _ ?_
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨fun x y _ => u.instSubsingleton.elim x y,
      fun y => ⟨u.default, Subsingleton.elim (α := PUnit) _ _⟩⟩
  · rw [TakesToProduct, spaceMap_spacesOfFunctor, spaceMap_spacesOfFunctor]
    refine @isHomotopyEquivalence_of_isIso _ _ _ ?_
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact hG.sum P Q

/-- The pairs with discrete values are the pairs of an ordinary algebra and an ordinary module. -/
theorem exists_discrete_iff_exists_pair (k : Type) [CommRing k]
    (G : (PolynomialModuleCat k)ᵒᵖ ⥤ Type) :
    (∃ X : (animatedModules k) _⦋0⦌, SSet.homOfVertex ((animatedModules.ι k).app (op ⦋0⦌) X) =
        spacesOfFunctor (G ⋙ discreteKanComplex)) ↔
      ∃ (A : CommAlgCat.{0} k) (M : ModuleCat.{0} A),
        Nonempty (G ≅ PolynomialModuleCat.points A M) := by
  constructor
  · rintro ⟨X, hX⟩
    obtain ⟨A, M, ⟨e⟩⟩ := PolynomialModuleCat.exists_iso_points (isProductive_pairComponents X)
    have h : X.1 = SSet.diagramVertex (spacesOfFunctor (G ⋙ discreteKanComplex)) :=
      (SSet.diagramVertex_homOfVertex_eq _).symm.trans (congrArg SSet.diagramVertex hX)
    exact ⟨A, M, ⟨(componentsDiscreteIso G).symm ≪≫
      eqToIso (congrArg componentsOfVertex h.symm) ≪≫ e⟩⟩
  · rintro ⟨A, M, ⟨e⟩⟩
    have hG : PolynomialModuleCat.IsProductive G := by
      refine ⟨⟨⟨⟨e.inv.app _ (aeval fun i => i.elim0, fun i => i.elim0)⟩, fun x => ?_⟩⟩,
        fun P Q => ?_⟩
      · refine (e.app (op ⟨⟨0⟩, 0⟩)).toEquiv.injective ?_
        exact Prod.ext (MvPolynomial.algHom_ext fun i => i.elim0) (funext fun i => i.elim0)
      · let E (T : PolynomialModuleCat k) := (e.app (op T)).toEquiv
        refine (((E P).bijective.prodMap (E Q).bijective).of_comp_iff' _).1 ?_
        refine Eq.subst (motive := Function.Bijective) (funext fun y => ?_)
          ((bijective_restrict_module A M P Q).comp (E (P.sum Q)).bijective)
        have h₁ := ConcreteCategory.congr_hom (e.hom.naturality (PolynomialModuleCat.inl P Q).op) y
        have h₂ := ConcreteCategory.congr_hom (e.hom.naturality (PolynomialModuleCat.inr P Q).op) y
        exact Prod.ext h₁.symm h₂.symm
    refine ⟨⟨SSet.diagramVertex (spacesOfFunctor (G ⋙ discreteKanComplex)), fun v => ?_⟩,
      SSet.homOfVertex_diagramVertex_eq _⟩
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, CategoryTheory.Functor.map_id_apply]
    change IsProductPreservingModule k (SSet.homOfVertex _)
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact isProductPreservingModule_of_isProductive hG

/-- **An example that is not discrete.**  The value at one basis vector of the line over the
rational numbers in degree one is connected and not contractible. -/
theorem exists_connected_not_takesToPoint : ∃ X : (animatedModules ℚ) _⦋0⦌,
    Subsingleton (SSet.π₀ (spaceAt (SSet.homOfVertex ((animatedModules.ι ℚ).app (op ⦋0⦌) X))
      (⟨⟨0⟩, 1⟩ : PolynomialModuleCat ℚ))) ∧
      ¬ TakesToPoint (SSet.homOfVertex ((animatedModules.ι ℚ).app (op ⦋0⦌) X))
        (⟨⟨0⟩, 1⟩ : PolynomialModuleCat ℚ) :=
  let ⟨X, h, hX⟩ := animatedModules.exists_connected_not_isZero
  ⟨X, h, fun h' => hX ((animatedModules.isZero_iff_takesToPoint X).2 h')⟩

/-- Pairs are fibred over animated algebras, and every animated algebra has a zero module. -/
theorem exists_projection (k : Type) [CommRing k] :
    ∃ p : animatedModules k ⟶ animatedAlgebras k, SSet.InnerFibration p ∧
      (∀ X, SSet.homOfVertex ((animatedAlgebras.ι k).app (op ⦋0⦌) (p.app (op ⦋0⦌) X)) =
        opIndexMap (PolynomialModuleCat.zeroModule k) ≫
          SSet.homOfVertex ((animatedModules.ι k).app (op ⦋0⦌) X)) ∧
      ∃ s : animatedAlgebras k ⟶ animatedModules k, s ≫ p = 𝟙 _ :=
  ⟨animatedModules.toAlgebra k, Cotangent.innerFibration_toAlgebra,
    animatedModules.homOfVertex_toAlgebra k, Cotangent.zeroSection k,
    Cotangent.zeroSection_toAlgebra k⟩

end DerivedGeometry.ProductPreservingModuleSanity

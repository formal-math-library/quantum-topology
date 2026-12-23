import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroAdjunction
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveAsSmall
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.RightAdjointLimits

/-!
# Product diagrams of discrete animated algebras

Products in a category are product diagrams in its nerve, and the embedding of commutative
algebras as discrete animated algebras is a right adjoint.  So the discrete algebra of the
components of the vertex of a product diagram is again a product.

## Main results

* `DerivedGeometry.isProductDiagram_nerveMap`: products give product diagrams of nerves.
* `DerivedGeometry.isProductDiagram_comp_ofAlgebraFunctor`: the embedding preserves products.
* `DerivedGeometry.isProductDiagram_piZero_ofAlgebra`: so does the discretisation.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

/-- A product in a category is a product diagram in its nerve. -/
theorem isProductDiagram_nerveMap {n : ℕ} {E : Type (u + 1)} [Category.{u + 1} E]
    (Ψ : (ProductShape.{u} n)ᵒᵖ ⥤ E)
    (h : IsLimit (Fan.mk (Ψ.obj (op WithTerminal.star)) fun i =>
      Ψ.map ((productShapeCofan.{u} n).inj i).op)) :
    IsProductDiagram (nerveMap Ψ) := by
  let c := Ψ.rightOp.mapCocone (productShapeCofan.{u} n)
  have hc : IsColimit c :=
    { desc := fun s => (h.lift (Fan.mk s.pt.unop fun i => (s.ι.app ⟨i⟩).unop)).op
      fac := fun s j => Quiver.Hom.unop_inj
        (h.fac (Fan.mk s.pt.unop fun i => (s.ι.app ⟨i⟩).unop) j)
      uniq := fun s m hm => Quiver.Hom.unop_inj
        (h.uniq (Fan.mk s.pt.unop fun i => (s.ι.app ⟨i⟩).unop) m.unop
          fun j => congrArg Quiver.Hom.unop (hm j)) }
  have H := ((isColimitCocone_nerveCocone_iff c).2 ⟨hc⟩).comp_iso (SSet.nerveOppositeIso E)
  have e : nerveCocone c ≫ (SSet.nerveOppositeIso E).hom =
      nerveCocone (productShapeCofan.{u} n) ≫ nerveReverse _ ≫ opFunctor.map (nerveMap Ψ) := by
    rw [← nerveCocone_comp_nerveMap, Category.assoc]
    rfl
  rw [e] at H
  refine (congrArg (IsColimitCocone _) ?_).mp H
  exact congrArg opObjEquiv.symm (ComposableArrows.ext₀ rfl)

/-- Reading an edge in the small category. -/
theorem homEquiv_map_nerveToAsSmall {C : Type (u + 1)} [Category.{u} C]
    {a b : (nerve C) _⦋0⦌} (e : SSet.Edge a b) :
    (nerve.homEquiv (e.map (nerveToAsSmall C))).down = nerve.homEquiv e := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
  simp [nerve.homEquiv, nerveToAsSmall]
  rfl

variable {k : Type u} [CommRing k]

/-- A diagram of algebras whose legs exhibit a product is a product diagram. -/
theorem isProductDiagram_of_bijective_legs {n : ℕ}
    (Φ : nerve (ProductShape.{u} n)ᵒᵖ ⟶ nerve (CommAlgCat.{u} k))
    (h : Function.Bijective fun
      (a : (nerveEquiv (Φ.app (op ⦋0⦌)
        (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n)))) : CommAlgCat.{u} k))
      (i : Fin n) => (nerve.homEquiv (productLeg Φ ⟨i⟩)).hom a) :
    IsProductDiagram Φ := by
  let Ψ := functorOfNerveMap (Φ ≫ nerveToAsSmall (CommAlgCat.{u} k))
  let A : CommAlgCat.{u} k :=
    nerveEquiv (Φ.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))))
  let B : Fin n → CommAlgCat.{u} k := fun i => nerveEquiv (Φ.app (op ⦋0⦌)
    (nerveEquiv.symm (op (WithTerminal.incl.obj (Discrete.mk ⟨i⟩) : ProductShape.{u} n))))
  let ρ : A ⟶ CommAlgCat.of k (∀ i, B i) :=
    CommAlgCat.ofHom (AlgHom.pi fun i => (nerve.homEquiv (productLeg Φ ⟨i⟩)).hom)
  let e : A ≅ CommAlgCat.of k (∀ i, B i) :=
    CommAlgCat.isoMk (AlgEquiv.ofBijective ρ.hom h)
  have hleg : ∀ i, (Ψ.map ((productShapeCofan.{u} n).inj i).op).down =
      nerve.homEquiv (productLeg Φ i) :=
    fun i => homEquiv_map_nerveToAsSmall (productLeg Φ i)
  have L : IsLimit (Fan.mk (Ψ.obj (op WithTerminal.star)) fun i =>
      Ψ.map ((productShapeCofan.{u} n).inj i).op) := by
    let lift : ∀ s : Fan fun i : ULift.{u + 1} (Fin n) =>
        Ψ.obj (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)),
        (AsSmall.down.obj s.pt : CommAlgCat.{u} k) ⟶ A := fun s =>
      CommAlgCat.ofHom (AlgHom.pi fun i => (s.proj ⟨i⟩).down.hom) ≫ e.inv
    have fac : ∀ s i, lift s ≫ nerve.homEquiv (productLeg Φ ⟨i⟩) = (s.proj ⟨i⟩).down := by
      intro s i
      refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
      exact congrFun
        ((AlgEquiv.ofBijective ρ.hom h).apply_symm_apply fun j => (s.proj ⟨j⟩).down.hom a) i
    refine Fan.IsLimit.mk _ (fun s => ⟨lift s⟩) (fun s i => ULift.ext _ _ ?_)
      fun s m hm => ULift.ext _ _ ?_
    · exact (congrArg (lift s ≫ ·) (hleg i)).trans (fac s i.down)
    · refine CommAlgCat.hom_ext (AlgHom.ext fun a => h.1 (funext fun i => ?_))
      refine Eq.trans ?_ (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (fac s i)) a).symm
      refine Eq.trans ?_ (AlgHom.congr_fun (congrArg (fun f => f.down.hom) (hm ⟨i⟩)) a)
      exact (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (hleg ⟨i⟩)) _).symm
  have H := (isProductDiagram_nerveMap Ψ L).comp_iso
    (opFunctor.mapIso (asIso (nerveToAsSmall (CommAlgCat.{u} k))).symm)
  rw [nerveMap_functorOfNerveMap, Category.assoc, Category.assoc] at H
  simp only [Functor.mapIso_hom, Iso.symm_hom, asIso_inv, ← Functor.map_comp, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id] at H
  refine (congrArg (IsColimitCocone _) ?_).mp H
  exact congrArg opObjEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app
    (IsIso.hom_inv_id (nerveToAsSmall (CommAlgCat.{u} k))) (op ⦋0⦌)) _)

/-- The discrete embedding of algebras carries products to products. -/
theorem isProductDiagram_comp_ofAlgebraFunctor {n : ℕ}
    {Φ : nerve (ProductShape.{u} n)ᵒᵖ ⟶ nerve (CommAlgCat.{u} k)} (hΦ : IsProductDiagram Φ) :
    IsProductDiagram (Φ ≫ animatedAlgebras.ofAlgebraFunctor k) := by
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  obtain ⟨adj'⟩ := nonempty_adjunction_qcatOpMap_iff.2 ⟨adj⟩
  refine (congrArg (fun φ => IsColimitCocone φ _) ?_).mp (adj'.isColimitCocone_comp hΦ)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (opFunctor.map_comp _ _).symm)))

/-- **The discrete algebra of the components of a product diagram is a product diagram.** -/
theorem isProductDiagram_piZero_ofAlgebra {n : ℕ}
    {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k} (hF : IsProductDiagram F) :
    IsProductDiagram (F ≫ animatedAlgebras.piZero k ≫ animatedAlgebras.ofAlgebraFunctor k) := by
  rw [← Category.assoc]
  exact isProductDiagram_comp_ofAlgebraFunctor (isProductDiagram_of_bijective_legs _
    (animatedAlgebras.bijective_piZero_productLeg hF))

end DerivedGeometry

end

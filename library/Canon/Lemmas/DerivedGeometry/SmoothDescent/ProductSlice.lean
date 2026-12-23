import Canon.Lemmas.DerivedGeometry.SmoothDescent.FlatCoverDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModules
import Canon.Lemmas.InfinityCat.DiscreteNerveProducts
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy

/-!
# Descent to the factors of a product, under an algebra

Let maps of semifree algebras `R ⟶ T i` from a finite family identify the homology of `R` with
the product of those of the `T i`.  Then sections of the family of modules over the slice of
algebras under `R` descend to the points `T i`.

## Main results

* `DerivedGeometry.descends_product_slice`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  CoherentNerve
open InfinityCat.MarkedPair (Descends)

noncomputable section

/-- The nerve of a discrete category is the coproduct of its points. -/
theorem InfinityCat.isIso_sigmaDesc_nerve_discrete (ι : Type u) :
    IsIso (Limits.Sigma.desc fun i : ι =>
      (SSet.const (nerveEquiv.symm (Discrete.mk i)) : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete ι))) := by
  let f := Limits.Sigma.desc fun i : ι =>
    (SSet.const (nerveEquiv.symm (Discrete.mk i)) : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete ι))
  let g : DiscreteDiagram.sset ι ⟶ ∐ fun _ : ι => (Δ[0] : SSet.{u}) := DiscreteDiagram.hom fun i : ι =>
    yonedaEquiv (Limits.Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i)
  let d := DiscreteDiagram.discreteNerveIso ι
  have hg : g ≫ f = d.hom := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun i => ?_)
    refine (NatTrans.naturality_apply f (SimplexCategory.const n.unop ⦋0⦌ 0).op _).trans ?_
    refine (congrArg (fun y => (nerve (Discrete ι)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op y)
      ((SSet.yonedaEquiv_comp _ f).symm.trans ((congrArg yonedaEquiv
        (Limits.Sigma.ι_desc _ i)).trans (yonedaEquiv_const _)))).trans ?_
    rfl
  refine ⟨⟨d.inv ≫ g, ?_, ?_⟩⟩
  · refine Limits.Sigma.hom_ext _ _ fun i => ?_
    rw [Category.comp_id, ← Category.assoc, Limits.Sigma.ι_desc, ← Category.assoc]
    refine yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg (g.app _) ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg (d.inv.app _) (yonedaEquiv_const _)))).trans ?_
    exact DiscreteDiagram.hom_app_zero _ i
  · rw [Category.assoc, hg, Iso.inv_hom_id]

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Sections over the slice under `R` descend to the factors of a product.** -/
theorem descends_product_slice {R : (semifreeAlgebras k).Obj} {n : ℕ}
    (T : Fin n → (semifreeAlgebras k).Obj) (η : ∀ i, R.1 ⟶ (T i).1)
    (hη : ∀ m : ℤ, Function.Bijective fun c i => CommDGAlgCat.homologyModuleMap (η i) m c) :
    Descends (moduleFamilyProj k) (sliceBase R)
      (Limits.Sigma.desc fun i : ULift.{u + 1} (Fin n) =>
        (SSet.const (altSlice.edgeVertex (algebraVertex R) (algebraEdge (η i.down))) :
          (Δ[0] : SSet.{u + 1}) ⟶ altSlice (SSet.const (algebraVertex R) :
            Δ[0] ⟶ DGAlgebra k))) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (SimplicialCategory.sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let Q := Discrete (ULift.{u + 1} (Fin n))
  let P₀ := Discrete (ULift.{u} (Fin n))
  let e' : Q ⥤ P₀ := Discrete.functor fun i => Discrete.mk ⟨i.down⟩
  let u' : P₀ ⥤ Q := Discrete.functor fun i => Discrete.mk ⟨i.down⟩
  have h : e' ⋙ u' = 𝟭 Q :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  let F : Q ⥤ (semifreeAlgebras k).Obj := Discrete.functor fun i => T i.down
  let G : WithInitial Q ⥤ (semifreeAlgebras k).Obj :=
    WithInitial.lift F (fun i => homOfMap (X := R) (η i.as.down)) fun i j f => by
      obtain rfl : i = j := Discrete.ext (Discrete.eq_of_hom f)
      obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
      rw [F.map_id, Category.comp_id]
  let ηG : (Functor.const (WithInitial Q)).obj R ⟶ G :=
    { app := fun x => G.map (WithInitial.starInitial.to x)
      naturality := fun x y f => (Category.id_comp _).trans
        ((congrArg G.map (WithInitial.starInitial.hom_ext _ _)).trans (G.map_comp _ f)) }
  let W := toUnderSlice ηG
  have hW : W ≫ altSlice.forget _ = nerveFunctor G := altSlice.lift_forget' _ _ _ _
  have hE : Descends (moduleFamilyProj k)
      (nerveFunctor G ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
      (ConeCylinder.inclMap Q) :=
    descends_of_isEquivalence_restrict _ _ <| isEquivalence_restrict_of_product
      (P₀ := P₀) ⟨fun f => Discrete.ext (Discrete.eq_of_hom f), fun _ _ => inferInstance⟩ e' u' h (nerveFunctor G) R rfl
      (fun p => T p.as.down) (fun p => η p.as.down)
      (fun p => congrArg ((ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
      fun m => by
        refine ⟨fun a b hab => (hη m).1 (funext fun i => congrFun hab (Discrete.mk ⟨i⟩)),
          fun z => ?_⟩
        obtain ⟨a, ha⟩ := (hη m).2 fun i => z (Discrete.mk ⟨i⟩)
        exact ⟨a, funext fun p => congrFun ha p.as.down⟩
  -- the slice and the cone descend to their initial objects
  have hstar : IsStronglyInitial (W.app (op ⦋0⦌) (nerveEquiv.symm WithInitial.star)) := by
    rw [toUnderSlice_app_vertex]
    have h₀ := isStronglyInitial_underFamily (A := WithInitial Q) (G := G) WithInitial.star
    rw [toUnderSlice_underFamily_app] at h₀
    exact (congrArg (fun g => altSlice.edgeVertex (vertexOf R) (morphismEdge g))
      (congrArg G.map (WithInitial.starInitial.hom_ext (WithInitial.starInitial.to _)
        (Under.mk (𝟙 (WithInitial.star : WithInitial Q))).hom))).symm ▸ h₀
  have hS : Descends (moduleFamilyProj k) (sliceBase R) W := by
    refine MarkedPair.Descends.of_comp_right
      (MarkedPair.descends_initialObject hq _ WithInitial.starInitial) ?_
    refine (congrArg (Descends _ _) (const_comp (X := (Δ[0] : SSet.{u + 1})) _ _)).mpr ?_
    have := mono_of_point (SSet.const (W.app (op ⦋0⦌) (nerveEquiv.symm WithInitial.star)) :
      Δ[0] ⟶ altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k))
    refine MarkedPair.descends_of_leftAnodyne hq ?_ _
    exact (SSet.yonedaEquiv_symm_zero (W.app (op ⦋0⦌) (nerveEquiv.symm WithInitial.star))) ▸
      hstar.leftAnodyne
  have := isIso_sigmaDesc_nerve_discrete (ULift.{u + 1} (Fin n))
  have hd := hS.comp (r' := (Limits.Sigma.desc fun i : ULift.{u + 1} (Fin n) =>
    (SSet.const (nerveEquiv.symm (Discrete.mk i)) : (Δ[0] : SSet.{u + 1}) ⟶ nerve Q)) ≫
      ConeCylinder.inclMap Q) (by
    refine (congrArg (fun v => Descends (moduleFamilyProj k) v _)
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))) hW))).mpr ?_
    exact hE.comp (MarkedPair.descends_of_isIso hq.1 _))
  convert hd using 1
  refine Limits.Sigma.hom_ext _ _ fun i => ?_
  refine (Limits.Sigma.ι_desc _ i).trans (Eq.symm ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ W) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ConeCylinder.inclMap Q) (Limits.Sigma.ι_desc _ i))))).trans ?_
  refine ((congrArg (· ≫ W) (const_comp _ _)).trans (const_comp _ _)).trans (congrArg SSet.const ?_)
  exact toUnderSlice_app_vertex ηG (WithInitial.of (Discrete.mk i))

end DerivedGeometry

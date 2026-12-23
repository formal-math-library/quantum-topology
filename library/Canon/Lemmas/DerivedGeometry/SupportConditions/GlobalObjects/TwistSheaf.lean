import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.DiscreteModuleDiagram
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.MarkedDescent.SectionFamilies
import Canon.DerivedGeometry.QCoh

/-!
# Sheaves from systems of ordinary modules over a diagram of smooth rings

Let dg points of `Y`, along which sections descend, lie under a transformation from flat models
`F` of a diagram of rings `r`.  The modules over `r` then push to modules over the algebras of
the points all at once, by coCartesian lifts, and a functor to systems over `r` gives sheaves
on `Y` functorially, with these modules as values: the sheaves of the coherent systems in the
twists of a sheaf.

## Main definitions and results

* `DerivedGeometry.BaseChangeSystem.familySection`: a functor to systems as one functor.
* `DerivedGeometry.exists_transported_modules`: the modules over the algebras of the points.
* `DerivedGeometry.exists_sheaves_of_systems`: the sheaves.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry

section

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [SmallCategory J]
  {r : J ⥤ CommAlgCat.{u} k}

/-- The systems of a functor, as one functor to the indexed modules. -/
def BaseChangeSystem.familySection {ι : Type (u + 1)} [SmallCategory ι]
    (V : ι ⥤ BaseChangeSystem r) : J × ι ⥤ IndexedModule r where
  obj p := (V.obj p.2).sectionFunctor.obj p.1
  map {p q} f := (V.obj p.2).sectionFunctor.map f.1 ≫
    ((IndexedModule.ofSystem r).map (V.map f.2)).hom.app.app q.1
  map_id p := IndexedModule.hom_ext (Category.comp_id _) fun m => by
    refine (congrArg (fun φ : V.obj p.2 ⟶ V.obj p.2 => (φ.app p.1).hom
      ((V.obj p.2).map (𝟙 p.1) m)) (V.map_id p.2)).trans ?_
    exact (V.obj p.2).map_id p.1 m
  map_comp {p q s} f g := IndexedModule.hom_ext (by
      change (f.1 ≫ g.1) ≫ 𝟙 _ = (f.1 ≫ 𝟙 _) ≫ g.1 ≫ 𝟙 _
      simp) fun m => by
    refine (congrArg (fun φ : V.obj p.2 ⟶ V.obj s.2 => (φ.app s.1).hom
      ((V.obj p.2).map (f.1 ≫ g.1) m)) (V.map_comp f.2 g.2)).trans ?_
    refine congrArg ((V.map g.2).app s.1).hom ?_
    exact (congrArg ((V.map f.2).app s.1).hom ((V.obj p.2).map_comp f.1 g.1 m)).trans
      ((V.map f.2).comm g.1 _)

/-- It lies over the first index. -/
theorem BaseChangeSystem.familySection_proj {ι : Type (u + 1)} [SmallCategory ι]
    (V : ι ⥤ BaseChangeSystem r) :
    familySection V ⋙ IndexedModule.proj r = CategoryTheory.Prod.fst J ι :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => by
    change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1 ≫ 𝟙 _
    simp

end

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [SmallCategory J]
  {r : J ⥤ CommAlgCat.{u} k} {F : J ⥤ SemifreeAlgebraMaps k}
  (π : F ⋙ inducedFunctor _ ⟶ r ⋙ degreeZeroAlgebras k)

/-- **The modules over `r` push along a transformation from the models.** Base changes along the
flat maps of models go to coCartesian edges. -/
theorem exists_transported_modules (hπ : ∀ j, IsHomologyBijective (π.app j))
    (hflat : ∀ {a b : J} (θ : a ⟶ b), CommDGAlgCat.IsFlatMap (F.map θ).hom)
    (H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k)
    (h₀ : ι₀ ≫ H = CoherentNerve.nerveToCoherent (F ⋙ algebraConstantForms k)) :
    ∃ G : nerve (IndexedModule r) ⊗ Δ[1] ⟶ moduleFamily k,
      G ≫ moduleFamilyProj k =
        lift (nerveMap (IndexedModule.proj r) ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1)) ∧
      ι₀ ≫ G = DGModulePair.sectionMap (IndexedModule.toPair π) ∧
      (∀ x : (nerve (IndexedModule r)) _⦋0⦌, IsCoCartesianEdge (moduleFamilyProj k)
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G))) ∧
      ∀ {x y : IndexedModule r} (f : x ⟶ y), f.map.semilinear.IsSemilinearBaseChange →
        IsCoCartesianEdge (moduleFamilyProj k)
          ((ι₁ ≫ G).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  obtain ⟨G, hG, hG₀, hGc, hGe⟩ := exists_coCartesian_pushforward
    (isCoCartesianFibration_moduleFamilyProj k) (DGModulePair.sectionMap (IndexedModule.toPair π))
    (lift (nerveMap (IndexedModule.proj r) ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1)))
    (by
      rw [DGModulePair.sectionMap_proj, comp_lift, comp_const, ι₀_comp_assoc, h₀]
      rfl)
  exact ⟨G, hG, hG₀, hGc, fun f hf =>
    hGe _ (IndexedModule.isCoCartesianEdge_sectionMap_toPair π hπ f (hflat f.base) hf)⟩

/-- **Systems over `r` give sheaves**, functorially, with the pushed modules as values. -/
theorem exists_sheaves_of_systems (Y : Prestack k) (L : nerve J ⟶ (dgPoints Y : SSet.{u + 1}))
    (hd : MarkedPair.Descends (moduleFamilyProj k)
      (MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) L)
    (H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k) (h₁ : ι₁ ≫ H = L ≫ dgPoints.algebra Y)
    (G : nerve (IndexedModule r) ⊗ Δ[1] ⟶ moduleFamily k)
    (hG : G ≫ moduleFamilyProj k =
      lift (nerveMap (IndexedModule.proj r) ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1)))
    (hbc : ∀ {x y : IndexedModule r} (f : x ⟶ y), f.map.semilinear.IsSemilinearBaseChange →
      IsCoCartesianEdge (moduleFamilyProj k)
        ((ι₁ ≫ G).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    {ι : Type (u + 1)} [SmallCategory ι] (V : ι ⥤ BaseChangeSystem r) :
    ∃ (D : nerve ι ⟶ (QCoh Y : SSet.{u + 1}))
      (Φ : nerve J ⊗ (nerve ι ⊗ Δ[1]) ⟶ moduleFamily k),
      Φ ≫ moduleFamilyProj k =
        fst _ _ ≫ lift (L ≫ dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1)) ∧
      nerve J ◁ ι₀ ≫ Φ = L ▷ nerve ι ≫ (dgPoints Y : SSet.{u + 1}) ◁ D ≫
        MarkedPair.sectionFamily (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) ∧
      nerve J ◁ ι₁ ≫ Φ = (nerveProdIso J ι).inv ≫
        nerveMap (BaseChangeSystem.familySection V) ≫ ι₁ ≫ G ∧
      ∀ (j : (nerve J) _⦋0⦌) (a : (nerve ι) _⦋0⦌), IsInvertibleEdge
        (Edge.mk' (SSet.yonedaEquiv
          (lift (SSet.const j) (lift (SSet.const a) (𝟙 Δ[1])) ≫ Φ))) := by
  have hv : L ≫ MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      lift (L ≫ dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [MarkedPair.baseAt, comp_lift_assoc, Category.comp_id, comp_const, lift_whiskerRight]
  have hp : nerveMap (BaseChangeSystem.familySection V) ≫ nerveMap (IndexedModule.proj r) =
      nerveMap (CategoryTheory.Prod.fst J ι) :=
    congrArg nerveMap (BaseChangeSystem.familySection_proj V)
  obtain ⟨D, Φ, hΦ, hΦ₀, hΦ₁, hΦi⟩ := hd.exists_family (innerFibration_moduleFamilyProj k)
    (g := dgPoints.algebra Y ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1) rfl
    ((nerveProdIso J ι).inv ≫ nerveMap (BaseChangeSystem.familySection V) ≫ ι₁ ≫ G)
    (by
      have h : (nerveProdIso J ι).inv ≫ nerveMap (CategoryTheory.Prod.fst J ι) = fst _ _ := rfl
      simp only [Category.assoc]
      rw [hG, hv, comp_lift, comp_lift, comp_lift, comp_lift, comp_const, comp_const, comp_const,
        comp_const, ι₁_comp_assoc, h₁, reassoc_of% hp, reassoc_of% h])
    (fun e a => by
      obtain ⟨b, c, θ, rfl⟩ := ComposableArrows.mk₁_surjective e
      obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective a
      refine (congrArg (fun z => IsCoCartesianEdge (moduleFamilyProj k) ((ι₁ ≫ G).app _ z)) ?_).mp
        (hbc ((BaseChangeSystem.familySection V).map ((θ, 𝟙 i) : (b, i) ⟶ (c, i))) ?_)
      · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      · refine ((V.obj i).isBaseChange θ).congr ?_ fun m => ?_
        · exact congrArg (fun q : r.obj b ⟶ r.obj c => q.hom.toRingHom)
            (Category.comp_id (r.map θ)).symm
        · change (V.obj i).map θ m = ((V.map (𝟙 i)).app c).hom ((V.obj i).map θ m)
          rw [V.map_id]
          rfl)
  exact ⟨D, Φ, hΦ.trans (congrArg (fst _ _ ≫ ·) hv), hΦ₀, hΦ₁, hΦi⟩

end DerivedGeometry

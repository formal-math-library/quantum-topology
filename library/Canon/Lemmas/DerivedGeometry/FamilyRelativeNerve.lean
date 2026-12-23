import Canon.Lemmas.DerivedGeometry.QCohFibration
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.RelativeNerveCoCartesian
import Canon.Lemmas.InfinityCat.RelativeNerveSections

/-!
# A family of modules at dg points is one functor

A family that compares a category over `Cᵒᵖ × Fin_*` with quasi-coherent sheaves on a functor `G` to
prestacks is given at the dg points of each `G c`.  It is the same as a functor to the family of the
categories `QCoh (G c)` with their pullbacks, a relative nerve.

## Main result

* `DerivedGeometry.IsFamilyOver.exists_toTotal`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.Monadicity (lastObj)
open InfinityCat.RelativeNerve (overObj overSimplices OverSimplex sectionsEquiv)

noncomputable section

namespace DerivedGeometry

open Prestack QCohFibration

variable {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C]
  {T : Type (u + 1)} [Category.{u} T] (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (G : C ⥤ Prestack k)

/-- The chains in the base, among those of the small category. -/
def operatorToSmall : nerve T ⟶ nerve (AsSmall.{u + 1} Cᵒᵖ) where
  app _ := ↾fun x => (x ⋙ (pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}) ⋙ AsSmall.up :
    ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) _)
  naturality _ _ _ := rfl

variable {pr} in
/-- The transition between last objects of chains in `T` is a map of the chain. -/
theorem down_lastTransition {d d' : SimplexCategory} (ψ : d' ⟶ d) (σ : ComposableArrows T d.len) :
    AsSmall.down.map (InfinityCat.Monadicity.lastTransition (operatorToSmall pr) ψ
        (show (nerve T).obj (op d) from σ)) =
      ((operatorToBase pr).app (op d) σ : ComposableArrows Cᵒᵖ d.len).map
        (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last _)))) :=
  congrArg AsSmall.down.map (Category.id_comp _)

/-- A simplex over `c` and a simplex of dg points of `G c`, as a pair. -/
def overPairs (i : AsSmall.{u + 1} Cᵒᵖ) :
    (dgPoints (G.obj (AsSmall.down.obj i).unop) : SSet.{u + 1}) ⊗ overObj (operatorToSmall pr) i ⟶
      (familyPairs pr G : SSet.{u + 1}) where
  app d := ↾fun w => ⟨((w.2 : OverSimplex (operatorToSmall pr) i d.unop).simplex,
    ⟨(operatorToBase pr).app d (w.2 : OverSimplex (operatorToSmall pr) i d.unop).simplex,
      ((G ⋙ dgPointsFunctor k).map (AsSmall.down.map
        (w.2 : OverSimplex (operatorToSmall pr) i d.unop).hom).unop).app d w.1⟩), rfl⟩
  naturality {d d'} θ := by
    ext ⟨z, σ⟩
    refine Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_)))
    refine (map_app_map_app (G ⋙ dgPointsFunctor k) _ _ _ ?_ θ z).symm
    exact congrArg Quiver.Hom.unop (congrArg (· ≫ AsSmall.down.map
      (σ : OverSimplex (operatorToSmall pr) i d.unop).hom) (down_lastTransition θ.unop _)).symm

variable {pr G}

/-- The pairs of a chain over one object and points of the value at `c` are those over the object
with the image of the points. -/
theorem overPairs_eq {i : AsSmall.{u + 1} Cᵒᵖ} {c : C} (q : (AsSmall.down.obj i).unop ⟶ c)
    {d : SimplexCategoryᵒᵖ} (z : (dgPoints (G.obj (AsSmall.down.obj i).unop) : SSet.{u + 1}).obj d)
    (x : OverSimplex (operatorToSmall pr) i d.unop)
    (x' : (operatorFibre pr c : SSet.{u + 1}).obj d) (hx : x.simplex = x'.1)
    (hq : AsSmall.down.map x.hom ≍ q.op) :
    (overPairs pr G i).app d (z, x) =
      (pairsOver pr G c).app d ((dgPointsMap (G.map q)).app d z, x') := by
  obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 x'.2
  have hb : ((operatorToBase pr).app d x.simplex : ComposableArrows Cᵒᵖ _) =
      (CategoryTheory.Functor.const _).obj (op c) := by
    rw [hx]
    exact hφ.symm.trans rfl
  refine Subtype.ext (Prod.ext hx (Sigma.ext hb ?_))
  have key : ∀ (b : Cᵒᵖ) (r : b ⟶ AsSmall.down.obj i), b = op c → r ≍ q.op →
      ((G ⋙ dgPointsFunctor k).map r.unop).app d z ≍ (dgPointsMap (G.map q)).app d z := by
    rintro b r rfl h
    obtain rfl := eq_of_heq h
    rfl
  exact key _ _ (CategoryTheory.Functor.congr_obj hb (Fin.last _)) hq

omit [CommRing k] in
/-- The maps of a constant functor are identities. -/
theorem map_comp_eqToHom_of_eq_const {J A : Type*} [Category* J] [Category* A] {F : J ⥤ A} {x : A}
    (h : F = (CategoryTheory.Functor.const J).obj x) {i j : J} (f : i ⟶ j) :
    F.map f ≫ eqToHom (CategoryTheory.Functor.congr_obj h j) =
      eqToHom (CategoryTheory.Functor.congr_obj h i) := by
  subst h
  simp

omit [CommRing k] in
/-- The chain of a simplex of the fibre is constant. -/
theorem operatorToBase_fibre {c : C} {d : SimplexCategoryᵒᵖ}
    (a : (operatorFibre pr c : SSet.{u + 1}).obj d) :
    ((operatorToBase pr).app d a.1 : ComposableArrows Cᵒᵖ d.unop.len) =
      (CategoryTheory.Functor.const _).obj (op c) := by
  obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 a.2
  exact hφ.symm.trans rfl

variable (pr) in
/-- The simplices over an object `c`, among those with a map to `c`. -/
def fibreToOver (c : C) : (operatorFibre pr c : SSet.{u + 1}) ⟶
    overObj (operatorToSmall pr) (AsSmall.up.obj (op c)) where
  app d := ↾fun a => ⟨a.1, AsSmall.up.map (eqToHom
    (CategoryTheory.Functor.congr_obj (operatorToBase_fibre a) (Fin.last _)))⟩
  naturality {d d'} θ := by
    ext a
    refine OverSimplex.ext rfl ((Category.id_comp _).trans ?_).symm
    exact ULift.ext _ _ ((congrArg (· ≫ eqToHom _) (down_lastTransition (pr := pr) θ.unop
      a.1)).trans (map_comp_eqToHom_of_eq_const (operatorToBase_fibre a) _))

/-- The pairs over `c` are those of the simplices over it. -/
theorem fibreToOver_overPairs (c : C) :
    (dgPoints (G.obj c) : SSet.{u + 1}) ◁ fibreToOver pr c ≫
      overPairs pr G (AsSmall.up.obj (op c)) = pairsOver pr G c := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, a⟩ => ?_)
  have h : eqToHom (CategoryTheory.Functor.congr_obj (operatorToBase_fibre a) (Fin.last _)) ≍
      (𝟙 c).op := eqToHom_heq_id_cod _ _ _
  refine (overPairs_eq (i := AsSmall.up.obj (op c)) (𝟙 c) z ((fibreToOver pr c).app d a) a rfl
    h).trans ?_
  exact congrArg (fun z' => (pairsOver pr G c).app d (z', a))
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((G ⋙ dgPointsFunctor k).map_id c) d) z)

variable [Algebra ℚ k]
  {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
  {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}

/-- The family at the points of a chain over one object is that of the functor of the object. -/
theorem IsFamilyOver.app_overPairs (h : IsFamilyOver pr G Φ Λ) {i : AsSmall.{u + 1} Cᵒᵖ} {c : C}
    (q : (AsSmall.down.obj i).unop ⟶ c) {d : SimplexCategoryᵒᵖ}
    (z : (dgPoints (G.obj (AsSmall.down.obj i).unop) : SSet.{u + 1}).obj d)
    (x : OverSimplex (operatorToSmall pr) i d.unop)
    (x' : (operatorFibre pr c : SSet.{u + 1}).obj d) (hx : x.simplex = x'.1)
    (hq : AsSmall.down.map x.hom ≍ q.op) :
    (overPairs pr G i ≫ Φ).app d (z, x) = (familiesMap (moduleFamilyProj k)
      (dgPoints.algebra (G.obj c) ▷ NFin.{u + 1})).app d
        ((dgPointsMap (G.map q)).app d z, (Λ c).app d x') := by
  refine (congrArg (Φ.app d) (overPairs_eq q z x x' hx hq)).trans ?_
  have hr : (dgPoints (G.obj c) : SSet.{u + 1}) ◁ Λ c ≫ familiesMap (moduleFamilyProj k)
      (dgPoints.algebra (G.obj c) ▷ NFin.{u + 1}) = pairsOver pr G c ≫ Φ :=
    (uncurry_eq_familiesMap (q := moduleFamilyProj k)
      (g := dgPoints.algebra (G.obj c) ▷ NFin.{u + 1}) (Λ c)).symm.trans (h.restrict c)
  exact (congrArg (fun t : (dgPoints (G.obj c) : SSet.{u + 1}) ⊗
    (operatorFibre pr c : SSet.{u + 1}) ⟶ moduleFamily k =>
      t.app d ((dgPointsMap (G.map q)).app d z, x')) hr).symm

/-- An object of `T`, over its object of the base. -/
def operatorVertex (A : T) : (operatorFibre pr (pr.obj A).1.unop : SSet.{u + 1}) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ A, (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
    ⟨𝟙 _, (ComposableArrows.ext₀ rfl :
      ((nerveEquiv.symm (op (pr.obj A).1.unop) : ComposableArrows Cᵒᵖ 0)) =
        ComposableArrows.mk₀ A ⋙ pr ⋙ CategoryTheory.Prod.fst _ _)⟩⟩

/-- The family at a simplex over `c` that stands still is that of a sheaf. -/
theorem IsFamilyOver.isCoCartesianEdge_overPairs (h : IsFamilyOver pr G Φ Λ)
    (i : AsSmall.{u + 1} Cᵒᵖ)
    (e : (dgPoints (G.obj (AsSmall.down.obj i).unop) : SSet.{u + 1}) _⦋1⦌)
    (y : (overObj (operatorToSmall pr) i) _⦋0⦌) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((overPairs pr G i ≫ Φ).app _ (e, (overObj (operatorToSmall pr) i).σ 0 y)) := by
  obtain ⟨a, f⟩ := (y : OverSimplex (operatorToSmall pr) i ⦋0⦌)
  obtain ⟨A, rfl⟩ := ComposableArrows.mk₀_surjective (show ComposableArrows T 0 from a)
  have hx := h.app_overPairs (AsSmall.down.map f).unop e
    ((overObj (operatorToSmall pr) i).σ 0 ⟨ComposableArrows.mk₀ A, f⟩)
    ((operatorFibre pr _ : SSet.{u + 1}).σ 0 (operatorVertex (pr := pr) A)) rfl
    (heq_of_eq ((congrArg (· ≫ AsSmall.down.map f) ((down_lastTransition (pr := pr)
      (SimplexCategory.σ 0) (ComposableArrows.mk₀ A)).trans
        (CategoryTheory.Functor.map_id _ _))).trans (Category.id_comp _)))
  rw [hx]
  exact (congrArg (fun w => IsCoCartesianEdge (moduleFamilyProj k)
    ((familiesMap (moduleFamilyProj k) _).app _
      ((dgPointsMap (G.map (AsSmall.down.map f).unop)).app _ e, w)))
        (σ_naturality_apply (Λ _) 0 _)).mpr (isCoCartesianEdge_familiesMap _ _)

/-- The sheaves of a family on the chains over an object. -/
theorem IsFamilyOver.exists_overSheaves (h : IsFamilyOver pr G Φ Λ) (i : AsSmall.{u + 1} Cᵒᵖ) :
    ∃ N : overObj (operatorToSmall pr) i ⟶ QCohTensor (G.obj (AsSmall.down.obj i).unop),
      MonoidalClosed.uncurry (N ≫ (QCohTensor _).ι ≫ fst _ _) = overPairs pr G i ≫ Φ ∧
      N ≫ qcohProj _ = { app := fun _ => ↾fun x => (operatorToNFin pr).app _ x.simplex } := by
  refine exists_hom_coCartesianSections (q := moduleFamilyProj k)
    (g := dgPoints.algebra (G.obj (AsSmall.down.obj i).unop) ▷ NFin.{u + 1}) _ _ ?_
    (h.isCoCartesianEdge_overPairs i)
  rw [Category.assoc, h.comp_proj]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, x⟩ => ?_)
  refine Prod.ext ?_ rfl
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra (G.map
    (AsSmall.down.map (x : OverSimplex (operatorToSmall pr) i d.unop).hom).unop)) d) z :)

omit [Algebra ℚ k] in
/-- Pairs over an object and pullback of points. -/
theorem whiskerLeft_overPairs {i j : AsSmall.{u + 1} Cᵒᵖ} (g : i ⟶ j) :
    _ ◁ (overSimplices (operatorToSmall pr)).map g ≫ overPairs pr G j =
      dgPointsMap (G.map (AsSmall.down.map g).unop) ▷ _ ≫ overPairs pr G i := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, x⟩ => ?_)
  refine Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_)))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((G ⋙ dgPointsFunctor k).map_comp
    (AsSmall.down.map g).unop
    (AsSmall.down.map (x : OverSimplex (operatorToSmall pr) i d.unop).hom).unop) d) z

/-- **A family of modules gives sheaves on the values of all objects over a chain**, naturally. -/
theorem IsFamilyOver.exists_natTrans (h : IsFamilyOver pr G Φ Λ) :
    ∃ α : overSimplices (operatorToSmall pr) ⟶ diagram G, ∀ i,
      MonoidalClosed.uncurry (α.app i ≫ (QCohTensor _).ι ≫ fst _ _) = overPairs pr G i ≫ Φ ∧
      α.app i ≫ qcohProj _ = { app := fun _ => ↾fun x => (operatorToNFin pr).app _ x.simplex } := by
  choose N hN₁ hN₂ using h.exists_overSheaves
  refine ⟨{ app := N, naturality := fun i j g => ?_ }, fun i => ⟨hN₁ i, hN₂ i⟩⟩
  refine coCartesianSections_hom_ext ?_ ?_
  · let g' : overObj (operatorToSmall pr) i ⟶ overObj (operatorToSmall pr) j :=
      (overSimplices (operatorToSmall pr)).map g
    have e : MonoidalClosed.uncurry ((g' ≫ N j) ≫ (QCohTensor _).ι ≫ fst _ _) =
        dgPointsMap (G.map (AsSmall.down.map g).unop) ▷ _ ≫
          MonoidalClosed.uncurry (N i ≫ (QCohTensor _).ι ≫ fst _ _) := by
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hN₁, hN₁, ← Category.assoc,
        ← Category.assoc]
      exact congrArg (· ≫ Φ) (whiskerLeft_overPairs g)
    exact e.trans (uncurry_comp_coCartesianSectionsRestrict (q := moduleFamilyProj k)
      (g := dgPoints.algebra (G.obj (AsSmall.down.obj i).unop) ▷ NFin.{u + 1})
      (dgPointsMap (G.map (AsSmall.down.map g).unop)) (N i)).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hN₂ j)).trans ?_)
    exact ((Category.assoc _ _ _).trans ((congrArg (N i ≫ ·) (pullback_proj _)).trans (hN₂ i))).symm

/-- The sheaves of a coCartesian map over an object are joined by a coCartesian edge. -/
theorem IsFamilyOver.isCoCartesianEdge_overSheaves (h : IsFamilyOver pr G Φ Λ)
    {i : AsSmall.{u + 1} Cᵒᵖ}
    {N : overObj (operatorToSmall pr) i ⟶ QCohTensor (G.obj (AsSmall.down.obj i).unop)}
    (hN : MonoidalClosed.uncurry (N ≫ (QCohTensor _).ι ≫ fst _ _) = overPairs pr G i ≫ Φ)
    (x : OverSimplex (operatorToSmall pr) i ⦋1⦌)
    (hx : pr.IsStronglyCocartesian (pr.map (show ComposableArrows T 1 from x.simplex).hom)
      (show ComposableArrows T 1 from x.simplex).hom) :
    IsCoCartesianEdge (qcohProj _) (N.app (op ⦋1⦌) x) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let D : SSet.{u + 1} := dgPoints (G.obj (AsSmall.down.obj i).unop)
  refine ((isCoCartesianFamily_moduleFamilyProj k).1.isCoCartesianEdge_familiesProj_iff
    (g := dgPoints.algebra (G.obj (AsSmall.down.obj i).unop) ▷ NFin.{u + 1}) _).2 fun z => ?_
  refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr
    (h.isCoCartesianEdge ((overPairs pr G i).app _ (D.σ 0 z, x)) hx
      ⟨(dgPoints.algebra (G.obj (AsSmall.down.obj i).unop)).app _ z, ?_⟩)
  · exact congrArg (fun t : D ⊗ overObj (operatorToSmall pr) i ⟶ moduleFamily k =>
      t.app _ (D.σ 0 z, x)) ((uncurry_eq_familiesMap (q := moduleFamilyProj k)
        (g := dgPoints.algebra (G.obj (AsSmall.down.obj i).unop) ▷ NFin.{u + 1}) N).symm.trans hN)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra (G.map
      (AsSmall.down.map x.hom).unop)) _) _).trans
        (σ_naturality_apply (dgPoints.algebra (G.obj (AsSmall.down.obj i).unop)) 0 z)

/-- **A family of modules is a map into the family of the categories of quasi-coherent sheaves**
with their pullbacks, which keeps coCartesian edges and restricts to the functors of the family. -/
theorem IsFamilyOver.exists_toTotal (h : IsFamilyOver pr G Φ Λ) :
    ∃ Ψ : nerve T ⟶ total G,
      Ψ ≫ QCohFibration.proj G = lift (operatorToSmall pr) (operatorToNFin pr) ∧
      (∀ {A B : T} (φ : A ⟶ B), pr.IsStronglyCocartesian (pr.map φ) φ →
        IsCoCartesianEdge (QCohFibration.proj G) (Ψ.app _ (ComposableArrows.mk₁ φ))) ∧
      ∀ c, Λ c ≫ inclusion G c = (operatorFibre pr c).ι ≫ Ψ := by
  obtain ⟨α, hα⟩ := h.exists_natTrans
  let b := operatorToSmall pr
  obtain ⟨⟨Ψ, hb⟩, hΨ'⟩ := (sectionsEquiv b (diagram G)).surjective α
  have hΨ : ∀ (i : AsSmall.{u + 1} Cᵒᵖ) (m : SimplexCategory) (x : OverSimplex b i m),
      ((diagram G).map x.hom).app (op m)
        ((InfinityCat.Monadicity.Family.ofHom Ψ hb).val m x.simplex) =
      (α.app i).app (op m) x := fun i m x =>
    congrArg (fun β : overSimplices b ⟶ diagram G => (β.app i).app (op m) x) hΨ'
  have hval : ∀ (m : SimplexCategory) (a : (nerve T).obj (op m)),
      (InfinityCat.Monadicity.Family.ofHom Ψ hb).val m a =
        (α.app (lastObj b a)).app (op m) (⟨a, 𝟙 _⟩ : OverSimplex b _ m) := fun m a =>
    (congrArg (fun f => f.app (op m) ((InfinityCat.Monadicity.Family.ofHom Ψ hb).val m a))
      ((diagram G).map_id _).symm).trans (hΨ _ m ⟨a, 𝟙 _⟩)
  refine ⟨Ψ, ?_, fun {A B} φ hφ => ?_, fun c => ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ (hb.trans (lift_fst _ _).symm) ?_
    refine Eq.trans ?_ (lift_snd _ _).symm
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_)
    refine (FurtherNotions.relativeNerveDesc_app (diagramProj G) Ψ hb m.unop a).trans ?_
    refine (congrArg ((qcohProj _).app m) (hval m.unop a)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hα (lastObj b a)).2 m) _
  · let e : Export.RelativeNerveSimplex (diagram G) ⦋1⦌ := Ψ.app _ (ComposableArrows.mk₁ φ)
    have he : e.chain.obj (Fin.last 1) = lastObj b (ComposableArrows.mk₁ φ) :=
      congrArg (fun c : ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) 1 => c.obj (Fin.last 1))
        (InfinityCat.Monadicity.simplexAt_chain Ψ hb (ComposableArrows.mk₁ φ))
    refine InfinityCat.RelativeNerve.isCoCartesianEdge_of_lastValue (diagramProj G) e
      fun {j} f => ?_
    refine (congrArg (IsCoCartesianEdge (qcohProj _)) ?_).mpr
      (h.isCoCartesianEdge_overSheaves (hα j).1
        ⟨ComposableArrows.mk₁ φ, eqToHom he.symm ≫ f⟩ hφ)
    refine Eq.trans ?_ (hΨ j ⦋1⦌ ⟨ComposableArrows.mk₁ φ, eqToHom he.symm ≫ f⟩)
    refine Eq.trans ?_ (InfinityCat.Monadicity.map_map_apply (diagram G) _ f _)
    exact congrArg (((diagram G).map f).app (op ⦋1⦌))
      (InfinityCat.Monadicity.map_eqToHom_lastValue e he he.symm).symm
  · let i : AsSmall.{u + 1} Cᵒᵖ := AsSmall.up.obj (op c)
    have h₁ : (Λ c ≫ inclusion G c) ≫ Export.relativeNerve.proj (diagram G) =
        SSet.const (InfinityCat.Monadicity.objVertex i) :=
      (Category.assoc _ _ _).trans ((congrArg (Λ c ≫ ·)
        (InfinityCat.Monadicity.valueIncl_proj (F := diagram G) i)).trans (comp_const _ _))
    have h₂ : ((operatorFibre pr c).ι ≫ Ψ) ≫ Export.relativeNerve.proj (diagram G) =
        SSet.const (InfinityCat.Monadicity.objVertex i) := by
      refine (Category.assoc _ _ _).trans ((congrArg ((operatorFibre pr c).ι ≫ ·) hb).trans ?_)
      refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_)
      exact congrArg (fun x : ComposableArrows Cᵒᵖ m.unop.len =>
        (x ⋙ AsSmall.up : ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) _)) (operatorToBase_fibre a)
    refine InfinityCat.Monadicity.hom_ext h₁ h₂ fun m a => ?_
    have h₃ : fibreToOver pr c ≫ α.app i = Λ c := by
      refine coCartesianSections_hom_ext ?_ ?_
      · refine Eq.trans ?_ (h.restrict c).symm
        let N : overObj b i ⟶ QCohTensor (G.obj c) := α.app i
        have hN : MonoidalClosed.uncurry (N ≫ (QCohTensor _).ι ≫ fst _ _) =
          overPairs pr G i ≫ Φ := (hα i).1
        have e : MonoidalClosed.uncurry ((fibreToOver pr c ≫ N) ≫ (QCohTensor _).ι ≫ fst _ _) =
            pairsOver pr G c ≫ Φ := by
          rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hN, ← fibreToOver_overPairs]
          exact (Category.assoc _ _ _).symm
        exact e
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hα i).2).trans ?_)
        exact (h.proj c).symm
    have e : lastObj b a.1 = i := congrArg AsSmall.up.obj
      (CategoryTheory.Functor.congr_obj (operatorToBase_fibre a) (Fin.last _))
    have hr : (InfinityCat.Monadicity.Family.ofHom ((operatorFibre pr c).ι ≫ Ψ) h₂).val m a =
        (α.app i).app (op m) ((fibreToOver pr c).app (op m) a) := by
      refine (InfinityCat.Monadicity.map_eqToHom_lastValue
        (InfinityCat.Monadicity.simplexAt Ψ a.1) _ e).symm.trans
          ((hΨ i m ⟨a.1, eqToHom e⟩).trans (congrArg ((α.app i).app (op m)) ?_))
      exact OverSimplex.ext rfl ((eqToHom_map AsSmall.up _).symm.trans (Category.id_comp _).symm)
    refine Eq.trans ?_ hr.symm
    refine (congrArg (fun φ : InfinityCat.Monadicity.Family _ (diagram G) =>
      φ.val m ((Λ c).app (op m) a))
        (InfinityCat.Monadicity.constFamily (diagram G) i).ofHom_toHom).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ (op m)) a).symm

end DerivedGeometry

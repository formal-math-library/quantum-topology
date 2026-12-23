import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.ModuleComplexesHeart
import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartFamilyMap
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift

/-!
# The heart of the modules over one algebra of a diagram

For an index of a diagram of semifree algebras the modules over its algebra with homology in
degree zero alone are, by homology in degree zero, the fibre of the indexed modules.

## Main definitions and results

* `InfinityCat.isEquivalence_nerveMapUp`, `InfinityCat.isIso_nerveFiberLift`.
* `DerivedGeometry.IsDiscreteModule x`: homology in degree zero alone.
* `DerivedGeometry.DiagramRings.isEquivalence_fibreMap`: the comparison on a fibre.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.RelativeLocalization (nerveDownIso nerveFiberLift nerveFiberLift_ι)

namespace InfinityCat

/-- The map of nerves of an equivalence to a category with larger homs is an equivalence. -/
theorem isEquivalence_nerveMapUp {A : Type (u + 1)} [Category.{u} A] {D : Type (u + 1)}
    [Category.{u + 1} D] (G : A ⥤ D) [G.IsEquivalence] : IsEquivalence (nerveMapUp G) := by
  let E : ULiftHom.{u + 1} A ≌ D :=
    (ULiftHom.equiv (C := A) : A ≌ ULiftHom.{u + 1} A).symm.trans G.asEquivalence
  have h : nerveMapUp G = (nerveDownIso (D := A)).inv ≫ nerveMap E.functor := rfl
  rw [h]
  exact (isEquivalence_of_isIso_map _).comp (CoherentNerve.isEquivalence_nerveMap E)

/-- The nerve of a fibre of a functor is the fibre of the map of nerves. -/
instance isIso_nerveFiberLift {D I : Type (u + 1)} [SmallCategory D] [SmallCategory I]
    (p : D ⥤ I) (i : I) : IsIso (nerveFiberLift p i) := by
  suffices ∀ n, Function.Bijective ((nerveFiberLift p i).app (op ⦋n⦌)) by
    have : ∀ d, IsIso ((nerveFiberLift p i).app d) := fun d => by
      obtain ⟨⟨n⟩⟩ := d
      exact (isIso_iff_bijective _).2 (this n)
    exact NatIso.isIso_of_isIso_app _
  refine fun n => ⟨fun c c' h => ?_, fun x => ?_⟩
  · have h' : c ⋙ Functor.Fiber.fiberInclusion = c' ⋙ Functor.Fiber.fiberInclusion :=
      congrArg Subtype.val h
    have he : ∀ {X Y : p.Fiber i} (e : X = Y), Functor.Fiber.fiberInclusion.map (eqToHom e) =
        eqToHom (congrArg (fun Z : p.Fiber i => Functor.Fiber.fiberInclusion.obj Z) e) := by
      rintro X Y rfl
      rfl
    exact CategoryTheory.Functor.ext (fun l => Subtype.ext (Functor.congr_obj h' l)) fun l m f =>
      Functor.Fiber.fiberInclusion.map_injective (by
        refine (Functor.congr_hom h' f).trans (Eq.symm ?_)
        refine (Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (he _) ?_)
        exact (Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) rfl (he _)))
  · let c : ComposableArrows D n := x.1
    have hx : c ⋙ p = (Functor.const _).obj i := by
      refine ((DerivedGeometry.mem_ofSimplex_vertex_iff _ _).1 x.2).trans ?_
      exact CategoryTheory.Functor.ext (fun _ => rfl) fun l m f => by
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact ⟨Functor.Fiber.inducedFunctor hx, Subtype.ext rfl⟩

end InfinityCat

namespace DerivedGeometry

open MappingFamily (family toBase toFamily toFamily_comp)

variable {k : Type u} [CommRing k] {I : Type (u + 1)} [SmallCategory I]
  {g : nerve I ⟶ DGAlgebra k}

/-- An index, as a vertex of the nerve. -/
abbrev indexVertex (a : I) : (nerve I) _⦋0⦌ :=
  nerveEquiv.symm a

/-- A module along a diagram with homology in degree zero alone. -/
def IsDiscreteModule (x : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ n : ℤ, n ≠ 0 → (SemifreePair.ofVertex
    ((toFamily (singleModulesProj k) g).app _ x)).module.toDGModule.HomologyVanishes n

section Fibre

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {a : I}

theorem range_moduleCategoryIncl_le :
    Subcomplex.range (moduleCategoryIncl R) ≤ singleModules k :=
  range_le_fibre _ _ _ (fibre_ι_comp (modProj (algebraVertex R)) _)

variable (hR : algebraVertex R = g.app (op ⦋0⦌) (indexVertex a))

include hR in
theorem range_moduleLift_le :
    Subcomplex.range (lift (Subcomplex.lift (moduleCategoryIncl R) range_moduleCategoryIncl_le)
      (SSet.const (indexVertex a) : moduleCategory R ⟶ nerve I)) ≤
        family (singleModulesProj k) g :=
  MappingFamily.range_lift_le_family _ _ (by
    rw [singleModulesProj, Subcomplex.lift_ι_assoc]
    refine Eq.trans ?_ ((congrArg SSet.const hR).trans (SSet.const_comp _ g).symm)
    rw [Category.assoc,
      show (Mod (algebraVertex R)).ι ≫ moduleFamilyToAlgebra k = SSet.const (algebraVertex R) from
        fibre_ι_comp _ _, comp_const])

/-- The modules over the algebra at an index, among the modules along the diagram over it. -/
noncomputable def moduleFibreLift : moduleCategory R ⟶
    (fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1}) :=
  Subcomplex.lift (Subcomplex.lift _ (range_moduleLift_le hR)) (range_le_fibre _ _ _ (by
    rw [Subcomplex.lift_ι_assoc, lift_snd]))

/-- It is the inclusion of the modules. -/
theorem moduleFibreLift_ι :
    moduleFibreLift hR ≫ (fibre (toBase (singleModulesProj k) g) (indexVertex a)).ι ≫
      toFamily (singleModulesProj k) g ≫ (singleModules k).ι = moduleCategoryIncl R := by
  rw [moduleFibreLift, Subcomplex.lift_ι_assoc, MappingFamily.toFamily, Category.assoc,
    Subcomplex.lift_ι_assoc, lift_fst_assoc, Subcomplex.lift_ι]

include hR in
theorem isIso_moduleFibreLift : IsIso (moduleFibreLift hR) := by
  let w := (fibre (toBase (singleModulesProj k) g) (indexVertex a)).ι ≫
    toFamily (singleModulesProj k) g ≫ (singleModules k).ι
  have h₁ : w ≫ moduleFamilyToAlgebra k = SSet.const (algebraVertex R) := by
    have h : toFamily (singleModulesProj k) g ≫ (singleModules k).ι ≫ moduleFamilyToAlgebra k =
        toBase (singleModulesProj k) g ≫ g := toFamily_comp _ g
    change ((fibre _ _).ι ≫ toFamily (singleModulesProj k) g ≫ (singleModules k).ι) ≫ _ = _
    rw [Category.assoc, Category.assoc]
    refine (congrArg (_ ≫ ·) h).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (fibre_ι_comp _ _))).trans ?_
    exact (SSet.const_comp _ g).trans (congrArg SSet.const hR.symm)
  have h₂ : w ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    change ((fibre _ _).ι ≫ toFamily (singleModulesProj k) g ≫ (singleModules k).ι) ≫ _ = _
    rw [Category.assoc, Category.assoc]
    refine (congrArg (fun φ => _ ≫ toFamily _ g ≫ φ) (fibre_ι_comp _ _)).trans ?_
    simp only [comp_const]
  let w₁ : (fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1}) ⟶
      (Mod (algebraVertex R) : SSet.{u + 1}) := Subcomplex.lift w (range_le_fibre _ _ _ h₁)
  let w₂ : (fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1}) ⟶
      moduleCategory R := Subcomplex.lift w₁ (range_le_fibre _ _ _
    (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ moduleFamilyToNFin k) (Subcomplex.lift_ι w _))).trans h₂))
  have hw : w₂ ≫ moduleCategoryIncl R = w :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (Mod (algebraVertex R)).ι) (Subcomplex.lift_ι w₁ _)).trans
        (Subcomplex.lift_ι w _))
  refine ⟨w₂, ?_, ?_⟩
  · refine (cancel_mono (moduleCategoryIncl R)).1 ?_
    rw [Category.assoc, hw, Category.id_comp]
    exact moduleFibreLift_ι hR
  · refine (cancel_mono (fibre _ _).ι).1 ((cancel_mono (family _ g).ι).1
      (CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono (singleModules k).ι).1 ?_) ?_))
    · have hl := moduleFibreLift_ι hR
      simp only [MappingFamily.toFamily, Category.assoc] at hl
      simp only [Category.assoc, Category.id_comp]
      exact ((congrArg (w₂ ≫ ·) hl).trans hw).trans (by simp only [w, Category.assoc])
    · simp only [Category.assoc, Category.id_comp]
      have hb : moduleFibreLift hR ≫ (fibre (toBase (singleModulesProj k) g) (indexVertex a)).ι ≫
          (family (singleModulesProj k) g).ι ≫ snd _ _ = SSet.const (indexVertex a) := by
        rw [moduleFibreLift, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι_assoc, lift_snd]
      exact ((congrArg (w₂ ≫ ·) hb).trans (comp_const _ _)).trans (fibre_ι_comp _ _).symm

/-- The pair below the lift of a module. -/
theorem ofVertex_moduleFibreLift (M : SemifreeModule R.1.obj) :
    SemifreePair.ofVertex ((toFamily (singleModulesProj k) g).app _
      ((moduleFibreLift hR).app _ (moduleObject R M)).1) = (⟨R, M⟩ : SemifreePair k) := by
  refine (congrArg SemifreePair.ofVertex (Subtype.ext ?_)).trans
    (SemifreePair.ofVertex_toSingle _)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (moduleFibreLift_ι hR) (op ⦋0⦌))
    (moduleObject R M)).trans ?_
  exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app _) (ComposableArrows.ext₀ rfl)

end Fibre

namespace DiagramRings

variable {r : I ⥤ CommAlgCat.{u} k} (D : DiagramRings g r)
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {a : I}
  (hR : algebraVertex R = g.app (op ⦋0⦌) (indexVertex a))

/-- Modules over the homology ring at an index, as indexed modules. -/
noncomputable def indexedAt :
    ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1) ⥤ IndexedModule r where
  obj M := ⟨a, ⟨CommAlgCat.of k R.1.zeroHomology, M⟩, D.isoAt (congrArg algebraOf hR)⟩
  map f := ⟨𝟙 a, ⟨𝟙 _, f.hom.toAddMonoidHom, fun c m => f.hom.map_smul c m⟩, by
    simp [r.map_id]⟩
  map_id _ := IndexedModule.hom_ext rfl fun _ => rfl
  map_comp _ _ := IndexedModule.hom_ext (Category.comp_id _).symm fun _ => rfl

theorem indexedAt_comp_proj :
    D.indexedAt hR ⋙ IndexedModule.proj r = (Functor.const _).obj a :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Modules over the homology ring at an index, in the fibre of the indexed modules. -/
noncomputable def toFibre :
    ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1) ⥤ (IndexedModule.proj r).Fiber a :=
  Functor.Fiber.inducedFunctor (D.indexedAt_comp_proj hR)

theorem isEquivalence_toFibre : (D.toFibre hR).IsEquivalence := by
  have hf : (D.toFibre hR).Faithful := ⟨fun {M N} f f' h => ModuleCat.hom_ext (LinearMap.ext
    fun m => congrArg (fun q : (D.toFibre hR).obj M ⟶ (D.toFibre hR).obj N => q.1.map.map m) h)⟩
  have hF : (D.toFibre hR).Full := ⟨fun {M N} φ => by
    have hb : φ.1.base = 𝟙 a :=
      (@IsHomLift.fac' _ _ _ _ (IndexedModule.proj r) _ _ _ _ (𝟙 a) φ.1 φ.2).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    have hr : φ.1.map.ring = 𝟙 _ := by
      rw [IndexedModule.map_ring_eq, hb]
      refine (congrArg (fun q => (D.isoAt (congrArg algebraOf hR)).inv ≫ q ≫
        (D.isoAt (congrArg algebraOf hR)).hom) (r.map_id a)).trans ?_
      simp
      rfl
    refine ⟨ModuleCat.ofHom ⟨φ.1.map.map.toAddHom, fun c m => ?_⟩,
      Subtype.ext (IndexedModule.hom_ext hb.symm fun _ => rfl)⟩
    refine (φ.1.map.map_smul c m).trans ?_
    rw [hr]
    rfl⟩
  have hE : (D.toFibre hR).EssSurj := ⟨fun z => by
    obtain ⟨⟨b, ⟨S, N⟩, φ⟩, hb⟩ := z
    change b = a at hb
    subst hb
    let ψ : CommAlgCat.of k R.1.zeroHomology ≅ S := (D.isoAt (congrArg algebraOf hR)).symm ≪≫ φ
    let M := (ModuleCat.restrictScalars ψ.hom.hom.toRingHom).obj N
    let f : (D.indexedAt hR).obj M ⟶ ⟨b, ⟨S, N⟩, φ⟩ :=
      ⟨𝟙 b, ⟨ψ.hom, AddMonoidHom.id _, fun _ _ => rfl⟩, by
        refine ((congrArg (· ≫ φ.hom) (r.map_id b)).trans (Category.id_comp _)).trans ?_
        exact (Iso.hom_inv_id_assoc (D.isoAt (congrArg algebraOf hR)) φ.hom).symm⟩
    let f' : (⟨b, ⟨S, N⟩, φ⟩ : IndexedModule r) ⟶ (D.indexedAt hR).obj M :=
      ⟨𝟙 b, ⟨ψ.inv, AddMonoidHom.id _, fun c m =>
        congrArg (· • (show N from m))
          (congrArg (fun q : S ⟶ S => q.hom c) ψ.inv_hom_id).symm⟩, by
        refine ((congrArg (· ≫ (D.isoAt (congrArg algebraOf hR)).hom) (r.map_id b)).trans
          (Category.id_comp _)).trans ?_
        exact (Iso.hom_inv_id_assoc φ (D.isoAt (congrArg algebraOf hR)).hom).symm⟩
    have h₁ : (IndexedModule.proj r).IsHomLift (𝟙 b) f :=
      IsHomLift.of_fac _ _ _ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
    have h₂ : (IndexedModule.proj r).IsHomLift (𝟙 b) f' :=
      IsHomLift.of_fac _ _ _ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact ⟨M, ⟨⟨⟨f, h₁⟩, ⟨f', h₂⟩,
      Subtype.ext (IndexedModule.hom_ext (Category.comp_id _) fun _ => rfl),
      Subtype.ext (IndexedModule.hom_ext (Category.comp_id _) fun _ => rfl)⟩⟩⟩⟩
  exact { }

variable [Algebra ℚ k] {Θ : (family (singleModulesProj k) g : SSet.{u + 1}) ⟶
    nerve (IndexedModule r)}

/-- On a fibre the homology of the modules along the diagram is that of the modules. -/
theorem moduleFibreLift_fibreMap (hΘ : Θ ≫ nerveMap (IndexedModule.proj r) = toBase _ g)
    (hedge : ∀ {x y : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌} (e : Edge x y),
      Θ.app _ e.edge = ComposableArrows.mk₁ (D.homologyHom e)) :
    moduleFibreLift hR ≫ fibreMap Θ hΘ (indexVertex a) =
      moduleHomology R ≫ nerveMapUp (D.toFibre hR) ≫
        nerveFiberLift (IndexedModule.proj r) a := by
  refine (cancel_mono (fibre _ _).ι).1 ?_
  simp only [Category.assoc, nerveFiberLift_ι, Straightening.fibreMap_ι]
  refine nerve_hom_ext_of_edges fun z => ?_
  obtain ⟨P, hP⟩ := exists_eq_moduleObject ((moduleCategory R).δ 1 z)
  obtain ⟨Q, hQ⟩ := exists_eq_moduleObject ((moduleCategory R).δ 0 z)
  obtain ⟨c, hc⟩ := exists_chainMapEdge_eq (R := R) (P := P) (Q := Q) (Edge.mk z hP hQ)
  obtain ⟨h, rfl⟩ := exists_homCycleOfHom_eq c
  obtain rfl : z = (chainMapEdge (R := R) (DGModule.homCycleOfHom h)).edge :=
    congrArg Edge.edge hc
  let f : (⟨R, P⟩ : SemifreePair k) ⟶ ⟨R, Q⟩ := SemifreePair.ofHom h
  let e : Edge _ _ := ((chainMapEdge (R := R) (DGModule.homCycleOfHom h)).map
    (moduleFibreLift hR)).map (fibre (toBase (singleModulesProj k) g) (indexVertex a)).ι
  have hbase : (toBase (singleModulesProj k) g).app _ e.edge = ComposableArrows.mk₁ (𝟙 a) :=
    ((mem_ofSimplex_vertex_iff _ _).1
      ((moduleFibreLift hR).app _ (chainMapEdge (R := R) (DGModule.homCycleOfHom h)).edge).2).trans
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hf : SemifreePair.edge f = ((toFamily (singleModulesProj k) g).app _ e.edge).1 :=
    (SemifreePair.edge_ofHom h).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (moduleFibreLift_ι hR) _) _).symm
  have hfam := ConcreteCategory.congr_hom
    (NatTrans.congr_app (toFamily_comp (singleModulesProj k) g) _) e.edge
  refine (hedge e).trans ((D.mk₁_homologyHom e (𝟙 a) hbase f hf (congrArg algebraOf hR)
    (congrArg algebraOf hR) ?_).trans ?_)
  · exact ((SemifreePair.toAlgebra_edge f).symm.trans (congrArg _ hf)).trans
      (hfam.trans (congrArg (g.app _) hbase))
  · refine Eq.trans ?_ (congrArg (fun q => (nerveMap (Functor.Fiber.fiberInclusion :
        (IndexedModule.proj r).Fiber a ⥤ IndexedModule r)).app (op ⦋1⦌)
      ((nerveMapUp (D.toFibre hR)).app (op ⦋1⦌) q)) (moduleHomology_chainMapEdge _)).symm
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine IndexedModule.hom_ext rfl fun m => ?_
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective m
    rfl

include D in
/-- **On each fibre homology in degree zero is an equivalence from the discrete modules.** -/
theorem isEquivalence_fibreMap (hΘ : Θ ≫ nerveMap (IndexedModule.proj r) = toBase _ g)
    (hedge : ∀ {x y : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌} (e : Edge x y),
      Θ.app _ e.edge = ComposableArrows.mk₁ (D.homologyHom e)) (a : I) :
    InfinityCat.IsEquivalence ((InfinityCat.fullSubcomplex
        (fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1})
        {x | IsDiscreteModule x.1}).ι ≫ fibreMap Θ hΘ (indexVertex a)) := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq (g.app (op ⦋0⦌) (indexVertex a))
  have := isIso_moduleFibreLift hR
  have hiff : ∀ x, x ∈ heartObjects R ↔ IsDiscreteModule ((moduleFibreLift hR).app _ x).1 :=
    fun x => by
    obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
    unfold IsDiscreteModule
    rw [ofVertex_moduleFibreLift hR M]
    exact ⟨fun h n hn => h (0 : Fin 1) n hn, fun h _ n hn => h n hn⟩
  let J : (InfinityCat.fullSubcomplex (moduleCategory R) (heartObjects R) : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex
        (fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1})
        {x | IsDiscreteModule x.1} : SSet.{u + 1}) :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex _ _).ι ≫ moduleFibreLift hR)
      (range_le_fullSubcomplex _ fun x => (hiff _).1 ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  have : IsIso J := by
    refine ⟨Subcomplex.lift ((InfinityCat.fullSubcomplex _ _).ι ≫ inv (moduleFibreLift hR))
      (range_le_fullSubcomplex _ fun y => (hiff _).2 ?_), ?_, ?_⟩
    · rw [show (moduleFibreLift hR).app _ (((InfinityCat.fullSubcomplex _ _).ι ≫
          inv (moduleFibreLift hR)).app _ y) = y.1 by
        rw [← NatTrans.comp_app_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        rfl]
      exact (vertex_mem_fullSubcomplex_iff _).1 y.2
    · refine (cancel_mono (InfinityCat.fullSubcomplex _ _).ι).1 ?_
      simp [J]
    · refine (cancel_mono (InfinityCat.fullSubcomplex _ _).ι).1 ?_
      simp [J]
  have hE := isEquivalence_heart_moduleHomology R
  have : (D.toFibre hR).IsEquivalence := D.isEquivalence_toFibre hR
  have hG := isEquivalence_nerveMapUp (D.toFibre hR)
  obtain ⟨hG₁, hG₂, -⟩ := id hG
  have : Quasicategory (fibre (nerveMap (IndexedModule.proj r)) (indexVertex a) :
      SSet.{u + 1}) := quasicategory_of_iso (asIso (nerveFiberLift (IndexedModule.proj r) a))
  have := hE.1
  have : Quasicategory (InfinityCat.fullSubcomplex
      (fibre (toBase (singleModulesProj k) g) (indexVertex a) : SSet.{u + 1})
      {x | IsDiscreteModule x.1} : SSet.{u + 1}) := quasicategory_of_iso (asIso J)
  refine InfinityCat.IsEquivalence.of_comp_left (isEquivalence_of_isIso_map J) ?_
  rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, D.moduleFibreLift_fibreMap hR hΘ hedge,
    ← Category.assoc]
  exact hE.comp (hG.comp (isEquivalence_of_isIso_map _))

end DiagramRings

end DerivedGeometry

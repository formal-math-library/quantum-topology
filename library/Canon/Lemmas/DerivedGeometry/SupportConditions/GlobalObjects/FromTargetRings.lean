import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.KoszulModel
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ExteriorFlat
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelModules
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.PointRingsOverModels
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictLevelPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.TransportedClasses

/-!
# The rings of points transported to the levels

Points over the models of algebras `C` that are transported along the maps `C → L` to the level
algebras make the rings of their targets the classical fibres `C / γ (ker ε)`.  So the classes of
the transport are surjective on rings, and where the kernels of `ε` generate, so do theirs.
Transports along invertible homotopies do not change this.

## Main results

* `DerivedGeometry.SupportConditions.bijective_classes_of_lift`: invertible transports.
* `DerivedGeometry.SupportConditions.surjective_and_ker_fromTarget_classes`: transports to the
  levels.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

/-- Generation of ideals passes to preimages along a square of bijections. -/
theorem Ideal.comap_le_map_of_comm {S₀ S₁ C₀ C₁ : Type u} [CommRing S₀] [CommRing S₁]
    [CommRing C₀] [CommRing C₁] (f : S₀ →+* S₁) (c : C₀ →+* C₁) (β₀ : S₀ →+* C₀) (β₁ : S₁ →+* C₁)
    (hβ₀ : Function.Surjective β₀) (hβ₁ : Function.Bijective β₁)
    (h : ∀ x, β₁ (f x) = c (β₀ x)) {I₀ : Ideal C₀} {I₁ : Ideal C₁} (hI : I₁ ≤ I₀.map c) :
    I₁.comap β₁ ≤ (I₀.comap β₀).map f := by
  have e : ((I₀.comap β₀).map f).map β₁ = I₀.map c := by
    rw [Ideal.map_map, show β₁.comp f = c.comp β₀ from RingHom.ext h, ← Ideal.map_map,
      Ideal.map_comap_of_surjective β₀ hβ₀]
  exact (Ideal.comap_mono (hI.trans e.ge)).trans (Ideal.comap_map_of_bijective β₁ hβ₁).le

namespace DerivedGeometry.SupportConditions

section Bijective

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [SmallCategory J]

/-- Kernels generated from earlier ones stay so after a bijective natural map. -/
theorem ker_comp_le_map {F G H : J ⥤ CommAlgCat.{u} k} (β : F ⟶ G) (φ : G ⟶ H)
    (hβ : ∀ j, Function.Bijective (β.app j).hom) {a b : J} (f : a ⟶ b)
    (hφ : RingHom.ker (φ.app b).hom ≤ (RingHom.ker (φ.app a).hom).map (G.map f).hom) :
    RingHom.ker (β.app b ≫ φ.app b).hom ≤
      (RingHom.ker (β.app a ≫ φ.app a).hom).map (F.map f).hom :=
  fun _ hx => Ideal.comap_le_map_of_comm (F.map f).hom.toRingHom (G.map f).hom.toRingHom
    (β.app a).hom.toRingHom (β.app b).hom.toRingHom (hβ a).2 (hβ b)
    (fun x => congrArg (fun m : F.obj a ⟶ G.obj b => m.hom x) (β.naturality f)) hφ hx

/-- The arrow below an edge with an inverse is an isomorphism. -/
theorem isIso_arrowBelow_of_invStruct {C : Type (u + 1)} [Category.{u} C] {B : SSet.{u + 1}}
    (π : B ⟶ nerve C) {s t : B _⦋0⦌} {d : Edge s t} (I : d.InvStruct) :
    IsIso (arrowBelow π d) :=
  ⟨arrowBelow π I.inv, (arrowBelow_comp (p := π) I.homInvId).trans (arrowBelow_id s),
    (arrowBelow_comp (p := π) I.invHomId).trans (arrowBelow_id t)⟩

/-- Generation of ideals passes to images along a square. -/
theorem map_le_map_map_of_comm {B₀ B₁ C₀ C₁ : CommAlgCat.{u} k} (f : B₀ ⟶ B₁) (c : C₀ ⟶ C₁)
    (γ₀ : B₀ ⟶ C₀) (γ₁ : B₁ ⟶ C₁) (h : f ≫ γ₁ = γ₀ ≫ c) {I₀ : Ideal B₀} {I₁ : Ideal B₁}
    (hI : I₁ ≤ I₀.map f.hom) : I₁.map γ₁.hom ≤ (I₀.map γ₀.hom).map c.hom := by
  refine (Ideal.map_mono hI).trans (le_of_eq ?_)
  rw [Ideal.map_mapₐ, Ideal.map_mapₐ]
  exact congrArg (fun m : B₀ ⟶ C₁ => Ideal.map m.hom I₀) h

/-- An arrow with the image of an edge over an isomorphism is bijective. -/
theorem bijective_of_mk₁_eq {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    {X Y : CommAlgCat.{u} k} (g : X ⟶ Y) {s t : B _⦋0⦌} (d : Edge s t)
    (h : ComposableArrows.mk₁ g = π.app _ d.edge) [IsIso (arrowBelow π d)] :
    Function.Bijective g.hom := by
  have h' : Arrow.mk g = Arrow.mk (arrowBelow π d) :=
    ComposableArrows.arrowEquiv.symm.injective (h.trans (mk₁_arrowBelow π d).symm)
  have hg : IsIso g :=
    (MorphismProperty.isomorphisms _).arrow_mk_iso_iff (eqToIso h') |>.2 ‹_›
  exact ConcreteCategory.bijective_of_isIso g

variable (U : Prestack k) [Quasicategory U.points]

/-- **The classes of a lift of an invertible homotopy are bijective on rings.** -/
theorem bijective_classes_of_lift [Algebra ℚ k] {η : nerve J ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hη : IsInvertibleTransformation η) {z z' : nerve J ⟶ U.points}
    (H : nerve J ⊗ Δ[1] ⟶ U.points) (h₀ : ι₀ ≫ H = z) (h₁ : ι₁ ≫ H = z') (hH : H ≫ U.proj = η)
    (j : J) :
    Function.Bijective ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map
      ((componentClassTransformation H h₀ h₁).app j)).hom := by
  have := animatedAlgebras.quasicategory k
  let d := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ η))
  obtain ⟨I⟩ := (isInvertibleEdge_iff_edge d).1 (hη (nerveEquiv.symm j))
  have : IsIso (arrowBelow (animatedAlgebras.piZero k) d) := isIso_arrowBelow_of_invStruct _ I
  refine bijective_of_mk₁_eq (animatedAlgebras.piZero k) _ d ?_
  rw [mk₁_indexFunctor_map_componentClassTransformation (animatedAlgebras.piZero k) H h₀ h₁ j, hH]
  rfl

end Bijective

variable {k : Type u} [Field k] [CharZero k]

/-- The values of the model of an algebra are natural. -/
theorem zeroHomologyValueEquiv_resolutionMap {B C : CommAlgCat.{u} k} (f : B ⟶ C)
    (hB : IsHomologyBijective (resolutionProj ((degreeZeroAlgebras k).obj B)))
    (hC : IsHomologyBijective (resolutionProj ((degreeZeroAlgebras k).obj C))) (x) :
    zeroHomologyValueEquiv hC (CommDGAlgCat.zeroHomologyMap
        (resolutionMap ((degreeZeroAlgebras k).map f)) x) =
      f.hom (zeroHomologyValueEquiv hB x) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (fun m => m.hom.toAlgHom z.1)
    (resolutionMap_proj ((degreeZeroAlgebras k).map f))

variable {B C : CommAlgCat.{u} k}

theorem isHomologyBijective_resolutionProj_discrete (C : CommAlgCat.{u} k) :
    IsHomologyBijective (resolutionProj ((degreeZeroAlgebras k).obj C)) :=
  isHomologyBijective_resolutionProj_of_exact fun m hm a ha _ =>
    ⟨0, by rw [map_zero, CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) hm.ne ha]⟩

theorem bijective_zeroHomologyMap_resolutionProj_levelAlgebra {A : CommAlgCat.{u} k} (ε : B ⟶ A)
    (γ : B ⟶ C) :
    Function.Bijective (CommDGAlgCat.zeroHomologyMap
      (resolutionProj (levelAlgebra k ε.hom γ.hom))) :=
  CommDGAlgCat.bijective_zeroHomologyMap_of_isHomologyBijective
    (isHomologyBijective_resolutionProj_of_exact fun m hm a ha _ =>
      ⟨0, by rw [map_zero, eq_zero_of_mem_exteriorDeg k _ _ hm ha]⟩)

/-- The map to a level is the map to the classical fibre on homology in degree zero. -/
theorem zeroHomologyMap_resolutionMap_fromTarget {A : CommAlgCat.{u} k} (ε : B ⟶ A) (γ : B ⟶ C)
    (x : (semifreeResolution ((degreeZeroAlgebras k).obj C)).zeroHomology) :
    CommDGAlgCat.zeroHomologyMap (resolutionProj (levelAlgebra k ε.hom γ.hom))
        (CommDGAlgCat.zeroHomologyMap (resolutionMap (fromTarget ε.hom γ.hom)) x) =
      exteriorZeroHomology k _ _ (ClassicalFibre.mk ε.hom γ.hom
        (zeroHomologyValueEquiv (isHomologyBijective_resolutionProj_discrete C) x)) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [exteriorZeroHomology_apply]
  refine congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext ?_)
  exact congrArg (fun m => m.hom.toAlgHom z.1) (resolutionMap_proj (fromTarget ε.hom γ.hom))

variable {K : SSet.{u + 1}} (q : K ⟶ animatedAlgebras k) {a b : K _⦋0⦌}

/-- The value at a point over the model of an algebra. -/
def modelValue (ha : q.app _ a = (toAnimated k).app _ (algebraVertex
      ((semifreeResolutionMaps k).obj ((degreeZeroAlgebras k).obj C)))) :
    (indexFunctor (q ≫ animatedAlgebras.piZero k)).obj
      (SSet.Truncated.HomotopyCategory.mk a) ≃ₐ[k] C :=
  (CommAlgCat.algEquivOfIso (ringIsoOfModel q ha)).trans
    (zeroHomologyValueEquiv (isHomologyBijective_resolutionProj_discrete C))

/-- The values are natural along classes over the edges of models of maps. -/
theorem modelValue_naturality
    (ha : q.app _ a = (toAnimated k).app _ (algebraVertex
      ((semifreeResolutionMaps k).obj ((degreeZeroAlgebras k).obj B))))
    (hb : q.app _ b = (toAnimated k).app _ (algebraVertex
      ((semifreeResolutionMaps k).obj ((degreeZeroAlgebras k).obj C))))
    (g : (indexFunctor (q ≫ animatedAlgebras.piZero k)).obj
        (SSet.Truncated.HomotopyCategory.mk a) ⟶
      (indexFunctor (q ≫ animatedAlgebras.piZero k)).obj
        (SSet.Truncated.HomotopyCategory.mk b)) (f : B ⟶ C)
    (hg : ComposableArrows.mk₁ g = (animatedAlgebras.piZero k).app _ ((algebraEdge
      (R := (semifreeResolutionMaps k).obj ((degreeZeroAlgebras k).obj B))
      (S := (semifreeResolutionMaps k).obj ((degreeZeroAlgebras k).obj C))
      (resolutionMap ((degreeZeroAlgebras k).map f))).map (toAnimated k)).edge) (x) :
    modelValue q hb (g.hom x) = f.hom (modelValue q ha x) :=
  (congrArg (zeroHomologyValueEquiv (isHomologyBijective_resolutionProj_discrete C))
    (algEquivOfIso_apply_of_comp (map_comp_ringIsoOfModel q ha hb g _ hg) x)).trans
      (zeroHomologyValueEquiv_resolutionMap f (isHomologyBijective_resolutionProj_discrete B)
        (isHomologyBijective_resolutionProj_discrete C)
        (CommAlgCat.algEquivOfIso (ringIsoOfModel q ha) x))

/-- **A class over the map to a level** is surjective, with kernel that of the classical fibre. -/
theorem surjective_and_ker_of_fromTarget {A : CommAlgCat.{u} k} (ε : B ⟶ A) (γ : B ⟶ C)
    (ha : q.app _ a = (toAnimated k).app _ (algebraVertex
      ((semifreeResolutionMaps k).obj ((degreeZeroAlgebras k).obj C))))
    (hb : q.app _ b = (toAnimated k).app _ (algebraVertex
      ((semifreeResolutionMaps k).obj (levelAlgebra k ε.hom γ.hom))))
    (g : (indexFunctor (q ≫ animatedAlgebras.piZero k)).obj
        (SSet.Truncated.HomotopyCategory.mk a) ⟶
      (indexFunctor (q ≫ animatedAlgebras.piZero k)).obj
        (SSet.Truncated.HomotopyCategory.mk b))
    (hg : ComposableArrows.mk₁ g = (animatedAlgebras.piZero k).app _ ((algebraEdge
      (R := (semifreeResolutionMaps k).obj ((degreeZeroAlgebras k).obj C))
      (S := (semifreeResolutionMaps k).obj (levelAlgebra k ε.hom γ.hom))
      (resolutionMap (fromTarget ε.hom γ.hom))).map (toAnimated k)).edge) :
    Function.Surjective g.hom ∧ RingHom.ker g.hom =
      ((RingHom.ker ε.hom).map γ.hom).comap (modelValue q ha).toRingEquiv.toRingHom := by
  let α' := CommAlgCat.algEquivOfIso (ringIsoOfModel q hb)
  have hp := bijective_zeroHomologyMap_resolutionProj_levelAlgebra ε γ
  let e := exteriorZeroHomology k (ClassicalFibre ε.hom γ.hom) (Conormal ε.hom γ.hom)
  have key : ∀ x, CommDGAlgCat.zeroHomologyMap (resolutionProj (levelAlgebra k ε.hom γ.hom))
      (α' (g.hom x)) = e (ClassicalFibre.mk ε.hom γ.hom (modelValue q ha x)) := fun x =>
    (congrArg (CommDGAlgCat.zeroHomologyMap (resolutionProj (levelAlgebra k ε.hom γ.hom)))
      (algEquivOfIso_apply_of_comp (map_comp_ringIsoOfModel q ha hb g _ hg) x)).trans
        (zeroHomologyMap_resolutionMap_fromTarget ε γ
          (CommAlgCat.algEquivOfIso (ringIsoOfModel q ha) x))
  refine ⟨fun y => ?_, Ideal.ext fun x => ?_⟩
  · obtain ⟨c, hc⟩ := e.surjective
      (CommDGAlgCat.zeroHomologyMap (resolutionProj (levelAlgebra k ε.hom γ.hom)) (α' y))
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨(modelValue q ha).symm c, α'.injective (hp.1 ((key _).trans ?_))⟩
    rw [AlgEquiv.apply_symm_apply]
    exact hc
  · exact (((map_eq_zero_iff α' α'.injective).symm.trans
      (map_eq_zero_iff (CommDGAlgCat.zeroHomologyMap
        (resolutionProj (levelAlgebra k ε.hom γ.hom))) hp.1).symm).trans
        (((iff_of_eq (congrArg (· = 0) (key x))).trans (map_eq_zero_iff e e.injective)).trans
          Ideal.Quotient.eq_zero_iff_mem))

variable {J : Type (u + 1)} [SmallCategory J] {FA FB FC : J ⥤ CommAlgCat.{u} k} (ε : FB ⟶ FA)
  (γ : FB ⟶ FC)

omit [CharZero k] in
/-- The component of a strict homotopy of models is the edge of its map. -/
theorem yonedaEquiv_component_modelPoints {F G : J ⥤ ULiftHom.{u + 1} (SemifreeAlgebraMaps k)}
    (c : F ⟶ G) (j : J) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
        InfinityCat.nerveHomotopy c ≫ modelPoints k) =
      ((algebraEdge (c.app j).down.hom).map (toAnimated k)).edge := by
  rw [← Category.assoc _ (InfinityCat.nerveHomotopy c), SSet.yonedaEquiv_comp,
    component_nerveHomotopy]
  refine congrArg ((toAnimated k).app (op ⦋1⦌)) ?_
  exact congrArg (fun y => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ y))
    (ComposableArrows.ext₁
      (F := ComposableArrows.mk₁ (c.app j) ⋙ ULiftHom.down ⋙ algebraConstantForms k)
      rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The vertices of a family over a strict diagram of models are those of its algebras. -/
theorem app_mk₀_of_semifreeDiagram {K B : SSet.{u + 1}} (Θ : DGAlgebra k ⟶ B) (q : K ⟶ B)
    (M : J ⥤ CommDGAlgCat.{u} k) {w : nerve J ⟶ K}
    (hw : w ≫ q = nerveMap (M ⋙ modelFunctor k) ≫ semifreeDiagram k ≫ Θ) (j : J) :
    q.app (op ⦋0⦌) (w.app _ (ComposableArrows.mk₀ j)) =
      Θ.app _ (algebraVertex ((semifreeResolutionMaps k).obj (M.obj j))) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hw (op ⦋0⦌))
    (ComposableArrows.mk₀ j)).trans (congrArg (Θ.app (op ⦋0⦌)) ?_)
  exact congrArg (fun y => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 0 ⋙ y))
    (ComposableArrows.ext₀ (F := (ComposableArrows.mk₀ j ⋙ M ⋙ modelFunctor k) ⋙ ULiftHom.down ⋙
      algebraConstantForms k)
      (G := nerveEquiv.symm ((semifreeResolutionMaps k).obj (M.obj j))) rfl)

/-- The edges of a family over a strict diagram of models are those of its maps. -/
theorem app_mk₁_of_semifreeDiagram {K B : SSet.{u + 1}} (Θ : DGAlgebra k ⟶ B) (q : K ⟶ B)
    (M : J ⥤ CommDGAlgCat.{u} k) {w : nerve J ⟶ K}
    (hw : w ≫ q = nerveMap (M ⋙ modelFunctor k) ≫ semifreeDiagram k ≫ Θ) {a b : J} (f : a ⟶ b) :
    q.app (op ⦋1⦌) ((nerve.edgeMk f).map w).edge =
      Θ.app _ (algebraEdge (R := (semifreeResolutionMaps k).obj (M.obj a))
        (S := (semifreeResolutionMaps k).obj (M.obj b)) (resolutionMap (M.map f))).edge := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hw (op ⦋1⦌))
    (ComposableArrows.mk₁ f)).trans (congrArg (Θ.app (op ⦋1⦌)) ?_)
  exact congrArg (fun y => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ y))
    (ComposableArrows.ext₁
      (F := (ComposableArrows.mk₁ f ⋙ M ⋙ modelFunctor k) ⋙ ULiftHom.down ⋙
        algebraConstantForms k)
      (G := ComposableArrows.mk₁ (algebraMapHom
        (R := (semifreeResolutionMaps k).obj (M.obj a))
        (S := (semifreeResolutionMaps k).obj (M.obj b)) (resolutionMap (M.map f))))
      rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable {U : Prestack k} [Quasicategory U.points] {w Z : nerve J ⟶ U.points}

/-- **The classes of a lift along the maps to the levels** are surjective on rings, with kernels
generated along `f` when those of `ε` are. -/
theorem surjective_and_ker_fromTarget_classes
    (hw : w ≫ U.proj = nerveMap (FC ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (hZ : Z ≫ U.proj = nerveMap (levelDiagram ε γ ⋙ modelFunctor k) ≫ modelPoints k)
    (H : nerve J ⊗ Δ[1] ⟶ U.points) (h₀ : ι₀ ≫ H = w) (h₁ : ι₁ ≫ H = Z)
    (hH : H ≫ U.proj = InfinityCat.nerveHomotopy
      (Functor.whiskerRight (fromTargetNat ε γ) (modelFunctor k)) ≫ modelPoints k) :
    (∀ j, Function.Surjective ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map
      ((componentClassTransformation H h₀ h₁).app j)).hom) ∧
    ∀ {a b : J} (f : a ⟶ b),
      RingHom.ker (ε.app b).hom ≤ (RingHom.ker (ε.app a).hom).map (FB.map f).hom →
      RingHom.ker ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map
          ((componentClassTransformation H h₀ h₁).app b)).hom ≤
        (RingHom.ker ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map
          ((componentClassTransformation H h₀ h₁).app a)).hom).map
            ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map
              ((nerveClasses w).map f)).hom := by
  let D := degreeZeroAlgebras k
  have ha := app_mk₀_of_semifreeDiagram (toAnimated k) U.proj (FC ⋙ D) hw
  have hb := app_mk₀_of_semifreeDiagram (toAnimated k) U.proj (levelDiagram ε γ) hZ
  have h := fun j => surjective_and_ker_of_fromTarget U.proj (ε.app j) (γ.app j) (ha j)
    (hb j) ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map
      ((componentClassTransformation H h₀ h₁).app j))
    (mk₁_indexFunctor_map_of_lift (animatedAlgebras.piZero k) H h₀ h₁ hH j
      (yonedaEquiv_component_modelPoints
        (Functor.whiskerRight (fromTargetNat ε γ) (modelFunctor k)) j))
  refine ⟨fun j => (h j).1, fun {a b} f hf => ?_⟩
  refine (h b).2.le.trans (le_trans ?_ (Ideal.map_mono (h a).2.ge))
  refine Ideal.comap_le_map_of_comm _ (FC.map f).hom.toRingHom _ _
    (modelValue U.proj (ha a)).surjective (modelValue U.proj (ha b)).bijective
    (fun x => modelValue_naturality U.proj (ha a) (ha b) _ (FC.map f) ?_ x) ?_
  · exact ((congrArg ComposableArrows.mk₁ (indexFunctor_map _ _)).trans
      (mk₁_arrowBelow _ _)).trans (congrArg ((animatedAlgebras.piZero k).app _)
        (app_mk₁_of_semifreeDiagram (toAnimated k) U.proj (FC ⋙ D) hw f))
  · exact map_le_map_map_of_comm (FB.map f) (FC.map f) (γ.app a) (γ.app b)
      (γ.naturality f) hf

end DerivedGeometry.SupportConditions

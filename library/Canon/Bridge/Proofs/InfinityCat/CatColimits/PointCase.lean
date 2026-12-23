import Canon.Bridge.Proofs.InfinityCat.CatColimits.TransportFibrations
import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConePoint
import Canon.Bridge.Proofs.InfinityCat.CoherentNerveHom.Comparison
import Canon.Lemmas.InfinityCat.CatColimits.PointElements
import Canon.Lemmas.InfinityCat.CatColimits.TransportCocone
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# Cocones over a single infinity-category

The cocones with apex `T` under a diagram on a point form the mapping space from its value to `T`
of the infinity-category of infinity-categories.  Every map out of the elements over a point
inverts the transport edges and restriction to the value is an equivalence; followed by the
comparison of the mapping object with the mapping space this is the map from maps out of elements
to cocones.  So the latter is an equivalence over a point.

## Main definitions and results

* `InfinityCat.cylinderCocones`, `InfinityCat.pointCocones`: the mapping space as cocones.
* `InfinityCat.isEquivalence_toCocones_point`.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.3.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve
open MonoidalClosed (pre)
open CoherentNerve.StrictCone (pointVertex)
open SSet.coneSlice (point)

namespace InfinityCat

section Swap

/-- The time coordinate first. -/
noncomputable abbrev timeFirst (N Z : SSet.{w + 1}) : (N ⊗ Z) ⊗ Δ[1] ⟶ Δ[1] ⊗ Z :=
  lift (snd _ _) (fst _ _ ≫ snd _ _)

/-- A point inserted in a cylinder. -/
noncomputable abbrev timeInsert {N : SSet.{w + 1}} (a : N _⦋0⦌) (Z : SSet.{w + 1}) :
    Δ[1] ⊗ Z ⟶ (N ⊗ Z) ⊗ Δ[1] :=
  lift (lift (SSet.const a) (snd _ _)) (fst _ _)

theorem timeInsert_timeFirst {N : SSet.{w + 1}} (a : N _⦋0⦌) (Z : SSet.{w + 1}) :
    timeInsert a Z ≫ timeFirst N Z = 𝟙 _ :=
  rfl

theorem timeFirst_timeInsert {N : SSet.{w + 1}} (a : N _⦋0⦌)
    (hN : ∀ d, Subsingleton (N.obj d)) (Z : SSet.{w + 1}) :
    timeFirst N Z ≫ timeInsert a Z = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact Prod.ext (Prod.ext ((hN d).elim _ _) rfl) rfl

/-- The cylinder of a map into a mapping space, with time last, has constant ends. -/
theorem timeFirst_ends (N : SSet.{w + 1}) {X Z : SSet.{w + 1}} {x y : X _⦋0⦌}
    (k : Z ⟶ SSet.homSpace X x y) :
    ι₀ ≫ timeFirst N Z ≫ homSpaceCylinder k = SSet.const x ∧
      ι₁ ≫ timeFirst N Z ≫ homSpaceCylinder k = SSet.const y := by
  refine ⟨?_, ?_⟩
  · have h : ι₀ ≫ timeFirst N Z =
        snd N Z ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) := rfl
    rw [← Category.assoc, h, Category.assoc, lift_const_zero_homSpaceCylinder, comp_const]
  · have h : ι₁ ≫ timeFirst N Z =
        snd N Z ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) := rfl
    rw [← Category.assoc, h, Category.assoc, lift_const_one_homSpaceCylinder, comp_const]

/-- A cylinder over a point with constant ends is that of a map into the mapping space. -/
theorem exists_timeInsert_eq {N X Z : SSet.{w + 1}} (a : N _⦋0⦌) {x y : X _⦋0⦌}
    (G : (N ⊗ Z) ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ G = SSet.const x) (h₁ : ι₁ ≫ G = SSet.const y) :
    ∃ k : Z ⟶ SSet.homSpace X x y, homSpaceCylinder k = timeInsert a Z ≫ G := by
  refine exists_homSpaceCylinder_eq _ ?_ ?_
  · have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ timeInsert a Z =
        lift (SSet.const a) (𝟙 Z) ≫ ι₀ := rfl
    rw [← Category.assoc, h, Category.assoc, h₀, comp_const]
  · have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ timeInsert a Z =
        lift (SSet.const a) (𝟙 Z) ≫ ι₁ := rfl
    rw [← Category.assoc, h, Category.assoc, h₁, comp_const]

end Swap

section Cylinder

variable {N : SSet.{w + 1}} {q : N ⟶ CatInfty.{w}} {x : CatInfty.{w} _⦋0⦌}
  (hq : q = SSet.const x) (T : CatObj.{w})

/-- The mapping space from the value of a constant diagram to the apex, as cocones. -/
noncomputable def cylinderCocones :
    SSet.homSpace CatInfty.{w} x (CoherentNerve.vertexOf (C := CatObj.{w}) T) ⟶
      sliceOver (apexMap T) q :=
  sliceOver.hom (timeFirst N _ ≫ homSpaceCylinder (𝟙 _)) (stdSimplex.isTerminalObj₀.from _)
    ((timeFirst_ends _ (𝟙 _)).1.trans ((comp_const _ _).symm.trans
      (congrArg (fst _ _ ≫ ·) hq.symm)))
    ((timeFirst_ends _ (𝟙 _)).2.trans ((comp_const _ _).symm.trans
      (congrArg (snd _ _ ≫ ·) (comp_const _ _).symm)))

/-- Families of cocones with equal cylinders are equal. -/
theorem sliceOverHom_congr {W : SSet.{w + 1}} {G G' : (N ⊗ W) ⊗ Δ[1] ⟶ CatInfty.{w}}
    {c c' : W ⟶ Δ[0]} {h₀ : ι₀ ≫ G = fst N W ≫ q} {h₁ : ι₁ ≫ G = snd N W ≫ c ≫ apexMap T}
    {h₀' : ι₀ ≫ G' = fst N W ≫ q} {h₁' : ι₁ ≫ G' = snd N W ≫ c' ≫ apexMap T}
    (h : G = G') : sliceOver.hom G c h₀ h₁ = sliceOver.hom G' c' h₀' h₁' := by
  subst h
  obtain rfl : c = c' := stdSimplex.isTerminalObj₀.hom_ext _ _
  rfl

/-- On a point the mapping space is all the cocones. -/
theorem isIso_cylinderCocones (a : N _⦋0⦌) (hN : ∀ d, Subsingleton (N.obj d)) :
    IsIso (cylinderCocones hq T) := by
  let Z := sliceOver (apexMap T) q
  obtain ⟨G, h₀, h₁, hG⟩ := sliceOver.exists_hom_eq (𝟙 Z)
  obtain ⟨k, hk⟩ := exists_timeInsert_eq (x := x)
    (y := CoherentNerve.vertexOf (C := CatObj.{w}) T) a G
    (h₀.trans ((congrArg (fst _ _ ≫ ·) hq).trans (comp_const _ _)))
    (h₁.trans ((congrArg (snd _ _ ≫ ·) (comp_const _ _)).trans (comp_const _ _)))
  refine ⟨k, homSpaceCylinder_injective ?_, ?_⟩
  · have e : (N ◁ cylinderCocones hq T) ▷ Δ[1] ≫ G =
        timeFirst _ _ ≫ homSpaceCylinder (𝟙 _) := by
      have e' : cylinderCocones hq T ≫ sliceOver.hom G _ h₀ h₁ = cylinderCocones hq T :=
        (congrArg (cylinderCocones hq T ≫ ·) hG).trans (Category.comp_id _)
      exact sliceOver.hom_inj
        ((sliceOver.comp_hom (cylinderCocones hq T) G _ h₀ h₁).symm.trans e')
    refine (homSpaceCylinder_comp _ _).trans ((congrArg (Δ[1] ◁ _ ≫ ·) hk).trans ?_)
    exact (rfl : _ = timeInsert a _ ≫ (N ◁ cylinderCocones hq T) ▷ Δ[1] ≫ G).trans
        ((congrArg (timeInsert a _ ≫ ·) e).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) (timeInsert_timeFirst _ _)).trans (Category.id_comp _))))
  · refine ((sliceOver.comp_hom k _ _ _ _).trans (sliceOverHom_congr T ?_)).trans hG
    refine (rfl : _ = timeFirst N Z ≫ Δ[1] ◁ k ≫ homSpaceCylinder
      (𝟙 (SSet.homSpace CatInfty.{w} x (CoherentNerve.vertexOf (C := CatObj.{w}) T)))).trans ?_
    refine (congrArg (timeFirst _ _ ≫ ·) (((homSpaceCylinder_comp k (𝟙 _)).symm.trans
      (congrArg homSpaceCylinder (Category.comp_id k))).trans hk)).trans ?_
    rw [← Category.assoc, timeFirst_timeInsert a hN, Category.id_comp]

end Cylinder

variable {K : SSet.{w}} (p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}) (T : CatObj.{w})
  (s : (Δ[0] : SSet.{w}) ⟶ K)

/-- The infinity-category at the point, as a vertex. -/
noncomputable abbrev pointValue : CatInfty.{w} _⦋0⦌ :=
  (overDiagram p (Over.mk s)).app _ ⟨pointVertex⟩

/-- A diagram on a point is constant. -/
theorem overDiagram_point : overDiagram p (Over.mk s) = SSet.const (pointValue p s) :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z =>
    (CoherentNerve.StrictCone.app_eq_degenerate (overDiagram p (Over.mk s)) z.down).trans
      (congrArg (fun φ : d.unop ⟶ ⦋0⦌ => CatInfty.{w}.map φ.op (pointValue p s))
        (SimplexCategory.isTerminalZero.hom_ext _ _)))

/-- The mapping space from the value to the apex. -/
noncomputable abbrev pointCaseHom : SSet.{w + 1} :=
  SSet.homSpace CatInfty.{w} (pointValue p s) (CoherentNerve.vertexOf (C := CatObj.{w}) T)

/-- The mapping object from the value to the apex. -/
noncomputable abbrev pointCaseHomObject : SSet.{w + 1} :=
  coneSlice.homSpace (pointValue p s) (CoherentNerve.vertexOf (C := CatObj.{w}) T)

/-- The point, as the shape of the diagram. -/
noncomputable abbrev pointShape : SSet.{w + 1} :=
  SSet.uliftFunctor.{w + 1, w}.obj (Over.mk s).left

/-- The vertex of the shape of the diagram. -/
noncomputable abbrev shapeVertex : (pointShape s) _⦋0⦌ :=
  ⟨pointVertex⟩

/-- The mapping space from the value to the apex, as cocones. -/
noncomputable abbrev pointCocones :
    pointCaseHom p T s ⟶ sliceOver (apexMap T) (overDiagram p (Over.mk s)) :=
  cylinderCocones (overDiagram_point p s) T

/-- The mapping space is all the cocones. -/
theorem isIso_pointCocones : IsIso (pointCocones p T s) :=
  isIso_cylinderCocones (overDiagram_point p s) T (shapeVertex s) fun d =>
    ⟨fun (a b : (pointShape s).obj d) =>
      ULift.ext _ _ (eq_of_stdSimplex_zero a.down b.down)⟩

/-- Restriction of maps out of the elements to the value. -/
noncomputable def pointMaps :
    (transportMaps p T (Over.mk s) : SSet.{w}) ⟶
      sHom (point (pointValue p s)) T :=
  Subcomplex.homOfLE inf_le_left ≫
    coreMap ((pre (catElements.inclusion (overDiagram p (Over.mk s)) pointVertex)).app T.carrier)

/-- The values of a restricted simplex of maps. -/
theorem pointMaps_app {d d' : SimplexCategoryᵒᵖ}
    (f : (transportMaps p T (Over.mk s) : SSet.{w}).obj d) (θ : d ⟶ d')
    (x : (point (pointValue p s)).carrier.obj d') :
    ((pointMaps p T s).app d f).1.app d' θ x = transportValue f θ
      ((catElements.inclusion (overDiagram p (Over.mk s)) pointVertex).app d' x) :=
  pre_app_app (catElements.inclusion (overDiagram p (Over.mk s)) pointVertex)
    (show ((ihom (overElements p (Over.mk s))).obj T.carrier).obj d from f.1) θ x

/-- Every map out of the elements over a point inverts transport. -/
theorem core_le_transportMaps : core ((ihom (overElements p (Over.mk s))).obj T.carrier) ≤
    (transportMaps p T (Over.mk s) : ((ihom (overElements p (Over.mk s))).obj T.carrier).Subcomplex) :=
  fun d f hf => ⟨hf, fun v c hc => by
    obtain ⟨I⟩ := (isInvertibleEdge_of_isTransportEdge_point (overDiagram p (Over.mk s)) hc)
    refine cast (congrArg T.carrier.IsInvertibleEdge ?_) (show T.carrier.IsInvertibleEdge _ from
      ⟨(I.map ((homVertexEquiv _ _).symm (((ihom _).obj T.carrier).map v.op f))).ofEq rfl⟩)
    rfl⟩

/-- Restriction to the value is a weak equivalence. -/
theorem isWeakEquivalence_pointMaps : Canon.IsWeakEquivalence (pointMaps p T s) := by
  have : IsIso (Subcomplex.homOfLE (inf_le_left :
      transportMaps p T (Over.mk s) ≤ core ((ihom (overElements p (Over.mk s))).obj T.carrier))) :=
    ⟨Subcomplex.homOfLE (core_le_transportMaps p T s), rfl, rfl⟩
  exact (Canon.IsWeakEquivalence.of_isIso (Subcomplex.homOfLE inf_le_left)).comp
    (isWeakEquivalence_coreMap_of_isEquivalence
      (CatTransfer.isEquivalence_pre (isEquivalence_inclusion_point _) T.carrier))

/-- The value of a simplex of maps at the cocone into elements over a product with a point. -/
theorem flatMap_coconeElement_point {m : SimplexCategory}
    (f : (transportMaps p T (Over.mk s) : SSet.{w}).obj (op m)) {e d : SimplexCategoryᵒᵖ}
    (z : (prodOver (Over.mk s) m).left.obj e) (j : Idx.{w} e)
    (v : (Chains (↑j : WithTop (Idx.{w} e)) ⊤).obj d)
    (x : (CatObj.forget.obj ((coconeValue (overDiagram p (prodOver (Over.mk s) m)) z).obj ⟨j⟩)).obj d)
    (x' : (point (pointValue p s)).carrier.obj d)
    (hx : (⟨(coconeValue (overDiagram p (prodOver (Over.mk s) m)) z).obj ⟨j⟩, x⟩ :
      Σ X : CatObj.{w}, X.carrier.obj d) = ⟨point (pointValue p s), x'⟩) :
    (flatMap p T f).app d
        (coconeElement CatObj.forget (overDiagram p (prodOver (Over.mk s) m)) z j v x) =
      transportValue f (StrictCocone.lastMap z.2 v).op
        ((catElements.inclusion (overDiagram p (Over.mk s)) pointVertex).app d x') := by
  refine congrArg₂ (fun θ c => transportValue f θ c) ?_ ?_
  · rfl
  · refine Eq.trans ?_ (coconeElement_point (overDiagram p (Over.mk s)) z.1 j v x x' hx)
    refine elementsPull_ext CatObj.forget p _ rfl ?_
    exact ((elementsPull_elementsRebase CatObj.forget p (fst _ _) rfl _).trans
      (elementsPull_coconeElement CatObj.forget _ p z j v x)).trans
      (elementsPull_coconeElement CatObj.forget _ p z.1 j v x).symm

/-- The cylinder of a simplex of maps over a point is the cylinder of the mapping object at its
restriction to the value. -/
theorem transportCylinder_point {m : SimplexCategory}
    (f : (transportMaps p T (Over.mk s) : SSet.{w}).obj (op m)) :
    transportCylinder p T f = timeFirst _ _ ≫
      Δ[1] ◁ (SSet.yonedaEquiv.symm ⟨(pointMaps p T s).app _ f⟩ :
        SSet.stdSimplex.{w + 1}.obj m ⟶ pointCaseHomObject p T s) ≫
        coneSlice.homCylinder (pointValue p s) (CoherentNerve.vertexOf (C := CatObj.{w}) T) := by
  refine SSet.hom_ext fun e => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨σ⟩, β⟩, t⟩ => ?_
  let S : (coneSlice.homSpace (pointValue p s) (CoherentNerve.vertexOf (C := CatObj.{w}) T)).obj e :=
    ⟨(sHom (point (pointValue p s)) T).map (stdSimplex.objEquiv β).op
      ((pointMaps p T s).app _ f)⟩
  let τ := (stdSimplex.objEquiv t).toOrderHom
  change _ = (coneSlice.homCylinder (pointValue p s) (CoherentNerve.vertexOf (C := CatObj.{w}) T)).app e (t, S)
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d v => ?_
  let R := (coneSlice.homCylinder (pointValue p s) (CoherentNerve.vertexOf (C := CatObj.{w}) T)).app e (t, S)
  have hle : τ i.down ≤ τ j.down := τ.monotone (ULift.down_le.2 (Chains.le_of_chain (a := i) (b := j) v))
  have hobj : ∀ a : Idx.{w} e, R.obj ⟨a⟩ =
      coneSlice.ends (point (pointValue p s)) (point (CoherentNerve.vertexOf (C := CatObj.{w}) T)) (τ a.down) :=
    fun a => coneSlice.homCylinder_obj t S a.down
  rcases Fin.exists_fin_two.1 ⟨τ i.down, rfl⟩ with hi | hi <;>
    rcases Fin.exists_fin_two.1 ⟨τ j.down, rfl⟩ with hj | hj
  · refine (StrictCocone.glueApp_sigma_zero hi hj _ _ _ _ _).trans
      ((CoherentNerve.StrictCone.map_sigma_point (overDiagram p (Over.mk s)) σ v).trans ?_)
    refine (sigma_of_heq ((hobj i).trans (congrArg _ hi)) ((hobj j).trans (congrArg _ hj))
      (((coneSlice.value_homCylinder_of_eq t S (hi.trans hj.symm) v).trans
        (coneSlice.sId_heq (congrArg _ hi))))).symm
  · have hcr : (⟨_, _, (R.map ⟨i⟩ ⟨j⟩).app d v⟩ : Σ A B : CatObj.{w}, (sHom A B).obj d) =
        ⟨point (pointValue p s), T, (sHom (point (pointValue p s)) T).map
          (Quiver.Hom.op (show d.unop ⟶ e.unop from SimplexCategory.Hom.mk
            (OrderHom.comp ⟨ULift.down, fun _ _ h => h⟩ (Chains.lastIndex
              (Chains.cut (τ.comp ⟨ULift.down, fun _ _ h => h⟩) hi v))))) S.down⟩ := by
      let v' := Chains.cut (τ.comp ⟨ULift.down, fun _ _ h => h⟩) (i := i) (j := j) hi v
      have hmem : ∀ k (c : Idx.{w} e), (↑c : WithTop (Idx.{w} e)) ∈ (v'.obj k).I ↔
          c ∈ (v.obj k).I ∧ τ c.down = 0 := fun k c => by
        refine ⟨fun h => ?_, fun h => Or.inl ⟨c, h, rfl⟩⟩
        rcases h with ⟨c', hc', e'⟩ | h
        · exact WithTop.coe_injective e' ▸ hc'
        · exact absurd h WithTop.coe_ne_top
      refine sigma_of_heq ((hobj i).trans (congrArg _ hi)) ((hobj j).trans (congrArg _ hj))
        (coneSlice.value_homCylinder_cross t S hi hj v _ (fun k => ?_) fun k c hc hc0 => ?_)
      · exact (hmem k _).1 (Chains.isGreatest_lastIndex v' k).1
      · exact (Chains.isGreatest_lastIndex v' k).2 ((hmem k ⟨c⟩).2 ⟨hc, hc0⟩)
    refine Eq.trans ?_ hcr.symm
    refine (StrictCocone.glueApp_sigma_cut hi hj _ _ _ _ _ ?_).trans ?_
    · exact CoherentNerve.vertexOf_sigma T _ _
        (Chains.push (SimplexCategory.const e.unop ⦋0⦌ 0).toOrderHom.uliftMap v)
    refine congrArg (fun z : Σ A : CatObj.{w}, (sHom A T).obj d =>
      (⟨z.1, T, z.2⟩ : Σ A B : CatObj.{w}, (sHom A B).obj d))
      (coconeFunctors_sigma_congr (CoherentNerve.StrictCone.obj_eq_point
        (overDiagram p (Over.mk s)) σ i) fun d' θ x x' hx => ?_)
    refine (flatMap_coconeElement_point p T s f (σ, stdSimplex.objEquiv.symm (stdSimplex.objEquiv β))
      i _ x x' hx).trans ?_
    refine Eq.trans ?_ (pointMaps_app p T s f _ x').symm
    refine congrArg (fun φ => transportValue f φ _) (Quiver.Hom.unop_inj ?_)
    ext k
    exact congrArg (fun g : Fin (d'.unop.len + 1) →o Idx.{w} e =>
      ((stdSimplex.objEquiv β).toOrderHom (g k).down).val)
      (Chains.lastIndex_map θ (Chains.cut (τ.comp ⟨ULift.down, fun _ _ h => h⟩) hi v))
  · exact absurd hle (by rw [hi, hj]; decide)
  · refine (StrictCocone.glueApp_sigma_one hi hj _ _ _ _ _).trans
      ((CoherentNerve.vertexOf_sigma T _ _
        (Chains.push (SimplexCategory.const e.unop ⦋0⦌ 0).toOrderHom.uliftMap v)).trans ?_)
    refine (sigma_of_heq ((hobj i).trans (congrArg _ hi)) ((hobj j).trans (congrArg _ hj))
      (((coneSlice.value_homCylinder_of_eq t S (hi.trans hj.symm) v).trans
        (coneSlice.sId_heq (congrArg _ hi))))).symm

/-- Over a point the map from maps out of elements to cocones is restriction to the value followed
by the comparison with the mapping space. -/
theorem toCoconesApp_point {φ : pointCaseHomObject p T s ⟶ pointCaseHom p T s}
    (hφ : homSpaceCylinder φ = coneSlice.homCylinder _ _) :
    toCoconesApp p T (Over.mk s) =
      SSet.uliftFunctor.{w + 1, w}.map (pointMaps p T s) ≫ φ ≫ pointCocones p T s := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun f => ?_
  let g : SSet.stdSimplex.{w + 1}.obj d.unop ⟶ pointCaseHomObject p T s :=
    SSet.yonedaEquiv.symm ⟨(pointMaps p T s).app _ f.down⟩
  change SSet.yonedaEquiv (transportHom p T (m := d.unop) f.down) = _
  have h : transportHom p T (m := d.unop) f.down = (g ≫ φ) ≫ pointCocones p T s := by
    refine Eq.trans ?_ (sliceOver.comp_hom _ _ _ _ _).symm
    refine coconeFamily_hom_congr ((transportCylinder_point p T s (m := d.unop) f.down).trans ?_)
    refine Eq.trans ?_ (rfl : timeFirst (pointShape s) _ ≫
      Δ[1] ◁ (g ≫ φ) ≫ homSpaceCylinder (𝟙 (pointCaseHom p T s)) = _)
    refine congrArg (timeFirst _ _ ≫ ·) (Eq.symm ?_)
    exact ((homSpaceCylinder_comp (g ≫ φ) (𝟙 _)).symm.trans
      (congrArg homSpaceCylinder (Category.comp_id _))).trans
      ((homSpaceCylinder_comp g φ).trans (congrArg (Δ[1] ◁ g ≫ ·) hφ))
  rw [h, Category.assoc]
  exact (SSet.yonedaEquiv_comp g _).trans
    (congrArg ((φ ≫ pointCocones p T s).app _) (Equiv.apply_symm_apply _ _))

/-- Over a point maps out of the elements that invert transport are cocones. -/
theorem isEquivalence_toCocones_point :
    IsEquivalence ((toCocones p T).app (op (Over.mk s))) := by
  let x := pointValue p s
  let y := CoherentNerve.vertexOf (C := CatObj.{w}) T
  have := CatObj.kanComplex_sHom (point x) T
  have : KanComplex (coneSlice.homSpace x y) := (SSet.Ulift.kanComplex_iff.{w + 1} _).2 this
  obtain ⟨φ, hφ, hφc⟩ :=
    coneSlice.exists_isWeakEquivalence_homSpace x y CatObj.kanComplex_sHom
  have := kanComplex_transportFamily p T (op (Over.mk s))
  have := kanComplex_coconeFamily p T (op (Over.mk s))
  rw [isEquivalence_iff_isWeakEquivalence, ← HigherCat.Bridge.isWeakEquivalence_iff]
  change Canon.IsWeakEquivalence (toCoconesApp p T (Over.mk s))
  rw [toCoconesApp_point p T s hφc]
  refine Canon.IsWeakEquivalence.comp ?_ (hφ.comp (@Canon.IsWeakEquivalence.of_isIso _ _ _ (isIso_pointCocones p T s)))
  rw [HigherCat.Bridge.isWeakEquivalence_iff, ← Ulift.isWeakEquivalence_iff_higherCat,
    Ulift.isWeakEquivalence_map_iff, Ulift.isWeakEquivalence_iff_higherCat,
    ← HigherCat.Bridge.isWeakEquivalence_iff]
  exact isWeakEquivalence_pointMaps p T s

end InfinityCat

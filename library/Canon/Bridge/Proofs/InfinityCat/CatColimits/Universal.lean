import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.Bridge.Proofs.InfinityCat.CatColimits.Comparison
import Canon.Bridge.Proofs.InfinityCat.CatColimits.PointCase
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.CatColimits.CompositeCocone
import Canon.Lemmas.InfinityCat.CatTransfer.InvertingLocalization
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Localisations of elements are colimits

Let `i` be a map out of the elements of a diagram of infinity-categories into `L` that inverts
the transport edges and has the lifting property of the localisations at them.  Composition with
the cocone of `i` is a map from the slice under `L` to the slice under the diagram, and over an
infinity-category `T` it is restriction along `i` followed by the comparison of maps out of the
elements with cocones.  So it is a fibrewise equivalence and the cocone of `i` is a colimit
cocone.

## Main results

* `InfinityCat.isColimitCocone_mapCocone`

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.3.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve
open SSet.coneSlice (point)

namespace InfinityCat

variable {K : SSet.{w}} {p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}} {C : Over K}
  {L : CatObj.{w}} (i : overElements p C ⟶ L.carrier)
  (hi : InvertsTransport (overDiagram p C) i) (T : CatObj.{w})

/-- All maps out of `L` invert its invertible edges. -/
theorem core_le_invertingMaps :
    CatObj.mappingSpace L T ≤ invertingMaps L.carrier.IsInvertibleEdge T.carrier :=
  fun _ _ hf => ⟨hf, fun _ c hc => (CatTransfer.invertsEdges_homOfVertex_iff _).1
    (fun _ he => LocalizationExistence.isInvertibleEdge_app _ he) c hc⟩

/-- Restriction along the map, as a map to maps out of elements that invert transport. -/
noncomputable def preMaps : sHom L T ⟶ (transportMaps p T C : SSet.{w}) :=
  Subcomplex.homOfLE (core_le_invertingMaps T) ≫
    invertingRestrict (S := L.carrier.IsInvertibleEdge) i hi

theorem transportValue_preMaps {d d' : SimplexCategoryᵒᵖ} (f : (sHom L T).obj d) (θ : d ⟶ d')
    (c : (overElements p C).obj d') :
    transportValue ((preMaps i hi T).app d f) θ c = f.1.app d' θ (i.app d' c) :=
  invertingRestrict_app (S := L.carrier.IsInvertibleEdge) i hi _ θ c

/-- Along a localisation restriction is a weak equivalence. -/
theorem isWeakEquivalence_preMaps
    (hloc : LocalizationExistence.LiftsInverting
      (IsTransportEdge CatObj.forget (overDiagram p C)) i) :
    Canon.IsWeakEquivalence (preMaps i hi T) := by
  let le : invertingMaps L.carrier.IsInvertibleEdge T.carrier ≤ CatObj.mappingSpace L T :=
    inf_le_left
  have heq : invertingMaps L.carrier.IsInvertibleEdge T.carrier = CatObj.mappingSpace L T :=
    le_antisymm le (core_le_invertingMaps T)
  have hL : KanComplex (invertingMaps L.carrier.IsInvertibleEdge T.carrier : SSet.{w}) := by
    rw [heq]
    exact CatObj.kanComplex_sHom L T
  have hK : KanComplex (transportMaps p T C : SSet.{w}) :=
    (SSet.Ulift.kanComplex_iff.{w + 1} _).1 (kanComplex_transportFamily p T (op C))
  have : IsIso (Subcomplex.homOfLE (core_le_invertingMaps T) : _ ⟶ _) :=
    ⟨Subcomplex.homOfLE le, rfl, rfl⟩
  refine (Canon.IsWeakEquivalence.of_isIso (Subcomplex.homOfLE (core_le_invertingMaps T))).comp ?_
  have he := @CatTransfer.isEquivalence_invertingRestrict_of_liftsInverting _ _ _ _ _ _ _
    i hi hloc hi (fun _ hc => hc) hK hL
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).2
    ((@isEquivalence_iff_isWeakEquivalence _ _ hL hK _).1 he)

/-- The cocone into elements over a product, in the elements over the shape. -/
theorem elementsRebase_coconeElement {m : SimplexCategory} {e d : SimplexCategoryᵒᵖ}
    (z : (prodOver C m).left.obj e) (j : Idx.{w} e)
    (v : (Chains (↑j : WithTop (Idx.{w} e)) ⊤).obj d)
    (x : (CatObj.forget.obj ((coconeValue (overDiagram p (prodOver C m)) z).obj ⟨j⟩)).obj d)
    (x' : (CatObj.forget.obj ((coconeValue (overDiagram p C) z.1).obj ⟨j⟩)).obj d) (hx : HEq x x') :
    (elementsRebase CatObj.forget p (fst C.left _) rfl).app d
        (coconeElement CatObj.forget (overDiagram p (prodOver C m)) z j v x) =
      coconeElement CatObj.forget (overDiagram p C) z.1 j v x' := by
  obtain rfl : x = x' := eq_of_heq hx
  refine elementsPull_ext CatObj.forget p _ rfl ?_
  exact (elementsPull_elementsRebase CatObj.forget p (fst C.left _) rfl _).trans
    ((elementsPull_coconeElement CatObj.forget _ p z j v x).trans
      (elementsPull_coconeElement CatObj.forget _ p z.1 j v x).symm)

/-- The cylinder of a simplex of maps out of `L`. -/
noncomputable abbrev mapsCylinder {m : SimplexCategory} (f : (sHom L T).obj (op m)) :
    ((Δ[0] : SSet.{w + 1}) ⊗ SSet.stdSimplex.obj m) ⊗ Δ[1] ⟶ CatInfty.{w} :=
  timeFirst _ _ ≫
    Δ[1] ◁ (SSet.yonedaEquiv.symm ⟨f⟩ : SSet.stdSimplex.{w + 1}.obj m ⟶
      coneSlice.homSpace (CoherentNerve.vertexOf (C := CatObj.{w}) L)
        (CoherentNerve.vertexOf (C := CatObj.{w}) T)) ≫
      coneSlice.homCylinder (CoherentNerve.vertexOf (C := CatObj.{w}) L)
        (CoherentNerve.vertexOf (C := CatObj.{w}) T)

/-- The composite of the cocone of the map with a simplex of maps out of `L` is the simplex of
cocones of the restricted simplex of maps. -/
theorem compositeCylinder_mapsCylinder {m : SimplexCategory} (f : (sHom L T).obj (op m))
    (h₀ : ι₀ ≫ mapsCylinder T f = fst _ _ ≫ apexMap L) :
    compositeCylinder i hi (mapsCylinder T f) h₀ =
      transportCylinder p T ((preMaps i hi T).app _ f) := by
  refine SSet.hom_ext fun e => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨σ⟩, β⟩, t⟩ => ?_
  let x := CoherentNerve.vertexOf (C := CatObj.{w}) L
  let y := CoherentNerve.vertexOf (C := CatObj.{w}) T
  let S : (coneSlice.homSpace x y).obj e := ⟨(sHom L T).map (stdSimplex.objEquiv β).op f⟩
  let τ := (stdSimplex.objEquiv t).toOrderHom
  refine enrichedFunctor_ext_of_sigma fun ⟨i'⟩ ⟨j⟩ d v => ?_
  let R := (coneSlice.homCylinder x y).app e (t, S)
  have hle : τ i'.down ≤ τ j.down :=
    τ.monotone (ULift.down_le.2 (Chains.le_of_chain (a := i') (b := j) v))
  have hobj : ∀ a : Idx.{w} e, R.obj ⟨a⟩ = coneSlice.ends (point x) (point y) (τ a.down) :=
    fun a => coneSlice.homCylinder_obj t S a.down
  rcases Fin.exists_fin_two.1 ⟨τ i'.down, rfl⟩ with hi' | hi' <;>
    rcases Fin.exists_fin_two.1 ⟨τ j.down, rfl⟩ with hj | hj
  · exact (StrictCocone.glueApp_sigma_zero hi' hj _ _ _ _ _).trans
      (StrictCocone.glueApp_sigma_zero hi' hj _ _ _ _ _).symm
  · let v' := Chains.cut (τ.comp ⟨ULift.down, fun _ _ h => h⟩) (i := i') (j := j) hi' v
    have hmem : ∀ k (c : Idx.{w} e), (↑c : WithTop (Idx.{w} e)) ∈ (v'.obj k).I ↔
        c ∈ (v.obj k).I ∧ τ c.down = 0 := fun k c => by
      refine ⟨fun h => ?_, fun h => Or.inl ⟨c, h, rfl⟩⟩
      rcases h with ⟨c', hc', e'⟩ | h
      · exact WithTop.coe_injective e' ▸ hc'
      · exact absurd h WithTop.coe_ne_top
    let θ₀ : e ⟶ d := Quiver.Hom.op (SimplexCategory.Hom.mk
      (OrderHom.comp ⟨ULift.down, fun _ _ h => h⟩ (Chains.lastIndex v')))
    have hcr : (⟨_, _, (R.map ⟨i'⟩ ⟨j⟩).app d v⟩ : Σ A B : CatObj.{w}, (sHom A B).obj d) =
        ⟨L, T, (sHom L T).map θ₀ S.down⟩ := by
      refine sigma_of_heq ((hobj i').trans (congrArg _ hi')) ((hobj j).trans (congrArg _ hj))
        (coneSlice.value_homCylinder_cross t S hi' hj v _ (fun k => ?_) fun k c hc hc0 => ?_)
      · exact (hmem k _).1 (Chains.isGreatest_lastIndex v' k).1
      · exact (Chains.isGreatest_lastIndex v' k).2 ((hmem k ⟨c⟩).2 ⟨hc, hc0⟩)
    refine (StrictCocone.glueApp_sigma_comp hi' hj _ _ _ _ _ ((sHom L T).map θ₀ S.down)
      hcr).trans ?_
    refine Eq.symm ((StrictCocone.glueApp_sigma_cut hi' hj _ _ _ _ _ ?_).trans ?_)
    · exact CoherentNerve.vertexOf_sigma T _ _
        (Chains.push (SimplexCategory.const e.unop ⦋0⦌ 0).toOrderHom.uliftMap v)
    refine congrArg (fun z : Σ A : CatObj.{w}, (sHom A T).obj d =>
      (⟨z.1, T, z.2⟩ : Σ A B : CatObj.{w}, (sHom A B).obj d))
      (coconeFunctors_sigma_congr rfl fun d' θ a a' ha => ?_)
    obtain rfl : a = a' := eq_of_heq (Sigma.mk.inj_iff.1 ha).2
    refine (transportValue_preMaps i hi T f _ _).trans ?_
    refine congrArg₂ (fun φ c => f.1.app d' φ c) (Quiver.Hom.unop_inj ?_)
      (congrArg (i.app d') (elementsRebase_coconeElement
        (σ, stdSimplex.objEquiv.symm (stdSimplex.objEquiv β)) i' _ a a HEq.rfl))
    ext k
    exact congrArg (fun g : Fin (d'.unop.len + 1) →o Idx.{w} e =>
      ((stdSimplex.objEquiv β).toOrderHom (g k).down).val) (Chains.lastIndex_map θ v')
  · exact absurd hle (by rw [hi', hj]; decide)
  · refine (StrictCocone.glueApp_sigma_one hi' hj _ _ _ _ _).trans (Eq.trans ?_
      ((StrictCocone.glueApp_sigma_one hi' hj _ _ _ _ _).trans (CoherentNerve.vertexOf_sigma T _ _
        (Chains.push (SimplexCategory.const e.unop ⦋0⦌ 0).toOrderHom.uliftMap v))).symm)
    exact sigma_of_heq ((hobj i').trans (congrArg _ hi')) ((hobj j).trans (congrArg _ hj))
      ((coneSlice.value_homCylinder_of_eq t S (hi'.trans hj.symm) v).trans
        (coneSlice.sId_heq (congrArg _ hi')))

/-- Composition with the cocone of the map on the cocones with apex `T`. -/
noncomputable abbrev compositeFibre :
    sliceOver (apexMap T) (apexMap L) ⟶ sliceOver (apexMap T) (overDiagram p C) :=
  leftFibrations.onFibre (compositeSlice i hi) (compositeSlice_forget i hi) (apexMap T)

/-- Composition on a simplex of cocones given by its cylinder. -/
theorem hom_compositeFibre {m : SimplexCategory}
    (G : ((Δ[0] : SSet.{w + 1}) ⊗ SSet.stdSimplex.obj m) ⊗ Δ[1] ⟶ CatInfty.{w})
    (c : SSet.stdSimplex.{w + 1}.obj m ⟶ Δ[0]) (h₀ : ι₀ ≫ G = fst _ _ ≫ apexMap L)
    (h₁ : ι₁ ≫ G = snd _ _ ≫ c ≫ apexMap T) :
    sliceOver.hom G c h₀ h₁ ≫ compositeFibre i hi T =
      sliceOver.hom (compositeCylinder i hi G h₀) c (ι₀_compositeCylinder i hi G h₀)
        (ι₁_compositeCylinder i hi G h₀ h₁) := by
  refine Limits.pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (sliceOver.hom G c h₀ h₁ ≫ ·)
      (leftFibrations.onFibre_fst _ _ _)).trans ?_)
    rw [← Category.assoc, sliceOver.hom, sliceOver.hom, Limits.pullback.lift_fst,
      Limits.pullback.lift_fst]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => altSlice.obj_ext ?_ rfl
    exact (compositeCylinder_restrict i hi G h₀ (stdSimplex.objEquiv z)
      (by rw [ι₀_comp_assoc, h₀, whiskerLeft_fst_assoc])).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (sliceOver.hom G c h₀ h₁ ≫ ·)
      (leftFibrations.onFibre_snd _ _ _)).trans ?_)
    rw [sliceOver.hom, sliceOver.hom, Limits.pullback.lift_snd, Limits.pullback.lift_snd]

/-- **Maps out of `L` are cocones under `L`**: the map that sends a simplex of maps to its cylinder
is a weak equivalence. -/
theorem exists_isWeakEquivalence_maps (L T : CatObj.{w}) :
    ∃ ψ : SSet.uliftFunctor.{w + 1, w}.obj (sHom L T : SSet.{w}) ⟶
        sliceOver (apexMap T) (apexMap L), Canon.IsWeakEquivalence ψ ∧
      ∀ {m : SimplexCategory} (f : (sHom L T).obj (op m)),
        ∃ (h₀ : ι₀ ≫ mapsCylinder T f = fst _ _ ≫ apexMap L)
          (h₁ : ι₁ ≫ mapsCylinder T f = snd _ _ ≫ stdSimplex.isTerminalObj₀.from _ ≫ apexMap T),
          ψ.app (op m) ⟨f⟩ = SSet.yonedaEquiv (sliceOver.hom (mapsCylinder T f) _ h₀ h₁) := by
  let x := CoherentNerve.vertexOf (C := CatObj.{w}) L
  let y := CoherentNerve.vertexOf (C := CatObj.{w}) T
  have := CatObj.kanComplex_sHom L T
  have : KanComplex (coneSlice.homSpace x y) := (SSet.Ulift.kanComplex_iff.{w + 1} _).2 this
  obtain ⟨φ, hφ, hφc⟩ :=
    coneSlice.exists_isWeakEquivalence_homSpace x y CatObj.kanComplex_sHom
  let μ := cylinderCocones (rfl : apexMap L = SSet.const x) T
  have hμ : IsIso μ := isIso_cylinderCocones _ T (stdSimplex.obj₀Equiv.symm 0)
    fun d => ⟨fun a b => eq_of_stdSimplex_zero a b⟩
  refine ⟨φ ≫ μ, hφ.comp (@Canon.IsWeakEquivalence.of_isIso _ _ _ hμ), fun {m} f => ?_⟩
  let g : SSet.stdSimplex.{w + 1}.obj m ⟶ coneSlice.homSpace x y := SSet.yonedaEquiv.symm ⟨f⟩
  have e : timeFirst (Δ[0] : SSet.{w + 1}) _ ≫
      Δ[1] ◁ (g ≫ φ) ≫ homSpaceCylinder (𝟙 (SSet.homSpace CatInfty.{w} x y)) = mapsCylinder T f :=
    congrArg (timeFirst _ _ ≫ ·) ((((homSpaceCylinder_comp (g ≫ φ) (𝟙 _)).symm.trans
      (congrArg homSpaceCylinder (Category.comp_id _))).trans (homSpaceCylinder_comp g φ)).trans
        (congrArg (Δ[1] ◁ g ≫ ·) hφc))
  have e' : timeFirst (Δ[0] : SSet.{w + 1}) _ ≫ homSpaceCylinder ((g ≫ φ) ≫ 𝟙 _) =
      mapsCylinder T f :=
    (congrArg (timeFirst _ _ ≫ ·) (homSpaceCylinder_comp (g ≫ φ) (𝟙 _))).trans e
  have h₀ : ι₀ ≫ mapsCylinder T f = fst _ _ ≫ apexMap L :=
    (congrArg (ι₀ ≫ ·) e'.symm).trans ((timeFirst_ends _ _).1.trans (comp_const _ _).symm)
  have h₁ : ι₁ ≫ mapsCylinder T f = snd _ _ ≫ stdSimplex.isTerminalObj₀.from _ ≫ apexMap T :=
    (congrArg (ι₁ ≫ ·) e'.symm).trans ((timeFirst_ends _ _).2.trans
      ((comp_const _ _).symm.trans (congrArg (snd _ _ ≫ ·) (comp_const _ _).symm)))
  have hg : (g ≫ φ) ≫ μ =
      sliceOver.hom (mapsCylinder T f) (stdSimplex.isTerminalObj₀.from _) h₀ h₁ :=
    (sliceOver.comp_hom _ _ _ _ _).trans
      (sliceOverHom_congr T ((rfl : _ = timeFirst (Δ[0] : SSet.{w + 1}) _ ≫
        Δ[1] ◁ (g ≫ φ) ≫ homSpaceCylinder (𝟙 (SSet.homSpace CatInfty.{w} x y))).trans e))
  refine ⟨h₀, h₁, ?_⟩
  rw [← hg]
  exact ((SSet.yonedaEquiv_comp (g ≫ φ) μ).trans (congrArg (μ.app _)
    ((SSet.yonedaEquiv_comp g φ).trans
      (congrArg (φ.app _) (Equiv.apply_symm_apply SSet.yonedaEquiv _))))).symm

/-- On maps out of `L` composition with the cocone of a map out of the elements is restriction along
this map. -/
theorem maps_comp_compositeFibre
    {ψ : SSet.uliftFunctor.{w + 1, w}.obj (sHom L T : SSet.{w}) ⟶ sliceOver (apexMap T) (apexMap L)}
    (hψ : ∀ {m : SimplexCategory} (f : (sHom L T).obj (op m)),
      ∃ (h₀ : ι₀ ≫ mapsCylinder T f = fst _ _ ≫ apexMap L)
        (h₁ : ι₁ ≫ mapsCylinder T f = snd _ _ ≫ stdSimplex.isTerminalObj₀.from _ ≫ apexMap T),
        ψ.app (op m) ⟨f⟩ = SSet.yonedaEquiv (sliceOver.hom (mapsCylinder T f) _ h₀ h₁)) :
    ψ ≫ compositeFibre i hi T =
      SSet.uliftFunctor.{w + 1, w}.map (preMaps i hi T) ≫ toCoconesApp p T C := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun f => ?_
  obtain ⟨h₀, h₁, hf⟩ := hψ (m := d.unop) f.down
  refine (congrArg ((compositeFibre i hi T).app _) hf).trans ((SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv ((hom_compositeFibre i hi T _ _ h₀ h₁).trans
      (coconeFamily_hom_congr ?_))))
  exact compositeCylinder_mapsCylinder i hi T (m := d.unop) f.down h₀

/-- Maps out of the elements that invert transport are equivalent to cocones. -/
theorem isWeakEquivalence_toCoconesApp : Canon.IsWeakEquivalence (toCoconesApp p T C) := by
  have := kanComplex_transportFamily p T (op C)
  have := kanComplex_coconeFamily p T (op C)
  have h := isEquivalence_toCocones p T (isEquivalence_toCocones_point p T) C
  rw [isEquivalence_iff_isWeakEquivalence, ← HigherCat.Bridge.isWeakEquivalence_iff] at h
  exact h

/-- **Composition with the cocone of a localisation is an equivalence on the cocones with every
apex.** -/
theorem isWeakEquivalence_compositeFibre
    (hloc : LocalizationExistence.LiftsInverting
      (IsTransportEdge CatObj.forget (overDiagram p C)) i) :
    Canon.IsWeakEquivalence (compositeFibre i hi T) := by
  obtain ⟨ψ, hψ, hf⟩ := exists_isWeakEquivalence_maps L T
  have heq := maps_comp_compositeFibre i hi T hf
  have hpre : Canon.IsWeakEquivalence (SSet.uliftFunctor.{w + 1, w}.map (preMaps i hi T)) := by
    rw [HigherCat.Bridge.isWeakEquivalence_iff, ← Ulift.isWeakEquivalence_iff_higherCat,
      Ulift.isWeakEquivalence_map_iff, Ulift.isWeakEquivalence_iff_higherCat,
      ← HigherCat.Bridge.isWeakEquivalence_iff]
    exact isWeakEquivalence_preMaps i hi T hloc
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (((HigherCat.Bridge.isWeakEquivalence_iff _).1 hψ).of_comp_left
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1
        (heq ▸ hpre.comp (isWeakEquivalence_toCoconesApp T))))

/-- **The cocone of a localisation of the elements at the transport edges is a colimit cocone**,
for a diagram on a shape over the shape. -/
theorem isColimitCocone_mapCocone_overDiagram
    (hloc : LocalizationExistence.LiftsInverting
      (IsTransportEdge CatObj.forget (overDiagram p C)) i) :
    IsColimitCocone (mapCocone (overDiagram p C) i hi)
      (CoherentNerve.vertexOf (C := CatObj.{w}) L) := by
  have : Quasicategory CatInfty.{w} :=
    SSet.simplicialNerve_isQuasicategory CatObj.{w} CatObj.kanComplex_sHom
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ (ι₀_mapCocone _ i hi)
    (ι₁_mapCocone _ i hi)).2 ?_
  refine Eq.mp (congrArg IsStronglyInitial (compositeSlice_app_coconeVertex i hi)) ?_
  refine (leftFibrations.isStronglyInitial_app_iff (altSlice.leftFibrations_forget _)
    (altSlice.leftFibrations_forget _) (compositeSlice i hi) (compositeSlice_forget i hi)
    (fun s => ?_) _).2 ?_
  rotate_left
  · exact HomInitial.isStronglyInitial_identity _
  · obtain ⟨T, rfl⟩ : ∃ T : CatObj.{w}, s = apexMap T := by
      refine ⟨point (C := CatObj.{w}) (SSet.yonedaEquiv s), ?_⟩
      refine SSet.yonedaEquiv.injective (Eq.trans ?_ (yonedaEquiv_const _).symm)
      exact coneSlice.vertex_ext rfl
    rw [← HigherCat.Bridge.isWeakEquivalence_iff]
    exact isWeakEquivalence_compositeFibre i hi T hloc

/-- **The cocone of a localisation of the elements at the transport edges is a colimit cocone**
(Lurie, *Higher topos theory*, Corollary 3.3.4.3). -/
theorem isColimitCocone_mapCocone {K : SSet.{w}}
    (p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}) {L : CatObj.{w}}
    (i : catElements p ⟶ L.carrier) (hi : InvertsTransport p i)
    (hloc : LocalizationExistence.LiftsInverting (IsTransportEdge CatObj.forget p) i) :
    IsColimitCocone (mapCocone p i hi) (CoherentNerve.vertexOf (C := CatObj.{w}) L) := by
  have key : ∀ (q : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}),
      overDiagram p (Over.mk (𝟙 K)) = q → ∀ (i : catElements q ⟶ L.carrier)
        (hi : InvertsTransport q i),
        LocalizationExistence.LiftsInverting (IsTransportEdge CatObj.forget q) i →
          IsColimitCocone (mapCocone q i hi) (CoherentNerve.vertexOf (C := CatObj.{w}) L) := by
    rintro _ rfl i hi hloc
    exact isColimitCocone_mapCocone_overDiagram i hi hloc
  exact key p ((congrArg (· ≫ p) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp p))
    i hi hloc

end InfinityCat

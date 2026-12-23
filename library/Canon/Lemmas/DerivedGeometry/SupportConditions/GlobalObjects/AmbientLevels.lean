import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedPairs
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.AmbientModels
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelPushouts
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension

/-!
# The models of ambient levels over levels of points

Let `G : Y ⟶ U` be a map of prestacks, `LY` and `LU` levels of points with an edge universal among
those to images, the algebras of `LU` discrete, and `j` a diagram of smooth dg points of `Y`
naturally equivalent to `LY` on injections.  Then the models of the algebras of `LU` map to the
algebras of `j`, and on homology in degree zero this gives pushouts along maps of index sets.

## Main results

* `DerivedGeometry.SupportConditions.exists_levelModelPushouts`: pushouts of rings of levels from
  a transformation out of their models.
* `DerivedGeometry.SupportConditions.exists_ambientSquare`: the transformation and its natural map
  on components.
* `DerivedGeometry.SupportConditions.exists_ambientLevels`: the transformation and the pushouts.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open InfinityCat.MapEdge (component)
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (SmallIndex InjectiveIndex injectiveMaps singleton onePoint
  IsLevelDiagram pointIndex pointIndexHom)
open DerivedGeometry.Prestack (smoothPoints dgPoints)

noncomputable section

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k]

/-- The diagram of dg algebras of a diagram of semifree algebras. -/
abbrev semifreeAlgebrasDiagram {J : Type (u + 1)} [SmallCategory J]
    (F : J ⥤ SemifreeAlgebraMaps k) : nerve J ⟶ DGAlgebra k :=
  CoherentNerve.nerveToCoherent (F ⋙ algebraConstantForms k)

/-- The natural map of a restricted transformation is the restriction of the natural map. -/
theorem componentMap_whisker {J J' : Type (u + 1)} [SmallCategory J] [SmallCategory J']
    (I : J' ⥤ J) {θ θ' : nerve J ⟶ animatedAlgebras k}
    {η : componentAlgebras θ ⟶ componentAlgebras θ'}
    {η' : componentAlgebras (nerveMap I ≫ θ) ⟶ componentAlgebras (nerveMap I ≫ θ')}
    {H : nerve J ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hη : InfinityCat.nerveHomotopy (Functor.whiskerRight η ULiftHom.up.{u, u + 1, u + 1}) =
      H ≫ liftedPiZero k)
    (hη' : InfinityCat.nerveHomotopy (Functor.whiskerRight η' ULiftHom.up.{u, u + 1, u + 1}) =
      (nerveMap I ▷ Δ[1] ≫ H) ≫ liftedPiZero k) :
    η' = eqToHom (componentAlgebras_nerveMap I θ) ≫ Functor.whiskerLeft I η ≫
      eqToHom (componentAlgebras_nerveMap I θ').symm := by
  ext d : 2
  have hv : (nerveMap I).app (op ⦋0⦌) (nerveEquiv.symm d) = nerveEquiv.symm (I.obj d) :=
    ComposableArrows.ext₀ rfl
  have h : ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map (η'.app d)) =
      ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map (η.app (I.obj d))) := by
    rw [← app_component_componentMap hη' d, ← app_component_componentMap hη (I.obj d)]
    refine congrArg (fun φ => (liftedPiZero k).app (op ⦋1⦌) (SSet.yonedaEquiv φ)) ?_
    rw [← Category.assoc, lift_whiskerRight]
    exact congrArg (fun φ => lift φ (𝟙 Δ[1]) ≫ H)
      ((SSet.const_comp _ _).trans (congrArg SSet.const hv))
  obtain ⟨p, q, e⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 h
  have e' := congrArg ULift.down e
  simp only [NatTrans.comp_app, eqToHom_app, Functor.whiskerLeft_app]
  have he : ∀ {A B : ULiftHom.{u + 1} (CommAlgCat.{u} k)} (r : A = B),
      (eqToHom r).down = eqToHom (congrArg ULiftHom.objDown r) := by
    rintro A B rfl
    rfl
  exact e'.trans (congrArg₂ (· ≫ ·) (he p) (congrArg₂ (· ≫ ·) rfl (he q.symm)))

variable [CharZero k]

/-- Three composable transformations of animated algebras lift to one of dg algebras whose map of
components is their composite. -/
theorem exists_lift_composite (hT : InfinityCat.IsEquivalence (toAnimated k))
    {J : Type (u + 1)} [SmallCategory J] {a b : nerve J ⟶ DGAlgebra k}
    {θ θ' : nerve J ⟶ animatedAlgebras k}
    {P W Q : nerve J ⊗ Δ[1] ⟶ animatedAlgebras k} (p₀ : ι₀ ≫ P = a ≫ toAnimated k)
    (p₁ : ι₁ ≫ P = θ) (w₀ : ι₀ ≫ W = θ) (w₁ : ι₁ ≫ W = θ') (q₀ : ι₀ ≫ Q = θ')
    (q₁ : ι₁ ≫ Q = b ≫ toAnimated k)
    {ηP : componentAlgebras (a ≫ toAnimated k) ⟶ componentAlgebras θ}
    {ηW : componentAlgebras θ ⟶ componentAlgebras θ'}
    {ηQ : componentAlgebras θ' ⟶ componentAlgebras (b ≫ toAnimated k)}
    (hP : InfinityCat.nerveHomotopy (Functor.whiskerRight ηP ULiftHom.up.{u, u + 1, u + 1}) =
      P ≫ liftedPiZero k)
    (hW : InfinityCat.nerveHomotopy (Functor.whiskerRight ηW ULiftHom.up.{u, u + 1, u + 1}) =
      W ≫ liftedPiZero k)
    (hQ : InfinityCat.nerveHomotopy (Functor.whiskerRight ηQ ULiftHom.up.{u, u + 1, u + 1}) =
      Q ≫ liftedPiZero k) :
    ∃ (H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k) (h₀ : ι₀ ≫ H = a) (h₁ : ι₁ ≫ H = b),
      ∀ d, (liftedPiZero k).app (op ⦋1⦌) ((toAnimated k).app (op ⦋1⦌)
          (component H h₀ h₁ (nerveEquiv.symm d)).edge) =
        ComposableArrows.mk₁
          (ULiftHom.up.{u, u + 1, u + 1}.map ((ηP ≫ ηW ≫ ηQ).app d)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  obtain ⟨C₁, c₀, c₁, hC₁⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls P p₀ p₁ ≫ MapEdge.cls W w₀ w₁)
  obtain ⟨C₂, d₀, d₁, hC₂⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls C₁ c₀ c₁ ≫ MapEdge.cls Q q₀ q₁)
  obtain ⟨η₁, hη₁⟩ := exists_componentMap C₁ c₀ c₁
  obtain ⟨η, hη⟩ := exists_componentMap C₂ d₀ d₁
  obtain ⟨H, h₀, h₁, hH⟩ := hT.exists_lift_transformation C₂ d₀ d₁
  refine ⟨H, h₀, h₁, fun d => ?_⟩
  have hc : (ηP ≫ ηW ≫ ηQ).app d = η.app d := by
    rw [NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, componentMap_comp hP hW hη₁ d
        (homMk_component_of_cls_comp hC₁.symm (nerveEquiv.symm d)),
      componentMap_comp hη₁ hQ hη d (homMk_component_of_cls_comp hC₂.symm (nerveEquiv.symm d))]
  rw [hc]
  exact componentMap_edge (h₀ := d₀) (h₁ := d₁) hη d
    (e := (component H h₀ h₁ (nerveEquiv.symm d)).map (toAnimated k)) (hH _).symm

/-- **A transformation along a map of diagrams on all maps.**  If diagrams of dg algebras on
injections are equivalent to restrictions of diagrams of animated algebras on all maps, a
transformation of the latter gives one of the former with the same map of components, up to
natural isomorphisms. -/
theorem exists_lift_restriction (hT : InfinityCat.IsEquivalence (toAnimated k))
    {J J' : Type (u + 1)} [SmallCategory J] [SmallCategory J'] (I : J' ⥤ J)
    {θ θ' : nerve J ⟶ animatedAlgebras k} {a b : nerve J' ⟶ DGAlgebra k}
    (ha : AreNaturallyEquivalent (a ≫ toAnimated k) (nerveMap I ≫ θ))
    (hb : AreNaturallyEquivalent (nerveMap I ≫ θ') (b ≫ toAnimated k))
    (K : nerve J ⊗ Δ[1] ⟶ animatedAlgebras k) (k₀ : ι₀ ≫ K = θ) (k₁ : ι₁ ≫ K = θ')
    {ε : componentAlgebras θ ⟶ componentAlgebras θ'}
    (hε : InfinityCat.nerveHomotopy (Functor.whiskerRight ε ULiftHom.up.{u, u + 1, u + 1}) =
      K ≫ liftedPiZero k) :
    ∃ (H : nerve J' ⊗ Δ[1] ⟶ DGAlgebra k) (h₀ : ι₀ ≫ H = a) (h₁ : ι₁ ≫ H = b)
      (α : componentAlgebras (a ≫ toAnimated k) ≅ I ⋙ componentAlgebras θ)
      (β : I ⋙ componentAlgebras θ' ≅ componentAlgebras (b ≫ toAnimated k))
      (η : componentAlgebras (a ≫ toAnimated k) ⟶ componentAlgebras (b ≫ toAnimated k)),
      η = α.hom ≫ Functor.whiskerLeft I ε ≫ β.hom ∧
      ∀ d, (liftedPiZero k).app (op ⦋1⦌) ((toAnimated k).app (op ⦋1⦌)
          (component H h₀ h₁ (nerveEquiv.symm d)).edge) =
        ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map (η.app d)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨P, p₀, p₁, hP⟩ := ha
  obtain ⟨Q, q₀, q₁, hQ⟩ := hb
  have w₀ : ι₀ ≫ nerveMap I ▷ Δ[1] ≫ K = nerveMap I ≫ θ := by rw [ι₀_comp_assoc, k₀]
  have w₁ : ι₁ ≫ nerveMap I ▷ Δ[1] ≫ K = nerveMap I ≫ θ' := by rw [ι₁_comp_assoc, k₁]
  obtain ⟨ηP, hηP⟩ := exists_componentMap P p₀ p₁
  obtain ⟨ηW, hηW⟩ := exists_componentMap (nerveMap I ▷ Δ[1] ≫ K) w₀ w₁
  obtain ⟨ηQ, hηQ⟩ := exists_componentMap Q q₀ q₁
  obtain ⟨H, h₀, h₁, hH⟩ := exists_lift_composite hT p₀ p₁ w₀ w₁ q₀ q₁ hηP hηW hηQ
  have : IsIso ηP := isIso_componentMap (h₀ := p₀) (h₁ := p₁) hηP hP
  have : IsIso ηQ := isIso_componentMap (h₀ := q₀) (h₁ := q₁) hηQ hQ
  refine ⟨H, h₀, h₁, asIso ηP ≪≫ eqToIso (componentAlgebras_nerveMap I θ),
    eqToIso (componentAlgebras_nerveMap I θ').symm ≪≫ asIso ηQ, ηP ≫ ηW ≫ ηQ, ?_, hH⟩
  rw [componentMap_whisker I hε hηW]
  simp only [Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc]

omit [CharZero k] in
/-- The map of components along an arrow of a diagram is that of its edge. -/
theorem liftedPiZero_app_edgeMk {J : Type (u + 1)} [SmallCategory J]
    (θ : nerve J ⟶ animatedAlgebras k) {c d : J} (l : c ⟶ d) :
    (liftedPiZero k).app (op ⦋1⦌) (θ.app (op ⦋1⦌) (nerve.edgeMk l).edge) =
      ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map ((componentAlgebras θ).map l)) :=
  (congrArg (fun φ => φ.app (op ⦋1⦌) (nerve.edgeMk l).edge)
    (nerveMap_componentAlgebras θ)).symm.trans (nerveMap_app_mk₁ _ l)

/-- The maps of components of a diagram of semifree algebras are the maps on homology. -/
theorem componentsValue_semifree_map {J : Type (u + 1)} [SmallCategory J]
    (F : J ⥤ SemifreeAlgebraMaps k) {c d : J} (l : c ⟶ d) (x) :
    componentsValue (semifreeAlgebrasDiagram F) d
        (((componentAlgebras (semifreeAlgebrasDiagram F ≫
          toAnimated k)).map l).hom x) =
      CommDGAlgCat.zeroHomologyMap (F.map l).hom
        (componentsValue (semifreeAlgebrasDiagram F) c x) := by
  have hψ : (algebraEdge (R := F.obj c) (S := F.obj d) (F.map l).hom).edge =
      ((nerve.edgeMk l).map (semifreeAlgebrasDiagram F)).edge :=
    congrArg (fun y => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ y))
      (ComposableArrows.ext₁ (F := ComposableArrows.mk₁ (algebraMapHom (F.map l).hom))
        rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have h := componentsValue_map (a := semifreeAlgebrasDiagram F) (b := semifreeAlgebrasDiagram F)
    ((nerve.edgeMk l).map (semifreeAlgebrasDiagram F))
    (liftedPiZero_app_edgeMk (semifreeAlgebrasDiagram F ≫ toAnimated k) l) (F.map l).hom hψ
  exact h x

/-- The algebras of components of the models are the algebras, by the values of cycles. -/
def levelModelValue (r : SmallIndex.{u} ⥤ CommAlgCat.{u} k) (d : InjectiveIndex.{u}) :
    (componentAlgebras (semifreeAlgebrasDiagram (levelModels r) ≫ toAnimated k)).obj d ≃ₐ[k]
      r.obj d.obj :=
  (componentsValue (semifreeAlgebrasDiagram (levelModels r)) d).trans
    (zeroHomologyValueEquiv (isHomologyBijective_levelModelsProj r d))

/-- The identification of the components of the models is natural. -/
theorem levelModelValue_map (r : SmallIndex.{u} ⥤ CommAlgCat.{u} k) {c d : InjectiveIndex.{u}}
    (l : c ⟶ d) (x) :
    levelModelValue r d
        (((componentAlgebras (semifreeAlgebrasDiagram (levelModels r) ≫ toAnimated k)).map l).hom
          x) =
      (r.map l.hom).hom (levelModelValue r c x) := by
  refine (congrArg (zeroHomologyValueEquiv (isHomologyBijective_levelModelsProj r d))
    (componentsValue_semifree_map (levelModels r) l x)).trans ?_
  exact zeroHomologyValueEquiv_resolutionMap (r.map l.hom)
    (isHomologyBijective_levelModelsProj r c) (isHomologyBijective_levelModelsProj r d) _

/-- The value of the identification at the class of a cycle is that of the map to the algebra. -/
theorem levelModelValue_symm (r : SmallIndex.{u} ⥤ CommAlgCat.{u} k) (d : InjectiveIndex.{u})
    (z : CommDGAlgCat.zeroCycles ((levelModels r).obj d).1) :
    levelModelValue r d ((componentsValue (semifreeAlgebrasDiagram (levelModels r)) d).symm
        (CommDGAlgCat.toZeroHomology _ z)) =
      (show (r.obj d.obj : Type u) from ((levelModelsProj r).app d).hom.toAlgHom z.1) :=
  (congrArg (zeroHomologyValueEquiv (isHomologyBijective_levelModelsProj r d))
    ((componentsValue (semifreeAlgebrasDiagram (levelModels r)) d).apply_symm_apply _)).trans
    rfl

/-- The identification of the components of the algebras of a diagram is natural. -/
theorem componentsValue_naturality {J : Type (u + 1)} [SmallCategory J]
    (b : nerve J ⟶ DGAlgebra k) {c d : J} (l : c ⟶ d) :
    ∃ ψ : (algebraOf (b.app (op ⦋0⦌) (nerveEquiv.symm c))).1 ⟶
        (algebraOf (b.app (op ⦋0⦌) (nerveEquiv.symm d))).1,
      (algebraEdge ψ).edge = b.app (op ⦋1⦌) (nerve.edgeMk l).edge ∧
      ∀ x, componentsValue b d (((componentAlgebras (b ≫ toAnimated k)).map l).hom x) =
        CommDGAlgCat.zeroHomologyMap ψ (componentsValue b c x) := by
  obtain ⟨ψ, hψ⟩ := exists_algebraEdge_eq (((nerve.edgeMk l).map b).ofEq
    (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm)
  exact ⟨ψ, hψ, componentsValue_map ((nerve.edgeMk l).map b)
    (liftedPiZero_app_edgeMk (b ≫ toAnimated k) l) ψ hψ⟩

/-- The indices of a map of nonempty sets. -/
abbrev indexHom {S T : FintypeCat.{0}} [hS : Nonempty S] [hT : Nonempty T] (g : S ⟶ T) :
    (AsSmall.up.obj ⟨S, hS⟩ : SmallIndex.{u}) ⟶ AsSmall.up.obj ⟨T, hT⟩ :=
  AsSmall.up.map (ObjectProperty.homMk g)

omit [CharZero k] in
/-- **Pushouts of rings from those of algebras.**  A natural map of algebras on all maps of index
sets with pushout squares gives, through natural identifications on injections, ring maps out of
the level nerve with pushout squares and the given values. -/
theorem exists_ringPushouts {r ry : SmallIndex.{u} ⥤ CommAlgCat.{u} k}
    {A B : InjectiveIndex.{u} ⥤ CommAlgCat.{u} k}
    (α : A ≅ wideSubcategoryInclusion injectiveMaps.{u} ⋙ r)
    (β : wideSubcategoryInclusion injectiveMaps.{u} ⋙ ry ≅ B) (ε : r ⟶ ry)
    (hε : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T),
      IsPushout (r.map (indexHom g)) (ε.app _) (ε.app _) (ry.map (indexHom g)))
    (v : ∀ d, A.obj d ≃ₐ[k] r.obj d.obj)
    (hv : ∀ {c d : InjectiveIndex.{u}} (l : c ⟶ d) x,
      v d ((A.map l).hom x) = (r.map l.hom).hom (v c x))
    {R : FintypeCat.{0} ⥤ CommRingCat.{u}}
    (ρ : ∀ (S : FintypeCat.{0}) [Nonempty S], R.obj S ≃+* B.obj (pointIndex S))
    (hρ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
      (hg : Function.Injective g) c,
      ρ T (R.map g c) = (B.map (pointIndexHom g hg)).hom (ρ S c)) :
    ∃ τ : ∀ (S : FintypeCat.{0}) [Nonempty S],
        (levelNerve (AsSmall.up ⋙ r)).obj S →+* R.obj S,
      (∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T), Function.Injective g →
        IsPushout ((levelNerve (AsSmall.up ⋙ r)).map g) (CommRingCat.ofHom (τ S))
          (CommRingCat.ofHom (τ T)) (R.map g)) ∧
      ∀ (S : FintypeCat.{0}) [hS : Nonempty S] (x : A.obj (pointIndex S))
        (c : (levelNerve (AsSmall.up ⋙ r)).obj S),
        v (pointIndex S) x = (levelObjIso (AsSmall.up ⋙ r) S hS).hom.hom c →
          ρ S (τ S c) = ((α.hom ≫ Functor.whiskerLeft _ ε ≫ β.hom).app (pointIndex S)).hom x := by
  let F := forget₂ (CommAlgCat.{u} k) CommRingCat.{u}
  let w : ∀ d : InjectiveIndex.{u}, r.obj d.obj ≅ r.obj d.obj := fun d =>
    (α.app d).symm ≪≫ CommAlgCat.isoMk (v d)
  let eA : ∀ (S : FintypeCat.{0}) [Nonempty S], F.obj (r.obj (pointIndex S).obj) ≅
      (levelNerve (AsSmall.up ⋙ r)).obj S := fun S hS =>
    F.mapIso (w (pointIndex S)) ≪≫ (levelNerveIso (AsSmall.up ⋙ r) ⟨S, hS⟩).symm
  let eB : ∀ (S : FintypeCat.{0}) [Nonempty S],
      F.obj (ry.obj (pointIndex S).obj) ≅ R.obj S := fun S hS =>
    ((CommAlgCat.algEquivOfIso (β.app (pointIndex S))).toRingEquiv.trans
      (ρ S).symm).toCommRingCatIso
  refine ⟨fun S hS => ((eA S).inv ≫ F.map (ε.app (pointIndex S).obj) ≫ (eB S).hom).hom,
    fun {S T hS hT'} g hg => ?_, fun S hS x c hx => ?_⟩
  · refine (CommAlgCat.isPushout_forget₂ (hε g)).of_iso (eA S) (eA T) (eB S) (eB T) ?_
      ((eA S).hom_inv_id_assoc _).symm ((eA T).hom_inv_id_assoc _).symm ?_
    · have hw : r.map (indexHom g) ≫ (w (pointIndex T)).hom =
          (w (pointIndex S)).hom ≫ r.map (indexHom g) := by
        refine CommAlgCat.hom_ext (AlgHom.ext fun y => ?_)
        exact (congrArg (v (pointIndex T))
          (ConcreteCategory.congr_hom (α.inv.naturality (pointIndexHom g hg)) y)).trans
            (hv (pointIndexHom g hg) ((α.inv.app (pointIndex S)).hom y))
      rw [show (levelNerve (AsSmall.up ⋙ r)).map g = _ from levelNerve_map (AsSmall.up ⋙ r)
        (ObjectProperty.homMk g : (⟨S, hS⟩ : tuplePower.Index) ⟶ ⟨T, hT'⟩)]
      simp only [eA, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [← F.map_comp_assoc, hw, F.map_comp_assoc]
      rfl
    · refine CommRingCat.hom_ext (RingHom.ext fun y => (ρ T).injective ?_)
      refine ((ρ T).apply_symm_apply _).trans (Eq.trans ?_ (hρ g hg _).symm)
      exact (ConcreteCategory.congr_hom (β.hom.naturality (pointIndexHom g hg)) y).trans
        (congrArg (B.map (pointIndexHom g hg)).hom ((ρ S).apply_symm_apply _).symm)
  · refine ((ρ S).apply_symm_apply _).trans ?_
    exact congrArg (fun t => (β.hom.app (pointIndex S)).hom ((ε.app (pointIndex S).obj).hom
      ((α.hom.app (pointIndex S)).hom t))) ((v (pointIndex S)).symm_apply_eq.2 hx.symm)

omit [CharZero k] in
/-- The value of an identification at an element read through its inverse. -/
private theorem apply_of_trans_symm_eq {A : CommAlgCat.{u} k} {K : Type u} [CommRing K]
    [Algebra k K] {Rc : CommRingCat.{u}} (e : A ≃ₐ[k] K) (ρ : Rc ≃+* K) {t : Rc} {x : A}
    (h : (ρ.trans e.symm.toRingEquiv) t = x) : e x = ρ t :=
  e.eq_symm_apply.1 h.symm

omit [CharZero k] in
/-- A square of identifications gives one of their inverses after maps of rings. -/
private theorem symm_square {A A' : CommAlgCat.{u} k} {K K' : Type u} [CommRing K] [CommRing K']
    [Algebra k K] [Algebra k K'] {Rc Rd : CommRingCat.{u}} (e : A ≃ₐ[k] K) (e' : A' ≃ₐ[k] K')
    (m : A ⟶ A') (χ : K →ₐ[k] K') (f : Rc ⟶ Rd) (ρc : Rc ≃+* K) (ρd : Rd ≃+* K')
    (hm : ∀ x, e' (m.hom x) = χ (e x)) (h : ∀ x, ρd (f x) = χ (ρc x)) (x : Rc) :
    (ρd.trans e'.symm.toRingEquiv) (f x) = m.hom ((ρc.trans e.symm.toRingEquiv) x) :=
  e'.symm_apply_eq.2 (((h x).trans (congrArg χ (e.apply_symm_apply _).symm)).trans (hm _).symm)

/-- Rings identified with those of a diagram of dg algebras are those of its components, naturally
when they are so for homology in degree zero. -/
theorem componentsValue_symm_natural (b : nerve InjectiveIndex.{u} ⟶ DGAlgebra k)
    {c d : InjectiveIndex.{u}} (l : c ⟶ d) {Rc Rd : CommRingCat.{u}} (f : Rc ⟶ Rd)
    (ρc : Rc ≃+* (algebraOf (b.app (op ⦋0⦌) (nerveEquiv.symm c))).1.zeroHomology)
    (ρd : Rd ≃+* (algebraOf (b.app (op ⦋0⦌) (nerveEquiv.symm d))).1.zeroHomology)
    (h : ∀ φ : (algebraOf (b.app (op ⦋0⦌) (nerveEquiv.symm c))).1 ⟶
        (algebraOf (b.app (op ⦋0⦌) (nerveEquiv.symm d))).1,
      (algebraEdge φ).edge = b.app (op ⦋1⦌) (nerve.edgeMk l).edge →
        ∀ x, ρd (f x) = CommDGAlgCat.zeroHomologyMap φ (ρc x)) (x : Rc) :
    (ρd.trans (componentsValue b d).symm.toRingEquiv) (f x) =
      ((componentAlgebras (b ≫ toAnimated k)).map l).hom
        ((ρc.trans (componentsValue b c).symm.toRingEquiv) x) := by
  obtain ⟨χ, hχ, hχ'⟩ := componentsValue_naturality b l
  exact symm_square (componentsValue b c) (componentsValue b d)
    ((componentAlgebras (b ≫ toAnimated k)).map l) (CommDGAlgCat.zeroHomologyMap χ) f ρc ρd hχ'
    (h χ hχ) x

/-- **The models over a diagram of dg algebras.**  A transformation from the models of `r` to a
diagram `b` whose map of components comes from a natural map `ε` with pushout squares gives
pushouts of the rings of the levels of `r` to those in degree zero of `b`. -/
theorem exists_levelModelPushouts {r ry : SmallIndex.{u} ⥤ CommAlgCat.{u} k}
    {b : nerve InjectiveIndex.{u} ⟶ DGAlgebra k}
    (α : componentAlgebras (semifreeAlgebrasDiagram (levelModels r) ≫ toAnimated k) ≅
      wideSubcategoryInclusion injectiveMaps.{u} ⋙ r)
    (β : wideSubcategoryInclusion injectiveMaps.{u} ⋙ ry ≅ componentAlgebras (b ≫ toAnimated k))
    (ε : r ⟶ ry)
    (hε : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T),
      IsPushout (r.map (indexHom g)) (ε.app _) (ε.app _) (ry.map (indexHom g)))
    {H : nerve InjectiveIndex.{u} ⊗ Δ[1] ⟶ DGAlgebra k}
    {h₀ : ι₀ ≫ H = semifreeAlgebrasDiagram (levelModels r)} {h₁ : ι₁ ≫ H = b}
    {η : componentAlgebras (semifreeAlgebrasDiagram (levelModels r) ≫ toAnimated k) ⟶
      componentAlgebras (b ≫ toAnimated k)}
    (hη : η = α.hom ≫ Functor.whiskerLeft _ ε ≫ β.hom)
    (hH : ∀ d, (liftedPiZero k).app (op ⦋1⦌) ((toAnimated k).app (op ⦋1⦌)
        (component H h₀ h₁ (nerveEquiv.symm d)).edge) =
      ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map (η.app d)))
    {R : FintypeCat.{0} ⥤ CommRingCat.{u}}
    (ρ : ∀ (S : FintypeCat.{0}) [Nonempty S],
      R.obj S ≃+* (algebraOf (b.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex S)))).1.zeroHomology)
    (hρ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
      (hg : Function.Injective g)
      (φ : (algebraOf (b.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex S)))).1 ⟶
        (algebraOf (b.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex T)))).1),
      (algebraEdge φ).edge = b.app (op ⦋1⦌) (nerve.edgeMk (pointIndexHom g hg)).edge →
        ∀ c, ρ T (R.map g c) = CommDGAlgCat.zeroHomologyMap φ (ρ S c)) :
    ∃ τ : ∀ (S : FintypeCat.{0}) [Nonempty S],
        (levelNerve (AsSmall.up ⋙ r)).obj S →+* R.obj S,
      (∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T), Function.Injective g →
        IsPushout ((levelNerve (AsSmall.up ⋙ r)).map g) (CommRingCat.ofHom (τ S))
          (CommRingCat.ofHom (τ T)) (R.map g)) ∧
      ∀ (S : FintypeCat.{0}) [hS : Nonempty S]
        (ψ : ((levelModels r).obj (pointIndex S)).1 ⟶
          (algebraOf (b.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex S)))).1),
        SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm (pointIndex S))) (𝟙 Δ[1]) ≫ H) =
          (algebraEdge ψ).edge →
        ∀ z : CommDGAlgCat.zeroCycles ((levelModels r).obj (pointIndex S)).1, ∀ c,
          (show (r.obj (AsSmall.up.obj ⟨S, hS⟩) : Type u) from
              ((levelModelsProj r).app (pointIndex S)).hom.toAlgHom z.1) =
              (levelObjIso (AsSmall.up ⋙ r) S hS).hom.hom c →
            CommDGAlgCat.zeroHomologyMap ψ (CommDGAlgCat.toZeroHomology _ z) = ρ S (τ S c) := by
  obtain ⟨τ, hτ, hτv⟩ := exists_ringPushouts α β ε hε (levelModelValue r) (levelModelValue_map r)
    (fun S hS => (ρ S).trans (componentsValue b (pointIndex S)).symm.toRingEquiv)
    (fun {S T hS hT'} g hg => by
      have h := componentsValue_symm_natural b (pointIndexHom g hg) (R.map g) (ρ S) (ρ T)
        (hρ g hg)
      with_reducible exact h)
  refine ⟨τ, hτ, fun S hS ψ hψ z c hc => ?_⟩
  have hx := hτv S ((componentsValue (semifreeAlgebrasDiagram (levelModels r))
    (pointIndex S)).symm (CommDGAlgCat.toZeroHomology _ z)) c
  have hq := levelModelValue_symm r (pointIndex S) z
  specialize hx (hq.trans hc)
  rw [← hη] at hx
  have hval := componentsValue_map (component H h₀ h₁ (nerveEquiv.symm (pointIndex S)))
    (hH (pointIndex S)) ψ hψ.symm ((componentsValue (semifreeAlgebrasDiagram (levelModels r))
      (pointIndex S)).symm (CommDGAlgCat.toZeroHomology _ z))
  refine ((congrArg (CommDGAlgCat.zeroHomologyMap ψ)
    ((componentsValue (semifreeAlgebrasDiagram (levelModels r)) (pointIndex S)).apply_symm_apply
      _)).symm.trans hval.symm).trans ?_
  with_reducible exact apply_of_trans_symm_eq (componentsValue b (pointIndex S)) (ρ S) hx

variable {Y U : Prestack k} [Quasicategory Y.points] [Quasicategory U.points]
  (hT : InfinityCat.IsEquivalence (toAnimated k)) (G : Y ⟶ U)
  {LY : nerve SmallIndex.{u} ⟶ Y.points} {LU : nerve SmallIndex.{u} ⟶ U.points}
  (hY : IsLevelDiagram LY) (hU : IsLevelDiagram LU)
  (e : Edge (LU.app (op ⦋0⦌) onePoint) ((LY ≫ Prestack.Hom.points G).app (op ⦋0⦌) onePoint))
  (tU : ∀ z, animatedAlgebras.IsTruncated 0 ((LU ≫ U.proj).app (op ⦋0⦌) z))
  (j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))
  (hj : AreNaturallyEquivalent (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ LY)
    (j ≫ (smoothPoints Y).ι ≫ dgPoints.point Y))

omit [Quasicategory Y.points] [Quasicategory U.points] in
include hT hU e tU hj in
/-- **The models of the ambient levels map to the algebras of the levels.**  On components the
transformation is, up to natural isomorphisms, the natural map `ε` of the levels. -/
theorem exists_ambientSquare :
    ∃ (K : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ U.points) (u₀ : ι₀ ≫ K = LU)
      (u₁ : ι₁ ≫ K = LY ≫ Prestack.Hom.points G)
      (ε : componentAlgebras (LU ≫ U.proj) ⟶ componentAlgebras (LY ≫ Y.proj))
      (H : nerve InjectiveIndex.{u} ⊗ Δ[1] ⟶ DGAlgebra k)
      (h₀ : ι₀ ≫ H = semifreeAlgebrasDiagram (levelModels (componentAlgebras (LU ≫ U.proj))))
      (h₁ : ι₁ ≫ H = (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y)
      (α : componentAlgebras (semifreeAlgebrasDiagram
          (levelModels (componentAlgebras (LU ≫ U.proj))) ≫
            toAnimated k) ≅
        wideSubcategoryInclusion injectiveMaps.{u} ⋙ componentAlgebras (LU ≫ U.proj))
      (β : wideSubcategoryInclusion injectiveMaps.{u} ⋙ componentAlgebras (LY ≫ Y.proj) ≅
        componentAlgebras (((j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y) ≫ toAnimated k))
      (η : componentAlgebras (semifreeAlgebrasDiagram
          (levelModels (componentAlgebras (LU ≫ U.proj))) ≫
            toAnimated k) ⟶
        componentAlgebras (((j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y) ≫ toAnimated k)),
      homMk (component K u₀ u₁ onePoint).toTruncated = homMk e.toTruncated ∧
      InfinityCat.nerveHomotopy (Functor.whiskerRight ε ULiftHom.up.{u, u + 1, u + 1}) =
        K ≫ U.proj ≫ liftedPiZero k ∧
      η = α.hom ≫ Functor.whiskerLeft _ ε ≫ β.hom ∧
      ∀ d, (liftedPiZero k).app (op ⦋1⦌) ((toAnimated k).app (op ⦋1⦌)
          (component H h₀ h₁ (nerveEquiv.symm d)).edge) =
        ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map (η.app d)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  obtain ⟨K, u₀, u₁, hK⟩ := hU.exists_transformation (LY ≫ Prestack.Hom.points G) e
  have k₀ : ι₀ ≫ K ≫ U.proj = LU ≫ U.proj := by rw [← Category.assoc, u₀]
  have k₁ : ι₁ ≫ K ≫ U.proj = LY ≫ Y.proj := by
    rw [← Category.assoc, u₁, Category.assoc, Prestack.Hom.points_proj]
  obtain ⟨ε, hε⟩ := exists_componentMap (K ≫ U.proj) k₀ k₁
  have ha : AreNaturallyEquivalent
      (semifreeAlgebrasDiagram (levelModels (componentAlgebras (LU ≫ U.proj))) ≫ toAnimated k)
      (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ LU ≫ U.proj) := by
    obtain ⟨P, p₀, p₁, hP⟩ := exists_componentsModel
      (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ LU ≫ U.proj) fun z => tU _
    rw [componentAlgebras_nerveMap] at p₀
    exact ⟨P, p₀, p₁, hP⟩
  have hb : AreNaturallyEquivalent
      (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ LY ≫ Y.proj)
      (((j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y) ≫ toAnimated k) := by
    have h := hj.comp_right Y.proj
    rw [Category.assoc j, Prestack.smoothPoints_point_proj] at h
    simp only [Category.assoc] at h ⊢
    exact h
  obtain ⟨H, h₀, h₁, α, β, η, hη, hH⟩ :=
    exists_lift_restriction hT _ ha hb (K ≫ U.proj) k₀ k₁ hε
  exact ⟨K, u₀, u₁, ε, H, h₀, h₁, α, β, η, hK, hε.trans (Category.assoc _ _ _), hη, hH⟩

include hT hY hU tU hj in
/-- **The models of the ambient levels over the levels.**  The models map to the algebras of `j`,
and the rings of the levels of `j` are pushed out from those of the ambient levels along maps of
index sets, compatibly with the maps on homology in degree zero. -/
theorem exists_ambientLevels
    (hex : ∀ (y : Y.points _⦋0⦌)
      (d : Edge (LU.app (op ⦋0⦌) onePoint) ((Prestack.Hom.points G).app (op ⦋0⦌) y)),
      ∃ g : Edge (LY.app (op ⦋0⦌) onePoint) y,
        homMk e.toTruncated ≫ homMk (g.map (Prestack.Hom.points G)).toTruncated =
          homMk d.toTruncated)
    (huniq : ∀ (y : Y.points _⦋0⦌) (g g' : Edge (LY.app (op ⦋0⦌) onePoint) y),
      homMk e.toTruncated ≫ homMk (g.map (Prestack.Hom.points G)).toTruncated =
        homMk e.toTruncated ≫ homMk (g'.map (Prestack.Hom.points G)).toTruncated →
      homMk g.toTruncated = homMk g'.toTruncated)
    {R : FintypeCat.{0} ⥤ CommRingCat.{u}}
    (ρ : ∀ (S : FintypeCat.{0}) [Nonempty S],
      R.obj S ≃+* CommDGAlgCat.zeroHomology (Prestack.levelAlgebra j (pointIndex S)).1)
    (hρ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
      (hg : Function.Injective g)
      (φ : (Prestack.levelAlgebra j (pointIndex S)).1 ⟶ (Prestack.levelAlgebra j (pointIndex T)).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _
          (j.app _ (nerve.edgeMk (pointIndexHom g hg)).edge) →
        ∀ c, ρ T (R.map g c) = CommDGAlgCat.zeroHomologyMap φ (ρ S c)) :
    ∃ (H : nerve InjectiveIndex.{u} ⊗ Δ[1] ⟶ DGAlgebra k)
      (_ : ι₀ ≫ H = CoherentNerve.nerveToCoherent
        (levelModels (componentAlgebras (LU ≫ U.proj)) ⋙ algebraConstantForms k))
      (_ : ι₁ ≫ H = (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y)
      (τ : ∀ (S : FintypeCat.{0}) [Nonempty S],
        (levelNerve (AsSmall.up ⋙ componentAlgebras (LU ≫ U.proj))).obj S →+* R.obj S),
      (∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T), Function.Injective g →
        IsPushout ((levelNerve (AsSmall.up ⋙ componentAlgebras (LU ≫ U.proj))).map g)
          (CommRingCat.ofHom (τ S)) (CommRingCat.ofHom (τ T)) (R.map g)) ∧
      ∀ (S : FintypeCat.{0}) [hS : Nonempty S]
        (ψ : ((levelModels (componentAlgebras (LU ≫ U.proj))).obj (pointIndex S)).1 ⟶
          (Prestack.levelAlgebra j (pointIndex S)).1),
        SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm (pointIndex S))) (𝟙 Δ[1]) ≫ H) =
          (algebraEdge ψ).edge →
        ∀ z : CommDGAlgCat.zeroCycles
          ((levelModels (componentAlgebras (LU ≫ U.proj))).obj (pointIndex S)).1, ∀ c,
          (show ((componentAlgebras (LU ≫ U.proj)).obj (AsSmall.up.obj ⟨S, hS⟩) : Type u) from
              ((levelModelsProj (componentAlgebras (LU ≫ U.proj))).app
                (pointIndex S)).hom.toAlgHom z.1) =
              (levelObjIso (AsSmall.up ⋙ componentAlgebras (LU ≫ U.proj)) S hS).hom.hom c →
            CommDGAlgCat.zeroHomologyMap ψ (CommDGAlgCat.toZeroHomology _ z) = ρ S (τ S c) := by
  obtain ⟨K, u₀, u₁, ε, H, h₀, h₁, α, β, η, hK, hε, hη, hH⟩ :=
    exists_ambientSquare hT G hU e tU j hj
  obtain ⟨τ, hτ, hτv⟩ := exists_levelModelPushouts (r := componentAlgebras (LU ≫ U.proj))
    (h₀ := h₀) (h₁ := h₁) α β ε
    (fun {S T hS hT'} g => by
      let θ : singleton.{u} ⟶ (pointIndex.{u} S).obj :=
        AsSmall.up.map (ObjectProperty.homMk (FintypeCat.homMk fun _ => Classical.arbitrary S))
      have h₁' := (isPushout_componentAlgebras G hY hU e hex huniq θ u₀ u₁ hK hε).flip
      have h₂ :=
        (isPushout_componentAlgebras G hY hU e hex huniq (θ ≫ indexHom g) u₀ u₁ hK hε).flip
      rw [Functor.map_comp, Functor.map_comp] at h₂
      exact h₂.of_left (ε.naturality (indexHom g)) h₁')
    hη hH ρ hρ
  exact ⟨H, h₀, h₁, τ, hτ, hτv⟩

end DerivedGeometry.SupportConditions

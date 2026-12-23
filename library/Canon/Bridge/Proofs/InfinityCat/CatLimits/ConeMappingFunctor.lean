import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.InfinityCat.CatLimits.CellInduction
import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConePoint
import Canon.Lemmas.InfinityCat.CatLimits.ConeLimFunctor
import Canon.Lemmas.InfinityCat.CatLimits.StageReindex

/-!
# Maps into the infinity-categories of cones, as a functor of the shape

For an infinity-category `T` the spaces of maps from `T` to the infinity-categories of cones over
the pullbacks of a diagram depend contravariantly on the simplicial set over the shape and are
glued from their values on simplices.  The invertibility of the edges of such a map is checked
on simplices, as the restriction of cones to the boundary of a simplex is an inner fibration.

## Main definitions and results

* `InfinityCat.CatLimits.IsGluedOnSimplices.of_levelwise`
* `InfinityCat.CatLimits.isGluedOnSimplices_coneLimFunctor`
* `InfinityCat.CatLimits.coneMappingFunctor`,
  `InfinityCat.CatLimits.isGluedOnSimplices_coneMappingFunctor`.
-/

universe v u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat.CatLimits

section Levelwise

variable {K : SSet.{u}} {F : (Over K)ᵒᵖ ⥤ SSet.{v}}

/-- A functor that is a sheaf on simplices at every dimension is glued on simplices. -/
theorem IsGluedOnSimplices.of_levelwise
    (h : ∀ m : ℕ,
      IsSheafOnSimplicesOver (F ⋙ (evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋m⦌))) :
    IsGluedOnSimplices F := by
  intro W C x hx
  have hx' : ∀ (d : SimplexCategoryᵒᵖ) (w : W.obj d) (m n : ℕ) (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n])
      (t : Δ[n] ⟶ C.left),
      (F.map (Over.homMk θ : Over.mk ((θ ≫ t) ≫ C.hom) ⟶ Over.mk (t ≫ C.hom)).op).app d
        ((x n t).app d w) = (x m (θ ≫ t)).app d w := fun d w m n θ t =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (hx m n θ t) d) w
  have hd : ∀ (d : SimplexCategoryᵒᵖ) (w : W.obj d), ∃! a : (F.obj (op C)).obj d,
      ∀ (n : ℕ) (t : Δ[n] ⟶ C.left),
        (F.map (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C).op).app d a = (x n t).app d w :=
    fun d w => by
      obtain ⟨⟨m⟩⟩ := d
      exact h m C (fun n t => (x n t).app _ w) (hx' _ w)
  choose a ha ha' using hd
  let g : W ⟶ F.obj (op C) :=
    { app := fun d => ↾(a d)
      naturality := fun d d' θ => by
        ext w
        refine (ha' d' (W.map θ w) _ fun n t => ?_).symm
        change (F.map _).app d' ((F.obj (op C)).map θ (a d w)) = _
        rw [NatTrans.naturality_apply, ha]
        exact (NatTrans.naturality_apply (x n t) θ w).symm }
  refine ⟨g, fun n t => ?_, fun g' hg' => ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_
    exact ha d w n t
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_
    exact ha' d w _ fun n t => ConcreteCategory.congr_hom (NatTrans.congr_app (hg' n t) d) w

end Levelwise

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The cones over the pullbacks of a diagram are glued from simplices. -/
theorem isGluedOnSimplices_coneLimFunctor : IsGluedOnSimplices (coneLimFunctor p) :=
  IsGluedOnSimplices.of_levelwise (isSheafOnSimplicesOver_coneLimFunctor p)

/-- The restriction of cones over a simplex to its boundary is an inner fibration. -/
theorem innerFibration_coneLimFunctor_boundary {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ K) :
    InnerFibration ((coneLimFunctor p).map (boundaryOver s).op) := by
  have h : (coneLimFunctor p).map (boundaryOver s).op =
      coneRestrict p (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι s := by
    ext d c
    exact coneLim_ext fun e σ j d' v t =>
      coneLimMap_leg _ (uliftMap_comp_pullDiagram p (boundaryOver s)) c σ j v t
  rw [h]
  exact innerFibration_coneRestrict _ s

instance (C : (Over K)ᵒᵖ) : Quasicategory ((coneLimFunctor p).obj C) :=
  inferInstanceAs (Quasicategory (coneLim _))

/-- The infinity-category of cones over the pullback to a simplicial set over the shape. -/
noncomputable abbrev pulledConeApex (A : Over K) : CatObj.{u} :=
  coneApex (pullDiagram p A.hom)

/-- The morphism between infinity-categories of cones given by a map over the shape. -/
noncomputable abbrev pulledConeMap {A B : Over K} (g : B ⟶ A) :
    pulledConeApex p A ⟶ pulledConeApex p B :=
  coneApexMap g.left (uliftMap_comp_pullDiagram p g)

variable (T : CatObj.{u})

/-- The spaces of maps from an infinity-category into the infinity-categories of cones over the
pullbacks of a diagram. -/
noncomputable def coneMappingFunctor : (Over K)ᵒᵖ ⥤ SSet.{u + 1} where
  obj A := SSet.uliftFunctor.{u + 1, u}.obj (sHom T (pulledConeApex p A.unop))
  map g := SSet.uliftFunctor.{u + 1, u}.map (CatObj.postcomp T (pulledConeMap p g.unop))
  map_id A := by
    have h : pulledConeMap p (𝟙 A.unop) = 𝟙 _ := (coneLimFunctor p).map_id A
    ext d ⟨w⟩
    refine ULift.ext _ _ (((CatObj.postcomp_app T _ d w).trans
      (congrArg (fun f => sComp w (constSimplex f d)) h)).trans ?_)
    rw [constSimplex_id]
    exact sComp_id w
  map_comp {A B C} g g' := by
    have h : pulledConeMap p (g'.unop ≫ g.unop) =
        pulledConeMap p g.unop ≫ pulledConeMap p g'.unop := (coneLimFunctor p).map_comp g g'
    ext d ⟨w⟩
    refine ULift.ext _ _ (((CatObj.postcomp_app T _ d w).trans
      (congrArg (fun f => sComp w (constSimplex f d)) h)).trans ?_)
    rw [← sComp_constSimplex, ← sComp_assoc]
    exact ((CatObj.postcomp_app T (pulledConeMap p g'.unop) d _).trans
      (congrArg (sComp · _) (CatObj.postcomp_app T (pulledConeMap p g.unop) d w))).symm

/-- The values of a restricted map into cones. -/
theorem act_map_coneMappingFunctor {A B : Over K} (g : B ⟶ A) {d d' : SimplexCategoryᵒᵖ}
    (φ : d ⟶ d') (w : (sHom T (pulledConeApex p A)).obj d) (a : T.carrier.obj d') :
    CatObj.act ((sHom T (pulledConeApex p B)).map φ
        (sComp w (constSimplex (pulledConeMap p g) d))) a =
      ((coneLimFunctor p).map g.op).app d' (CatObj.act ((sHom T _).map φ w) a) := by
  rw [sComp_map, map_constSimplex, CatObj.act_sComp, CatObj.act_constSimplex]
  rfl

/-- The spaces of maps into the cones are glued from simplices. -/
theorem isGluedOnSimplices_coneMappingFunctor :
    IsGluedOnSimplices (coneMappingFunctor p T) := by
  refine IsGluedOnSimplices.of_levelwise fun m C x hx => ?_
  let d₀ : SimplexCategoryᵒᵖ := op ⦋m⦌
  let y : ∀ {d' : SimplexCategoryᵒᵖ}, (d₀ ⟶ d') → T.carrier.obj d' → ∀ (n : ℕ)
      (t : Δ[n] ⟶ C.left), ((coneLimFunctor p).obj (op (Over.mk (t ≫ C.hom)))).obj d' :=
    fun φ a n t => CatObj.act ((sHom T _).map φ (x n t).down) a
  have hy : ∀ {d' : SimplexCategoryᵒᵖ} (φ : d₀ ⟶ d') (a : T.carrier.obj d') (k n : ℕ)
      (θ : (Δ[k] : SSet.{u}) ⟶ Δ[n]) (t : Δ[n] ⟶ C.left),
      ((coneLimFunctor p).map (Over.homMk θ : Over.mk ((θ ≫ t) ≫ C.hom) ⟶
        Over.mk (t ≫ C.hom)).op).app d' (y φ a n t) = y φ a k (θ ≫ t) := fun φ a k n θ t =>
    (act_map_coneMappingFunctor p T (Over.homMk θ : Over.mk ((θ ≫ t) ≫ C.hom) ⟶
        Over.mk (t ≫ C.hom)) φ (x n t).down a).symm.trans
      (congrArg (fun w => CatObj.act ((sHom T _).map φ w) a)
        (congrArg ULift.down (hx k n θ t)))
  have hd : ∀ (d' : SimplexCategoryᵒᵖ) (φ : d₀ ⟶ d') (a : T.carrier.obj d'),
      ∃! c : ((coneLimFunctor p).obj (op C)).obj d', ∀ (n : ℕ) (t : Δ[n] ⟶ C.left),
        ((coneLimFunctor p).map (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C).op).app d' c =
          y φ a n t := fun d' φ a => by
    obtain ⟨⟨k⟩⟩ := d'
    exact isSheafOnSimplicesOver_coneLimFunctor p k C (y φ a) (hy φ a)
  choose f hf hf' using hd
  have hnat : ∀ {d' d'' : SimplexCategoryᵒᵖ} (θ : d' ⟶ d'') (φ : d₀ ⟶ d')
      (a : T.carrier.obj d'), f d'' (φ ≫ θ) (T.carrier.map θ a) =
        ((coneLimFunctor p).obj (op C)).map θ (f d' φ a) := fun {d' d''} θ φ a => by
    refine (hf' d'' _ _ _ fun n t => ?_).symm
    rw [NatTrans.naturality_apply, hf]
    change _ = CatObj.act ((sHom T _).map (φ ≫ θ) (x n t).down) (T.carrier.map θ a)
    rw [Functor.map_comp_apply, CatObj.act_map]
    rfl
  have hcore : ∀ a : T.carrier _⦋0⦌,
      f d₀ (𝟙 d₀) (T.carrier.map (SimplexCategory.const d₀.unop ⦋0⦌ 0).op a) ∈
        (core (pulledConeApex p C).carrier).obj d₀ := fun a e => by
    refine (isInvertibleEdge_iff_isEquivalenceEdge (X := (coneLimFunctor p).obj (op C)) _).2 ?_
    refine (isGluedOnSimplices_coneLimFunctor p).isEquivalenceEdge_of_simplices
      (fun n s => innerFibration_coneLimFunctor_boundary p s) _ fun n t => ?_
    let G : Over.mk (t ≫ C.hom) ⟶ C := Over.homMk t
    let a₀ : T.carrier.obj d₀ := T.carrier.map (SimplexCategory.const d₀.unop ⦋0⦌ 0).op a
    have hw : y (𝟙 d₀) a₀ n t = CatObj.act (x n t).down a₀ :=
      congrArg (fun w => CatObj.act w a₀) (Functor.map_id_apply (sHom T _) d₀ (x n t).down)
    refine (congrArg (fun z => IsEquivalenceEdge_o (Edge.mk' z))
      ((NatTrans.naturality_apply ((coneLimFunctor p).map G.op) e.op (f d₀ (𝟙 d₀) a₀)).trans
        (congrArg _ ((hf d₀ (𝟙 d₀) a₀ n t).trans hw)))).mpr ?_
    exact (isInvertibleEdge_iff_isEquivalenceEdge _).1 (CatObj.act_mem_core (x n t).down a e)
  refine ⟨ULift.up (CatObj.simplexOfFamily f hnat hcore), fun n t => ULift.ext _ _
    (CatObj.ext_act fun d' φ a => ?_), fun z hz => ULift.ext _ _
    (CatObj.ext_act fun d' φ a => ?_)⟩
  · refine (act_map_coneMappingFunctor p T (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C) φ
      (CatObj.simplexOfFamily f hnat hcore) a).trans ?_
    refine Eq.trans (congrArg _ ?_) (hf d' φ a n t)
    exact CatObj.act_map_simplexOfFamily (Y := pulledConeApex p C) (d := d₀) f hnat hcore φ a
  · refine Eq.trans (b := f d' φ a) ?_
      (CatObj.act_map_simplexOfFamily (Y := pulledConeApex p C) (d := d₀) f hnat hcore φ a).symm
    refine hf' d' φ a _ fun n t => ?_
    refine (act_map_coneMappingFunctor p T (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C) φ
      z.down a).symm.trans ?_
    exact congrArg (fun w => CatObj.act ((sHom T _).map φ w) a) (congrArg ULift.down (hz n t))

end InfinityCat.CatLimits

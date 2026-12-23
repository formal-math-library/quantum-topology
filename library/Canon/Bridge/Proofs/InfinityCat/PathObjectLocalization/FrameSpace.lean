import Canon.Bridge.Proofs.InfinityCat.RelativeCategoryLocalization
import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization.CoreEquivalence
import Canon.Lemmas.InfinityCat.PathObjectLocalization.Projection

/-!
# The simplicial space of maps out of frames

For a quasicategory `V` the maps out of the nerves of frames that invert the edges fixing the
vertex form a simplicial space.  The projections make it levelwise equivalent to the classifying
diagram of `V`, so a family of such maps indexed by the simplices of a simplicial set gives a map
into `V`, and a homotopy of families an invertible transformation.

## Main definitions and results

* `InfinityCat.frameSpace V`, `InfinityCat.frameComparison V`.
* `InfinityCat.frameFamilyMap`, `InfinityCat.frameFamilyHomotopy`.
* `InfinityCat.exists_frameRectification`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

open LocalizationExistence CobordismGeneral.Localisation

variable (V : SSet.{u}) [Quasicategory V]

/-- The maps out of the frames over `Δ[n]` that invert the edges fixing the vertex. -/
def frameMaps (n : ℕ) : ((ihom (nerve (Frame.{u} n))).obj V).Subcomplex :=
  fullSubcomplex _ {G | InvertsEdges (Frame.fixedEdges n) (homOfVertex G)}

omit [Quasicategory V] in
/-- Restriction along a monotone map of vertices keeps those maps. -/
theorem range_frameRestrict_le {k n : ℕ} (α : Fin (k + 1) →o Fin (n + 1)) :
    Subcomplex.range ((frameMaps V n).ι ≫ (pre (nerveMap (Frame.map.{u} α))).app V) ≤
      frameMaps V k := by
  refine range_le_fullSubcomplex _ fun w e he => ?_
  change V.IsInvertibleEdge ((homOfVertex (((pre (nerveMap (Frame.map.{u} α))).app V).app _
    w.1)).app _ e)
  rw [homOfVertex_pre_app_vertex]
  exact (vertex_mem_fullSubcomplex_iff _).1 w.2 _ (congrArg α he)

/-- Restriction along a monotone map of vertices. -/
def frameRestrict {k n : ℕ} (α : Fin (k + 1) →o Fin (n + 1)) :
    (frameMaps V n : SSet.{u}) ⟶ (frameMaps V k : SSet.{u}) :=
  Subcomplex.lift _ (range_frameRestrict_le V α)

/-- The simplicial space of maps out of frames. -/
def frameSpace : SimplicialObject SSet.{u} where
  obj m := (core (frameMaps V m.unop.len : SSet.{u}) : SSet.{u})
  map θ := coreMap (frameRestrict V θ.unop.toOrderHom)
  map_id m := by
    refine Eq.trans (congrArg coreMap ?_) (coreMap_id _)
    refine (cancel_mono (frameMaps V m.unop.len).ι).1 ?_
    refine (Subcomplex.lift_ι _ _).trans ?_
    have h : nerveMap (Frame.map.{u} (𝟙 m : m ⟶ m).unop.toOrderHom) = 𝟙 _ :=
      (congrArg nerveMap Frame.map_id).trans rfl
    rw [h, pre_id, NatTrans.id_app]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_comp {a b c} θ θ' := by
    refine Eq.trans (congrArg coreMap ?_) (coreMap_comp _ _)
    refine (cancel_mono (frameMaps V c.unop.len).ι).1 ?_
    refine (Subcomplex.lift_ι _ _).trans ?_
    rw [Category.assoc, frameRestrict, frameRestrict, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
      Category.assoc, ← NatTrans.comp_app, ← pre_map]
    have h : nerveMap (Frame.map.{u} (θ ≫ θ').unop.toOrderHom) =
        nerveMap (Frame.map.{u} θ'.unop.toOrderHom) ≫ nerveMap (Frame.map θ.unop.toOrderHom) :=
      (congrArg nerveMap (Frame.map_comp _ _)).trans rfl
    rw [h]

omit [Quasicategory V] in
/-- The projection sends maps out of the simplex to maps that invert the fixed edges. -/
theorem range_toSimplex_pre_le (n : ℕ) :
    Subcomplex.range ((pre (Frame.toSimplex.{u} n)).app V) ≤ frameMaps V n := by
  refine range_le_fullSubcomplex _ fun w e he => ?_
  rw [homOfVertex_pre_app_vertex]
  exact isInvertibleEdge_app (homOfVertex w) (Frame.invertsEdges_toSimplex n e he)

/-- Restriction along the projection. -/
def simplexToFrames (n : ℕ) :
    (ihom (Δ[n] : SSet.{u})).obj V ⟶ (frameMaps V n : SSet.{u}) :=
  Subcomplex.lift _ (range_toSimplex_pre_le V n)

/-- The comparison from the classifying diagram. -/
def frameComparison : classifyingDiagram V ⟶ frameSpace V where
  app m := coreMap (simplexToFrames V m.unop.len)
  naturality m m' θ := by
    refine (coreMap_comp _ _).symm.trans (Eq.trans (congrArg coreMap ?_) (coreMap_comp _ _))
    refine (cancel_mono (frameMaps V m'.unop.len).ι).1 ?_
    rw [Category.assoc, Category.assoc, simplexToFrames, simplexToFrames, frameRestrict,
      Subcomplex.lift_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map]
    exact congrArg (fun φ => (pre φ).app V) (Frame.nerveMap_map_toSimplex θ.unop).symm

/-- The comparison is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_frameComparison :
    Canon.IsLevelwiseWeakEquivalence (frameComparison V) := fun m => by
  have : Quasicategory (Δ[m.unop.len] : SSet.{u}) :=
    SSet.ChainColimit.quasicategory_stdSimplex _
  obtain ⟨P, hP, he⟩ := exists_isEquivalence_restriction (E := V)
    (Frame.isLocalizationAt_toSimplex.{u} m.unop.len)
  have h : simplexToFrames V m.unop.len = P :=
    (cancel_mono (frameMaps V m.unop.len).ι).1 ((Subcomplex.lift_ι _ _).trans hP.symm)
  exact isWeakEquivalence_coreMap_of_isEquivalence (h ▸ he)

/-- A rectification of the frame space: a map to the classifying diagram that is inverse to the
comparison up to homotopy. -/
theorem exists_frameRectification :
    ∃ ρ : frameSpace V ⟶ classifyingDiagram V,
      SSet.π₀.mk (Canon.mapSpace.ofHom (frameComparison V ≫ ρ)) =
        SSet.π₀.mk (Canon.mapSpace.ofHom (𝟙 (classifyingDiagram V))) := by
  have hV : Canon.IsInjectivelyFibrant
      (classifyingDiagram V : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
    isInjectivelyFibrant_classifyingDiagram
  obtain ⟨c, hc⟩ := (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
    (isLevelwiseWeakEquivalence_frameComparison V) hV).bijective_mapπ₀.2
    (SSet.π₀.mk (Canon.mapSpace.ofHom (𝟙 (classifyingDiagram V))))
  obtain ⟨x, rfl⟩ := c.mk_surjective
  obtain ⟨ρ, rfl⟩ := Canon.mapSpace.ofHom_surjective x
  rw [SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom] at hc
  exact ⟨ρ, hc⟩

variable {V} {A : SSet.{u}}

/-- A family of maps out of frames indexed by the simplices of `A`. -/
structure FrameFamily (A : SSet.{u}) (V : SSet.{u}) where
  /-- The maps. -/
  map : ∀ (m : SimplexCategoryᵒᵖ), A.obj m → (nerve (Frame.{u} m.unop.len) ⟶ V)
  naturality : ∀ {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (a : A.obj m),
    map m' (A.map θ a) = nerveMap (Frame.map θ.unop.toOrderHom) ≫ map m a
  inverts : ∀ (m : SimplexCategoryᵒᵖ) (a : A.obj m),
    InvertsEdges (Frame.fixedEdges m.unop.len) (map m a)

/-- The transpose of the family at one degree. -/
def FrameFamily.evalMap (φ : FrameFamily A V) (m : SimplexCategoryᵒᵖ) :
    nerve (Frame.{u} m.unop.len) ⊗ (rowZero A).obj m ⟶ V where
  app l := ↾fun p => (φ.map m p.2).app l p.1
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p =>
    NatTrans.naturality_apply (φ.map m p.2) θ p.1

omit [Quasicategory V] in
/-- The transpose at a vertex is the map. -/
theorem FrameFamily.homOfVertex_evalMap (φ : FrameFamily A V) (m : SimplexCategoryᵒᵖ)
    (a : A.obj m) : homOfVertex ((curry (φ.evalMap m)).app (op ⦋0⦌) a) = φ.map m a := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_
  rfl

omit [Quasicategory V] in
/-- The transpose lands in the maps that invert the fixed edges. -/
theorem FrameFamily.range_curry_le (φ : FrameFamily A V) (m : SimplexCategoryᵒᵖ) :
    Subcomplex.range (curry (φ.evalMap m)) ≤ frameMaps V m.unop.len := by
  refine range_le_fullSubcomplex _ fun a => ?_
  exact (congrArg (InvertsEdges (Frame.fixedEdges m.unop.len))
    (φ.homOfVertex_evalMap m a)).mpr (φ.inverts m a)

/-- A map out of a discrete simplicial set lands in the core. -/
theorem range_le_core_of_const {T : Type u} {Y : SSet.{u}}
    (f : (Functor.const SimplexCategoryᵒᵖ).obj T ⟶ Y) : Subcomplex.range f ≤ core Y := by
  rintro l _ ⟨a, rfl⟩ e
  rw [← NatTrans.naturality_apply]
  refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_id (f.app (op ⦋0⦌) a))
  exact (NatTrans.naturality_apply f (SimplexCategory.σ (n := 0) 0).op a).symm

/-- The map of simplicial spaces given by a family. -/
def frameFamilyMap (φ : FrameFamily A V) : rowZero A ⟶ frameSpace V where
  app m := Subcomplex.lift (Subcomplex.lift (curry (φ.evalMap m)) (φ.range_curry_le m))
    (range_le_core_of_const _)
  naturality m m' θ := by
    refine (cancel_mono (core _).ι).1 ?_
    refine (cancel_mono (frameMaps V m'.unop.len).ι).1 ?_
    show (rowZero A).map θ ≫ curry (φ.evalMap m') =
      curry (φ.evalMap m) ≫ (pre (nerveMap (Frame.map.{u} θ.unop.toOrderHom))).app V
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app, uncurry_curry]
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p => ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality θ p.2) l) p.1

/-- The family of a map, through the projections. -/
def FrameFamily.ofMap (g : A ⟶ V) : FrameFamily A V where
  map m a := Frame.toSimplex m.unop.len ≫
    (SSet.yonedaEquiv.symm (g.app m a) : SSet.stdSimplex.obj m.unop ⟶ V)
  naturality {m m'} θ a := by
    rw [← Category.assoc, Frame.nerveMap_map_toSimplex]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (Frame.toSimplex m'.unop.len ≫ ·) ?_
    rw [NatTrans.naturality_apply g θ a]
    exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (by rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]; rfl))
  inverts m a e he := isInvertibleEdge_app
    (SSet.yonedaEquiv.symm (g.app m a) : SSet.stdSimplex.obj m.unop ⟶ V)
    (Frame.invertsEdges_toSimplex m.unop.len e he)

omit [Quasicategory V] in
/-- The family of a map gives the map followed by the comparison. -/
theorem frameFamilyMap_ofMap (g : A ⟶ V) :
    frameFamilyMap (FrameFamily.ofMap g) =
      rowZeroMap g ≫ classifyingRow V ≫ frameComparison V := by
  refine NatTrans.ext (funext fun m => ?_)
  refine (cancel_mono (core _).ι).1 ?_
  refine (cancel_mono (frameMaps V m.unop.len).ι).1 ?_
  show curry ((FrameFamily.ofMap g).evalMap m) =
    ((rowZeroMap g).app m ≫ curry (rowEval V m)) ≫ (pre (Frame.toSimplex.{u} m.unop.len)).app V
  refine uncurry_injective ?_
  rw [uncurry_curry, uncurry_pre_app, uncurry_natural_left, uncurry_curry]
  exact SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p => rfl

/-- A family of invertible transformations between two families. -/
structure FrameFamily.Homotopy (φ φ' : FrameFamily A V) where
  /-- The transformations. -/
  map : ∀ (m : SimplexCategoryᵒᵖ), A.obj m → (nerve (Frame.{u} m.unop.len) ⊗ Δ[1] ⟶ V)
  naturality : ∀ {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (a : A.obj m),
    map m' (A.map θ a) = nerveMap (Frame.map θ.unop.toOrderHom) ▷ Δ[1] ≫ map m a
  ι₀_map : ∀ m a, ι₀ ≫ map m a = φ.map m a
  ι₁_map : ∀ m a, ι₁ ≫ map m a = φ'.map m a
  invertible : ∀ m a, IsInvertibleTransformation (map m a)

variable {φ φ' : FrameFamily A V} (H : FrameFamily.Homotopy φ φ')

/-- The transpose of a homotopy at one degree. -/
def FrameFamily.Homotopy.evalMap (m : SimplexCategoryᵒᵖ) :
    nerve (Frame.{u} m.unop.len) ⊗ ((rowZero A).obj m ⊗ Δ[1]) ⟶ V where
  app l := ↾fun p => (H.map m p.2.1).app l
    (show (nerve (Frame.{u} m.unop.len) ⊗ Δ[1] : SSet.{u}).obj l from (p.1, p.2.2))
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p =>
    NatTrans.naturality_apply (H.map m p.2.1) θ
      (show (nerve (Frame.{u} m.unop.len) ⊗ Δ[1] : SSet.{u}).obj _ from (p.1, p.2.2))

omit [Quasicategory V] in
/-- The transpose of a homotopy at the end `0`. -/
theorem FrameFamily.Homotopy.ι₀_curry (m : SimplexCategoryᵒᵖ) :
    ι₀ ≫ curry (H.evalMap m) = curry (φ.evalMap m) := by
  rw [← curry_natural_left]
  refine congrArg curry (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p => ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (H.ι₀_map m p.2) l) p.1

omit [Quasicategory V] in
/-- The transpose of a homotopy at the end `1`. -/
theorem FrameFamily.Homotopy.ι₁_curry (m : SimplexCategoryᵒᵖ) :
    ι₁ ≫ curry (H.evalMap m) = curry (φ'.evalMap m) := by
  rw [← curry_natural_left]
  refine congrArg curry (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p => ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (H.ι₁_map m p.2) l) p.1

omit [Quasicategory V] in
/-- The transpose of a homotopy at a vertex is one of its two ends. -/
theorem FrameFamily.Homotopy.homOfVertex_evalMap (m : SimplexCategoryᵒᵖ) (a : A.obj m)
    (j : Fin 2) :
    homOfVertex ((curry (H.evalMap m)).app (op ⦋0⦌)
        (show ((rowZero A).obj m ⊗ Δ[1] : SSet.{u}) _⦋0⦌ from
          (a, stdSimplex.obj₀Equiv.symm j))) =
      (if j = 0 then φ.map m a else φ'.map m a) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_
  let z : (nerve (Frame.{u} m.unop.len) ⊗ Δ[1] : SSet.{u}).obj l :=
    (c, (Δ[1] : SSet.{u}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm j))
  refine Eq.trans (show _ = (H.map m a).app l z from rfl) ?_
  fin_cases j
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (H.ι₀_map m a) l) c
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (H.ι₁_map m a) l) c

/-- The transpose of a homotopy lands in the maps that invert the fixed edges. -/
theorem FrameFamily.Homotopy.range_curry_le (m : SimplexCategoryᵒᵖ) :
    Subcomplex.range (curry (H.evalMap m)) ≤ frameMaps V m.unop.len := by
  refine range_le_fullSubcomplex _ ?_
  rintro ⟨a, t⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  refine (congrArg (InvertsEdges (Frame.fixedEdges m.unop.len))
    (H.homOfVertex_evalMap m a j)).mpr ?_
  split
  exacts [φ.inverts m a, φ'.inverts m a]

/-- The transpose of a homotopy has invertible edges. -/
theorem FrameFamily.Homotopy.range_lift_le (m : SimplexCategoryᵒᵖ) :
    Subcomplex.range (Subcomplex.lift (curry (H.evalMap m)) (H.range_curry_le m)) ≤
      core (frameMaps V m.unop.len : SSet.{u}) := by
  rintro l _ ⟨p, rfl⟩ e
  rw [← NatTrans.naturality_apply]
  refine isInvertibleEdge_fullSubcomplex _ ?_
  generalize ((rowZero A).obj m ⊗ Δ[1] : SSet.{u}).map e.op p = q
  obtain ⟨a, t⟩ := q
  change IsInvertibleEdge (Edge.mk' ((curry (H.evalMap m)).app (op ⦋1⦌) (a, t)))
  refine isInvertibleEdge_mk' (isInvertibleEdge_of_components _ fun k => ?_)
  have e₁ : ((curry (H.evalMap m)).app (op ⦋1⦌) (a, t)).app (op ⦋1⦌) (𝟙 _)
      ((nerve (Frame.{u} m.unop.len)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k) =
      (H.map m a).app (op ⦋1⦌)
        ((nerve (Frame.{u} m.unop.len)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k,
          (Δ[1] : SSet.{u}).map (𝟙 _) t) := rfl
  rw [e₁, Functor.map_id_apply]
  refine (invertsEdge_iff (𝟙 V) _).1 ?_
  obtain ⟨i, rfl⟩ := (stdSimplex.objMk₁_bijective (n := 1)).2 t
  fin_cases i
  · refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_id ((ι₁ ≫ H.map m a).app _ k))
    refine ((NatTrans.naturality_apply (ι₁ ≫ H.map m a)
      (SimplexCategory.σ (n := 0) 0).op k).symm.trans ?_)
    refine congrArg ((H.map m a).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
    · exact congrArg (fun f => (nerve (Frame.{u} m.unop.len)).map (Quiver.Hom.op f) k)
        (Subsingleton.elim _ _)
    · refine stdSimplex.objEquiv.injective ?_
      ext j : 3
      fin_cases j <;> rfl
  · refine isInvertibleEdge_of_edge_eq ?_ (H.invertible m a k)
    refine congrArg ((H.map m a).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
    · exact congrArg (fun f => (nerve (Frame.{u} m.unop.len)).map (Quiver.Hom.op f) k)
        (Subsingleton.elim _ _)
    · refine stdSimplex.objEquiv.injective ?_
      ext j : 3
      fin_cases j <;> rfl
  · refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_id ((ι₀ ≫ H.map m a).app _ k))
    refine ((NatTrans.naturality_apply (ι₀ ≫ H.map m a)
      (SimplexCategory.σ (n := 0) 0).op k).symm.trans ?_)
    refine congrArg ((H.map m a).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
    · exact congrArg (fun f => (nerve (Frame.{u} m.unop.len)).map (Quiver.Hom.op f) k)
        (Subsingleton.elim _ _)
    · refine stdSimplex.objEquiv.injective ?_
      ext j : 3
      fin_cases j <;> rfl

/-- The homotopy of maps of simplicial spaces given by a homotopy of families. -/
def frameFamilyHomotopy : rowZero A ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ frameSpace V where
  app m := Subcomplex.lift _ (H.range_lift_le m)
  naturality m m' θ := by
    refine (cancel_mono (core _).ι).1 ?_
    refine (cancel_mono (frameMaps V m'.unop.len).ι).1 ?_
    show (rowZero A).map θ ▷ Δ[1] ≫ curry (H.evalMap m') =
      curry (H.evalMap m) ≫ (pre (nerveMap (Frame.map.{u} θ.unop.toOrderHom))).app V
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app, uncurry_curry]
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p => ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (H.naturality θ p.2.1) l)
      (show (nerve (Frame.{u} m'.unop.len) ⊗ Δ[1] : SSet.{u}).obj l from (p.1, p.2.2))

/-- The homotopy starts at the first family. -/
theorem ι₀_frameFamilyHomotopy (m : SimplexCategoryᵒᵖ) :
    ι₀ ≫ (frameFamilyHomotopy H).app m = (frameFamilyMap φ).app m :=
  (cancel_mono (core _).ι).1 ((cancel_mono (frameMaps V m.unop.len).ι).1 (H.ι₀_curry m :))

/-- The homotopy ends at the second family. -/
theorem ι₁_frameFamilyHomotopy (m : SimplexCategoryᵒᵖ) :
    ι₁ ≫ (frameFamilyHomotopy H).app m = (frameFamilyMap φ').app m :=
  (cancel_mono (core _).ι).1 ((cancel_mono (frameMaps V m.unop.len).ι).1 (H.ι₁_curry m :))

end InfinityCat

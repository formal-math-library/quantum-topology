import Canon.AlgebraicTopology.KTheory.Noncommutative.Presheaf
import Canon.Lemmas.ComplementaryLemmas.ExactPrecomposition
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# The K-theory of exact functors, natural in the source

An exact functor `F : B' ⟶ B` of stable ∞-categories restricts exact functors out of `B` to exact
functors out of `B'`, and this restriction is itself exact.  So it acts on the `S`-construction of
the exact functors to a fixed stable ∞-category, and on its realization.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

noncomputable section

namespace ComplementaryLemmas

/-- The exact functors, as morphisms of simplicial sets. -/
def exactMorphisms : MorphismProperty SSet.{u} := fun _ _ F => IsExactFunctor F

instance : exactMorphisms.{u}.IsMultiplicative where
  id_mem _ := ⟨fun _ hz => hz, fun _ _ _ _ _ _ _ _ _ _ _ h => h⟩
  comp_mem _ _ hF hG := isExactFunctor_comp hF hG

variable {C D E : SSet.{u}}

/-- An exact functor carries gap diagrams to gap diagrams. -/
def gapMap {P : Type u} [Preorder P] {F : C ⟶ D} (hF : IsExactFunctor F) (Z : P → Prop)
    (S : (Fin 3 →o P) → (Fin 3 →o P) → Prop) :
    (gapSubcomplex C Z S : SSet.{u}) ⟶ gapSubcomplex D Z S :=
  Subcomplex.lift ((gapSubcomplex C Z S).ι ≫ (ihom (nerve P)).map F) <|
    InfinityCat.range_le_fullSubcomplex (P := {G | IsGapDiagram Z S (homOfVertex G)}) _ fun G => by
      change IsGapDiagram Z S (homOfVertex _)
      rw [NatTrans.comp_app_apply, InfinityCat.homOfVertex_map]
      obtain ⟨h₀, h₂⟩ : IsGapDiagram Z S (homOfVertex G.1) :=
        (vertex_mem_fullSubcomplex_iff_pred _ G.1).1 G.2
      refine ⟨fun p hp => hF.1 _ (h₀ p hp), fun σ₁ σ₂ hσ => ?_⟩
      obtain ⟨a, b, c, d, f, g, f', g', h, τ₁, τ₂, e₁, e₂, hτ⟩ := h₂ σ₁ σ₂ hσ
      exact ⟨_, _, _, _, _, _, _, _, _, τ₁.map F, τ₂.map F, congrArg (F.app _) e₁,
        congrArg (F.app _) e₂, hF.2 τ₁ τ₂ hτ⟩

theorem gapMap_ι {P : Type u} [Preorder P] {F : C ⟶ D} (hF : IsExactFunctor F) (Z : P → Prop)
    (S : (Fin 3 →o P) → (Fin 3 →o P) → Prop) :
    gapMap hF Z S ≫ (gapSubcomplex D Z S).ι = (gapSubcomplex C Z S).ι ≫ (ihom (nerve P)).map F :=
  Subcomplex.lift_ι _ _

/-- Restriction of gap diagrams commutes with exact functors. -/
theorem comp_gapMap {P P' : Type u} [Preorder P] [Preorder P'] {F : C ⟶ D}
    (hF : IsExactFunctor F) {Z : P → Prop} {S : (Fin 3 →o P) → (Fin 3 →o P) → Prop}
    {Z' : P' → Prop} {S' : (Fin 3 →o P') → (Fin 3 →o P') → Prop} {g : nerve P' ⟶ nerve P}
    {r : (gapSubcomplex C Z S : SSet.{u}) ⟶ gapSubcomplex C Z' S'}
    {r' : (gapSubcomplex D Z S : SSet.{u}) ⟶ gapSubcomplex D Z' S'}
    (h : r ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (pre g).app C)
    (h' : r' ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (pre g).app D) :
    r ≫ gapMap hF Z' S' = gapMap hF Z S ≫ r' := by
  rw [← cancel_mono (gapSubcomplex D Z' S').ι, Category.assoc, Category.assoc, gapMap_ι, h',
    reassoc_of% h, reassoc_of% gapMap_ι hF, NatTrans.naturality]

theorem gapMap_id {P : Type u} [Preorder P] (h : IsExactFunctor (𝟙 C)) (Z : P → Prop)
    (S : (Fin 3 →o P) → (Fin 3 →o P) → Prop) : gapMap h Z S = 𝟙 _ := by
  rw [← cancel_mono (gapSubcomplex C Z S).ι, gapMap_ι, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.id_comp]

theorem gapMap_comp {P : Type u} [Preorder P] {F : C ⟶ D} {G : D ⟶ E} (hF : IsExactFunctor F)
    (hG : IsExactFunctor G) (h : IsExactFunctor (F ≫ G)) (Z : P → Prop)
    (S : (Fin 3 →o P) → (Fin 3 →o P) → Prop) :
    gapMap h Z S = gapMap hF Z S ≫ gapMap hG Z S := by
  rw [← cancel_mono (gapSubcomplex E Z S).ι, gapMap_ι, Category.assoc, gapMap_ι,
    reassoc_of% gapMap_ι hF, Functor.map_comp]

/-- The `S`-construction, on exact functors. -/
def sInftyFunctor : WideSubcategory exactMorphisms.{u} ⥤ SimplicialObject SSet.{u} where
  obj C := sInfty C.obj
  map F :=
    { app _ := gapMap F.property _ _
      naturality _ _ θ := comp_gapMap F.property
        (g := nerveMap (SimplexCategory.Ar.map θ.unop.toOrderHom).monotone.functor) rfl rfl }
  map_id C := NatTrans.ext (funext fun _ => gapMap_id (exactMorphisms.id_mem C.obj) _ _)
  map_comp F G := NatTrans.ext (funext fun _ =>
    gapMap_comp F.property G.property (exactMorphisms.comp_mem _ _ F.property G.property) _ _)

/-- The `q`-fold `S`-construction along the diagonal, on exact functors. -/
def multiGapFunctor (q : ℕ) : WideSubcategory exactMorphisms.{u} ⥤ SimplicialObject SSet.{u} where
  obj C := multiGapDiag C.obj q
  map F :=
    { app _ := gapMap F.property _ _
      naturality _ _ θ := comp_gapMap F.property
        (g := nerveMap (multiArMap (q := q) θ.unop.toOrderHom).monotone.functor) rfl rfl }
  map_id C := NatTrans.ext (funext fun _ => gapMap_id (exactMorphisms.id_mem C.obj) _ _)
  map_comp F G := NatTrans.ext (funext fun _ =>
    gapMap_comp F.property G.property (exactMorphisms.comp_mem _ _ F.property G.property) _ _)

/-- The small idempotent complete stable ∞-categories and the exact functors between them, as an
ordinary category. -/
abbrev PerfCat : Type (u + 1) :=
  InducedWideCategory SSet.{u}
    (fun B : {X : SSet.{u} // IsStableCategory X ∧ IsIdempotentComplete X} => B.1)
    exactMorphisms.{u}

/-- The exact functors to a stable ∞-category `E`, with precomposition. -/
def exactFunctorsTo (hE : IsStableCategory E) :
    PerfCat.{u}ᵒᵖ ⥤ WideSubcategory exactMorphisms.{u} where
  obj B := ⟨exactFunctors B.unop.1 E⟩
  map {B B'} F := ⟨exactPrecomp F.unop.property E,
    isExactFunctor_exactPrecomp B'.unop.2.1 B.unop.2.1 hE F.unop.property⟩
  map_id _ := WideSubcategory.hom_ext _ (exactPrecomp_id (exactMorphisms.id_mem _))
  map_comp F G := WideSubcategory.hom_ext _ (exactPrecomp_comp G.unop.property F.unop.property
    (exactMorphisms.comp_mem _ _ G.unop.property F.unop.property))

/-- The realization of a simplicial diagram of simplicial sets, as a functor. -/
def realizationFunctor : SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (curriedTensor SSet.{u} ⋙
    (Functor.whiskeringLeft SimplexCategory SSet.{u} SSet.{u}).obj stdSimplex) ⋙ coendFunctor _ _

/-- The singular complex of the geometric realization, a functorial Kan complex. -/
def realizationKanComplex :
    SSet.{u} ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y :=
  ObjectProperty.lift _ (toTop ⋙ TopCat.toSSet) fun _ => TopCat.kanComplex_toSSet_obj _

/-- The space `|(S_•^∞ Fun^ex(B, E))^iso|`, as a functor of `B` for precomposition with exact
functors. -/
def waldhausenSpaces (hE : IsStableCategory E) :
    PerfCat.{u}ᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y :=
  exactFunctorsTo hE ⋙ sInftyFunctor ⋙ (SimplicialObject.whiskering _ _).obj coreFunctor ⋙
    realizationFunctor ⋙ realizationKanComplex

/-- The space `|((S^∞)^{(q)} Fun^ex(B, E))^iso|`, as a functor of `B` for precomposition with exact
functors. -/
def deloopedSpaces (hE : IsStableCategory E) (q : ℕ) :
    PerfCat.{u}ᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y :=
  exactFunctorsTo hE ⋙ multiGapFunctor q ⋙ (SimplicialObject.whiskering _ _).obj coreFunctor ⋙
    realizationFunctor ⋙ realizationKanComplex

/-- The quasicategories beneath the objects of `PerfCat`. -/
def perfQCat : PerfCat.{u} ⥤ QCat.KanCore.{u} where
  obj B := ⟨B.1, B.2.1.quasicategory⟩
  map F := ObjectProperty.homMk F.hom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem ofNerve_mem_catPerf {n : SimplexCategoryᵒᵖ} (c : (nerve PerfCat.{u}).obj n) :
    (nerveMap perfQCat ≫ CoherentNerve.ofNerve QCat.KanCore.{u}).app n c ∈ catPerf.{u}.obj n := by
  let f := nerveMap perfQCat ≫ CoherentNerve.ofNerve QCat.KanCore.{u}
  refine ⟨fun i => ?_, fun e => ?_⟩
  · have h : quasicategoryOfQuasicategories.map i.op (f.app n c) =
        f.app _ ((nerve PerfCat.{u}).map i.op c) := (NatTrans.naturality_apply f i.op c).symm
    refine (congrArg (fun σ : quasicategoryOfQuasicategories.{u} _⦋0⦌ =>
      IsStableCategory (σ.obj ⟨⟨0⟩⟩).obj ∧ IsIdempotentComplete (σ.obj ⟨⟨0⟩⟩).obj) h).mpr ?_
    exact (((nerve PerfCat.{u}).map i.op c : ComposableArrows PerfCat.{u} 0).obj 0).2
  · have h : quasicategoryOfQuasicategories.map e.op (f.app n c) =
        f.app _ ((nerve PerfCat.{u}).map e.op c) := (NatTrans.naturality_apply f e.op c).symm
    refine (congrArg (fun σ : quasicategoryOfQuasicategories.{u} _⦋1⦌ =>
      IsExactFunctor (quasicategoryOfQuasicategories.edgeFunctor σ)) h).mpr ?_
    let c' : ComposableArrows PerfCat.{u} 1 := (nerve PerfCat.{u}).map e.op c
    have h' : quasicategoryOfQuasicategories.edgeFunctor (f.app (op ⦋1⦌) c') =
        (c'.map' 0 1).hom :=
      congrArg InducedCategory.Hom.hom
        ((SimplicialCategory.homEquiv' _ _).symm_apply_apply (perfQCat.map (c'.map' 0 1)))
    exact (congrArg (fun F => IsExactFunctor F) h').mpr (c'.map' 0 1).property

/-- Chains of exact functors, as simplices of the ∞-category `Cat^perf`. -/
def toCatPerf : nerve PerfCat.{u} ⟶ (catPerf.{u} : SSet.{u + 1}) :=
  Subcomplex.lift (nerveMap perfQCat ≫ CoherentNerve.ofNerve QCat.KanCore.{u}) (by
    rintro n _ ⟨c, rfl⟩
    exact ofNerve_mem_catPerf c)

end ComplementaryLemmas

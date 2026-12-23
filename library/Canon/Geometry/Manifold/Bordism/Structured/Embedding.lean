import Canon.Geometry.Manifold.Bordism.Structured.Germy

/-!
# Cut-respecting embeddings of bordisms

The bordisms with compact cut grid and the cut-respecting embeddings between them form a category:
an embedding is a morphism of the families `ι M × U → U` over the identity of `U` which pulls the
grid and the labelling back and whose image contains the core of the target. Changes of base,
labels and multisimplices act on this category by functors, and sending an embedding to the germ
of the span with identity left leg is a functor to the groupoid of bordisms and germs.

## Main definitions

* `Manifold.StructuredSite.CompactBordism`, with its category structure
* `Manifold.StructuredSite.CompactBordism.toGerm`
-/

open CategoryTheory Limits Opposite Set Topology Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace StructuredSite

variable {S : StructuredSite} {d : ℕ}

/-- A bordism whose cut grid is compact: the whole regions between cuts, the trash bin included,
are proper over the base. These are the objects of the categories whose nerves make up the
multiple bordism category with cut-respecting embeddings.

See more: grady-pavlov-extended-field-theories-local p.26 -/
@[ext]
structure CompactBordism (S : StructuredSite) {d : ℕ} (U : S.StCart) (l : ℕ)
    (m : Multisimplex d) : Type where
  /-- The bordism. -/
  bordism : Bordism S U l m
  isCompact : bordism.grid.IsCompact

namespace CompactBordism

variable {U U' : S.StCart} {l l' : ℕ} {m m' : Multisimplex d}

/-- A cut-respecting embedding of compact bordisms: a morphism of their families over the identity
of the base that pulls the grid and the labelling back and reaches the core of the target.

See more: grady-pavlov-extended-field-theories-local p.27 -/
@[ext]
structure Hom (A B : CompactBordism S U l m) : Type where
  /-- The morphism of families. -/
  map : A.bordism.family ⟶ B.bordism.family
  base_eq : map.base = 𝟙 U.obj
  grid_eq : FEmb.CutGrid.comap map B.bordism.grid = A.bordism.grid
  partition_eq : ∀ x, B.bordism.partition (S.reduction.map map.total x) = A.bordism.partition x
  core_subset : B.bordism.core ⊆ range (S.reduction.map map.total)

/-- The core of the target of an embedding pulls back to the core of the source. -/
theorem Hom.mem_core {A B : CompactBordism S U l m} (φ : Hom A B) {x : A.bordism.family.Tot}
    (hx : S.reduction.map φ.map.total x ∈ B.bordism.core) : x ∈ A.bordism.core := by
  refine ⟨?_, fun h => hx.2 ((φ.partition_eq x).trans h)⟩
  rw [← φ.grid_eq]
  have h := hx.1
  simp only [FEmb.CutGrid.hull, FEmb.CutGrid.region, mem_iInter] at h ⊢
  exact h

/-- An embedding reaches the core of its target. -/
theorem Hom.core_range {A B : CompactBordism S U l m} (φ : Hom A B) :
    B.bordism.core ⊆ range (S.reduction.map φ.map.total) :=
  φ.core_subset

/-- Two embeddings in a row reach the core of the last target. -/
theorem Hom.comp_core_subset {A B C : CompactBordism S U l m} (φ : Hom A B) (ψ : Hom B C) :
    C.bordism.core ⊆ range (S.reduction.map (φ.map ≫ ψ.map).total) := fun y hy => by
  obtain ⟨x, rfl⟩ := ψ.core_range hy
  obtain ⟨w, rfl⟩ := φ.core_range (ψ.mem_core hy)
  exact ⟨w, map_comp_apply _ _ _⟩

/-- Compact bordisms and cut-respecting embeddings form a category. -/
instance : Category (CompactBordism S U l m) where
  Hom := Hom
  id A :=
    { map := 𝟙 _
      base_eq := rfl
      grid_eq := FEmb.CutGrid.comap_id _
      partition_eq := fun x => congrArg A.bordism.partition (map_id_apply x)
      core_subset := fun x _ => ⟨x, map_id_apply x⟩ }
  comp {A B C} φ ψ :=
    { map := φ.map ≫ ψ.map
      base_eq := by rw [FEmb.comp_base, φ.base_eq, ψ.base_eq]; exact Category.comp_id _
      grid_eq := by rw [FEmb.CutGrid.comap_comp, ψ.grid_eq, φ.grid_eq]
      partition_eq := fun x => by
        rw [FEmb.comp_total, map_comp_apply, ψ.partition_eq, φ.partition_eq]
      core_subset := φ.comp_core_subset ψ }
  id_comp φ := Hom.ext (Category.id_comp φ.map)
  comp_id φ := Hom.ext (Category.comp_id φ.map)
  assoc φ ψ χ := Hom.ext (Category.assoc φ.map ψ.map χ.map)

variable {A A' B B' : CompactBordism S U l m}

/-- The map of total spaces of an embedding lies over the base. -/
theorem Hom.total_snd (φ : A ⟶ B) : φ.map.total ≫ prod.snd = prod.snd :=
  (φ.map.isFiberwiseOpenEmbedding.1.trans (congrArg (CategoryStruct.comp prod.snd) φ.base_eq)).trans
    (Category.comp_id _)

/-- The map of total spaces of an embedding is an open embedding. -/
theorem openEmbedding_total (φ : A ⟶ B) : IsStructuredOpenEmbedding S.reduction φ.map.total := by
  have h : S.IsFiberwiseOpenEmbedding (prod.snd : A.bordism.total ⟶ U.obj)
      (prod.snd : B.bordism.total ⟶ U.obj) φ.map.total φ.map.base := φ.map.isFiberwiseOpenEmbedding
  rw [φ.base_eq] at h
  exact h.openEmbedding_of_id

/-- Embeddings of equal bordisms are equal when their maps of total spaces are. -/
theorem hom_heq (hA : A = A') (hB : B = B') {φ : A ⟶ B} {ψ : A' ⟶ B'}
    (h : HEq φ.map.total ψ.map.total) : HEq φ ψ := by
  subst hA; subst hB
  exact heq_of_eq (Hom.ext (FEmb.hom_ext (eq_of_heq h) (φ.base_eq.trans ψ.base_eq.symm)))

/-- The compact bordism carried along a change of base, labels and multisimplices. -/
@[reducible]
def transform (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    (A : CompactBordism S U l m) : CompactBordism S U' l' m' :=
  ⟨A.bordism.transform g F f, (Bordism.isCompact_comap A.isCompact g).reindex f⟩

/-- The map of total spaces of an embedding carried along a change of base. -/
def baseTotal (φ : A ⟶ B) (g : U' ⟶ U) :
    S.embedding.obj A.bordism.manifold ⨯ U'.obj ⟶ S.embedding.obj B.bordism.manifold ⨯ U'.obj :=
  prod.lift (A.bordism.totalMap g ≫ φ.map.total ≫ prod.fst) prod.snd

/-- The base changed map covers the map. -/
theorem baseTotal_totalMap (φ : A ⟶ B) (g : U' ⟶ U) :
    baseTotal φ g ≫ B.bordism.totalMap g = A.bordism.totalMap g ≫ φ.map.total := by
  apply prod.hom_ext
  · rw [Category.assoc, prod.map_fst, Category.comp_id, baseTotal, prod.lift_fst, Category.assoc]
  · rw [Category.assoc, prod.map_snd, baseTotal, prod.lift_snd_assoc, Category.assoc,
      φ.total_snd, prod.map_snd]

/-- The base changed map is a base change of the map. -/
theorem isPullback_baseTotal (φ : A ⟶ B) (g : U' ⟶ U) :
    IsPullback (A.bordism.totalMap g) (baseTotal φ g) φ.map.total (B.bordism.totalMap g) := by
  refine IsPullback.of_isLimit' ⟨(baseTotal_totalMap φ g).symm⟩
    (PullbackCone.IsLimit.mk _ (fun c => prod.lift (c.fst ≫ prod.fst) (c.snd ≫ prod.snd))
      (fun c => ?_) (fun c => ?_) fun c u h₁ h₂ => ?_)
  all_goals apply prod.hom_ext
  · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
  · have w := congrArg (fun k => CategoryStruct.comp k prod.snd) c.condition
    simp only [Category.assoc, prod.map_snd, φ.total_snd] at w
    rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc, Category.assoc, w]
  · have w := congrArg (fun k => CategoryStruct.comp k prod.fst) c.condition
    simp only [Category.assoc, prod.map_fst, Category.comp_id] at w
    rw [Category.assoc, baseTotal, prod.lift_fst, ← w]
    have key : prod.lift (c.fst ≫ prod.fst) (c.snd ≫ prod.snd) ≫ A.bordism.totalMap g = c.fst := by
      have w' := congrArg (fun k => CategoryStruct.comp k prod.snd) c.condition
      simp only [Category.assoc, prod.map_snd, φ.total_snd] at w'
      apply prod.hom_ext
      · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
      · rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc, Category.assoc, w']
    rw [reassoc_of% key]
  · rw [Category.assoc, baseTotal, prod.lift_snd, prod.lift_snd]
  · rw [prod.lift_fst, ← h₁, Category.assoc, prod.map_fst, Category.comp_id]
  · rw [prod.lift_snd, ← h₂, Category.assoc, baseTotal, prod.lift_snd]

/-- An embedding carried along a change reaches the core of its target. -/
theorem transform_core_range (φ : A ⟶ B) (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l')
    (f : m' ⟶ m) :
    (B.transform g F f).bordism.core ⊆
      range (S.reduction.map (baseTotal (A := A) (B := B) φ g)) := fun y hy => by
  rw [range_of_isPullback (isPullback_baseTotal φ g) (openEmbedding_total φ)]
  exact Hom.core_range φ (Bordism.core_transform g F f B.bordism hy)

/-- An embedding carried along a change of base, labels and multisimplices. -/
def transformHom (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m) (φ : A ⟶ B) :
    A.transform g F f ⟶ B.transform g F f where
  map := FEmb.trivialHom (baseTotal (A := A) (B := B) φ g) (prod.lift_snd _ _)
    (openEmbedding_of_isPullback (isPullback_baseTotal φ g) (openEmbedding_total φ))
  base_eq := rfl
  grid_eq := by
    have e : FEmb.trivialHom (baseTotal (A := A) (B := B) φ g) (prod.lift_snd _ _)
        (openEmbedding_of_isPullback (isPullback_baseTotal φ g) (openEmbedding_total φ)) ≫
        FEmb.trivialBaseChange B.bordism.manifold B.bordism.dim_eq g =
        FEmb.trivialBaseChange A.bordism.manifold A.bordism.dim_eq g ≫ φ.map :=
      FEmb.hom_ext (baseTotal_totalMap φ g)
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg _ φ.base_eq.symm)))
    change FEmb.CutGrid.reindex f (FEmb.CutGrid.comap _ (FEmb.CutGrid.comap _ B.bordism.grid)) = _
    rw [← FEmb.CutGrid.comap_comp, e, FEmb.CutGrid.comap_comp, φ.grid_eq]
  partition_eq x := by
    change F.hom.toFun (B.bordism.partition (S.reduction.map (B.bordism.totalMap g)
        (S.reduction.map (baseTotal φ g) x))) =
      F.hom.toFun (A.bordism.partition (S.reduction.map (A.bordism.totalMap g) x))
    rw [← map_comp_apply, baseTotal_totalMap, map_comp_apply, φ.partition_eq]
  core_subset := transform_core_range φ g F f

/-- The functor of compact bordisms given by a change of base, labels and multisimplices. -/
def transformFunctor (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m) :
    CompactBordism S U l m ⥤ CompactBordism S U' l' m' where
  obj A := A.transform g F f
  map φ := transformHom g F f φ
  map_id A := by
    refine Hom.ext (FEmb.hom_ext ?_ rfl)
    change baseTotal (𝟙 A) g = 𝟙 _
    apply prod.hom_ext
    · rw [baseTotal, prod.lift_fst, Category.id_comp]
      change A.bordism.totalMap g ≫ 𝟙 _ ≫ prod.fst = prod.fst
      rw [Category.id_comp, prod.map_fst, Category.comp_id]
    · rw [baseTotal, prod.lift_snd, Category.id_comp]
  map_comp {A B C} φ ψ := by
    refine Hom.ext (FEmb.hom_ext ?_ (Category.id_comp _).symm)
    change baseTotal (φ ≫ ψ) g = baseTotal φ g ≫ baseTotal ψ g
    apply prod.hom_ext
    · have e : ∀ {X Y : CompactBordism S U l m} (χ : X ⟶ Y), baseTotal χ g ≫ prod.fst =
          X.bordism.totalMap g ≫ χ.map.total ≫ prod.fst := fun _ => prod.lift_fst _ _
      rw [Category.assoc, e, e, reassoc_of% baseTotal_totalMap φ g]
      change _ ≫ (φ.map.total ≫ ψ.map.total) ≫ prod.fst = _
      rw [Category.assoc]
    · rw [Category.assoc, baseTotal, baseTotal, baseTotal, prod.lift_snd, prod.lift_snd,
        prod.lift_snd]

/-- The changes by identities do nothing to compact bordisms. -/
theorem transformFunctor_id (U : S.StCart) (l : ℕ) (m : Multisimplex d) :
    transformFunctor (𝟙 U) (𝟙 (FinPointed.of l)) (𝟙 m) = 𝟭 (CompactBordism S U l m) := by
  refine Functor.hext (fun A => CompactBordism.ext (Bordism.transform_id A.bordism))
    fun A B φ => hom_heq (CompactBordism.ext (Bordism.transform_id A.bordism))
      (CompactBordism.ext (Bordism.transform_id B.bordism)) (heq_of_eq ?_)
  change baseTotal φ (𝟙 U) = φ.map.total
  have h : ∀ C : CompactBordism S U l m, C.bordism.totalMap (𝟙 U) = 𝟙 _ := fun _ => prod.map_id_id
  have := baseTotal_totalMap φ (𝟙 U)
  rwa [h, h, Category.comp_id, Category.id_comp] at this

/-- Successive changes of compact bordisms compose to the composite functor. -/
theorem transformFunctor_comp {U'' : S.StCart} {l'' : ℕ} {m'' : Multisimplex d} (g : U' ⟶ U)
    (g' : U'' ⟶ U') (F : FinPointed.of l ⟶ FinPointed.of l')
    (F' : FinPointed.of l' ⟶ FinPointed.of l'') (f : m' ⟶ m) (f' : m'' ⟶ m') :
    transformFunctor (g' ≫ g) (F ≫ F') (f' ≫ f) =
      transformFunctor g F f ⋙ transformFunctor g' F' f' := by
  refine Functor.hext
    (fun A => CompactBordism.ext (Bordism.transform_comp g g' F F' f f' A.bordism)) fun A B φ =>
    hom_heq (CompactBordism.ext (Bordism.transform_comp g g' F F' f f' A.bordism))
      (CompactBordism.ext (Bordism.transform_comp g g' F F' f f' B.bordism)) (heq_of_eq ?_)
  change baseTotal φ (g' ≫ g) = baseTotal (transformHom g F f φ) g'
  apply prod.hom_ext
  · rw [baseTotal, baseTotal, prod.lift_fst, prod.lift_fst]
    change _ = prod.map (𝟙 _) g'.hom ≫ baseTotal φ g ≫ prod.fst
    rw [baseTotal, prod.lift_fst, ← Category.assoc (prod.map (𝟙 _) g'.hom), ← prod.map_id_comp]
    rfl
  · rw [baseTotal, baseTotal, prod.lift_snd, prod.lift_snd]

/-- A cut-respecting embedding as a span whose left leg is an identity. -/
@[reducible]
def toSpan (φ : A ⟶ B) : Bordism.Span A.bordism B.bordism where
  obj := A.bordism.total
  left := 𝟙 _
  right := φ.map.total
  openEmbedding_left := openEmbedding_id _
  openEmbedding_right := openEmbedding_total φ
  over_base := (Category.id_comp _).trans (Hom.total_snd φ).symm
  lt_eq i j := by
    rw [← φ.grid_eq]; ext x; rw [mem_preimage, map_id_apply]; rfl
  eq_eq i j := by
    rw [← φ.grid_eq]; ext x; rw [mem_preimage, map_id_apply]; rfl
  gt_eq i j := by
    rw [← φ.grid_eq]; ext x; rw [mem_preimage, map_id_apply]; rfl
  partition_eq x := by rw [φ.partition_eq, map_id_apply]
  core_left x _ := ⟨x, map_id_apply x⟩
  core_right := Hom.core_range φ

variable (S) in
/-- The functor from compact bordisms and embeddings to bordisms and germs: an embedding goes to
the germ of the span with identity left leg. -/
def toGerm (U : S.StCart) (l : ℕ) (m : Multisimplex d) :
    CompactBordism S U l m ⥤ Bordism S U l m where
  obj A := A.bordism
  map φ := Bordism.Germ.mk (toSpan φ)
  map_id _ := rfl
  map_comp {A B C} φ ψ := by
    let s := toSpan φ
    let t := toSpan ψ
    refine (Bordism.Germ.sound (s := s.comp t) (t := toSpan (φ ≫ ψ)) (s.middle t) (𝟙 _)
      (s.middleFst t) (openEmbedding_id _) (Category.id_comp _) ?_ ?_).symm
    · change 𝟙 _ ≫ s.middleSnd t ≫ ψ.map.total = s.middleFst t ≫ φ.map.total ≫ ψ.map.total
      rw [Category.id_comp, ← Category.assoc (s.middleFst t), ← (s.isPullback_middle t).w,
        Category.comp_id]
    · rw [Category.id_comp]; exact (s.comp t).core_subset_left

end CompactBordism

variable (S d) in
/-- The categories of compact bordisms and cut-respecting embeddings as a functor to categories. -/
def compactBordismFunctor : BordismIndex S d ⥤ Cat.{0, 0} where
  obj x := Cat.of (CompactBordism S x.1.1.unop x.1.2 x.2.unop)
  map φ := (CompactBordism.transformFunctor φ.1.1.unop φ.1.2 φ.2.unop).toCatHom
  map_id _ := Cat.Hom.ext (CompactBordism.transformFunctor_id _ _ _)
  map_comp φ ψ := Cat.Hom.ext
    (CompactBordism.transformFunctor_comp φ.1.1.unop ψ.1.1.unop φ.1.2 ψ.1.2 φ.2.unop ψ.2.unop)

end StructuredSite

end Manifold

end

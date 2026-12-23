import Canon.Lemmas.FactorizationHomology.Particles.Kind
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap

/-!
# Configurations of particles as a functor

A morphism of families of surfaces moves particles from the members of its source to those of its
target. So the configurations of particles on the members are a functor from families of surfaces to
families of spaces.

## Main definitions

* `FactorizationHomology.ParticleKind.ofFamilies`: the functor on families.
* `FactorizationHomology.ParticleKind.toSpaces`: the functor from surfaces to spaces with their
  products.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory InfinityCat Topology
open OperadicNerve.Fam

noncomputable section

namespace FactorizationHomology.ParticleKind

variable {s : Bool} (K : ParticleKind s) {X Y Z : Families s} {c d : SimplexCategoryᵒᵖ}

/-! ### Moving particles -/

/-- The index map of a simplex of morphisms of families. -/
def index (F : (sHom X Y).obj d) : Fin X.1 → Option (Fin Y.1) :=
  Hom.index (simplexMap F (stdSimplex.vertex 0))

/-- The index map is constant. -/
theorem index_simplexMap (F : (sHom X Y).obj d) (p) : Hom.index (simplexMap F p) = index F := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
  exact ((isLocallyConstant_hom_index X Y).comp_continuous
    (simplexMap F).continuous).apply_eq_of_preconnectedSpace _ _

/-- Simplicial operators do not change the index map. -/
theorem index_map (F : (sHom X Y).obj d) (θ : d ⟶ c) : index ((sHom X Y).map θ F) = index F :=
  index_simplexMap F _

/-- A morphism of families carries a particle on a member to one on a member of the target. -/
def Carries (F : X ⟶ Y) (i : Fin X.1) (j : Fin Y.1) (x : K.space (X.2 i)) (y : K.space (Y.2 j)) :
    Prop :=
  ∃ f : X.2 i ⟶ Y.2 j, F.1 i = Sum.inr ⟨j, f⟩ ∧ K.act f x = y

/-- The singular simplices of particles on a surface. -/
abbrev Simplex (M : Surface.{0} s) (d : SimplexCategoryᵒᵖ) : Type :=
  (TopCat.toSSet.obj (K.space M)).obj d

/-- A simplex of morphisms of families carries a simplex of particles to another one. -/
def CarriesSimplex (F : (sHom X Y).obj d) (i : Fin X.1) (j : Fin Y.1)
    (σ : K.Simplex (X.2 i) d) (τ : K.Simplex (Y.2 j) d) : Prop :=
  ∀ p, K.Carries (simplexMap F p) i j (TopCat.toSSetObjEquiv _ d σ p)
    (TopCat.toSSetObjEquiv _ d τ p)

/-- Simplices of particles on the members that are kept are carried to simplices. -/
theorem exists_carriesSimplex (F : (sHom X Y).obj d) {i : Fin X.1} {j : Fin Y.1}
    (h : index F i = some j) (σ : K.Simplex (X.2 i) d) : ∃ τ, K.CarriesSimplex F i j σ τ := by
  choose f hf using fun p =>
    (simplexMap F p).exists_of_index_eq_some ((congrFun (index_simplexMap F p) i).trans h)
  have he : IsEmbedding fun f : X.2 i ⟶ Y.2 j => (Sum.inr ⟨j, f⟩ : Component X Y i) :=
    IsOpenEmbedding.inr.isEmbedding.comp IsOpenEmbedding.sigmaMk.isEmbedding
  have hc : Continuous f := he.continuous_iff.2 (((continuous_apply i).comp
    (continuous_subtype_val.comp (simplexMap F).continuous)).congr hf)
  refine ⟨(TopCat.toSSetObjEquiv _ d).symm ⟨fun p => K.act (f p) (TopCat.toSSetObjEquiv _ d σ p),
    (K.continuous_act _ _).comp (hc.prodMk (ContinuousMap.continuous _))⟩, fun p => ?_⟩
  exact ⟨f p, hf p, by rw [Equiv.apply_symm_apply]; rfl⟩

namespace CarriesSimplex

variable {K} {F : (sHom X Y).obj d} {i : Fin X.1} {j : Fin Y.1} {σ : K.Simplex (X.2 i) d}
  {τ τ' : K.Simplex (Y.2 j) d}

/-- A simplex of particles is carried to one simplex only. -/
theorem unique (h : K.CarriesSimplex F i j σ τ) (h' : K.CarriesSimplex F i j σ τ') : τ = τ' := by
  refine (TopCat.toSSetObjEquiv _ d).injective (ContinuousMap.ext fun p => ?_)
  obtain ⟨f, hf, e⟩ := h p
  obtain ⟨f', hf', e'⟩ := h' p
  obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hf.symm.trans hf'))).2
  exact e.symm.trans e'

/-- Simplicial operators respect the relation. -/
theorem map (h : K.CarriesSimplex F i j σ τ) (θ : d ⟶ c) :
    K.CarriesSimplex ((sHom X Y).map θ F) i j ((TopCat.toSSet.obj (K.space (X.2 i))).map θ σ)
      ((TopCat.toSSet.obj (K.space (Y.2 j))).map θ τ) :=
  fun _ => h _

/-- A simplex that carries particles keeps their member. -/
theorem index_eq (h : K.CarriesSimplex F i j σ τ) : index F i = some j :=
  let ⟨_, hf, _⟩ := h (stdSimplex.vertex 0)
  Hom.index_of_eq_inr _ hf

/-- Particles carried by a restricted simplex of morphisms are restrictions. -/
theorem exists_of_map {θ : d ⟶ c} {ρ : K.Simplex (Y.2 j) c}
    (h : K.CarriesSimplex ((sHom X Y).map θ F) i j ((TopCat.toSSet.obj (K.space (X.2 i))).map θ σ)
      ρ) : ∃ τ, K.CarriesSimplex F i j σ τ ∧ (TopCat.toSSet.obj (K.space (Y.2 j))).map θ τ = ρ := by
  obtain ⟨τ, h'⟩ := K.exists_carriesSimplex F (index_map F θ ▸ h.index_eq) σ
  exact ⟨τ, h', (h'.map θ).unique h⟩

end CarriesSimplex

/-! ### Moving configurations -/

/-- The particles on a member of the target that come from given configurations. -/
def images (F : (sHom X Y).obj d) {α : Fin X.1 → Option (Fin Y.1)} (hα : index F = α) (j : Fin Y.1)
    (x : ∀ i : {i : Fin X.1 // α i = some j}, (K.config (X.2 i.1)).obj d) :
    (K.config (Y.2 j)).obj d :=
  ⟨{τ | ∃ i, ∃ σ ∈ (x i).1, K.CarriesSimplex F i.1 j σ τ}, by
    choose g hg using fun i : {i : Fin X.1 // α i = some j} =>
      K.exists_carriesSimplex F ((congrFun hα i.1).trans i.2)
    refine (Set.finite_iUnion fun i => (x i).2.1.image (g i)).subset ?_
    rintro τ ⟨i, σ, hσ, h⟩
    exact Set.mem_iUnion.2 ⟨i, σ, hσ, (hg i σ).unique h⟩, by
    rintro τ ⟨i, σ, hσ, h⟩ τ' ⟨i', σ', hσ', h'⟩ hne p
    obtain ⟨f, hf, e⟩ := h p
    obtain ⟨f', hf', e'⟩ := h' p
    rw [← e, ← e', K.body_act, K.body_act]
    by_cases hi : i = i'
    · subst hi
      obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hf.symm.trans hf'))).2
      exact Set.disjoint_image_of_injective (Surface.Hom.isEmbedding f).1
        ((x i).2.2 hσ hσ' (fun e => hne (h.unique (e ▸ h'))) p)
    · exact ((simplexMap F p).2.2 i.1 i'.1 j f f' (fun e => hi (Subtype.ext e)) hf hf').mono
        (Set.image_subset_range _ _) (Set.image_subset_range _ _)⟩

/-- The images of configurations are compatible with simplicial operators. -/
theorem images_map (F : (sHom X Y).obj d) (θ : d ⟶ c) {G : (sHom X Y).obj c}
    (hG : G = (sHom X Y).map θ F) {α : Fin X.1 → Option (Fin Y.1)} (hα : index F = α)
    (hα' : index G = α) (j : Fin Y.1)
    (x : ∀ i : {i : Fin X.1 // α i = some j}, (K.config (X.2 i.1)).obj d) :
    K.images G hα' j (fun i => (K.config (X.2 i.1)).map θ (x i)) =
      (K.config (Y.2 j)).map θ (K.images F hα j x) := by
  subst hG
  refine Subtype.ext (Set.ext fun τ => ⟨?_, ?_⟩)
  · rintro ⟨i, _, ⟨σ, hσ, rfl⟩, h⟩
    obtain ⟨τ', h', rfl⟩ := h.exists_of_map
    exact ⟨τ', ⟨i, σ, hσ, h'⟩, rfl⟩
  · rintro ⟨τ', ⟨i, σ, hσ, h⟩, rfl⟩
    exact ⟨i, _, ⟨σ, hσ, rfl⟩, h.map θ⟩

/-- The operation on configurations that a simplex of morphisms of families gives. -/
def operation (F : (sHom X Y).obj d) (j : Fin Y.1) :
    (sHom ((K.configFam X).inputs (index F) j) ((K.configFam Y).member j)).obj d where
  app _ φ := ↾fun x => K.images ((sHom X Y).map φ F) (index_map F φ) j x
  naturality θ φ := ConcreteCategory.hom_ext _ _ fun x =>
    K.images_map ((sHom X Y).map φ F) θ (Functor.map_comp_apply (sHom X Y) φ θ F)
      (index_map F φ) (index_map F (φ ≫ θ)) j x

/-- The operation lies in the core: its target is a Kan complex. -/
theorem operation_mem_core (F : (sHom X Y).obj d) (j : Fin Y.1) :
    K.operation F j ∈ (core (sHom ((K.configFam X).inputs (index F) j)
      ((K.configFam Y).member j))).obj d := fun e => by
  have : SSet.KanComplex ((K.configFam Y).member j) :=
    inferInstanceAs (SSet.KanComplex (K.config (Y.2 j)))
  have : SSet.KanComplex (sHom ((K.configFam X).inputs (index F) j) ((K.configFam Y).member j)) :=
    inferInstanceAs (SSet.KanComplex ((ihom _).obj _))
  exact isInvertibleEdge_of_kanComplex _

/-- The simplex of morphisms of families of configurations. -/
def configMap (F : (sHom X Y).obj d) :
    (CatFamily.mapObj (K.configFam X) (K.configFam Y)).obj d :=
  ⟨index F, fun j => ⟨K.operation F j, K.operation_mem_core F j⟩⟩

/-- Configurations are moved in the same way by equal simplices. -/
theorem images_congr {F G : (sHom X Y).obj d} (h : F = G) {α β : Fin X.1 → Option (Fin Y.1)}
    (hα : index F = α) (hβ : index G = β) (j : Fin Y.1)
    (x : ∀ i : {i : Fin X.1 // β i = some j}, (K.config (X.2 i.1)).obj d) :
    K.images F hα j (fun i => x ⟨i.1, (congrFun (hβ.symm.trans (h ▸ hα)) i.1).trans i.2⟩) =
      K.images G hβ j x := by
  subst h hα hβ
  rfl

/-- The index map of a composite. -/
theorem index_sComp (F : (sHom X Y).obj d) (G : (sHom Y Z).obj d) (i : Fin X.1) :
    index (CoherentNerve.sComp F G) i = (index F i).bind (index G) :=
  (congrArg (fun H => Hom.index H i) (simplexMap_sComp F G _)).trans (Hom.index_comp _ _ i)

/-- A composite carries particles in two steps. -/
theorem carriesSimplex_sComp_iff (F : (sHom X Y).obj d) (G : (sHom Y Z).obj d) {i : Fin X.1}
    {k : Fin Z.1} {σ : K.Simplex (X.2 i) d} {ρ : K.Simplex (Z.2 k) d} :
    K.CarriesSimplex (CoherentNerve.sComp F G) i k σ ρ ↔
      ∃ j τ, K.CarriesSimplex F i j σ τ ∧ K.CarriesSimplex G j k τ ρ := by
  have key {j τ ρ} (h : K.CarriesSimplex F i j σ τ) (h' : K.CarriesSimplex G j k τ ρ) :
      K.CarriesSimplex (CoherentNerve.sComp F G) i k σ ρ := fun p => by
    obtain ⟨f, hf, e⟩ := h p
    obtain ⟨g, hg, e'⟩ := h' p
    refine ⟨f ≫ g, ?_, by rw [K.act_comp, e, e']⟩
    rw [simplexMap_sComp]
    exact (compComponent_eq_inr_iff _ _ _ _).2 ⟨j, f, g, hf, hg, rfl⟩
  refine ⟨fun h => ?_, fun ⟨j, τ, h, h'⟩ => key h h'⟩
  obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 ((index_sComp F G i).symm.trans h.index_eq)
  obtain ⟨τ, hτ⟩ := K.exists_carriesSimplex F hj σ
  obtain ⟨ρ', hρ⟩ := K.exists_carriesSimplex G hk τ
  obtain rfl := h.unique (key hτ hρ)
  exact ⟨j, τ, hτ, hρ⟩

/-- The morphisms in an identity simplex are identities. -/
theorem simplexMap_sId (X : Families s) (d : SimplexCategoryᵒᵖ) (p) :
    simplexMap (CoherentNerve.sId X d) p = 𝟙 X :=
  rfl

/-- The index map of an identity. -/
theorem index_sId (X : Families s) (d : SimplexCategoryᵒᵖ) :
    index (CoherentNerve.sId X d) = fun i => some i :=
  rfl

/-- Simplicial operators act on the morphisms of families of configurations. -/
theorem configMap_map (F : (sHom X Y).obj d) (θ : d ⟶ c) :
    K.configMap ((sHom X Y).map θ F) =
      (CatFamily.mapObj (K.configFam X) (K.configFam Y)).map θ (K.configMap F) :=
  CatFamily.mapObj_ext (X := K.configFam X) (Y := K.configFam Y) (index_map F θ) fun j _ φ x =>
    K.images_congr (Functor.map_comp_apply (sHom X Y) θ φ F).symm
      (index_map ((sHom X Y).map θ F) φ) (index_map F (θ ≫ φ)) j x

/-- An identity does not move configurations. -/
theorem images_sId (X : Families s) {F : (sHom X X).obj d} (hF : F = CoherentNerve.sId X d)
    {α : Fin X.1 → Option (Fin X.1)} (hα : index F = α) (hα' : α = some) (j : Fin X.1)
    (x : ∀ i : {i : Fin X.1 // α i = some j}, (K.config (X.2 i.1)).obj d) :
    K.images F hα j x = x ⟨j, congrFun hα' j⟩ := by
  subst hF hα'
  refine Subtype.ext (Set.ext fun τ => ⟨?_, fun h => ⟨⟨j, rfl⟩, τ, h, fun p => ?_⟩⟩)
  · rintro ⟨⟨i, hi⟩, σ, hσ, h⟩
    obtain rfl : i = j := Option.some.inj hi
    have : K.CarriesSimplex (CoherentNerve.sId X d) i i σ σ := fun p => ⟨𝟙 _, rfl, K.act_id _⟩
    exact h.unique this ▸ hσ
  · exact ⟨𝟙 _, rfl, K.act_id _⟩

/-- The identity of a family gives the identity of its configurations. -/
theorem configMap_sId (X : Families s) (d : SimplexCategoryᵒᵖ) :
    K.configMap (CoherentNerve.sId X d) = (eId SSet (K.configFam X)).app d PUnit.unit :=
  CatFamily.mapObj_ext (X := K.configFam X) (Y := K.configFam X)
    (t := (eId SSet (K.configFam X)).app d PUnit.unit) (index_sId X d) fun j _ φ _ =>
      K.images_sId X (NatTrans.naturality_apply (eId SSet X) φ PUnit.unit).symm
        (index_map _ φ) (index_sId X d) j _

/-- A composite moves configurations in two steps. -/
theorem images_sComp {F : (sHom X Y).obj d} {G : (sHom Y Z).obj d} {H : (sHom X Z).obj d}
    (hH : H = CoherentNerve.sComp F G) {α : Fin X.1 → Option (Fin Y.1)}
    {β : Fin Y.1 → Option (Fin Z.1)} {γ : Fin X.1 → Option (Fin Z.1)} (hα : index F = α)
    (hβ : index G = β) (hγ : index H = γ) (hγ' : γ = CatFamily.compIndex α β) (k : Fin Z.1)
    (x : ∀ i : {i : Fin X.1 // CatFamily.compIndex α β i = some k}, (K.config (X.2 i.1)).obj d) :
    K.images H hγ k (fun i => x ⟨i.1, hγ' ▸ i.2⟩) =
      K.images G hβ k fun j => K.images F hα j.1 fun i =>
        x ⟨i.1, (congrArg (fun o => o.bind β) i.2).trans j.2⟩ := by
  subst hH hα hβ hγ'
  refine Subtype.ext (Set.ext fun ρ => ⟨?_, ?_⟩)
  · rintro ⟨i, σ, hσ, h⟩
    obtain ⟨j, τ, h, h'⟩ := (K.carriesSimplex_sComp_iff F G).1 h
    exact ⟨⟨j, h'.index_eq⟩, τ, ⟨⟨i.1, h.index_eq⟩, σ, hσ, h⟩, h'⟩
  · rintro ⟨j, τ, ⟨i, σ, hσ, h⟩, h'⟩
    exact ⟨⟨i.1, (congrArg (fun o => o.bind (index G)) i.2).trans j.2⟩, σ, hσ,
      (K.carriesSimplex_sComp_iff F G).2 ⟨j.1, τ, h, h'⟩⟩

/-- Composites give composites. -/
theorem configMap_sComp (F : (sHom X Y).obj d) (G : (sHom Y Z).obj d) :
    K.configMap (CoherentNerve.sComp F G) =
      (CatFamily.mapComp (K.configFam X) (K.configFam Y) (K.configFam Z)).app d
        (K.configMap F, K.configMap G) :=
  CatFamily.mapObj_ext (X := K.configFam X) (Y := K.configFam Z)
    (t := (CatFamily.mapComp (K.configFam X) (K.configFam Y) (K.configFam Z)).app d
        (K.configMap F, K.configMap G))
    (funext fun i => index_sComp F G i) fun k _ φ x =>
      K.images_sComp (CoherentNerve.sComp_map φ F G) (index_map F φ) (index_map G φ)
        (index_map _ φ) (funext fun i => index_sComp F G i) k x

/-- Configurations of particles, as a functor on families of surfaces. -/
def ofFamilies : EnrichedFunctor SSet.{0} (Families s) SpaceFamily.{0} where
  obj X := ⟨K.configFam X, fun i => inferInstanceAs (SSet.KanComplex (K.config (X.2 i)))⟩
  map _ _ :=
    { app := fun _ => ↾fun F => K.configMap F
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun F => K.configMap_map F θ }
  map_id X := NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ =>
    K.configMap_sId X d)
  map_comp _ _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun F =>
    K.configMap_sComp F.1 F.2)

/-- Configurations of particles, as a functor from surfaces to spaces. -/
def toSpaces : (Mfld2Op.{0} s).1 ⟶ SpacesTimes.{0} :=
  CoherentNerve.mapOfEnriched K.ofFamilies

end FactorizationHomology.ParticleKind

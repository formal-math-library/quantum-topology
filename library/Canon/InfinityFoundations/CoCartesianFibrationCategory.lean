import Canon.InfinityCat.CatInfty
import Canon.InfinityCat.SimplicialSubcategory
import Canon.InfinityFoundations.LeftFibrationCategory
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# The ∞-category of coCartesian fibrations over a simplicial set

For a small simplicial set `S` the coCartesian fibrations over `S` with small fibres are the
objects of a simplicial category.  Its mapping complex from `X` to `Y` consists of the simplices
of `Fun_S(X, Y)` whose vertices carry coCartesian edges to coCartesian edges and whose edges are
invertible.  The homotopy coherent nerve of this simplicial category is `coCart(S)`.  Pullback
along `f : T ⟶ S` is a functor `coCart(S) ⟶ coCart(T)`, and forgetting the map to the point
identifies `coCart(Δ[0])` with the ∞-category of ∞-categories.

## Main definitions

* `InfinityFoundations.coCartesianFibrationCategory`: the ∞-category `coCart(S)`.
* `InfinityFoundations.coCartesianFibrationPullback`: pullback along a map of the bases.
* `InfinityFoundations.pointCoCartesianFibrationsToCatInfty`: from `coCart(Δ[0])` to `Cat_∞`.
* `InfinityFoundations.coCartesianFibrationCategory.toOver`: the fibration that an object is.
* `InfinityFoundations.coCartesianFibrationCategory.fibreAt`: its fibres.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

open InfinityCat

namespace InfinityFoundations

variable {S T : SSet.{u}}

/-- A map over `S` carries coCartesian edges to coCartesian edges. -/
def PreservesCoCartesianEdges {X Y : Over S} (F : X ⟶ Y) : Prop :=
  ∀ e : X.left _⦋1⦌, IsCoCartesianEdge X.hom e → IsCoCartesianEdge Y.hom (F.left.app _ e)

/-- The mapping complex of coCartesian fibrations: the simplices of the complex of maps over `S`
with invertible edges whose vertices carry coCartesian edges to coCartesian edges. -/
noncomputable def coCartesianMappingSpace (X Y : Over S) : (sHom X Y).Subcomplex :=
  core (sHom X Y) ⊓ fullSubcomplex (sHom X Y)
    {v | PreservesCoCartesianEdges ((homEquiv' X Y).symm v)}

/-- A map is a vertex of the mapping complex exactly when it carries coCartesian edges to
coCartesian edges. -/
theorem homEquiv'_mem_coCartesianMappingSpace_iff {X Y : Over S} (F : X ⟶ Y) :
    homEquiv' X Y F ∈ (coCartesianMappingSpace X Y).obj (op ⦋0⦌) ↔
      PreservesCoCartesianEdges F := by
  refine ⟨fun h => ?_, fun h => ⟨fun e => ?_, fun v => ?_⟩⟩
  · have h' := h.2 (𝟙 _)
    simpa using h'
  · have he : e = SimplexCategory.σ 0 := Subsingleton.elim _ _
    subst he
    exact isInvertibleEdge_of_edge_eq (f := Edge.id _) rfl (isInvertibleEdge_id _)
  · have hv : v = 𝟙 _ := Subsingleton.elim _ _
    subst hv
    simpa using h

/-- Composites of members of the mapping complexes are members. -/
theorem comp_mem_coCartesianMappingSpace {X Y Z : Over S} {d : SimplexCategoryᵒᵖ}
    {a : (sHom X Y).obj d} {b : (sHom Y Z).obj d} (ha : a ∈ (coCartesianMappingSpace X Y).obj d)
    (hb : b ∈ (coCartesianMappingSpace Y Z).obj d) :
    (sHomComp X Y Z).app d (a, b) ∈ (coCartesianMappingSpace X Z).obj d := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · refine isInvertibleEdge_of_edge_eq ?_ ((IsInvertibleEdge.of_prod
      (e := Edge.mk' (X := (sHom X Y ⊗ sHom Y Z : SSet.{u}))
        ((sHom X Y).map e.op a, (sHom Y Z).map e.op b))
      (isInvertibleEdge_of_edge_eq rfl (ha.1 e))
      (isInvertibleEdge_of_edge_eq rfl (hb.1 e))).map (sHomComp X Y Z))
    exact (NatTrans.naturality_apply (sHomComp X Y Z) e.op
      (show (sHom X Y ⊗ sHom Y Z : SSet.{u}).obj d from (a, b)))
  · change PreservesCoCartesianEdges ((homEquiv' _ _).symm _)
    have h := NatTrans.naturality_apply (sHomComp X Y Z) v.op
      (show (sHom X Y ⊗ sHom Y Z : SSet.{u}).obj d from (a, b))
    have hF : PreservesCoCartesianEdges
        ((homEquiv' X Y).symm ((sHom X Y).map v.op a) ≫
          (homEquiv' Y Z).symm ((sHom Y Z).map v.op b)) :=
      fun e he => hb.2 v _ (ha.2 v e he)
    rw [← (homEquiv' X Z).symm_apply_apply
      ((homEquiv' _ _).symm _ ≫ (homEquiv' _ _).symm _), CoherentNerve.homEquiv'_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hF
    exact h ▸ hF

/-- The simplicial category of coCartesian fibrations over `S`, cut out of the simplicial sets
over `S`. -/
noncomputable def coCartesianSubcategory (S : SSet.{u}) :
    SimplicialSubcategory (Over S) {X : Over S // IsCoCartesianFibration X.hom} where
  obj := Subtype.val
  hom X Y := coCartesianMappingSpace X.1 Y.1
  id_mem _ := (homEquiv'_mem_coCartesianMappingSpace_iff _).2 fun _ he => he
  comp_mem := comp_mem_coCartesianMappingSpace

/-- The ∞-category `coCart(S)`: the homotopy coherent nerve of the simplicial category whose
objects are the coCartesian fibrations `X ⟶ S` and whose mapping complex from `X` to `Y` is the
largest Kan complex in the ∞-category of maps `X ⟶ Y` over `S` that carry coCartesian edges to
coCartesian edges.

See more: lurie-htt p.172 ; lurie-htt p.187
Convention: the coCartesian dual of the source; small means belonging to `SSet.{u}`, so that over a small `S` the total space is small; the largest Kan complex is taken as the simplices with invertible edges, which it is by Joyal's theorem. -/
noncomputable def coCartesianFibrationCategory (S : SSet.{u}) : SSet.{u + 1} :=
  SimplicialNerve (coCartesianSubcategory S).Obj

namespace coCartesianFibrationCategory

/-- The coCartesian fibration that an object of `coCart(S)` is, as a simplicial set over `S`.

See more: standard textbooks -/
noncomputable def toOver (v : (coCartesianFibrationCategory S) _⦋0⦌) : Over S :=
  (coCartesianSubcategory S).obj
    (show (coCartesianSubcategory S).Obj from EnrichedFunctor.obj v ⟨⟨0⟩⟩)

/-- The fibre `X_s` at a vertex `s` of `S` of an object `X` of `coCart(S)`.

See more: standard textbooks -/
noncomputable def fibreAt (v : (coCartesianFibrationCategory S) _⦋0⦌) (s : S _⦋0⦌) : SSet.{u} :=
  (InfinityCat.fibre (toOver v).hom s : SSet.{u})

end coCartesianFibrationCategory

section Pullback

variable (f : T ⟶ S)

/-- The fibre product is a pullback. -/
theorem isPullback_fibreProduct (X : Over S) :
    IsPullback ((fibreProduct f X).ι ≫ fst X.left T) (pullbackOver f X).hom X.hom f := by
  refine ⟨⟨?_⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun c => Subfunctor.lift (lift c.fst c.snd) ?_) (fun c => ?_) (fun c => ?_)
    (fun c m hm hm' => ?_)⟩⟩
  · ext n p
    exact p.2
  · rintro n _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (congr_app c.condition n) x
  · rfl
  · rfl
  · ext n x
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom (congr_app hm n) x
    · exact ConcreteCategory.congr_hom (congr_app hm' n) x

/-- A pullback of a coCartesian fibration is a coCartesian fibration. -/
theorem isCoCartesianFibration_pullbackOver {X : Over S} (hX : IsCoCartesianFibration X.hom) :
    IsCoCartesianFibration (pullbackOver f X).hom :=
  hX.of_isPullback (isPullback_fibreProduct f X)

/-- Pullback carries members of the mapping complexes to members. -/
theorem range_pullbackSHom_le {X Y : Over S} (hX : IsCoCartesianFibration X.hom) :
    Subcomplex.range ((coCartesianMappingSpace X Y).ι ≫ pullbackSHom f X Y) ≤
      coCartesianMappingSpace (pullbackOver f X) (pullbackOver f Y) := by
  rintro d _ ⟨a, rfl⟩
  refine ⟨fun e => isInvertibleEdge_of_edge_eq
      (NatTrans.naturality_apply (pullbackSHom f X Y) e.op a.1)
      ((a.2.1 e).map (pullbackSHom f X Y)), fun v e he => ?_⟩
  exact IsCoCartesianEdge.of_isPullback (isPullback_fibreProduct f Y)
    (a.2.2 v _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hX
      (isPullback_fibreProduct f X) e).2 he))

/-- Pullback along `f` as a simplicial functor between the categories of coCartesian
fibrations. -/
noncomputable def coCartesianPullbackFunctor :
    EnrichedFunctor SSet.{u} (coCartesianSubcategory S).Obj (coCartesianSubcategory T).Obj where
  obj X := ⟨pullbackOver f X.1, isCoCartesianFibration_pullbackOver f X.2⟩
  map X Y := Subcomplex.lift ((coCartesianMappingSpace X.1 Y.1).ι ≫ pullbackSHom f X.1 Y.1)
    (range_pullbackSHom_le f X.2)
  map_id X := by
    ext n x
    rfl
  map_comp X Y Z := by
    ext n x
    rfl

/-- Pullback of coCartesian fibrations along `f : T ⟶ S`, as a functor
`coCart(S) ⟶ coCart(T)`: a fibration `X ⟶ S` goes to `X ×_S T ⟶ T`, and a simplex of maps over
`S` to its pullback.

See more: standard textbooks
Convention: the fibre product is the subcomplex of pairs of simplices with equal images in `S`. -/
noncomputable def coCartesianFibrationPullback :
    coCartesianFibrationCategory S ⟶ coCartesianFibrationCategory T where
  app _ := ↾fun σ ↦ EnrichedFunctor.comp SSet σ (coCartesianPullbackFunctor f)
  naturality _ _ _ := rfl

end Pullback

/-- A coCartesian fibration over a point has a quasicategory as total space. -/
theorem quasicategory_of_isCoCartesianFibration {X : Over (Δ[0] : SSet.{u})}
    (hX : IsCoCartesianFibration X.hom) : X.left.Quasicategory := by
  have := hX.1
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  exact quasicategory_of_innerFibration X.hom

/-- The forgetful simplicial functor from coCartesian fibrations over a point to
∞-categories. -/
noncomputable def pointCoCartesianFunctor :
    EnrichedFunctor SSet.{u} (coCartesianSubcategory (Δ[0] : SSet.{u})).Obj CatObj.{u} where
  obj X := (⟨X.1.left, quasicategory_of_isCoCartesianFibration X.2⟩ : SSet.QCat.{u})
  map X Y := Subcomplex.lift
    ((coCartesianMappingSpace X.1 Y.1).ι ≫ (SSet.overSHomFibre X.1 Y.1).ι)
    (by
      rintro d _ ⟨a, rfl⟩ e
      exact isInvertibleEdge_of_edge_eq
        (NatTrans.naturality_apply (SSet.overSHomFibre X.1 Y.1).ι e.op a.1)
        ((a.2.1 e).map (SSet.overSHomFibre X.1 Y.1).ι))
  map_id X := by
    ext n x
    rfl
  map_comp X Y Z := by
    ext n x
    rfl

/-- The identification of the ∞-category of coCartesian fibrations over a point with the
∞-category of ∞-categories: a fibration over `Δ[0]` is sent to its total space, and maps over
`Δ[0]` to the maps of the total spaces.  It is an isomorphism.  With it the straightening theorem
says what its equivalence is over a point.

See more: lurie-htt p.163 ; lurie-htt p.181
Convention: a fibrant marked simplicial set of the source, an ∞-category with its equivalences marked, is here the coCartesian fibration over a point of which they are the coCartesian edges; the source's equivalence is here this isomorphism, which sends a fibration to the ∞-category that classifies it. -/
noncomputable def pointCoCartesianFibrationsToCatInfty :
    coCartesianFibrationCategory (Δ[0] : SSet.{u}) ⟶ CatInfty.{u} where
  app _ := ↾fun σ ↦ EnrichedFunctor.comp SSet σ pointCoCartesianFunctor
  naturality _ _ _ := rfl

end InfinityFoundations

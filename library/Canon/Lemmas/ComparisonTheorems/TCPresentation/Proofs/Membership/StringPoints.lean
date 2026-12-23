/-
The families of strings of level diagrams as points of the Γ-object of composite algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.Rows
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.CompositeFaces
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.Families
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.StringVertex
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.ChainPlaces

/-!
# Strings of level diagrams as points of the `Γ`-object of composite algebras

The family of a normal string of level diagrams of the Morita 3-category is the family of a point of
the `Γ`-object of composite algebras, if the restrictions of its algebras to the triangles are
composite.

## Main results

* `ComparisonTheorems.TCPresentation.isComposite_of_isPullback_cut`: composite algebras over a tensor
  product, seen in the symmetric monoidal infinity-category.
* `ComparisonTheorems.TCPresentation.Points.exists_point_of_string`: the points of strings.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Opposite MonoidalCategory InfinityCat HigherCat
open Canon hiding SegalGamma
open CartesianMonoidalCategory (fst snd lift)
open Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

/-- A map to the tensor products of a symmetric monoidal infinity-category is a composite algebra if
it sends inert edges to coCartesian ones and its restrictions to the triangles are composite
algebras as soon as they are algebras. -/
theorem isComposite_of_isPullback_cut {V C : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ}
    {I : Fin n → SimplexCategory} (hq : InfinityCat.IsSymmetricMonoidal q)
    (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r) (hn : 1 ≤ n)
    {t : C ⟶ V} {p : C ⟶ NDelta.{u} n} (sq : IsPullback t p q (NDelta.cut.{u} n))
    {M : NDelta.over.{u} I ⟶ C} (hM : M ≫ p = NDelta.overProj.{u} I)
    (hin : ∀ e : (NDelta.over.{u} I) _⦋1⦌, NDelta.IsInertEdge ((NDelta.overProj.{u} I).app _ e) →
      IsCoCartesianEdge q ((M ≫ t).app _ e))
    (h : ∀ g : (fun _ => ⦋2⦌ : Fin n → SimplexCategory) ⟶ I,
      IsDeltaAlg (NDelta.overProj.{u} _) p ((NDelta.overFunctor.{u} n).map g ≫ M) →
        DeltaAlg.IsComposite p (fun _ => ⦋2⦌) ((NDelta.overFunctor.{u} n).map g ≫ M)) :
    DeltaAlg.IsComposite p I M :=
  have hin' (e : (NDelta.over.{u} I) _⦋1⦌)
      (he : NDelta.IsInertEdge ((NDelta.overProj.{u} I).app _ e)) :
      IsCoCartesianEdge p (M.app _ e) := IsCoCartesianEdge.of_isPullback sq (hin e he)
  isComposite_of_triangles hn (isDeltaMonoidal_of_isPullback_cut sq hq)
    (fun _ D r hr => hgood D r (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨t, sq⟩ hr))
    ⟨hM, fun e _ => hin' e⟩ fun g => h g ⟨(Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hM),
      fun e _ => hin' (((NDelta.overFunctor.{u} n).map g).app _ e)⟩

namespace Points

open StrongArrows

/-- The places of the algebra at a map of pointed finite sets, as a slice of the places of all
colours. -/
theorem lift_const_comp_places {m m' : HigherCat.SegalGamma}
    (f : FinPtd.ofGamma.{u}.obj m ⟶ FinPtd.ofGamma.obj m') (I : Fin 1 → SimplexCategory) :
    lift (SSet.const (gammaVertex f)) (𝟙 _) ≫ nerveProd _ _ ≫ nerveMap (placeFunctor _ I) =
      colourPlaces f I :=
  rfl

/-- The image of an edge under a composite map. -/
theorem isCoCartesianEdge_comp_app {S T E N : SSet.{u}} {q : E ⟶ N} (F : S ⟶ T) (G : T ⟶ E)
    {e : S _⦋1⦌} (h : IsCoCartesianEdge q (G.app _ (F.app _ e))) :
    IsCoCartesianEdge q ((F ≫ G).app _ e) :=
  h

variable {k : Type w} [Field k]

/-- The algebra of a level diagram at a map of places restricts the algebra at all places. -/
theorem levelDiagram_toHom {S : SSet.{w + 2}} {m a : ℕ} (P : S ⟶ nerve (Place.{w + 2} m a))
    (L : LevelData k m (Fin (a + 1))) :
    P ≫ (levelDiagram (𝟙 _) L).as.toHom = (levelDiagram P L).as.toHom :=
  (toHom_comap P (levelDiagram (𝟙 _) L).as).symm.trans
    (congrArg Diagram.toHom (comap_levelDiagram P L))

/-- Restriction of an algebra over a level diagram. -/
theorem comp_eq_levelDiagram_toHom {S T D R : SSet.{w + 2}} {m a : ℕ} {g : S ⟶ T} {M : T ⟶ D}
    {t : D ⟶ R} {Q : T ⟶ nerve (Place.{w + 2} m a)} {L : LevelData k m (Fin (a + 1))}
    {r : duskinNerve (RexOp.{w} k) ⟶ R} (h : M ≫ t = Q ≫ (levelDiagram (𝟙 _) L).as.toHom ≫ r) :
    (g ≫ M) ≫ t = (levelDiagram (g ≫ Q) L).as.toHom ≫ r := by
  rw [Category.assoc, h, ← levelDiagram_toHom (g ≫ Q)]
  simp only [Category.assoc]

section Vertex

variable {I : Fin 1 → SimplexCategory} {A : FinPtd.{w + 2}}
  {L : LevelData k A.card (Fin ((I 0).len + 1))}

/-- The algebras of a level diagram of the Morita 3-category send inert edges to coCartesian
edges. -/
theorem isCoCartesianEdge_colourPlaces (hL : L.IsMoritaLevel) {B : FinPtd.{w + 2}} (f : A ⟶ B)
    {e : (NDelta.over.{w + 2} I) _⦋1⦌} (he : NDelta.IsInertEdge ((NDelta.overProj I).app _ e)) :
    IsCoCartesianEdge ((rexProj k).app (op (HigherCat.zeroIndex 1)))
      ((colourPlaces f I ≫ (levelDiagram (𝟙 _) L).as.toHom ≫ firstRow _).app _ e) :=
  isCoCartesianEdge_comp_app _ _ (isCoCartesianEdge_levelDiagram hL _ fun s =>
    (he 0 s.succ).trans (congrArg (· + 1) (he 0 s.castSucc)).symm)

/-- The diagram of a level diagram of the Morita 3-category has coCartesian edges in the direction
of the pointed finite sets. -/
theorem isCoCartesianEdge_pointedSets (hL : L.IsMoritaLevel) (x : (NDelta.over.{w + 2} I) _⦋0⦌)
    (e : (nerve (Under A)) _⦋1⦌) :
    IsCoCartesianEdge ((rexProj k).app (op (HigherCat.zeroIndex 1)))
      (((nerveProd _ _ ≫ nerveMap (placeFunctor A I)) ≫ (levelDiagram (𝟙 _) L).as.toHom ≫
        firstRow _).app _ (e, (NDelta.over.{w + 2} I).σ 0 x)) := by
  refine isCoCartesianEdge_comp_app _ _ (isCoCartesianEdge_levelDiagram hL _ fun s => ?_)
  have key : ∀ {y : (Over (DeltaN.of.{w + 2} I))ᵒᵖ} (f : y ⟶ y) (_ : f = 𝟙 y)
      (s : Fin (y.unop.left.shape 0).len),
      Fin.val ((f.unop.left 0).toOrderHom s.succ) = (f.unop.left 0).toOrderHom s.castSucc + 1 := by
    rintro y _ rfl s
    rfl
  exact key _ (CategoryTheory.Functor.map_id x _) s

/-- The pointed sets under the diagram of a level diagram are the sets of cells of the spines. -/
theorem levelDiagram_toHom_comp {m a : ℕ} (L : LevelData k m (Fin (a + 1))) :
    ((levelDiagram (𝟙 _) L).as.toHom ≫ firstRow _) ≫
      (rexProj k).app (op (HigherCat.zeroIndex 1)) = nerveMap (Place.cellsFunctor.{w + 2} m a) := by
  have key : ∀ e : (nerve (Place.{w + 2} m a)) _⦋1⦌, (((levelDiagram (𝟙 _) L).as.toHom ≫
      firstRow _) ≫ (rexProj k).app (op (HigherCat.zeroIndex 1))).app _ e =
        (nerveMap (Place.cellsFunctor.{w + 2} m a)).app _ e := by
    intro e
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine (congrArg (((rexProj k).app (op (HigherCat.zeroIndex 1))).app _)
      (toHom_firstRow_app_edge (levelDiagram (𝟙 _) L).as (nerve.edgeMk f))).trans
        ((rowsProj_app_cellEdge _ _ _).trans ?_)
    refine Eq.trans ?_ (nerveMap_app_mk₁ (Place.cellsFunctor.{w + 2} m a) f).symm
    exact congrArg (fun f => ComposableArrows.mk₁ ((Place.cellsFunctor.{w + 2} m a).map f))
      (nerve.homEquiv_edgeMk f)
  refine nerve.hom_ext_of_edges (fun v => ?_) key
  rw [← SSet.δ_comp_σ_self_apply (0 : Fin 1) v]
  exact (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ (key _)).trans
    (SSet.δ_naturality_apply _ _ _).symm)

end Vertex

variable {Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} {K : Fin (1 + 1 + 1) → SimplexCategory}
  {C : SSet.{w + 2}} {t : C ⟶ (rows (RexOp.{w} k)).obj (op (HigherCat.zeroIndex 1))}
  {p : C ⟶ NDelta.{w + 2} 1} {m : ℕ}

/-- **The family of a string of level diagrams of the Morita 3-category is a point** of the
`Γ`-object of composite algebras, if the algebras of the triangles of these level diagrams are
composite. -/
theorem exists_point_of_string (hι : IsAlgRowsEmbedding (rexProj k) ι)
    (sq : IsPullback t p ((rexProj k).app (op (HigherCat.zeroIndex 1))) (NDelta.cut 1))
    {V : Fin (((takeFunctor (1 + 1) 1).obj K (Fin.last 1)).len + 1) →
      LevelData k m (Fin (((initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K) 0).len + 1))}
    (X : Fin (((dropFunctor (1 + 1) 1).obj K 0).len + 1) ⥤ LevelString V)
    (hX : ∀ i, IsNormal (X.obj i)) (hV : ∀ v, (V v).IsMoritaLevel)
    (h : ∀ v (β : Fin m) (g : (fun _ => ⦋2⦌ : Fin 1 → SimplexCategory) ⟶ _)
      (M : NDelta.over.{w + 2} (fun _ => ⦋2⦌ : Fin 1 → SimplexCategory) ⟶ C),
      IsDeltaAlg (NDelta.overProj _) p M → M ≫ t =
        (levelDiagram ((NDelta.overFunctor.{w + 2} 1).map g ≫
          colourPlaces (FinPtd.ofGamma.map (SegalGamma.segalMorphism m β)) _) (V v)).as.toHom ≫
            firstRow _ → DeltaAlg.IsComposite p _ M) :
    ∃ y, family (StrongArrows.chainMap (((ι.app (m : ℕ)).app (op K)).app _ y)) =
      stringFamily X hX := by
  have hq := RexOp.isSymmetricMonoidal_rowsProj k (op (HigherCat.zeroIndex 1))
  refine exists_point_of_family hι hq (fun _ _ => hasGoodRelativeTensorProducts_rexProj k) le_rfl sq
    (stringFamily_comp X hX) fun v => ⟨_, stringFamily_evalVertex X hX v, ?_,
      isCoCartesianEdge_pointedSets (hV _), fun β M hM ht => ?_⟩
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (levelDiagram_toHom_comp _))
  · have ht' := ht.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (lift_const_comp_places _ _)))
    refine isComposite_of_isPullback_cut hq (fun _ _ => hasGoodRelativeTensorProducts_rexProj k)
      le_rfl sq hM (fun e he => ht'.symm ▸ isCoCartesianEdge_colourPlaces (hV _) _ he)
        fun g hg => h ((stdSimplex.objEquiv v).toOrderHom 0) β g _ hg ?_
    exact comp_eq_levelDiagram_toHom ht'

end Points

end ComparisonTheorems.TCPresentation

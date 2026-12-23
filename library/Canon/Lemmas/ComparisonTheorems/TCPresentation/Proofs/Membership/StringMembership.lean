/-
Every string of level diagrams is a point of the Γ-object of composite algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Fibre.CollageAlgebras
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.StringPoints
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelReading
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelRestriction
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringPoint

/-!
# The points of strings of level diagrams

The algebras of a level diagram of the Morita 3-category at the points of a pointed finite set are
written by its collages, so they are composite.  Hence the point of every normal string of such
level diagrams lies in the `Γ`-object of composite algebras.

## Main results

* `ComparisonTheorems.TCPresentation.Points.isComposite_levelDiagram`
* `ComparisonTheorems.TCPresentation.Points.exists_point_eq_stringFamily`,
  `ComparisonTheorems.TCPresentation.Points.exists_eq_stringPoint`
-/

universe w u

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Opposite MonoidalCategory InfinityCat HigherCat
open Canon hiding SegalGamma
open CartesianMonoidalCategory (fst snd lift)
open Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

namespace Points

open StrongArrows

/-- The places of the restriction of an algebra to the chains of elements of `[a]`. -/
theorem overFunctor_map_colourPlaces {A : FinPtd.{u}} (f : A ⟶ FinPtd.ofGamma.{u}.obj (1 : ℕ))
    {a : ℕ} {I : Fin 1 → SimplexCategory} (g : (fun _ => ⦋a⦌) ⟶ I) :
    (NDelta.overFunctor.{u} 1).map g ≫ colourPlaces f I =
      chainPlaces a ≫ nerveMap (Place.base (pointedColour f) (g 0).toOrderHom) :=
  rfl

variable {k : Type w} [Field k]

/-- The algebras of a level diagram of the Morita 3-category at one point are composite. -/
theorem isComposite_levelDiagram {A : FinPtd.{w + 2}}
    {f : A ⟶ FinPtd.ofGamma.{w + 2}.obj (1 : ℕ)} {I : Fin 1 → SimplexCategory} {a : ℕ}
    {g : (fun _ => ⦋a⦌) ⟶ I} {L : LevelData k A.card (Fin ((I 0).len + 1))}
    (hL : L.IsMoritaLevel) {E : SSet.{w + 2}} {t : E ⟶ duskinNerve (Chains (RexOp.{w} k) ⦋0⦌)}
    {p : E ⟶ NDelta.{w + 2} 1} (sq : IsPullback t p (rowProj k ⦋0⦌) (NDelta.cut.{w + 2} 1))
    {M : chainShape.{w + 2} a ⟶ E} (hM : IsDeltaAlg (NDelta.overProj _) p M)
    (hX : M ≫ t = (levelDiagram ((NDelta.overFunctor.{w + 2} 1).map g ≫
      colourPlaces f I) L).as.toHom ≫ firstRow _) : DeltaAlg.IsComposite p (fun _ => ⦋a⦌) M := by
  refine PointReading.isComposite sq
    ((hL.pullback (pointedColour f) (g 0).toOrderHom).isMoritaDiagram (fullColour 1))
    (levelReading _) hM (hX.trans ?_)
  exact congrArg (fun X : Diagrams (chainShape.{w + 2} a) (RexOp k) => X.as.toHom ≫ firstRow _)
    ((congrArg (levelDiagram · L) (overFunctor_map_colourPlaces f g)).trans
      (levelDiagram_pullback _ _ _ L).symm)

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι)
  {K : Fin (1 + 1 + 1) → SimplexCategory} {m : ℕ}

include hι

/-- **The family of a normal string of level diagrams of the Morita 3-category is a point** of the
`Γ`-object of composite algebras. -/
theorem exists_point_eq_stringFamily
    {V : Fin (((takeFunctor (1 + 1) 1).obj K (Fin.last 1)).len + 1) →
      LevelData k m (Fin (((initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K) 0).len + 1))}
    (X : Fin (((dropFunctor (1 + 1) 1).obj K 0).len + 1) ⥤ LevelString V)
    (hX : ∀ i, IsNormal (X.obj i)) (hV : ∀ v, (V v).IsMoritaLevel) :
    ∃ y, family (StrongArrows.chainMap (((ι.app (m : ℕ)).app (op K)).app _ y)) =
      stringFamily X hX :=
  exists_point_of_string hι (IsPullback.of_hasPullback _ _) X hX hV fun v _ _ _ hM ht =>
    isComposite_levelDiagram (hV v) (IsPullback.of_hasPullback _ _) hM ht

/-- The point of a normal string of level diagrams of the Morita 3-category lies in the `Γ`-object
of composite algebras. -/
theorem exists_eq_stringPoint {V : Fin ((K 1).len + 1) → LevelData k m (Fin ((K 0).len + 1))}
    (X : Fin ((K 2).len + 1) ⥤ LevelString V) (hX : ∀ i, IsNormal (X.obj i))
    (hV : ∀ v, (V v).IsMoritaLevel) :
    ∃ y, ((ι.app (m : ℕ)).app (op K)).app _ y = stringPoint X hX := by
  obtain ⟨y, hy⟩ := exists_point_eq_stringFamily hι X hX hV
  exact ⟨y, eq_ambientPoint hι hy⟩

end Points

end ComparisonTheorems.TCPresentation

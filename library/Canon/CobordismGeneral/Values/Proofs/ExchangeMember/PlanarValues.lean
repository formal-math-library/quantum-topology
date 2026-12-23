import Canon.CobordismGeneral.Generation.Proofs.Exports.PlanarData
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleLeg

/-!
# Planar models as simplices of bordisms

A planar model over a space of parameters, with a label at each point, gives a simplex of
labelled bordisms over each singular simplex of the space, naturally.  This commutes with maps of
indices, which read the intervals along faces, and with maps of parameters.

## Main definitions

* `CobordismGeneral.Exchange.planarSimplices`: the simplices.
* `CobordismGeneral.Exchange.planarMembers`: the same, with critical points in given data.

## Main results

* `CobordismGeneral.Exchange.planarSimplices_vertexIndex`: maps of indices.
* `CobordismGeneral.Exchange.toSSetMap_planarSimplices`: maps of parameters.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow CobordismGeneral.Generation
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c : ℕ} {P P' : Type} [TopologicalSpace P] [T2Space P] [TopologicalSpace P']
  [T2Space P'] {k k' : Fin (j + 3) → SimplexCategory} {D : MovingGrid P fun r ↦ (k r).len}
  {q : Coord 2 × P → ℝ} {B : C(P, FramingSpace (c + 2) (j + 3))}

omit [T2Space P] in
/-- A planar model with the standard frame, as a profile model. -/
theorem isProfileModel_planar (h : IsPlanarModel D q B) :
    IsProfileModel D (timedRows B) (planeProfile q) (modelForm B c) (standardFrame (j + 2) P)
      (some (0 : Fin 1)) :=
  h.isProfileModel (standardFrame (j + 2) P).continuous linearIndependent_standardFrame

/-- The labelled family of a planar model over a simplex of parameters. -/
abbrev planarFamily (h : IsPlanarModel D q B)
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    StructuredFamily (fieldStructure (labelType (j + 2 + 1))) 1 (fun r ↦ (k r).len) a :=
  (isProfileModel_planar h).family tag.continuous.continuousOn g

/-- **The simplices of bordisms of a planar model.** -/
def planarSimplices (h : IsPlanarModel D q B)
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) :
    TopCat.toSSet.obj (TopCat.of P) ⟶
      (fieldBord (labelType (j + 2 + 1))).obj (Local.Index.mk 1 k) where
  app L := ↾fun x ↦ planarFamily h tag ((Sites.singReading P).read x)
  naturality L L' f := by
    ext x
    refine Eq.trans ?_ (CobordismGeneral.Sites.labelled_comp_map
      (isProfileModel_planar h).isPlaced (tag := fun _ ↦ tag)
      (fun _ ↦ tag.continuous.continuousOn) ((Sites.singReading P).read x) f.unop)
    exact congrArg (fun g ↦ planarFamily h tag g) ((Sites.singReading P).read_map f x)

/-- **Maps of indices read the intervals along faces.** -/
theorem planarSimplices_vertexIndex (h : IsPlanarModel D q B)
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) (θ : k' ⟶ k) :
    planarSimplices h tag ≫ (fieldBord (labelType (j + 2 + 1))).map (Local.vertexIndex 1 θ) =
      planarSimplices (k := k') (h.reindex fun r ↦ (θ r).toOrderHom) tag := by
  ext L x
  refine (Opens.fieldBord_map_apply (Local.vertexIndex 1 θ)
    ((planarSimplices h tag).app L x)).trans ?_
  have e : (Bridge.toCanonGamma.map (Local.vertexIndex 1 θ).1).toFun = some := by
    change (Bridge.toCanonGamma.map (𝟙 (Local.Index.mk 1 k).1)).toFun = some
    rw [CategoryTheory.Functor.map_id]
    rfl
  have hre : IsProfileModel (D.reindex fun r ↦ (θ r).toOrderHom) (timedRows B) (planeProfile q)
      (modelForm B c) (standardFrame (j + 2) P)
      ((some (0 : Fin 1)).bind (Bridge.toCanonGamma.map (Local.vertexIndex 1 θ).1).toFun) := by
    rw [e]
    exact isProfileModel_planar (h.reindex fun r ↦ (θ r).toOrderHom)
  refine ((isProfileModel_planar h).reindex_family tag.continuous.continuousOn
    ((Sites.singReading P).read x) _ _ hre).trans ?_
  exact hre.family_congr _ _ (isProfileModel_planar (h.reindex fun r ↦ (θ r).toOrderHom))
    tag.continuous.continuousOn _ (by rw [e]; rfl) rfl (fun _ _ ↦ rfl) fun _ _ _ ↦ ⟨rfl, rfl⟩

variable {D' : MovingGrid P' fun r ↦ (k r).len} {q' : Coord 2 × P' → ℝ}
  {B' : C(P', FramingSpace (c + 2) (j + 3))}

/-- **Models agreeing along a map of parameters give the same simplices.** -/
theorem toSSetMap_planarSimplices (h : IsPlanarModel D q B) (h' : IsPlanarModel D' q' B')
    (φ : C(P, P')) (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3)))
    (tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3)))
    (hlo : ∀ r y p, D'.lo r y (φ p) = D.lo r y p) (hhi : ∀ r y p, D'.hi r y (φ p) = D.hi r y p)
    (hq : ∀ z p, q' (z, φ p) = q (z, p)) (hB : ∀ p, B' (φ p) = B p)
    (htag : ∀ u p, tag' (u, φ p) = tag (u, p)) :
    TopCat.toSSet.map (TopCat.ofHom φ) ≫ planarSimplices h' tag' = planarSimplices h tag := by
  ext L x
  let g := (Sites.singReading P).read x
  change planarFamily h' tag' (φ.comp g) = planarFamily h tag g
  refine ((isProfileModel_planar h).family_congr _ g (isProfileModel_planar h') _ (φ.comp g) rfl
    (funext fun r ↦ IntervalFamily.ext (funext fun y ↦ funext fun s ↦ (hlo r y (g s)).symm)
      (funext fun y ↦ funext fun s ↦ (hhi r y (g s)).symm)) (fun u s ↦ ?_) fun u s _ ↦ ?_).symm
  · funext r
    induction r using Fin.lastCases with
    | last =>
      simp only [ContinuousMap.comp_apply, profileTimes_last, planeProfile, timedRows_apply,
        modelForm_apply, hB, hq]
    | cast r => simp only [ContinuousMap.comp_apply, profileTimes_castSucc, timedRows_apply, hB]
  · exact ⟨rfl, htag u (g s)⟩

/-- **The simplices of a planar model with critical points in given data.** -/
def planarMembers (h : IsPlanarModel D q B)
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) {Q : CriticalData (j + 2 + 1) → Prop}
    (hQ : ∀ {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)),
      HasCriticalPointsIn Q (planarFamily h tag g)) :
    TopCat.toSSet.obj (TopCat.of P) ⟶ (criticalSub Q).toDiagram.obj (Local.Index.mk 1 k) where
  app L := ↾fun x ↦ ⟨(planarSimplices h tag).app L x, hQ _⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (NatTrans.naturality_apply (planarSimplices h tag) f x)

end CobordismGeneral.Exchange

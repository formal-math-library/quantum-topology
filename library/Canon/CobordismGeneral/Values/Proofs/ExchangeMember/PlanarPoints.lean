import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Lift
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.LevelValues
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.PlanarValues
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.TerminalRows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PairAdjoints

/-!
# Points of levels from planar models

A planar model at the index of a level gives, through a theory, a map from the singular simplices
of its parameters to that level, natural in the level and in the parameters.  Points and paths of
parameters give points and paths of the level.  The degenerate points on an object given by a
model over a point are those of the model with repeated intervals.

## Main definitions

* `CobordismGeneral.Exchange.levelLens`, `levelFace`: the numbers and maps of intervals of a level.
* `CobordismGeneral.Exchange.planarValue`: the values.
* `CobordismGeneral.Exchange.parameterPoint`, `parameterPath`: points and paths of parameters.
* `CobordismGeneral.Exchange.modelObject`: the object of a model over a point.

## Main results

* `CobordismGeneral.Exchange.planarValue_fst`, `planarValue_snd`, `planarValue_last`,
  `toSSetMap_planarValue`: naturality.
* `CobordismGeneral.Exchange.objectValue_modelObject`: its degenerate points.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge
open CobordismLow CobordismGeneral.Generation
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Values (lastThree)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Exchange

/-! ### Points and paths of parameters -/

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']

/-- A point of the parameters as a point of their singular simplices. -/
def parameterPoint (p : P) : (Δ[0] : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of P) :=
  SSet.yonedaEquiv.symm ((TopCat.toSSetObj₀Equiv (X := TopCat.of P)).symm p)

/-- A path of the parameters as a path of their singular simplices. -/
def parameterPath (γ : C(I, P)) : (Δ[1] : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of P) :=
  SSet.yonedaEquiv.symm (((TopCat.of P).toSSetObjEquiv (op ⦋1⦌)).symm
    (γ.comp ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩))

/-- Maps of parameters map points. -/
theorem parameterPoint_map (φ : C(P, P')) (p : P) :
    parameterPoint p ≫ TopCat.toSSet.map (TopCat.ofHom φ) = parameterPoint (φ p) := by
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
  rw [parameterPoint, parameterPoint, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ((TopCat.of P').toSSetObjEquiv (op ⦋0⦌)).injective (ContinuousMap.ext fun s ↦ ?_)
  rfl

/-- Maps of parameters map paths. -/
theorem parameterPath_map (φ : C(P, P')) (γ : C(I, P)) :
    parameterPath γ ≫ TopCat.toSSet.map (TopCat.ofHom φ) = parameterPath (φ.comp γ) := by
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
  rw [parameterPath, parameterPath, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ((TopCat.of P').toSSetObjEquiv (op ⦋1⦌)).injective (ContinuousMap.ext fun s ↦ ?_)
  rfl

/-- The ends of a path. -/
theorem intervalVertex_parameterPath (γ : C(I, P)) :
    intervalVertex 0 ≫ parameterPath γ = parameterPoint (γ 0) ∧
      intervalVertex 1 ≫ parameterPath γ = parameterPoint (γ 1) := by
  constructor
  · rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const, parameterPath,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    refine congrArg SSet.yonedaEquiv.symm (TopCat.toSSetObj₀Equiv.injective ?_)
    rw [Equiv.apply_symm_apply, TopCat.toSSetObj₀Equiv_apply, TopCat.toSSetObjEquiv_δ_apply,
      Equiv.apply_symm_apply]
    refine congrArg γ (Eq.trans (congrArg stdSimplexHomeomorphUnitInterval ?_)
      stdSimplexHomeomorphUnitInterval_zero)
    rw [Subsingleton.elim (default : stdSimplex ℝ (Fin 1)) (stdSimplex.vertex 0),
      stdSimplex.map_vertex]
    rfl
  · rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const, parameterPath,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    refine congrArg SSet.yonedaEquiv.symm (TopCat.toSSetObj₀Equiv.injective ?_)
    rw [Equiv.apply_symm_apply, TopCat.toSSetObj₀Equiv_apply, TopCat.toSSetObjEquiv_δ_apply,
      Equiv.apply_symm_apply]
    refine congrArg γ (Eq.trans (congrArg stdSimplexHomeomorphUnitInterval ?_)
      stdSimplexHomeomorphUnitInterval_one)
    rw [Subsingleton.elim (default : stdSimplex ℝ (Fin 1)) (stdSimplex.vertex 0),
      stdSimplex.map_vertex]
    rfl

/-! ### Values of planar models -/

variable {j c : ℕ} [T2Space P] [T2Space P'] {a a' b b' e e' : SimplexCategory}

/-- The numbers of intervals of a level. -/
abbrev levelLens (j : ℕ) (a b e : SimplexCategory) : Fin (j + 3) → ℕ :=
  fun r ↦ (levelVector j a b e r).len

/-- The maps of intervals of maps of the three simplices of a level. -/
abbrev levelFace (j : ℕ) (f : a' ⟶ a) (g : b' ⟶ b) (h : e' ⟶ e) (r : Fin (j + 3)) :
    Fin (levelLens j a' b' e' r + 1) →o Fin (levelLens j a b e r + 1) :=
  ((cubeVector j).map (tripleMap f g h) r).toOrderHom

variable {D : MovingGrid P (levelLens j a b e)} {q : Coord 2 × P → ℝ}
  {B : C(P, FramingSpace (c + 2) (j + 3))}
  {tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))}
  {Q : CriticalData (j + 2 + 1) → Prop} {Z : Local.Diagram (j + 3)}
  (y : (criticalSub Q).toDiagram ⟶ Z)

/-- The families of a planar model have critical points in given data. -/
abbrev HasPlanarCriticalPoints (h : IsPlanarModel D q B)
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3)))
    (Q : CriticalData (j + 2 + 1) → Prop) : Prop :=
  ∀ {l : SimplexCategory} (g : C(Canon.TopologicalSimplex l.len, P)),
    HasCriticalPointsIn Q (planarFamily (k := levelVector j a b e) h tag g)

/-- **The values of a planar model at a level.** -/
def planarValue (h : IsPlanarModel D q B) (hQ : HasPlanarCriticalPoints h tag Q) :
    TopCat.toSSet.obj (TopCat.of P) ⟶
      (((diagramTriple (lastThree j ⋙ Z)).obj (op a)).obj (op b)).obj (op e) :=
  planarMembers (k := levelVector j a b e) h tag hQ ≫ levelValue y (tripleVec a b e)

/-- Models agreeing along a map of parameters have the same values. -/
theorem toSSetMap_planarValue {h : IsPlanarModel D q B} (hQ : HasPlanarCriticalPoints h tag Q)
    {D' : MovingGrid P' (levelLens j a b e)} {q' : Coord 2 × P' → ℝ}
    {B' : C(P', FramingSpace (c + 2) (j + 3))}
    {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))}
    {h' : IsPlanarModel D' q' B'} (hQ' : HasPlanarCriticalPoints h' tag' Q) (φ : C(P, P'))
    (hlo : ∀ r x p, D'.lo r x (φ p) = D.lo r x p) (hhi : ∀ r x p, D'.hi r x (φ p) = D.hi r x p)
    (hq : ∀ z p, q' (z, φ p) = q (z, p)) (hB : ∀ p, B' (φ p) = B p)
    (htag : ∀ u p, tag' (u, φ p) = tag (u, p)) :
    TopCat.toSSet.map (TopCat.ofHom φ) ≫ planarValue y h' hQ' = planarValue y h hQ := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ levelValue y (tripleVec a b e)) ?_)
  exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
    (congrArg (fun t ↦ t.app L x)
      (toSSetMap_planarSimplices (k := levelVector j a b e) h h' φ tag tag' hlo hhi hq hB htag))

/-- Faces of models with critical points in given data have them there. -/
theorem HasPlanarCriticalPoints.reindex {h : IsPlanarModel D q B}
    (hQ : HasPlanarCriticalPoints h tag Q) (f : a' ⟶ a) (g : b' ⟶ b) (k : e' ⟶ e) :
    HasPlanarCriticalPoints (h.reindex (levelFace j f g k)) tag Q := fun {l} γ ↦ by
  have he := congrArg
    (fun t ↦ t.app (op l) (((TopCat.of P).toSSetObjEquiv (op l)).symm γ))
    (planarSimplices_vertexIndex (k := levelVector j a b e) h tag
      ((cubeVector j).map (tripleMap f g k)))
  have hm := ((criticalSub Q).toDiagram.map
    (Local.vertexIndex 1 ((cubeVector j).map (tripleMap f g k)))).app (op l)
      ((planarMembers (k := levelVector j a b e) h tag hQ).app (op l)
        (((TopCat.of P).toSSetObjEquiv (op l)).symm γ)) |>.2
  exact (congrArg (HasCriticalPointsIn Q) (he.trans (congrArg
    (planarFamily (k := levelVector j a' b' e') (h.reindex (levelFace j f g k)) tag)
    (Equiv.apply_symm_apply ((TopCat.of P).toSSetObjEquiv (op l)) γ)))).mp hm

omit [T2Space P] [T2Space P'] in
/-- A planar model pulled back along a map of parameters. -/
theorem isPlanarModel_comap (h : IsPlanarModel D q B) (φ : C(P', P)) :
    IsPlanarModel (D.comap φ) (fun z ↦ q (z.1, φ z.2)) (B.comp φ) where
  smooth := (h.smooth.pullback φ.continuous).mono fun _ _ ↦ trivial
  le := h.le
  untimed i hi x p := h.untimed i hi x (φ p)
  timed i hi hi' x p := h.timed i hi hi' x (φ p)
  first_plane x p := h.first_plane x (φ p)
  second_plane x p := h.second_plane x (φ p)
  critical x p := h.critical x (φ p)

/-- Models pulled back have critical points in the same data. -/
theorem HasPlanarCriticalPoints.comap {h : IsPlanarModel D q B}
    (hQ : HasPlanarCriticalPoints h tag Q) (φ : C(P', P)) :
    HasPlanarCriticalPoints (isPlanarModel_comap h φ)
      (tag.comp ((ContinuousMap.id _).prodMap φ)) Q := fun {l} γ ↦ by
  have he := congrArg
    (fun t ↦ t.app (op l) (((TopCat.of P').toSSetObjEquiv (op l)).symm γ))
    (toSSetMap_planarSimplices (k := levelVector j a b e) (isPlanarModel_comap h φ) h φ
      (tag.comp ((ContinuousMap.id _).prodMap φ)) tag (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ _ ↦ rfl)
  exact (congrArg (HasCriticalPointsIn Q) (he.trans (congrArg
    (planarFamily (k := levelVector j a b e) (isPlanarModel_comap h φ)
      (tag.comp ((ContinuousMap.id _).prodMap φ)))
    (Equiv.apply_symm_apply ((TopCat.of P').toSSetObjEquiv (op l)) γ)))).mp (hQ _)

/-- The values of a face are those of the model with the intervals read along it. -/
theorem planarMembers_levelFace {h : IsPlanarModel D q B}
    (hQ : HasPlanarCriticalPoints h tag Q) (f : a' ⟶ a) (g : b' ⟶ b) (k : e' ⟶ e)
    (hQ' : HasPlanarCriticalPoints (h.reindex (levelFace j f g k)) tag Q) :
    planarMembers (k := levelVector j a b e) h tag hQ ≫
        (criticalSub Q).toDiagram.map
          (Local.vertexIndex 1 ((cubeVector j).map (tripleMap f g k))) =
      planarMembers (k := levelVector j a' b' e') (h.reindex (levelFace j f g k)) tag hQ' :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
    (congrArg (fun t ↦ t.app L x)
      (planarSimplices_vertexIndex (k := levelVector j a b e) h tag
        ((cubeVector j).map (tripleMap f g k))))

/-- Values commute with the first direction. -/
theorem planarValue_fst {h : IsPlanarModel D q B} (hQ : HasPlanarCriticalPoints h tag Q)
    (f : a' ⟶ a) (hQ' : HasPlanarCriticalPoints (h.reindex (levelFace j f (𝟙 b) (𝟙 e))) tag Q) :
    planarValue y h hQ ≫ (((diagramTriple (lastThree j ⋙ Z)).map f.op).app (op b)).app (op e) =
      planarValue y (h.reindex (levelFace j f (𝟙 b) (𝟙 e))) hQ' :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (levelValue_fst y f).symm).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ levelValue y _) (planarMembers_levelFace hQ f (𝟙 b) (𝟙 e) hQ'))))

/-- Values commute with the middle direction. -/
theorem planarValue_snd {h : IsPlanarModel D q B} (hQ : HasPlanarCriticalPoints h tag Q)
    (g : b' ⟶ b) (hQ' : HasPlanarCriticalPoints (h.reindex (levelFace j (𝟙 a) g (𝟙 e))) tag Q) :
    planarValue y h hQ ≫ (((diagramTriple (lastThree j ⋙ Z)).obj (op a)).map g.op).app (op e) =
      planarValue y (h.reindex (levelFace j (𝟙 a) g (𝟙 e))) hQ' :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (levelValue_snd y g).symm).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ levelValue y _) (planarMembers_levelFace hQ (𝟙 a) g (𝟙 e) hQ'))))

/-- Values commute with the last direction. -/
theorem planarValue_last {h : IsPlanarModel D q B} (hQ : HasPlanarCriticalPoints h tag Q)
    (k : e' ⟶ e) (hQ' : HasPlanarCriticalPoints (h.reindex (levelFace j (𝟙 a) (𝟙 b) k)) tag Q) :
    planarValue y h hQ ≫ (((diagramTriple (lastThree j ⋙ Z)).obj (op a)).obj (op b)).map k.op =
      planarValue y (h.reindex (levelFace j (𝟙 a) (𝟙 b) k)) hQ' :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (levelValue_last y k).symm).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ levelValue y _) (planarMembers_levelFace hQ (𝟙 a) (𝟙 b) k hQ'))))

/-! ### Objects of models over a point -/

variable {D₀ : MovingGrid PUnit (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)} {q₀ : Coord 2 × PUnit → ℝ}
  {B₀ : C(PUnit, FramingSpace (c + 2) (j + 3))}
  {tag₀ : C(Coord (j + 3) × PUnit, Fin (j + 3) → Coord (j + 3))}

/-- **The object of a model over a point.** -/
def modelObject (h : IsPlanarModel D₀ q₀ B₀) (hQ : HasPlanarCriticalPoints h tag₀ Q) :
    Objects (diagramTriple (lastThree j ⋙ Z)) :=
  SSet.yonedaEquiv (parameterPoint PUnit.unit ≫ planarValue y h hQ)

/-- The degenerate points on an object are images of it. -/
theorem objectValue_yonedaEquiv
    {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
    (φ : Δ[0] ⟶ ((W _⦋0⦌) _⦋0⦌) _⦋0⦌) (b e : SimplexCategory) :
    objectValue (W := W) (SSet.yonedaEquiv φ) (op b) (op e) =
      φ ≫ ((W _⦋0⦌).map (SimplexCategory.const b ⦋0⦌ 0).op).app (op ⦋0⦌) ≫
        ((W _⦋0⦌).obj (op b)).map (SimplexCategory.const e ⦋0⦌ 0).op := by
  let α := pointRows (W := W _⦋0⦌) (SSet.yonedaEquiv φ)
  have h₀ : (α.app (op ⦋0⦌)).app (op ⦋0⦌) = φ :=
    SSet.yonedaEquiv.injective (mapPoint_pointRows (W := W _⦋0⦌) (SSet.yonedaEquiv φ))
  have h₁ : (α.app (op b)).app (op ⦋0⦌) =
      φ ≫ ((W _⦋0⦌).map (SimplexCategory.const b ⦋0⦌ 0).op).app (op ⦋0⦌) :=
    (Category.id_comp _).symm.trans ((congrArg (fun t ↦ NatTrans.app t (op ⦋0⦌))
      (α.naturality (SimplexCategory.const b ⦋0⦌ 0).op)).trans (congrArg (· ≫ _) h₀))
  exact (Category.id_comp _).symm.trans
    (((α.app (op b)).naturality (SimplexCategory.const e ⦋0⦌ 0).op).trans
      ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)))

/-- The intervals of a model over a point, repeated. -/
abbrev repeatedGrid (D₀ : MovingGrid PUnit (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)) (b e : SimplexCategory) :
    MovingGrid PUnit (levelLens j ⦋0⦌ b e) :=
  (D₀.reindex (levelFace j (𝟙 _) (SimplexCategory.const b ⦋0⦌ 0) (𝟙 _))).reindex
    (levelFace j (𝟙 _) (𝟙 _) (SimplexCategory.const e ⦋0⦌ 0))

/-- **The degenerate points on the object of a model repeat its intervals.** -/
theorem objectValue_modelObject {h : IsPlanarModel D₀ q₀ B₀}
    (hQ : HasPlanarCriticalPoints h tag₀ Q) (b e : SimplexCategory)
    {h' : IsPlanarModel (repeatedGrid D₀ b e) q₀ B₀} (hQ' : HasPlanarCriticalPoints h' tag₀ Q) :
    objectValue (modelObject y h hQ) (op b) (op e) =
      parameterPoint PUnit.unit ≫ planarValue y h' hQ' := by
  refine (objectValue_yonedaEquiv (parameterPoint PUnit.unit ≫ planarValue y h hQ) b e).trans ?_
  rw [Category.assoc, ← Category.assoc (planarValue y h hQ),
    planarValue_snd y hQ _ (hQ.reindex _ _ _),
    planarValue_last y (hQ.reindex _ _ _) _ hQ']

end CobordismGeneral.Exchange

import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.PlanarPoints
import Canon.CobordismProgram.Host.Proofs.ExchangeMember.PlanarValues

/-!
# Points of levels from planar models, in a host

A planar model at the index of a level gives, through a theory, a map from the singular simplices of
its parameters to that level, natural in the level and in the parameters. Points and paths of
parameters give points and paths of the level. The degenerate points on an object given by a model
over a point are those of the model with repeated intervals. This is shown here in the classes of a
host, for models level in the last coordinate.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge

open CobordismLow CobordismGeneral.Generation

open CobordismLow.Opens (fieldBord)

open CobordismGeneral.Values (lastThree)

open scoped unitInterval

noncomputable section

open CobordismGeneral CobordismGeneral.Exchange

namespace CobordismProgram.Host

variable [Host]

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']

variable {j c : ℕ} [T2Space P] [T2Space P'] {a a' b b' e e' : SimplexCategory}

variable {D : MovingGrid P (levelLens j a b e)} {q : Coord 2 × P → ℝ}
  {B : C(P, FramingSpace (c + 2) (j + 3))}
  {tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))}
  {Q : ℕ} {Z : Local.Diagram (j + 3)}
  (y : (criticalSub Q).toDiagram ⟶ Z)

/-- The families of a planar model lie in the class of a host at given data. -/
abbrev HasPlanarCriticalPoints (h : IsPlanarModel D q B)
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3)))
    (Q : ℕ) : Prop :=
  ∀ {l : SimplexCategory} (g : C(Canon.TopologicalSimplex l.len, P)),
    IsPlanarMember (k := levelVector j a b e) Q h tag g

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
  exact (congrArg (criticalSub Q).Mem (he.trans (congrArg
    (planarFamily (k := levelVector j a' b' e') (h.reindex (levelFace j f g k)) tag)
    (Equiv.apply_symm_apply ((TopCat.of P).toSSetObjEquiv (op l)) γ)))).mp hm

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
  exact (congrArg (criticalSub Q).Mem (he.trans (congrArg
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

variable {D₀ : MovingGrid PUnit (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)} {q₀ : Coord 2 × PUnit → ℝ}
  {B₀ : C(PUnit, FramingSpace (c + 2) (j + 3))}
  {tag₀ : C(Coord (j + 3) × PUnit, Fin (j + 3) → Coord (j + 3))}

/-- **The object of a model over a point.** -/
def modelObject (h : IsPlanarModel D₀ q₀ B₀) (hQ : HasPlanarCriticalPoints h tag₀ Q) :
    Objects (diagramTriple (lastThree j ⋙ Z)) :=
  SSet.yonedaEquiv (parameterPoint PUnit.unit ≫ planarValue y h hQ)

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

end CobordismProgram.Host

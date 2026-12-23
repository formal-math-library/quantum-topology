import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Spine
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Level

/-!
# Points of level diagrams are determined by their spines

The spine of a point of a level diagram on `{0, …, r}` consists of its cells of one colour at the
pairs of consecutive indices.  The functor that sends a point to its spine is an equivalence.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.LevelPoint.spine`: the spine of a point.
-/

universe w

noncomputable section

open CategoryTheory Canon

namespace ComparisonTheorems.TCPresentation.Points.LevelPoint

variable {k : Type w} [Field k] {n : ℕ} {P : Type} [Preorder P]

/-- The points of a level diagram as compatible families of points of its collages. -/
def toFamily (L : LevelData k n P) : LevelPoint L ⥤ (levelTensor L).Family where
  obj x :=
    { obj := x.point
      mulIso := fun s => pointIso (fun _ _ h => x.mulIso s h) (fun h h' => x.mulIso_comp s h h')
        fun i => x.mulIso_unit s i
      oneIso := fun hE => pointIso (fun _ _ h => x.oneIso hE h) (fun h h' => x.oneIso_comp hE h h')
        fun i => x.oneIso_unit hE i
      mulIso_α := fun a b c d => point_hom_ext fun _ _ h => x.mulIso_α a b c d h
      mulIso_σ := fun a b => point_hom_ext fun _ _ h => x.mulIso_σ a b h
      mulIso_υ := fun hE a => point_hom_ext fun _ _ h => x.mulIso_υ hE a h }
  map f :=
    { app := f.app
      mulIso_comm := fun s => point_hom_ext fun _ _ h => f.mulIso_comm s h
      oneIso_comm := fun hE => point_hom_ext fun _ _ h => f.oneIso_comm hE h }

instance (L : LevelData k n P) : (toFamily L).Faithful where
  map_injective w := hom_ext fun S => congrArg (fun f => ColourTensor.Family.Hom.app f S) w

instance (L : LevelData k n P) : (toFamily L).Full where
  map_surjective g :=
    ⟨{ app := g.app
       mulIso_comm := fun s i j h => congrArg (fun f => PointHom.app f i j h) (g.mulIso_comm s)
       oneIso_comm := fun hE i j h => congrArg (fun f => PointHom.app f i j h) (g.oneIso_comm hE) },
      rfl⟩

/-- A compatible family of points of the collages of a level diagram, as a point of it. -/
def ofFamily {L : LevelData k n P} (x : (levelTensor L).Family) : LevelPoint L where
  point := x.obj
  mulIso s _ _ h := (cellFunctor _ _ _ h).mapIso (x.mulIso s)
  oneIso hE _ _ h := (cellFunctor _ _ _ h).mapIso (x.oneIso hE)
  mulIso_comp s _ _ _ h h' := (x.mulIso s).hom.comp_comm h h'
  mulIso_unit s i := (x.mulIso s).hom.unit_comm i
  oneIso_comp hE _ _ _ h h' := (x.oneIso hE).hom.comp_comm h h'
  oneIso_unit hE i := (x.oneIso hE).hom.unit_comm i
  mulIso_α a b c d i j h := congrArg (fun f => PointHom.app f i j h) (x.mulIso_α a b c d)
  mulIso_σ a b i j h := congrArg (fun f => PointHom.app f i j h) (x.mulIso_σ a b)
  mulIso_υ hE a i j h := congrArg (fun f => PointHom.app f i j h) (x.mulIso_υ hE a)

instance (L : LevelData k n P) : (toFamily L).EssSurj where
  mem_essImage x := ⟨ofFamily x, ⟨eqToIso (by
    obtain ⟨o, m, e, hα, hσ, hυ⟩ := x
    rfl)⟩⟩

variable {r : ℕ} (L : LevelData k n (Fin (r + 1)))

/-- The cells of one colour at the pairs of consecutive indices of a point of a level diagram. -/
@[simps]
def spine : LevelPoint L ⥤ ∀ (t : Fin n) (b : Fin r),
    (L.collage (singleColour t)).Cell b.castSucc b.succ Fin.castSucc_lt_succ.le where
  obj x t b := (x.point (singleColour t)).cell _ _ Fin.castSucc_lt_succ.le
  map f t b := (f.app (singleColour t)).app _ _ Fin.castSucc_lt_succ.le

instance : (spine L).Faithful where
  map_injective w := (toFamily L).map_injective ((ColourTensor.Family.atoms _).map_injective
    (funext fun t => (TCPresentation.spine _).map_injective (congrFun w t)))

instance : (spine L).Full where
  map_surjective {x y} f := by
    obtain ⟨g, hg⟩ := (ColourTensor.Family.atoms (levelTensor L)).map_surjective
      (X := (toFamily L).obj x) (Y := (toFamily L).obj y)
      fun t => (TCPresentation.spine (L.collage (singleColour t))).preimage (f t)
    obtain ⟨h, rfl⟩ := (toFamily L).map_surjective g
    exact ⟨h, funext fun t => (congrArg (TCPresentation.spine _).map (congrFun hg t)).trans
      ((TCPresentation.spine _).map_preimage (f t))⟩

instance : (spine L).EssSurj where
  mem_essImage v := by
    let y := (ColourTensor.Family.atoms (levelTensor L)).objPreimage
      fun t => (TCPresentation.spine (L.collage (singleColour t))).objPreimage (v t)
    let i :=
      (ColourTensor.Family.atoms (levelTensor L)).mapIso ((toFamily L).objObjPreimageIso y) ≪≫
        (ColourTensor.Family.atoms (levelTensor L)).objObjPreimageIso _
    exact ⟨(toFamily L).objPreimage y, ⟨Pi.isoMk fun t =>
      (TCPresentation.spine (L.collage (singleColour t))).mapIso (Pi.isoApp i t) ≪≫
        (TCPresentation.spine (L.collage (singleColour t))).objObjPreimageIso (v t)⟩⟩

end ComparisonTheorems.TCPresentation.Points.LevelPoint

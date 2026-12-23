import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FibreProduct
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.PathCorner

/-!
# The corner of the strict square, in diagrams

For a diagram of sections `σ` with retractions `ε` and maps `γ` the mapping path algebras of
`A` in the levels form a diagram, with the projection to `A` and its section, and the strict paths
map `B` to it.

## Main definitions and results

* `CommDGAlgCat.fibreProductDiagram`: fibre products of diagrams.
* `DerivedGeometry.SupportConditions.cornerDiagram`, with `cornerFst`, `cornerEnd`,
  `cornerSection` and `toCornerNat`.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {J : Type*} [Category J] {F G H : J ⥤ CommDGAlgCat.{u} k}
  (a : F ⟶ H) (b : G ⟶ H)

/-- The compatibility of the projections with the maps of a diagram. -/
theorem fibreMap_cond {i j : J} (φ : i ⟶ j) :
    (fibreFst (a.app i) (b.app i) ≫ F.map φ) ≫ a.app j =
      (fibreSnd (a.app i) (b.app i) ≫ G.map φ) ≫ b.app j := by
  rw [Category.assoc, Category.assoc, a.naturality, b.naturality, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ H.map φ)
    (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => x.2)))

/-- The fibre products of two maps of diagrams. -/
def fibreProductDiagram : J ⥤ CommDGAlgCat.{u} k where
  obj j := fibreProduct (a.app j) (b.app j)
  map φ := fibreLift (fibreFst _ _ ≫ F.map φ) (fibreSnd _ _ ≫ G.map φ) (fibreMap_cond a b φ)
  map_id j := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => fibre_ext
    (congrArg (fun m : F.obj j ⟶ F.obj j => m.hom.toAlgHom x.1.1) (F.map_id j))
    (congrArg (fun m : G.obj j ⟶ G.obj j => m.hom.toAlgHom x.1.2) (G.map_id j))))
  map_comp {i _ l} φ ψ := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => fibre_ext
    (congrArg (fun m : F.obj i ⟶ F.obj l => m.hom.toAlgHom x.1.1) (F.map_comp φ ψ))
    (congrArg (fun m : G.obj i ⟶ G.obj l => m.hom.toAlgHom x.1.2) (G.map_comp φ ψ))))

/-- The first projection, naturally. -/
def fibreFstNat : fibreProductDiagram a b ⟶ F where
  app j := fibreFst (a.app j) (b.app j)

/-- The second projection, naturally. -/
def fibreSndNat : fibreProductDiagram a b ⟶ G where
  app j := fibreSnd (a.app j) (b.app j)

variable {a b} in
/-- The natural map to the fibre products given by two natural maps with equal composites. -/
def fibreLiftNat {K : J ⥤ CommDGAlgCat.{u} k} (p : K ⟶ F) (q : K ⟶ G) (h : p ≫ a = q ≫ b) :
    K ⟶ fibreProductDiagram a b where
  app j := fibreLift (p.app j) (q.app j) (NatTrans.congr_app h j)
  naturality i j φ := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => fibre_ext
    (congrArg (fun m : K.obj i ⟶ F.obj j => m.hom.toAlgHom x) (p.naturality φ))
    (congrArg (fun m : K.obj i ⟶ G.obj j => m.hom.toAlgHom x) (q.naturality φ))))

end CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SupportConditions

variable {J : Type*} [Category J] {FA FB FC : J ⥤ CommAlgCat.{u} k} (σ : FA ⟶ FB) (ε : FB ⟶ FA)
  (γ : FB ⟶ FC)

/-- The corners: pairs of an element of `A` and a path of the level ending at it. -/
abbrev cornerDiagram : J ⥤ CommDGAlgCat.{u} k :=
  fibreProductDiagram (fromBaseNat σ ε γ)
    (Functor.whiskerLeft (levelDiagram ε γ) (PathForms.evalNat k 1))

/-- The projection to `A`. -/
abbrev cornerFst : cornerDiagram σ ε γ ⟶ FA ⋙ degreeZeroAlgebras k :=
  fibreFstNat _ _

/-- The start of the path. -/
abbrev cornerEnd : cornerDiagram σ ε γ ⟶ levelDiagram ε γ :=
  fibreSndNat _ _ ≫ Functor.whiskerLeft (levelDiagram ε γ) (PathForms.evalNat k 0)

/-- The section by constant paths. -/
def cornerSection : FA ⋙ degreeZeroAlgebras k ⟶ cornerDiagram σ ε γ :=
  fibreLiftNat (𝟙 _) (fromBaseNat σ ε γ ≫
    Functor.whiskerLeft (levelDiagram ε γ) (PathForms.constNat k)) (by
      ext j : 2
      exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a =>
        (PathForms.eval_const (S := (levelDiagram ε γ).obj j) 1
          (((fromBaseNat σ ε γ).app j).hom.toAlgHom a)).symm)))

theorem cornerSection_fst : cornerSection σ ε γ ≫ cornerFst σ ε γ = 𝟙 _ :=
  rfl

theorem cornerSection_end : cornerSection σ ε γ ≫ cornerEnd σ ε γ = fromBaseNat σ ε γ := by
  ext j : 2
  exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a =>
    PathForms.eval_const (S := (levelDiagram ε γ).obj j) 0
      (((fromBaseNat σ ε γ).app j).hom.toAlgHom a)))

variable {σ ε} (hσ : σ ≫ ε = 𝟙 FA)

/-- The map from `B` by the strict paths. -/
def toCornerNat : FB ⋙ degreeZeroAlgebras k ⟶ cornerDiagram σ ε γ :=
  fibreLiftNat (Functor.whiskerRight ε (degreeZeroAlgebras k)) (strictPathNat γ hσ)
    (strictPathNat_eval_one γ hσ).symm

theorem toCornerNat_fst :
    toCornerNat γ hσ ≫ cornerFst σ ε γ = Functor.whiskerRight ε (degreeZeroAlgebras k) :=
  rfl

theorem toCornerNat_end : toCornerNat γ hσ ≫ cornerEnd σ ε γ =
    Functor.whiskerRight γ (degreeZeroAlgebras k) ≫ fromTargetNat ε γ :=
  strictPathNat_eval_zero γ hσ

end SupportConditions

end DerivedGeometry

import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModel
import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap

/-!
# Maps of diagrams given by models of births

Models of births on the faces of a diagram give its map into the labelled bordisms, with standard
frame and the vectors of the framing as labels.  Models over an interval of parameters give a
cylinder, which starts at the map of models with the intervals and profile of time zero.

## Main definitions

* `CobordismGeneral.Generation.birthMap`, `birthCylinder`.

## Main results

* `CobordismGeneral.Generation.birthMap_app`, `birthCylinder_app`: their simplices.
* `CobordismGeneral.Generation.start_birthCylinder`: the start of a cylinder.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local.DiagonalCylinder (start finish)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismGeneral.Generation

variable {j kk : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
  (B : C(P, FramingSpace kk (j + 2))) (h1 : 1 ≤ kk) (h2 : kk ≤ j + 2)
  {k k' : Fin (j + 2) → SimplexCategory} {D : MovingGrid P fun r ↦ (k r).len} {μ : ℝ × P → ℝ}
  {X : Local.Diagram (j + 2)} (ρ : X ⟶ Local.corep (Local.Index.mk 1 k))
  (hρ : ∀ {c : Local.Index (j + 2)} {l : SimplexCategoryᵒᵖ} (x : (X.obj c).obj l),
    IsBirthModel kk (faceGrid (k := k) D ((ρ.app c).app l x : Local.Index.mk 1 k ⟶ c)) μ
      (colour (k := k) ((ρ.app c).app l x : Local.Index.mk 1 k ⟶ c)))
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

omit [T2Space P] in
/-- A birth model is a profile model with the standard frame. -/
theorem IsBirthModel.isProfileModel_standardFrame {m : ℕ} {k : Fin (j + 2) → ℕ}
    {D : MovingGrid P k} {μ : ℝ × P → ℝ} {o : Option (Fin m)} (h : IsBirthModel kk D μ o)
    (h1 : 1 ≤ kk) (h2 : kk ≤ j + 2) :
    IsProfileModel D (timedRows B) (foldProfile j μ) (modelForm B (kk - 1))
      (standardFrame (j + 1) P) o :=
  h.isProfileModel B h1 h2 (standardFrame (j + 1) P).continuous linearIndependent_standardFrame

/-- **The map of models of births.** -/
def birthMap : X ⋙ tensorRight S ⟶ fieldBord (labelType (j + 2)) :=
  profileMap (framingLabel B) ρ (fun x ↦ (hρ x).isProfileModel_standardFrame B h1 h2) Rd

/-- A simplex of the map is the family of the model. -/
theorem birthMap_app {c : Local.Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (y : ((X ⋙ tensorRight S).obj c).obj l) :
    (((birthMap B h1 h2 ρ hρ Rd).app c).app l y :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) =
      ((hρ y.1).isProfileModel_standardFrame B h1 h2).family
        (framingLabel B).continuous.continuousOn (Rd.read y.2) (a := l.unop) :=
  rfl

variable {D' : MovingGrid (P × unitInterval) fun r ↦ (k' r).len}
  {μ' : ℝ × (P × unitInterval) → ℝ}
  (hD : ∀ {c : Local.Index (j + 2)} (z : Local.Index.mk 1 k' ⟶ c),
    IsBirthModel kk (faceGrid (k := k') D' z) μ' (colour (k := k') z))

/-- The framings over a product with the interval. -/
abbrev cylinderFraming : C(P × unitInterval, FramingSpace kk (j + 2)) :=
  B.comp ContinuousMap.fst

/-- **The cylinder of models of births over the interval.** -/
def birthCylinder : (Local.corep (Local.Index.mk 1 k') ⋙ tensorRight S) ⋙ tensorRight Δ[1] ⟶
    fieldBord (labelType (j + 2)) :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (tensorRightTensor S Δ[1]).inv ≫
    birthMap (cylinderFraming B) h1 h2 (𝟙 _) (fun x ↦ hD x) Rd.cylinder

/-- A simplex of the cylinder. -/
theorem birthCylinder_app {c : Local.Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (z : (((Local.corep (Local.Index.mk 1 k') ⋙ tensorRight S) ⋙
      tensorRight Δ[1]).obj c).obj l) :
    (((birthCylinder B h1 h2 Rd hD).app c).app l z :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) =
      ((hD z.1.1).isProfileModel_standardFrame (cylinderFraming B) h1 h2).family
        (framingLabel (cylinderFraming B)).continuous.continuousOn
        ((Rd.read z.1.2).prodMk (edgeParam z.2)) (a := l.unop) :=
  rfl

/-- **The start of a cylinder** is the map of models along a box with its intervals, when the
profiles agree at time zero. -/
theorem start_birthCylinder (v : ∀ i, Fin ((k' i).len + 1) ↪o Fin ((k i).len + 1))
    (box : Local.corep (Local.Index.mk 1 k') ⟶ X)
    (hbox : box ≫ ρ = Local.faceMap v (Function.Embedding.refl (Fin 1)))
    (hlo : ∀ r i p, D'.lo r i (p, 0) = D.lo r (v r i) p)
    (hhi : ∀ r i p, D'.hi r i (p, 0) = D.hi r (v r i) p)
    (hμ : ∀ x p, μ' (x, (p, 0)) = μ (x, p)) :
    start _ ≫ birthCylinder B h1 h2 Rd hD =
      Functor.whiskerRight box (tensorRight S) ≫ birthMap B h1 h2 ρ hρ Rd := by
  refine NatTrans.ext (funext fun c ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  have e : ((ρ.app c).app l ((box.app c).app l y.1) : Local.Index.mk 1 k ⟶ c) =
      Local.faceHom v (Function.Embedding.refl (Fin 1)) ≫ y.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hbox c) l) y.1
  refine (birthCylinder_app B h1 h2 Rd hD (((start (Local.corep (Local.Index.mk 1 k') ⋙
    tensorRight S)).app c).app l y)).trans (Eq.trans ?_
      (birthMap_app B h1 h2 ρ hρ Rd (((box.app c).app l y.1), y.2)).symm)
  have ht : ∀ s, edgeParam (((start (Local.corep (Local.Index.mk 1 k') ⋙
      tensorRight S)).app c).app l y).2 s = 0 := fun s ↦ Subtype.ext (edgeParam_ι₀ y s)
  refine IsProfileModel.family_congr _ _ _ _ _ _ ?_ ?_ (fun u s ↦ ?_) fun u s _ ↦ ⟨rfl, rfl⟩
  · rw [e]
    exact (colour_faceHom_comp v y.1).symm
  · refine funext fun r ↦ IntervalFamily.ext (funext fun i ↦ funext fun s ↦ ?_)
      (funext fun i ↦ funext fun s ↦ ?_)
    · refine (congrArg (fun t ↦ D'.lo r _ ((Rd.read y.2 s), t)) (ht s)).trans ((hlo _ _ _).trans ?_)
      rw [e]
      rfl
    · refine (congrArg (fun t ↦ D'.hi r _ ((Rd.read y.2 s), t)) (ht s)).trans ((hhi _ _ _).trans ?_)
      rw [e]
      rfl
  · refine funext fun r ↦ ?_
    cases r using Fin.lastCases with
    | last =>
      simp only [profileTimes_last, foldProfile]
      refine congrArg₂ (· + ·) ?_ rfl
      exact (hμ _ _).symm.trans (congrArg (fun t ↦ μ' (_, ((Rd.read y.2 s), t))) (ht s).symm)
    | cast r => simp only [profileTimes_castSucc]; rfl

end CobordismGeneral.Generation

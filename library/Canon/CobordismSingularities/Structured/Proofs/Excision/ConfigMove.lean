import Canon.CobordismSingularities.Proofs.Excision.ConfigMoved
import Canon.CobordismSingularities.Structured.Proofs.Excision.Band
import Canon.CobordismSingularities.Structured.Proofs.Excision.PushValue

/-!
# Moves of the times of structured configurations

A move of the times moves the vectors taken to a frame by its derivative at the folded point and
keeps the frame and the offsets of the walls.  The class recorded in a band is that of a point of
the collar, so its vectors are moved in the same way.  Moves commute with pullbacks and the move
without change changes nothing.

## Main definitions

* `CobordismSingularities.Structured.Excision.Rep.mapVec T r`: the vectors moved by a linear map.
* `CobordismSingularities.Structured.Excision.movedValue F p v`, `moveConfig σ h`: moved
  configurations.
* `CobordismSingularities.Structured.Excision.moveBand σ h`: moved configurations with a band.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Generic (Move)
open CobordismSingularities.Excision (coordPart fold foldConfig movedMap movedVector moveValues
  liftVector)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k l m N c : ℕ} {K : Fin n → ℕ} {a b : SimplexCategory} {P : Type}

namespace Rep

/-- A representative with its vectors moved by a linear map. -/
def mapVec (T : Ambient n →ₗ[ℝ] Ambient n) (r : Rep P n c) : Rep P n c :=
  ⟨r.frame, fun d ↦ T (r.vec d), r.walls⟩

variable [MulAction (Matrix.orthogonalGroup (Fin (n - c)) ℝ) P]

/-- Moving the vectors commutes with rotations. -/
theorem smul_mapVec (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ)
    (T : Ambient n →ₗ[ℝ] Ambient n) (r : Rep P n c) : g • r.mapVec T = (g • r).mapVec T :=
  Rep.ext rfl (padSMul_map T g r.vec) rfl

end Rep

variable {X : ConfigShape n k}

/-- A class with the vectors of its representatives moved by a linear map. -/
def mapClass {j : Fin (k + 1)} (T : Ambient n →ₗ[ℝ] Ambient n) (q : StratumValue X j) :
    StratumValue X j :=
  Quotient.map (Rep.mapVec T) (fun r r' hr ↦ by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 hr
    exact MulAction.orbitRel_apply.2 ⟨g, Rep.smul_mapVec g T r'⟩) q

/-- A value with the vectors of its representatives moved by a linear map. -/
def mapValueVec (T : Ambient n →ₗ[ℝ] Ambient n) (v : ConfigValue X) : ConfigValue X :=
  ⟨v.1, mapClass T v.2⟩

/-- The identity moves no class. -/
theorem mapClass_id {j : Fin (k + 1)} (q : StratumValue X j) : mapClass LinearMap.id q = q := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep q
  rfl

/-- The moved value of a representative. -/
@[simp]
theorem mapValueVec_mkValue (T : Ambient n →ₗ[ℝ] Ambient n) (j : Fin (k + 1))
    (r : StratumRep X j) : mapValueVec T (mkValue j r) = mkValue j (r.mapVec T) :=
  rfl

/-- The identity moves no value. -/
theorem mapValueVec_id (v : ConfigValue X) : mapValueVec LinearMap.id v = v := by
  exact Sigma.ext rfl (heq_of_eq (mapClass_id v.2))

/-- The value of a configuration after a move of the times: the vectors of representatives moved
by the derivative at the folded point. -/
def movedValue (F : Move n N (TopologicalSimplex l)) (p : Point n l) (v : ConfigValue X) :
    ConfigValue X :=
  mapValueVec (movedMap F ((foldConfig n (k - codim v) p.1.1, p.1.2), p.2)) v

/-- Moved vectors depend continuously on point and vector. -/
theorem continuous_movedVector (F : Move n N (TopologicalSimplex l)) :
    Continuous fun z : Point n l × Ambient n ↦ movedVector F z.1 z.2 := by
  have hlift : Continuous (liftVector (n := n)) :=
    (continuous_pi fun q ↦ by
      by_cases hq : q < n + 2
      · simp only [if_pos hq]; exact continuous_const
      · simp only [if_neg hq]; fun_prop).prodMk continuous_snd
  have hD : Continuous (fibreDeriv F.change) :=
    continuousOn_univ.1 ((F.isSmoothAlongFibres.fibreDeriv isOpen_univ).continuousOn)
  have hq : Continuous fun z : Point n l × Ambient n ↦
      ((projLinear n N z.1.1, z.1.2) :
        ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :=
    ((projLinear n N).continuous.comp (by fun_prop)).prodMk (by fun_prop)
  exact continuous_snd.fst.prodMk (continuous_snd.snd.add (((hD.comp hq).clm_apply
    ((projLinear n N).continuous.comp (hlift.comp continuous_snd))).snd))

/-- Folding is continuous. -/
theorem continuous_foldConfig (c : ℕ) : Continuous (foldConfig n c) :=
  continuous_pi fun q ↦ by
    dsimp only [foldConfig, fold, coordPart]
    split_ifs <;> fun_prop

/-- Moved classes depend continuously on class and point. -/
theorem continuous_mapClass_movedMap (F : Move n N (TopologicalSimplex l)) (j : Fin (k + 1)) :
    Continuous fun w : StratumValue X j × Point n l ↦ mapClass (movedMap F w.2) w.1 := by
  have hrep : Continuous fun w : StratumRep X j × Point n l ↦ w.1.mapVec (movedMap F w.2) :=
    Rep.continuous_iff.2 ⟨(Rep.continuous_frame_vec (P := X.Frame j)).fst.comp continuous_fst,
      continuous_pi fun d ↦ (continuous_movedVector F).comp (continuous_snd.prodMk
        ((continuous_apply d).comp
          ((Rep.continuous_frame_vec (P := X.Frame j)).snd.comp continuous_fst)))⟩
  refine ((MulAction.isOpenQuotientMap_quotientMk
    (Γ := Matrix.orthogonalGroup (Fin (n - j)) ℝ) (T := StratumRep X j)).prodMap
    IsOpenQuotientMap.id).continuous_comp_iff.1 ?_
  exact continuous_quotient_mk'.comp hrep

/-- The moved value depends continuously on the point and the value. -/
theorem continuous_movedValue (F : Move n N (TopologicalSimplex l)) :
    Continuous fun z : Point n l × ConfigValue X ↦ movedValue F z.1 z.2 := by
  let e : Point n l × ConfigValue X ≃ₜ Σ j, StratumValue X j × Point n l :=
    (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
  suffices Continuous fun z : Σ j, StratumValue X j × Point n l ↦
      movedValue F z.2.2 (⟨z.1, z.2.1⟩ : ConfigValue X) from
    (this.comp e.continuous).congr fun z ↦ by
      obtain ⟨p, j, q⟩ := z
      rfl
  refine continuous_sigma fun j ↦ ?_
  have hfold : Continuous fun p : Point n l ↦
      (((foldConfig n (k - j) p.1.1, p.1.2), p.2) : Point n l) :=
    (((continuous_foldConfig _).comp (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop)
  have hclass : Continuous fun w : StratumValue X j × Point n l ↦
      mapClass (movedMap F ((foldConfig n (k - j) w.2.1.1, w.2.1.2), w.2.2)) w.1 :=
    Continuous.comp (g := fun w : StratumValue X j × Point n l ↦ mapClass (movedMap F w.2) w.1)
      (f := fun w : StratumValue X j × Point n l ↦
        (w.1, (((foldConfig n (k - j) w.2.1.1, w.2.1.2), w.2.2) : Point n l)))
      (continuous_mapClass_movedMap F j) (continuous_fst.prodMk (hfold.comp continuous_snd))
  exact continuous_sigmaMk.comp hclass

/-- Without change the derivative moves no vector. -/
theorem movedMap_eq_id {F : Move n N (TopologicalSimplex l)} (hF : ∀ q, F.change q = 0)
    (p : Point n l) : movedMap F p = LinearMap.id := by
  have hz : ∀ q, fibreDeriv F.change q = 0 := fun q ↦ by
    rw [fibreDeriv, show (fun e ↦ F.change (e, q.2)) = fun _ ↦ 0 from funext fun e ↦ hF _]
    exact fderiv_const_apply 0
  refine LinearMap.ext fun e ↦ ?_
  show movedVector F p e = e
  simp [movedVector, hz]

/-- Without change nothing moves. -/
theorem movedValue_eq_self {F : Move n N (TopologicalSimplex l)} (hF : ∀ q, F.change q = 0)
    (p : Point n l) (v : ConfigValue X) : movedValue F p v = v := by
  rw [movedValue, movedMap_eq_id hF, mapValueVec_id]

/-- A configuration moved by a move of the times. -/
def moveConfig (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1) :
    StructuredFamily (fieldStructure (configType X)) m K a :=
  moveValues (fun _ _ ↦ trivial) σ h ⟨fun z ↦ movedValue F z.1 z.2, continuous_movedValue F⟩

/-- The values of a moved configuration. -/
theorem value_moveConfig (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1) (p : h.moveFamily.total) :
    value (moveConfig σ h) p = movedValue F (h.oldPoint p).1 (value σ (h.oldPoint p)) :=
  rfl

variable {Y : ConfigShape n (k + 1)}

/-- A recorded class with the vectors of its representatives moved by a linear map. -/
def TopDatum.mapVec (T : Ambient n →ₗ[ℝ] Ambient n) (δ : TopDatum Y) : TopDatum Y :=
  ⟨δ.get.map (mapClass T)⟩

/-- The formula for the values of a moved configuration with a band: the weight stays, the
recorded class moves with the point. -/
def bandFormula (Y : ConfigShape n (k + 1)) (F : Move n N (TopologicalSimplex l)) :
    C(Point n l × (bandType Y).Value, (bandType Y).Value) :=
  ⟨fun z ↦ (movedValue F z.1 z.2.1, (z.2.2.1, z.2.2.2.mapVec
      (movedMap F ((foldConfig n (k + 1 - codim z.2.1) z.1.1.1, z.1.1.2), z.1.2)))),
    ((continuous_movedValue F).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (continuous_snd.snd.fst.prodMk continuous_top)⟩

/-- A configuration with a band moved by a move of the times. -/
def moveBand (σ : StructuredFamily (fieldStructure (bandType Y)) m K a)
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1) :
    StructuredFamily (fieldStructure (bandType Y)) m K a :=
  moveValues (fun _ _ ↦ ⟨trivial, trivial⟩) σ h (bandFormula Y F)

/-- Moved configurations with a band commute with pullbacks. -/
theorem pullField_moveBand (σ : StructuredFamily (fieldStructure (bandType Y)) m K b)
    {F : Move n N (TopologicalSimplex b.len)} (h : F.Fits σ.1)
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) :
    pullField u (moveBand σ h) = moveBand (pullField u σ) (h.pull u) :=
  CobordismSingularities.Excision.pullField_moveValues _ σ h _ u _ fun _ _ ↦ rfl

/-- A configuration with a band is unmoved by a move without change. -/
theorem moveBand_eq_self (σ : StructuredFamily (fieldStructure (bandType Y)) m K a)
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1) (hF : ∀ q, F.change q = 0) :
    moveBand σ h = σ :=
  CobordismSingularities.Excision.moveValues_eq_self _ σ h _ hF fun p v ↦ by
    refine Prod.ext (movedValue_eq_self hF p v.1) (Prod.ext rfl ?_)
    show TopDatum.mapVec (movedMap F _) v.2.2 = v.2.2
    rw [movedMap_eq_id hF]
    exact congrArg TopDatum.mk ((congrArg (Option.map · v.2.2.get)
      (funext fun q ↦ mapClass_id q)).trans Option.map_id_apply)

end CobordismSingularities.Structured.Excision

import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.KTensorHom
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

/-!
# Free W-spaces in based k-spaces

For a finite based CW-space `A` and a based k-space `K` the W-space `F_A K` has the value
`W(A, B) ∧ K` at `B`, where `W(A, B)` is the space of based maps with the k-ification of the
compact-open topology and the smash product is that of based k-spaces.  Based maps `K → Y(A)`
correspond to maps of W-spaces `F_A K → Y`.

## Main statements

* `ComplementaryLemmas.WSpace.free`: the W-space `B ↦ W(A, B) ∧ K`.
* `ComplementaryLemmas.WSpace.exists_unique_lift`: its universal property.
* `ComplementaryLemmas.WSpace.levelsWH_free`: its levels are weak Hausdorff if `K` is.
-/

open CategoryTheory PointedTop KTop KTopStar MonoidalCategory Topology

noncomputable section

attribute [local instance] KTopStar.instMonoidal

namespace ComplementaryLemmas.WSpace

open _root_.WSpace

/-- The represented W-space `W(A, -)` in based k-spaces: its value at `B` is the space of based maps
from `A` to `B` with the k-ification of the compact-open topology. -/
def represented (A : FiniteCW.{0}) : KWSpace := KWSpace.ofW (WSpaceRepresented.representedW A)

/-- The free W-space `F_A K`, with value `W(A, B) ∧ K` at `B`. -/
def free (A : FiniteCW.{0}) (K : KTopStar.Obj.{0}) : KWSpace := (represented A).smash K

/-- The value of the free W-space `F_A K` at `B` is `W(A, B) ∧ K`. -/
theorem free_obj (A : FiniteCW.{0}) (K : KTopStar.Obj.{0}) (B : FiniteCW.{0}) :
    (free A K).toFunctor.obj B =
      smash (ofPt (kify (A.obj ⟶ B.obj)) (toK (const A.obj B.obj))) K := rfl

/-- The unit `K → (F_A K)(A)`, `k ↦ [id, k]`. -/
def freeUnit (A : FiniteCW.{0}) (K : KTopStar.Obj.{0}) : K ⟶ (free A K).toFunctor.obj A :=
  bmk (fun k => smk (toK (𝟙 A.obj)) k)
    (continuous_quot_mk.comp (plift (KTop.mk (A := K.right) (B := kify (A.obj ⟶ A.obj))
      (fun _ => toK (𝟙 A.obj)) continuous_const) (𝟙 K.right)).hom.hom.continuous)
    (smk_base_right _)

/-- The unit sends `k` to `[id, k]`. -/
theorem freeUnit_apply (A : FiniteCW.{0}) (K : KTopStar.Obj.{0}) (k : K.right) :
    ap (freeUnit A K).right k =
      smk (A := (represented A).toFunctor.obj A) (B := K) (toK (𝟙 A.obj)) k := rfl

/-- For a based map `g : K → Y(A)`, the map `W(A, B) ∧ K → Y(B)`, `[f, k] ↦ Y(f)(g(k))`. -/
def freeLiftApp {A : FiniteCW.{0}} {K : KTopStar.Obj.{0}} {Y : KWSpace}
    (g : K ⟶ Y.toFunctor.obj A) (B : FiniteCW.{0}) :
    (free A K).toFunctor.obj B ⟶ Y.toFunctor.obj B :=
  bmk (smashLift (A := (represented A).toFunctor.obj B) (B := K)
      (fun f k => ap (Y.toFunctor.map (ObjectProperty.homMk (fromK f))).right (ap g.right k))
      (base (Y.toFunctor.obj B))
      (fun k => by
        have h := Y.map_const A B
        exact congrArg (fun φ => ap φ.right (ap g.right k)) h)
      (fun f => by
        rw [ap_base]
        exact ap_base _))
    (continuous_quot_lift _ ((Y.continuous_eval A B).comp
      (plift (pfst _ _) (psnd _ _ ≫ g.right)).hom.hom.continuous))
    (by
      have h := Y.map_const A B
      exact congrArg (fun φ => ap φ.right (ap g.right (base K))) h)

/-- The map of W-spaces `F_A K → Y`, `[f, k] ↦ Y(f)(g(k))`, of a based map `g : K → Y(A)`. -/
def freeLift {A : FiniteCW.{0}} {K : KTopStar.Obj.{0}} {Y : KWSpace}
    (g : K ⟶ Y.toFunctor.obj A) : free A K ⟶ Y :=
  InducedCategory.homMk
    { app := freeLiftApp g
      naturality B B' h := smash_hom_ext fun f k => by
        have e := Y.toFunctor.map_comp (ObjectProperty.homMk (fromK f) : A ⟶ B) h
        exact congrArg (fun φ => ap φ.right (ap g.right k)) e }

/-- The map `F_A K → Y` of a based map `g : K → Y(A)` sends `[f, k]` to `Y(f)(g(k))`. -/
theorem freeLift_apply {A : FiniteCW.{0}} {K : KTopStar.Obj.{0}} {Y : KWSpace}
    (g : K ⟶ Y.toFunctor.obj A) {B : FiniteCW.{0}} (f : A ⟶ B) (k : K.right) :
    ap ((freeLift g).hom.app B).right
        (smk (A := (represented A).toFunctor.obj B) (B := K) (toK f.hom) k) =
      ap (Y.toFunctor.map f).right (ap g.right k) := rfl

/-- The map `F_A K → Y` of a based map `g : K → Y(A)` restricts to `g` along the unit. -/
theorem freeUnit_comp_freeLift {A : FiniteCW.{0}} {K : KTopStar.Obj.{0}} {Y : KWSpace}
    (g : K ⟶ Y.toFunctor.obj A) : freeUnit A K ≫ (freeLift g).hom.app A = g :=
  Under.UnderMorphism.ext (hom_ext' fun k => by
    have e := Y.toFunctor.map_id A
    exact congrArg (fun φ => ap φ.right (ap g.right k)) e)

/-- Maps of W-spaces out of `F_A K` are determined by their values on the points `[id, k]`. -/
theorem free_hom_ext {A : FiniteCW.{0}} {K : KTopStar.Obj.{0}} {Y : KWSpace}
    {φ ψ : free A K ⟶ Y} (h : freeUnit A K ≫ φ.hom.app A = freeUnit A K ≫ ψ.hom.app A) : φ = ψ := by
  refine InducedCategory.hom_ext (NatTrans.ext (funext fun B => smash_hom_ext fun f k => ?_))
  have key : ∀ χ : free A K ⟶ Y, ap (χ.hom.app B).right
      (smk (A := (represented A).toFunctor.obj B) (B := K) f k) =
        ap (Y.toFunctor.map (ObjectProperty.homMk (fromK f))).right
          (ap (freeUnit A K ≫ χ.hom.app A).right k) := fun χ => by
    have e := χ.hom.naturality (ObjectProperty.homMk (fromK f) : A ⟶ B)
    exact congrArg (fun φ => ap φ.right
      (smk (A := (represented A).toFunctor.obj A) (B := K) (toK (𝟙 A.obj)) k)) e
  exact (key φ).trans ((congrArg (fun χ => ap (Y.toFunctor.map
    (ObjectProperty.homMk (fromK f))).right (ap χ.right k)) h).trans (key ψ).symm)

/-- The universal property of the free W-space `F_A K`: every based map `K → Y(A)` extends along
the unit to exactly one map of W-spaces `F_A K → Y`. -/
theorem exists_unique_lift {A : FiniteCW.{0}} {K : KTopStar.Obj.{0}} {Y : KWSpace}
    (g : K ⟶ Y.toFunctor.obj A) :
    ∃! φ : free A K ⟶ Y, freeUnit A K ≫ φ.hom.app A = g :=
  ⟨freeLift g, freeUnit_comp_freeLift g, fun _ hφ =>
    free_hom_ext (hφ.trans (freeUnit_comp_freeLift g).symm)⟩

/-- The k-ification of a Hausdorff space is weak Hausdorff. -/
theorem weakHausdorff_kify (T : Type) [TopologicalSpace T] [T2Space T] :
    WeakHausdorffSpace.{0} (kify T) := by
  have h : Continuous fun x : WithGeneratedByTopology KTest.{0} T => fromK x :=
    WithGeneratedByTopology.continuous_equiv
  have : T2Space (WithGeneratedByTopology KTest.{0} T) :=
    T2Space.of_injective_continuous (WithGeneratedByTopology.equiv (X := KTest.{0})).injective h
  exact ⟨fun _ g => (isCompact_range g.continuous).isClosed⟩

/-- The levels of the free W-space `F_A K` on a based weak Hausdorff k-space `K` are weak
Hausdorff: `F_A K` is a functor into the category of based compactly generated spaces. -/
theorem levelsWH_free (A : FiniteCW.{0}) {K : KTopStar.Obj.{0}} (hK : IsWH K) :
    (free A K).LevelsWH := by
  refine KWSpace.levelsWH_smash (fun B => ?_) hK
  have : T2Space B.obj.carrier := B.property.1
  have : T2Space (A.obj ⟶ B.obj) :=
    inferInstanceAs (T2Space {f : C(A.obj, B.obj) // f A.obj.base = B.obj.base})
  exact weakHausdorff_kify (A.obj ⟶ B.obj)

end ComplementaryLemmas.WSpace

import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.ToFunctor
import Canon.Lemmas.InfinityCat.CoherentExtension
import Canon.Lemmas.InfinityCat.EquivalentOver
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Forgetting the sides of the collage

In the collage of cubes and families of pieces every object has a morphism to the family of
pieces under it, namely the identity of this family. These morphisms form a homotopy from the
identity of the coherent nerve to the map forgetting the sides, constant over pointed sets. So a
lift that inverts the morphisms at the numbers of cubes is, up to equivalence over pointed sets,
its restriction to the families of pieces read back on the collage.

## Main definitions and results

* `FactorizationHomology.CubeCollage.forgetPrism`, with `ι₀_comp_forgetPrism`,
  `ι₁_comp_forgetPrism` and `forgetPrism_comp_toNerve`
* `FactorizationHomology.CubeCollage.forgetEdge`
* `FactorizationHomology.CubeCollage.areNaturallyEquivalentOver_upToFrOp`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CoherentNerve (Diagram Chains)
open InfinityCat InfinityCat.Rectification

universe u

noncomputable section

namespace FactorizationHomology.CubeCollage

variable {n : ℕ}

/-- An object at time `0` and the family of pieces under it at time `1`. -/
def timeObj (s : Fin 2) (a : CubeCollage n) : CubeCollage n :=
  match s with
  | 0 => a
  | 1 => familyObj (family a)

/-- A morphism as one between the objects at the times `s ≤ t`. -/
def sideHom {s t : Fin 2} (hst : s ≤ t) (a b : CubeCollage n) :
    C(a ⟶ b, timeObj s a ⟶ timeObj t b) :=
  match s, t, hst with
  | 0, 0, _ => ContinuousMap.id _
  | 0, 1, _ => ⟨fun f => ⟨f.1, fun _ h => absurd h (not_isCubes_familyObj _),
      fun h => absurd h (not_isCubes_familyObj _)⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  | 1, 1, _ => ⟨fun f => ⟨f.1, fun h => absurd h (not_isCubes_familyObj _),
      fun h => absurd h (not_isCubes_familyObj _)⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  | 1, 0, h => absurd h (by decide)

theorem sideHom_id (s : Fin 2) (a : CubeCollage n) :
    sideHom (le_refl s) a a (𝟙 a) = 𝟙 (timeObj s a) := by
  fin_cases s <;> rfl

theorem sideHom_comp {r s t : Fin 2} (hrs : r ≤ s) (hst : s ≤ t) {a b c : CubeCollage n}
    (f : a ⟶ b) (g : b ⟶ c) :
    sideHom (hrs.trans hst) a c (f ≫ g) = sideHom hrs a b f ≫ sideHom hst b c g := by
  fin_cases r <;> fin_cases s <;> fin_cases t <;>
    first
      | rfl
      | exact absurd hrs (by decide)
      | exact absurd hst (by decide)

theorem index_timeObj (s : Fin 2) (a : CubeCollage n) : index (timeObj s a) = index a := by
  fin_cases s <;> rfl

theorem indexMap_sideHom {s t : Fin 2} (hst : s ≤ t) {a b : CubeCollage n} (f : a ⟶ b) :
    indexMap (sideHom hst a b f) =
      eqToHom (index_timeObj s a) ≫ indexMap f ≫ eqToHom (index_timeObj t b).symm := by
  fin_cases s <;> fin_cases t <;>
    first
      | exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      | exact absurd hst (by decide)

/-- The simplices of morphisms at the times `s ≤ t`. -/
def sideMap {s t : Fin 2} (hst : s ≤ t) (a b : CubeCollage n) :
    (a ⟶[SSet.{0}] b) ⟶ (timeObj s a ⟶[SSet.{0}] timeObj t b) :=
  TopCat.toSSet.map (TopCat.ofHom (X := (a ⟶ b)) (Y := (timeObj s a ⟶ timeObj t b))
    (sideHom hst a b))

theorem homAt_sideMap {s t : Fin 2} (hst : s ≤ t) {a b : CubeCollage n} {d : SimplexCategoryᵒᵖ}
    (e : (a ⟶[SSet.{0}] b).obj d) (x : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    homAt ((sideMap hst a b).app d e) x = sideHom hst a b (homAt e x) :=
  rfl

/-- The simplex of the homotopy over a simplex and times. -/
def sideDiagram {m : ℕ}
    (S : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (m + 1)))) (CubeCollage n))
    (τ : Fin (m + 1) →o Fin 2) :
    Diagram fun i : ULift.{0} (Fin (m + 1)) => timeObj (τ i.down) (S.obj ⟨i⟩) where
  app i j d s := (sideMap (τ.monotone (Chains.le_of_chain s : i ≤ j)) _ _).app d
    ((S.map ⟨i⟩ ⟨j⟩).app d s)
  app_map i j d d' θ s := by
    rw [NatTrans.naturality_apply (S.map ⟨i⟩ ⟨j⟩) θ s]
    exact NatTrans.naturality_apply (sideMap _ _ _) θ _
  app_id i d := by
    refine homAt_ext fun x => ?_
    have hid : (S.map ⟨i⟩ ⟨i⟩).app d (Chains.id i d) =
        (eId SSet.{0} (S.obj ⟨i⟩)).app d PUnit.unit :=
      congrArg (fun φ => φ.app d PUnit.unit) (S.map_id ⟨i⟩)
    rw [homAt_sideMap, hid, homAt_id]
    exact (sideHom_id _ _).trans (homAt_id _ d x).symm
  app_comp i j k d s t := by
    refine homAt_ext fun x => ?_
    have hcomp : (S.map ⟨i⟩ ⟨k⟩).app d (Chains.comp s t) =
        (eComp SSet.{0} (S.obj ⟨i⟩) (S.obj ⟨j⟩) (S.obj ⟨k⟩)).app d
          ((S.map ⟨i⟩ ⟨j⟩).app d s, (S.map ⟨j⟩ ⟨k⟩).app d t) :=
      congrArg (fun φ : ((SimplicialThickening.mk i ⟶[SSet] SimplicialThickening.mk j) ⊗
        (SimplicialThickening.mk j ⟶[SSet] SimplicialThickening.mk k) : SSet.{0}) ⟶
          (S.obj ⟨i⟩ ⟶[SSet.{0}] S.obj ⟨k⟩) => φ.app d (s, t)) (S.map_comp ⟨i⟩ ⟨j⟩ ⟨k⟩)
    rw [homAt_sideMap, hcomp, homAt_comp]
    exact (sideHom_comp (τ.monotone (Chains.le_of_chain s : i ≤ j))
      (τ.monotone (Chains.le_of_chain t : j ≤ k)) _ _).trans
        (homAt_comp ((sideMap _ _ _).app d _) ((sideMap _ _ _).app d _) x).symm

/-- The homotopy from the identity to forgetting the sides. -/
def forgetPrism (n : ℕ) : nerve n ⊗ Δ[1] ⟶ nerve n where
  app d := ↾fun q => (sideDiagram q.1 (SSet.stdSimplex.asOrderHom q.2)).toFunctor
  naturality d d' g := by
    ext q
    exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl

theorem ι₀_comp_forgetPrism : SSet.ι₀ ≫ forgetPrism n = 𝟙 (nerve n) := by
  ext d S
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext d' s
  rfl

theorem ι₁_comp_forgetPrism : SSet.ι₁ ≫ forgetPrism n = toFrOp n ≫ ofFrOp n := by
  ext d S
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext d' s
  rfl

/-- The homotopy is constant over pointed sets. -/
theorem forgetPrism_comp_toNerve :
    forgetPrism n ≫ (toGamma n).toNerve = fst _ _ ≫ (toGamma n).toNerve := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_
  obtain ⟨S, τ⟩ := q
  exact CategoryTheory.Functor.ext (fun i => index_timeObj _ _) fun i j f =>
    indexMap_sideHom (SSet.stdSimplex.asOrderHom τ |>.monotone f.le) _

/-- The edge from a vertex to the family of pieces under it. -/
def forgetEdge (v : (nerve n) _⦋0⦌) : (nerve n) _⦋1⦌ :=
  (forgetPrism n).app (op ⦋1⦌) ((nerve n).σ 0 v, SSet.stdSimplex.objMk₁ (n := 1) 1)

theorem timeObj_familyObj (s : Fin 2) (X : FrFam.{0} n) :
    timeObj s (familyObj X) = familyObj X := by
  fin_cases s <;> rfl

theorem sideMap_familyObj {s t : Fin 2} (hst : s ≤ t) (X Y : FrFam.{0} n) :
    sideMap hst (familyObj X) (familyObj Y) ≫
      eqToHom (by rw [timeObj_familyObj, timeObj_familyObj]) = 𝟙 _ := by
  fin_cases s <;> fin_cases t <;>
    first
      | (refine (Category.comp_id _).trans ?_; exact TopCat.toSSet.map_id _)
      | exact absurd hst (by decide)

/-- On the families of pieces the homotopy is constant. -/
theorem whiskerRight_ofFrOp_forgetPrism :
    ofFrOp n ▷ Δ[1] ≫ forgetPrism n = fst _ _ ≫ ofFrOp n := by
  ext d q
  refine EnrichedFunctor.ext _ (fun i => timeObj_familyObj _ _) fun i j => ?_
  ext d' x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (sideMap_familyObj ((SSet.stdSimplex.asOrderHom q.2).monotone
      (Chains.le_of_chain x : i.as ≤ j.as)) _ _) d') _

theorem toGamma_forgetEdge (v : (nerve n) _⦋0⦌) :
    (toGamma n).toNerve.app _ (forgetEdge v) =
      (CategoryTheory.nerve Canon.SegalGamma).σ 0 ((toGamma n).toNerve.app _ v) :=
  (congrArg (fun f => f.app (op ⦋1⦌) ((nerve n).σ 0 v, SSet.stdSimplex.objMk₁ (n := 1) 1))
    forgetPrism_comp_toNerve).trans (SSet.σ_naturality_apply (toGamma n).toNerve 0 v)

/-- The cylinder on a small simplicial set, in a larger universe. -/
def upCylinder (X : SSet.{0}) :
    SSet.uliftFunctor.{u, 0}.obj X ⊗ Δ[1] ⟶ SSet.uliftFunctor.{u, 0}.obj (X ⊗ Δ[1]) where
  app _ := ↾fun z => ULift.up (z.1.down,
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2))
  naturality _ _ _ := rfl

theorem upToFrOp_upOfFrOp : upToFrOp.{u} n ≫ upOfFrOp.{u} n =
    SSet.uliftFunctor.map (toFrOp n ≫ ofFrOp n) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A lift that sends the edges from numbers of cubes to their families to coCartesian edges is
naturally equivalent over pointed sets to its restriction to the families of pieces read back on
the collage. The edge clause of `exists_functor_of_section` gives the hypothesis from a section
that inverts these edges. -/
theorem areNaturallyEquivalentOver_upToFrOp (hq : IsSymmetricMonoidal q)
    {g : SSet.uliftFunctor.{u + 1, 0}.obj (nerve n) ⟶ elements q}
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map (toGamma n).toNerve ≫ segalNerve)
    (hcubes : ∀ v : (nerve n) _⦋0⦌, IsCubesVertex v →
      IsCoCartesianEdge q ((g ≫ elementsToTotal q).app _ (upSimplex (forgetEdge v)))) :
    AreNaturallyEquivalentOver q (g ≫ elementsToTotal q)
      (upToFrOp n ≫ upOfFrOp n ≫ g ≫ elementsToTotal q) := by
  have hbase : (g ≫ elementsToTotal q) ≫ q =
      SSet.uliftFunctor.map (toGamma n).toNerve ≫ segalNerve :=
    (lift_elementsBase (F := g ≫ elementsToTotal q) rfl).symm.trans hg
  have : SSet.InnerFibration (show V ⟶ CategoryTheory.nerve FinPtd.{u + 1} from q) :=
    hq.isCoCartesianFibration.1
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration (show V ⟶ CategoryTheory.nerve FinPtd.{u + 1} from q)
  let up := SSet.uliftFunctor.{u + 1, 0}
  have h₀ : SSet.ι₀ ≫ upCylinder (nerve n) ≫ up.map (forgetPrism n) = 𝟙 _ := by
    refine Eq.trans ?_ ((congrArg up.map ι₀_comp_forgetPrism).trans (up.map_id _))
    rw [Functor.map_comp, ← Category.assoc]
    rfl
  have h₁ : SSet.ι₁ ≫ upCylinder (nerve n) ≫ up.map (forgetPrism n) =
      upToFrOp n ≫ upOfFrOp n := by
    refine Eq.trans ?_ ((congrArg up.map ι₁_comp_forgetPrism).trans upToFrOp_upOfFrOp.symm)
    rw [Functor.map_comp, ← Category.assoc]
    rfl
  have : SSet.InnerFibration q := hq.isCoCartesianFibration.1
  refine areNaturallyEquivalentOver_of_transformation
    (upCylinder (nerve n) ≫ up.map (forgetPrism n) ≫ g ≫ elementsToTotal q) ?_ ?_ ?_ ?_
  · exact (congrArg (· ≫ g ≫ elementsToTotal q) h₀).trans (Category.id_comp _)
  · exact (congrArg (· ≫ g ≫ elementsToTotal q) h₁).trans (Category.assoc _ _ _)
  · rw [Category.assoc, Category.assoc, hbase]
    exact (congrArg (upCylinder (nerve n) ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ segalNerve) ((up.map_comp _ _).symm.trans
        (congrArg up.map forgetPrism_comp_toNerve))))).trans rfl
  refine (isInvertibleTransformation_iff_edges _).2 fun ⟨v⟩ => ?_
  show SSet.IsEquivalenceEdge_o
    (SSet.Edge.mk' ((g ≫ elementsToTotal q).app _ (upSimplex (forgetEdge v))))
  by_cases hv : IsCubesVertex v
  · refine (hcubes v hv).isEquivalenceEdge_of_degenerate hq.isCoCartesianFibration.1
      (s := ((g ≫ elementsToTotal q) ≫ q).app _ (upSimplex v)) ?_
    rw [hbase]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hbase (op ⦋1⦌))
      (upSimplex (forgetEdge v))).trans ?_
    exact (congrArg (fun x => segalNerve.app (op ⦋1⦌) (ULift.up x)) (toGamma_forgetEdge v)).trans
      (SSet.σ_naturality_apply segalNerve 0 (ULift.up ((toGamma n).toNerve.app _ v)))
  · obtain ⟨X, hX⟩ := exists_eq_familyPoint.{u + 1} ⟨v⟩ hv
    obtain rfl : v = familyVertex X := congrArg ULift.down hX
    have he : forgetEdge (familyVertex X) = (nerve n).σ 0 (familyVertex X) := by
      refine Eq.trans ?_ (SSet.σ_naturality_apply (ofFrOp n) 0 (FrOp.vertex X))
      exact (congrArg (fun x => (forgetPrism n).app (op ⦋1⦌)
        (x, SSet.stdSimplex.objMk₁ (n := 1) 1))
          (SSet.σ_naturality_apply (ofFrOp n) 0 (FrOp.vertex X)).symm).trans
        (congrArg (fun f => f.app (op ⦋1⦌) ((FrOp n).σ 0 (FrOp.vertex X),
          SSet.stdSimplex.objMk₁ (n := 1) 1)) whiskerRight_ofFrOp_forgetPrism)
    rw [he]
    exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
      (SSet.σ_naturality_apply (g ≫ elementsToTotal q) 0 (upSimplex (familyVertex X))).symm
      (SSet.isEquivalenceEdge_σ _)

end FactorizationHomology.CubeCollage

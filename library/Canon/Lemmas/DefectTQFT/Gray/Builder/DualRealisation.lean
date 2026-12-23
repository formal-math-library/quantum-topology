import Canon.Lemmas.DefectTQFT.Gray.Builder.DualLaws
import Canon.Lemmas.DefectTQFT.Gray.Builder.Realisation
import Canon.Lemmas.DefectTQFT.Gray.BuilderDualsCategory
import Canon.Lemmas.FurtherTheory.Gray.RealisationLinear
import Canon.Lemmas.FurtherNotions.GrayDuals.Comparison
import Canon.Lemmas.FurtherNotions.GrayDuals.Equality

/-!
# Coherent dual operations form a linear Gray category with duals

The Gray category of coherent operations carries duals once the dual operations satisfy
`DefectTQFT.GrayDualOperations.HasDualLaws` and the triangulators are invertible and satisfy the
two coherence equations.

## Main definitions

* `DefectTQFT.GrayDualOperations.HasTriangulatorLaws`: the equations of the triangulators.
* `DefectTQFT.GrayDualOperations.HasTriangulatorLaws.comparison`: the Gray category with duals that
  is built from the operations.

## Main results

* `DefectTQFT.GrayDualOperations.HasTriangulatorLaws.isLinearGrayCategoryWithDuals`: the
  operations form a linear Gray category with duals.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory

namespace DefectTQFT

namespace GrayData

open Pasting

variable (G : GrayData.{w, v, u, u₀})

/-- A straight 2-morphism is an identity. -/
theorem straight_heq {a b : G.Obj} (f : G.Hom a b) : HEq (straight f) (𝟙 f) :=
  (eqToHom_heq_eqToHom (G.obj_id f) (G.id_obj f) _ rfl).trans (heq_of_eq (eqToHom_refl _ _))

/-- The identification of the Z of an identity with the straight 2-morphism is an identity. -/
theorem zorro_id_heq (D : G.FoldData) (a : G.Obj) :
    HEq (eqToHom (D.zorro_id a)) (𝟙 (𝟙 (G.id a))) :=
  (Pasting.eqToHom_heq (G.obj_id _) (G.id_obj _) (D.zorro_id a) rfl
    ((heq_of_eq (D.zorro_id a)).trans (G.straight_heq (G.id a)))).trans
      (heq_of_eq (eqToHom_refl _ _))

end GrayData

namespace GrayDualOperations

open GrayOperations.IsCoherent
open scoped GrayOperations.IsCoherent

variable {k : Type uk} [Field k] {O : GrayDualOperations.{w, v, u, u₀} k False}
  [hO : Fact O.toGrayOperations.IsCoherent] (h : O.HasDualLaws)

/-- The equations of the Z-shaped and straight 2-morphisms and of the triangulators.  The two
coherence equations are stated for every family of isomorphisms equal to the triangulators. -/
structure HasTriangulatorLaws : Prop where
  zorro_eq : ∀ {a b : O.Obj} (f : O.Hom₁ a b), O.zorro f = h.foldData.zorro f
  straight_eq : ∀ {a b : O.Obj} (f : O.Hom₁ a b),
    O.straight f = GrayData.straight (G := grayData O.toGrayOperations) f
  exists_iso : ∀ {a b : O.Obj} (f : O.Hom₁ a b),
    ∃ t : h.foldData.zorro f ≅ GrayData.straight (G := grayData O.toGrayOperations) f,
      HEq t.hom (O.triangulator f)
  triangulator_id : ∀ a : O.Obj,
    HEq (O.triangulator (O.id₁ a)) (O.id₃ (O.id₂ (O.id₁ a)))
  triangulator_comp : ∀ t : (∀ {a b : O.Obj} (f : O.Hom₁ a b),
      h.foldData.zorro f ≅ GrayData.straight (G := grayData O.toGrayOperations) f),
    (∀ {a b : O.Obj} (f : O.Hom₁ a b), HEq (t f).hom (O.triangulator f)) →
      ∀ {a b c : O.Obj} (f : O.Hom₁ a b) (g : O.Hom₁ b c),
        (t (O.comp₁ f g)).hom = h.foldData.compTriangulator t f g
  untwist : ∀ t : (∀ {a b : O.Obj} (f : O.Hom₁ a b),
      h.foldData.zorro f ≅ GrayData.straight (G := grayData O.toGrayOperations) f),
    (∀ {a b : O.Obj} (f : O.Hom₁ a b), HEq (t f).hom (O.triangulator f)) →
      ∀ {a b : O.Obj} (f : O.Hom₁ a b), h.foldData.twistLoop t f = 𝟙 (h.foldData.fold f)

namespace HasTriangulatorLaws

variable {h}

/-- The Gray category with duals that is built from the operations has their cells. -/
noncomputable def comparison (T : HasTriangulatorLaws h) : FurtherNotions.GrayDuals.Comparison O :=
  let t : ∀ {a b : O.Obj} (f : O.Hom₁ a b),
      h.foldData.zorro f ≅ GrayData.straight (G := grayData O.toGrayOperations) f :=
    fun f => (T.exists_iso f).choose
  have ht : ∀ {a b : O.Obj} (f : O.Hom₁ a b), HEq (t f).hom (O.triangulator f) :=
    fun f => (T.exists_iso f).choose_spec
  let G := grayData O.toGrayOperations
  have hid : ∀ a : O.Obj, (t (O.id₁ a)).hom = eqToHom (h.foldData.zorro_id a) := fun a =>
    eq_of_heq ((ht (O.id₁ a)).trans
      ((T.triangulator_id a).trans (G.zorro_id_heq h.foldData a).symm))
  { toRealisation := realisation
    duals := h.foldData.duals t hid (T.triangulator_comp t ht) (T.untwist t ht)
    map_sharp := fun _ => rfl
    map_dagger := fun _ => rfl
    map_ev := fun _ => HEq.rfl
    map_coev := fun _ => HEq.rfl
    map_fold := fun _ => HEq.rfl
    map_zorro := fun f =>
      heq_of_eq ((T.zorro_eq f).trans (h.foldData.grayCategory_zorro f).symm)
    map_straight := fun f => (heq_of_eq (T.straight_eq f)).trans (G.straight_heq f)
    map_triangulator := fun f =>
      (ht f).symm.trans (h.foldData.triangulatorIso_hom_heq t f).symm }

/-- The operations form a linear Gray category with duals. -/
theorem isLinearGrayCategoryWithDuals (T : HasTriangulatorLaws h) :
    O.IsLinearGrayCategoryWithDuals := by
  have hG : T.comparison.G.IsLinear k :=
    FurtherTheory.GrayRealisation.isLinear T.comparison.toRealisation
  let S : Realisation k := { hG with G := T.comparison.G, duals := T.comparison.duals }
  refine ⟨S, ?_⟩
  change ({ O with
    box₂ := S.operations.box₂
    comp₃ := S.operations.comp₃
    hcomp₃ := S.operations.hcomp₃
    box₃ := S.operations.box₃
    tensorator := S.operations.tensorator
    exists_equiv := S.operations.exists_equiv
    zorro := S.operations.zorro
    straight := S.operations.straight
    triangulator := S.operations.triangulator
    zorro_eq := S.operations.zorro_eq
    straight_eq := S.operations.straight_eq
    exists_duals := S.operations.exists_duals } : GrayDualOperations.{w, v, u, u₀} k False) = O
  refine FurtherNotions.GrayDuals.eq_of_cells O ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun X Y => (eq_of_heq (T.comparison.map_box₂ X Y)).symm
  · exact fun φ ψ => (T.comparison.map_comp₃ φ ψ).symm
  · exact fun φ ψ => (eq_of_heq (T.comparison.map_hcomp₃ φ ψ)).symm
  · exact fun φ ψ => (T.comparison.map_box₃ φ ψ).symm
  · exact fun X Y => HEq.trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
      (T.comparison.map_tensorator X Y).symm
  · exact fun f => (eq_of_heq (T.comparison.map_zorro f)).symm
  · exact fun f => eq_of_heq ((FurtherNotions.GrayDuals.straight_heq T.comparison.G f).trans
      (T.comparison.map_straight f).symm)
  · exact fun f => (T.comparison.map_triangulator f).symm

end HasTriangulatorLaws

end GrayDualOperations

end DefectTQFT

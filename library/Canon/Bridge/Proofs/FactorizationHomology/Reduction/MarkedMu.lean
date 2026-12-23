/-
A punctured surface pushed away from the puncture and a marked plane put there.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CoveringClass
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RadialPush
import Canon.FactorizationHomology.MarkedPointModule
import Canon.Lemmas.InfinityCat.OperadicNervePair

/-!
# The punctured surface and the marked plane in the marked surface

The pushed punctured surface and an embedded plane that fixes its origin, nearer to the puncture,
give a morphism of families to the surface marked at the puncture, which covers the mark.

* `FactorizationHomology.Bridge.muHom`: this morphism; `continuous_muHom`.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The pushed punctured surface in the marked surface. -/
def muOuter (d : RadialDepth) : unmarked S' ⟶ ofChart e :=
  ⟨radialPush hr d ≫ j, fun q => iff_of_false
    (fun h => hr.subset ⟨Hom.toContinuousMap (radialPush hr d) q, rfl⟩
      ((forget_map_comp_apply (radialPush hr d) j q).symm.trans (Finset.mem_singleton.1 h)))
    (Finset.notMem_empty _)⟩

/-- An embedded plane fixing its origin, as an embedding of the marked plane. -/
def muInner (e : Surface.plane.{u} false ⟶ S) (g : Surface.plane.{u} false ⟶ Surface.plane false)
    (hg0 : Hom.toContinuousMap g (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0) :
    markedPlane ⟶ ofChart e :=
  (⟨g, fun p => by
    refine Finset.mem_singleton.trans
      (Iff.trans ⟨fun h => Hom.injective g (h.trans hg0.symm), fun h => ?_⟩
        (Finset.mem_singleton (a := ModelDisk.ofPlane.{u} 0) (b := p)).symm)
    exact (congrArg ((Surface.forget false).map g) h).trans hg0⟩ : markedPlane ⟶ markedPlane) ≫
      chartHom e

/-- A pushed point and a point of the plane nearer to the puncture differ. -/
theorem disjoint_muOuter_muInner (d : RadialDepth) {B : ℝ} (hB : ∀ z, z ≠ 0 → d.depth z ≤ B)
    (g : Surface.plane.{u} false ⟶ Surface.plane false) (hg0)
    (hg : ∀ p, ‖ModelDisk.toPlane (Hom.toContinuousMap g p)‖ < Real.exp (-B)) :
    Disjoint (range (MarkedPointSurface.forget.map (muOuter hr d)))
      (range (MarkedPointSurface.forget.map (muInner e g hg0))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨p, hp⟩
  exact (hg p).not_ge (norm_ge_of_radialPush hr d hB (q := q)
    (((forget_map_comp_apply (radialPush hr d) j q).symm.trans hp.symm).trans
      (forget_map_comp_apply g e p)))

/-- The morphism of the pushed surface and the marked plane to the marked surface. -/
def muHom (d : RadialDepth) {B : ℝ} (hB : ∀ z, z ≠ 0 → d.depth z ≤ B)
    (g : Surface.plane.{u} false ⟶ Surface.plane false)
    (hg0 : Hom.toContinuousMap g (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (hg : ∀ p, ‖ModelDisk.toPlane (Hom.toContinuousMap g p)‖ < Real.exp (-B)) :
    (⟨Fam.pair _ _ (unmarked S') markedPlane⟩ : coveringClass.{u}.Wide) ⟶
      ⟨Fam.singleObj _ _ (ofChart e)⟩ :=
  ⟨Fam.Hom.ofPair (muOuter hr d) (muInner e g hg0) (Surface.injective_forget_false_map _)
      (Surface.injective_forget_false_map _) (disjoint_muOuter_muInner hr d hB g hg0 hg),
    fun i q hq => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨(1 : Fin 2), muInner e g hg0, rfl, ModelDisk.ofPlane 0,
        ((forget_map_comp_apply g e (ModelDisk.ofPlane 0)).trans
          (congrArg ((Surface.forget false).map e) hg0)).trans (Finset.mem_singleton.1 hq).symm⟩⟩

theorem continuous_muHom {T : Type*} [TopologicalSpace T] (d : T → RadialDepth)
    (hd : ContinuousOn (fun q : T × ℂ => (d q.1).depth q.2) (univ ×ˢ {0}ᶜ)) {B : T → ℝ}
    (hB : ∀ t z, z ≠ 0 → (d t).depth z ≤ B t)
    (g : T → (Surface.plane.{u} false ⟶ Surface.plane false)) (hgc : Continuous g)
    (hg0 : ∀ t, Hom.toContinuousMap (g t) (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (hg : ∀ t p, ‖ModelDisk.toPlane (Hom.toContinuousMap (g t) p)‖ < Real.exp (-B t)) :
    Continuous fun t => muHom hr (d t) (hB t) (g t) (hg0 t) (hg t) := by
  refine continuous_induced_rng.2 ?_
  refine Fam.Hom.continuous_ofIndexed
    (X := Fam.pair MarkedPointSurface.forget MarkedPointSurface.continuous_comp (unmarked S')
      markedPlane)
    (Y := Fam.singleObj _ _ (ofChart e))
    (fun _ => (0 : Fin 1)) (fun t => Fam.pairComponent (muOuter hr (d t))
      (muInner e (g t) (hg0 t)))
    (fun _ _ => Surface.injective_forget_false_map _) (fun t i i' hii' x x' => ?_) fun i => ?_
  · obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt hii'
    exact Fam.sigma_mk_ne fun h => Set.disjoint_left.1
      (disjoint_muOuter_muInner hr (d t) (hB t) (g t) (hg0 t) (hg t)) ⟨x, rfl⟩ ⟨x', h.symm⟩
  fin_cases i
  · exact ((Surface.continuous_comp false _ _ _).comp
      ((continuous_radialPush hr d hd).prodMk continuous_const)).subtype_mk _
  · exact ((Surface.continuous_comp false _ _ _).comp (hgc.prodMk continuous_const)).subtype_mk _

end FactorizationHomology.Bridge

end

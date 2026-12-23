/-
The loop of the nearer of two discs attached at a puncture, on two planes without marks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.TameLoop
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureTwiceMaps

/-!
# The loop at a puncture on two planes

On two planes without marks attached in turn at a puncture, the loop of the disc of the site is
homotopic to the loop of the nearer plane round the puncture.

* `twicePlanesHom_insBesideHom`: attaching the first plane is attaching it beside the second.
* `nearLoopPlanes`, `nearLoopPlanes_apply`: the loop, given by planes over the loop near the point.
* `nearLoopPlanes_homotopic`: it is the loop of the site.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface Mfld2Op

variable {S T : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ T} {j : S ⟶ T}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The farther plane attached beside the nearer. -/
theorem twicePlanesHom_insBesideHom :
    twicePlanesHom S ≫ insBesideHom hr = planesPairHom ≫ farAttach hr :=
  FamClass.wide_ext (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

theorem twicePlanesHom_insBesideHom_insHom :
    planesPairHom ≫ farAttach hr ≫ insHom hr =
      twicePlanesHom S ≫ insBesideHom hr ≫ insHom hr :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ insHom hr) (twicePlanesHom_insBesideHom hr).symm).trans (Category.assoc _ _ _))

/-- The loop of the nearer plane on two planes without marks. -/
def nearLoopPlanes : Path (twicePlanesHom S ≫ insBesideHom hr ≫ insHom hr)
    (twicePlanesHom S ≫ insBesideHom hr ≫ insHom hr) :=
  pathPrecomp coveringClass.continuous_comp planesPairHom (nearLoopHom hr)
    (twicePlanesHom_insBesideHom_insHom hr) (twicePlanesHom_insBesideHom_insHom hr)

/-- It is given by any planes lying over the loop near the point. -/
theorem nearLoopPlanes_apply (t : unitInterval) {g : PlanesInto S 2}
    (hg : ∀ i, g.1 i ≫ j = (Puncture.loopPlanesAt e t).1 i) :
    nearLoopPlanes hr t = unmarkedFamilies.map g.toHom := by
  obtain ⟨h₀, h₁⟩ := nearLoopHom_component hr t
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact singleInr_congr ((Category.id_comp _).trans
      (Surface.hom_eq_of_comp_eq j (h₀.trans (hg 0).symm)))
  · exact singleInr_congr ((Category.id_comp _).trans
      (Surface.hom_eq_of_comp_eq j (h₁.trans (hg 1).symm)))

/-- Beside the farther attached disc the loop of the site is the loop of the nearer. -/
theorem farAttach_insLoopPath_homotopic :
    ((insLoopPath hr).map (continuous_farAttach_comp hr)).Homotopic (nearLoopHom hr) := by
  rw [insLoopPath, Path.map_trans, Path.map_trans, ← Path.map_symm]
  exact (Path.Homotopic.trans_assoc _ _ _).trans
    (((Path.Homotopic.refl _).hcomp (nearLoopHom_homotopic hr)).trans
      ((Path.Homotopic.trans_assoc _ _ _).symm.trans
        (((Path.Homotopic.symm_trans _).hcomp (Path.Homotopic.refl _)).trans
          (Path.Homotopic.refl_trans _))))

/-- **On two planes attached in turn the loop of the site is the loop of the nearer plane.** -/
theorem nearLoopPlanes_homotopic :
    (pathPrecomp coveringClass.continuous_comp (twicePlanesHom S ≫ insBesideHom hr)
      (insLoopPath hr) (h := twicePlanesHom S ≫ insBesideHom hr ≫ insHom hr)
      (h' := twicePlanesHom S ≫ insBesideHom hr ≫ insHom hr) (Category.assoc _ _ _)
        (Category.assoc _ _ _)).Homotopic (nearLoopPlanes hr) :=
  homotopic_cast ((farAttach_insLoopPath_homotopic hr).map
      ⟨fun f => planesPairHom ≫ f,
        (coveringClass.continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id)⟩)
    (twicePlanesHom_insBesideHom_insHom hr).symm (twicePlanesHom_insBesideHom_insHom hr).symm
    (fun t => (congrArg (· ≫ insLoopPath hr t) (twicePlanesHom_insBesideHom hr)).trans
      (Category.assoc _ _ _))
    fun _ => rfl

end FactorizationHomology.Bridge

end

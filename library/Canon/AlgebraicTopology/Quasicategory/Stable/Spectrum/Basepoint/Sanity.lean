import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.Basepoint
import Canon.Lemmas.SSet.FunctorComplexVertex

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory

noncomputable section

namespace SSet

/-- H6a, COMPILED from H6c and H6a'. -/
theorem basepointHomSubsingleton (hm : BasepointMem.{u}) (e : PointedHomSpaceIso.{u})
    (h : AmbientBasepointSubsingleton.{u} hm) (v : infinityCategoryOfPointedSpaces.{u} _⦋0⦌)
    (n : ℕ) : Subsingleton ((homSpace infinityCategoryOfPointedSpaces.{u} v (basepoint hm)) _⦋n⦌) :=
  ⟨fun a b => by
    have ha := congrArg (fun φ => φ.app _ a) (e v (basepoint hm)).hom_inv_id
    have hb := congrArg (fun φ => φ.app _ b) (e v (basepoint hm)).hom_inv_id
    have hab := congrArg (fun z => (e v (basepoint hm)).inv.app _ z)
      ((h v n).elim ((e v (basepoint hm)).hom.app _ a) ((e v (basepoint hm)).hom.app _ b))
    exact ha.symm.trans (hab.trans hb)⟩

/-- H6b, BUILT from H6c and H6b' (data, no choice). -/
def basepointVertex (hm : BasepointMem.{u}) (e : PointedHomSpaceIso.{u})
    (a : AmbientBasepointVertex.{u} hm) (v : infinityCategoryOfPointedSpaces.{u} _⦋0⦌) :
    (homSpace infinityCategoryOfPointedSpaces.{u} v (basepoint hm)) _⦋0⦌ :=
  (e v (basepoint hm)).inv.app _ (a v)

/-- H6 (terminal half), COMPILED: `id_{Δ⁰}` is final in `S_*`. -/
theorem isHomTerminal_basepoint_of (hm : BasepointMem.{u}) (e : PointedHomSpaceIso.{u})
    (h : AmbientBasepointSubsingleton.{u} hm) (a : AmbientBasepointVertex.{u} hm) :
    IsHomTerminal infinityCategoryOfPointedSpaces.{u} (basepoint hm) := fun v =>
  trivialFibrations_toUnit_of_subsingleton (basepointVertex hm e a v)
    (basepointHomSubsingleton hm e h v)

/-- The joint for the second target, GIVEN H7 (NOT proved): from H5, H6c, H6a', H6b' and H7,
`id_{Δ⁰}` is a zero vertex of `S_*`. -/
theorem isZeroVertex_basepoint_of (hm : BasepointMem.{u}) (e : PointedHomSpaceIso.{u})
    (h : AmbientBasepointSubsingleton.{u} hm) (a : AmbientBasepointVertex.{u} hm)
    (h7 : BasepointInitial.{u} hm) :
    IsZeroVertex infinityCategoryOfPointedSpaces.{u} (basepoint hm) :=
  ⟨h7, isHomTerminal_basepoint_of hm e h a⟩

/-- `S_*` is non-empty, from H5. -/
theorem nonempty_pointedSpaces (hm : BasepointMem.{u}) :
    Nonempty (infinityCategoryOfPointedSpaces.{u} _⦋0⦌) :=
  ⟨basepoint hm⟩

/-- A1 PROVED (H5): the degenerate edge at `Δ⁰` lies in `S_*`. -/
theorem basepointMem : BasepointMem.{u} := by
  intro f
  rw [simplex_zero_hom_eq_id f, op_id, Functor.map_id_apply]
  show IsHomTerminal Spc.{u} _
  rw [← evalAt_app_eq_homOfVertex_app, evalAt_idPt]
  exact isHomTerminal_pt

/-- A2 BUILT (H6c, data, no choice): each mapping space of `S_*` is the ambient one. -/
def pointedHomSpaceIso : PointedHomSpaceIso.{u} := fun v w => homSpaceFullIso v w

/-- A3 PROVED (H6a'). -/
theorem ambientBasepointSubsingleton : AmbientBasepointSubsingleton.{u} basepointMem.{u} :=
  fun v n => ambientSubsingleton v.1 n

/-- H6b' BUILT (data, no choice): the vertex of `Map_{S^{Δ¹}}(f, id_{Δ⁰})` of the square of `f`
and `id_{Δ⁰}`, for every `f` in `S_*`. -/
def ambientBasepointVertex (hm : BasepointMem.{u}) : AmbientBasepointVertex.{u} hm := fun v =>
  yonedaEquiv (X := homSpace ((ihom Δ[1]).obj Spc.{u}) v.1 (basepoint hm).1)
    (pullback.lift (MonoidalClosed.curry (fst _ _ ≫ squareCurry v.1)) (𝟙 _)
      (lift_cond _ _ _ _ _
        ((curry_fst_evAt _ _).trans (congrArg const (squareCurry_zero v.1)))
        ((curry_fst_evAt _ _).trans (congrArg const (squareCurry_one v.1)))))

/-- H6 (the terminal half of `S_*`), with NO hypothesis: `id_{Δ⁰}` is a final vertex of `S_*`. -/
theorem isHomTerminal_basepoint :
    IsHomTerminal infinityCategoryOfPointedSpaces.{u} (basepoint basepointMem.{u}) :=
  isHomTerminal_basepoint_of basepointMem pointedHomSpaceIso ambientBasepointSubsingleton
    (ambientBasepointVertex basepointMem)

/-- The pointedness statement, with `BasepointInitial` (not proved here) as its one
hypothesis. -/
theorem isZeroVertex_basepoint (h7 : BasepointInitial.{u} basepointMem.{u}) :
    IsZeroVertex infinityCategoryOfPointedSpaces.{u} (basepoint basepointMem.{u}) :=
  isZeroVertex_basepoint_of basepointMem pointedHomSpaceIso ambientBasepointSubsingleton
    (ambientBasepointVertex basepointMem) h7

theorem nonempty_infinityCategoryOfPointedSpaces :
    Nonempty (infinityCategoryOfPointedSpaces.{u} _⦋0⦌) :=
  nonempty_pointedSpaces basepointMem

theorem exists_isHomTerminal_infinityCategoryOfSpaces :
    ∃ t, IsHomTerminal infinityCategoryOfSpaces.{u} t :=
  ⟨pt, isHomTerminal_pt⟩

namespace BasepointSanity

/-- Pin: the Kan complex of `pt` is `Δ⁰`. -/
theorem ptK_obj : ptK.{u}.obj = Δ[0] := rfl

/-- Pin: the underlying vertex of the basepoint is the degenerate edge `id_{Δ⁰}`. -/
theorem basepoint_val : (basepoint basepointMem.{u}).1 = idPt.{u} := rfl

/-- Row: the `0`-end (the source) of the basepoint is `Δ⁰`. -/
theorem basepoint_source :
    (evalAt Spc.{u} (stdSimplex.obj₀Equiv.symm 0)).app _ (basepoint basepointMem.{u}).1 =
      pt.{u} :=
  evalAt_idPt _

/-- Row: the forgetful functor `S_* ⟶ S` takes the basepoint to `Δ⁰`. -/
theorem forget_basepoint :
    (pointedObjectCategory.forget Spc.{u}).app _ (basepoint basepointMem.{u}) = pt.{u} :=
  evalAt_idPt (stdSimplex.obj₀Equiv.symm 1)

/-- Orientation falsifier at `w = ∅`: `Δ⁰` is NOT initial in `S` (`Map_S(Δ⁰, ∅)` is empty). A
swapped `homSpace` or a swapped `IsHomTerminal` would make it initial. -/
theorem not_isHomInitial_pt : ¬ IsHomInitial Spc.{u} pt.{u} := fun h =>
  not_trivialFibrations_toUnit_of_isEmpty isEmpty_homSpace_pt_empty (h emptyV)

/-- Orientation falsifier at `w = ∅`: `∅` is NOT final in `S`, so the degenerate edge at `∅` is
not in `S_*`. -/
theorem not_isHomTerminal_emptyV : ¬ IsHomTerminal Spc.{u} emptyV.{u} := fun h =>
  not_trivialFibrations_toUnit_of_isEmpty isEmpty_homSpace_pt_empty (h pt)

/-- H6a' at the basepoint, in degree `1`. -/
theorem ambient_basepoint_one :
    Subsingleton ((homSpace ((ihom Δ[1]).obj Spc.{u}) (basepoint basepointMem.{u}).1
      idPt.{u}) _⦋1⦌) :=
  ambientBasepointSubsingleton (basepoint basepointMem) 1

end BasepointSanity

end SSet


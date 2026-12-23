import Canon.Lemmas.DerivedGeometry.Postnikov.RestrictionComparison
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapOver

/-!
# Components of maps into fibre products by paths

Let `f : X ⟶ V` and `g : U ⟶ V` be maps of left fibrations over `B`, `p : S ⟶ B` a diagram and
`v` a vertex of `S` over `b`. Write `θ` for the map from the maps into `X` to the homotopy fibre
product of the values of `f` at `v` and of the values at `v` of maps into `V`. Where the homotopy
fibres of `θ` are nonempty, every point of the fibre product by paths over `b` extends along any
map into `U` with a compatible value; where the one at the restriction of an extension is
connected, that extension is unique up to homotopy.

## Main results

* `InfinityCat.pathFibreProduct.exists_mapOver_of_value`: existence.
* `InfinityCat.pathFibreProduct.π₀_mk_eq_of_value`: uniqueness.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (leftFibrations overFibreMap)
open HigherCat (hoPullback)

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B S : SSet.{u}} {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V) {p : S ⟶ B} {b : B _⦋0⦌}
  {v : S _⦋0⦌} (hv : p.app _ v = b) (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
  (hV : leftFibrations V.hom)

include hX hU hV in
/-- A point of the fibre product by paths over `b` and a map into `U` with value in the component
of its second projection come from one map into the fibre product by paths. -/
theorem exists_mapOver_of_value
    (h : ∀ w : Δ[0] ⟶ hoPullback (overFibreMap f b) (mapOver.evalTo V.hom hv),
      Nonempty ((hoPullback (HigherCat.hoPullback.lift
        (mapOver.postcomp_evalTo _ f.left (Over.w f) hv).symm) w) _⦋0⦌))
    (x : (pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) b)) _⦋0⦌)
    (a : (mapOver p U.hom) _⦋0⦌)
    (ha : SSet.π₀.mk ((mapOver.evalTo U.hom hv).app _ a) =
      SSet.π₀.mk ((overFibreMap (snd f g) b).app _ x)) :
    ∃ z : (mapOver p (pathFibreProduct f g).hom) _⦋0⦌,
      SSet.π₀.mk ((mapOver.postcomp p (snd f g).left (Over.w _)).app _ z) = SSet.π₀.mk a ∧
        SSet.π₀.mk ((mapOver.evalTo (pathFibreProduct f g).hom hv).app _ z) = SSet.π₀.mk x := by
  have := hX.kanComplex_mapOver p
  have := hU.kanComplex_mapOver p
  have := hV.kanComplex_mapOver p
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hU b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV b
  have := mapOver.fibration_evalTo hU hv
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ ha
  obtain ⟨a', ha', ⟨d⟩⟩ :=
    SSet.exists_edge_over_of_fibration (mapOver.evalTo U.hom hv) a e
  let T := toFibreHoPullback f g b
  let x₀ := T.app _ x
  have hT : (HigherCat.hoPullback.snd _ _).app _ x₀ = (overFibreMap (snd f g) b).app _ x :=
    congrArg (fun m => m.app (op ⦋0⦌) x)
      (HigherCat.hoPullback.mk_snd .. : T ≫ HigherCat.hoPullback.snd _ _ = _)
  let u : Δ[0] ⟶ hoPullback (overFibreMap f b) (mapOver.evalTo V.hom hv) :=
    HigherCat.hoPullback.mk (SSet.const x₀ ≫ HigherCat.hoPullback.fst _ _)
      (SSet.const a' ≫ mapOver.postcomp p g.left (Over.w g))
      (SSet.const x₀ ≫ HigherCat.hoPullback.path _ _)
      (by rw [Category.assoc, Category.assoc, HigherCat.hoPullback.condition₀])
      (by
        rw [Category.assoc, Category.assoc,
          mapOver.postcomp_evalTo _ g.left (Over.w g) hv, ← HigherCat.hoPullback.condition₁,
          ← Category.assoc, ← Category.assoc, SSet.const_comp, SSet.const_comp, ha']
        erw [SSet.const_comp x₀, hT]
        exact (SSet.const_comp _ _).symm)
  obtain ⟨z, hz, hzx⟩ := HigherCat.exists_point_of_restriction
    (mapOver.postcomp_evalTo _ f.left (Over.w f) hv)
    (mapOver.postcomp_evalTo _ g.left (Over.w g) hv) x₀ a'
    (ha'.trans hT.symm)
    u (HigherCat.hoPullback.mk_fst ..) (HigherCat.hoPullback.mk_snd ..)
    (HigherCat.hoPullback.mk_path ..) (h u)
  let F := toMapOverHoPullback f g p
  refine ⟨(inv F).app _ z, ?_, ?_⟩
  · have e := congrArg (fun m => m.app (op ⦋0⦌) z)
      (show inv F ≫ mapOver.postcomp p (snd f g).left (Over.w _) = HigherCat.hoPullback.snd _ _ by
        rw [IsIso.inv_comp_eq, toMapOverHoPullback_snd])
    exact (congrArg SSet.π₀.mk (e.trans hz)).trans (SSet.π₀.sound d).symm
  · have e := congrArg (fun m => m.app (op ⦋0⦌) z)
      (show inv F ≫ mapOver.evalTo (pathFibreProduct f g).hom hv =
          HigherCat.hoPullback.map (mapOver.evalTo X.hom hv) (mapOver.evalTo U.hom hv)
            (mapOver.evalTo V.hom hv) (mapOver.postcomp_evalTo _ f.left (Over.w f) hv)
            (mapOver.postcomp_evalTo _ g.left (Over.w g) hv) ≫ inv T by
        rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
        exact (evalTo_toFibreHoPullback f g p hv).symm)
    have e' := congrArg (SSet.mapπ₀ (inv T)) hzx
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e'
    exact (congrArg SSet.π₀.mk e).trans (e'.trans (congrArg SSet.π₀.mk
      (congrArg (fun m => m.app (op ⦋0⦌) x) (IsIso.hom_inv_id T))))

include hX hU hV in
/-- Two maps into the fibre product by paths with second projections and values in one component
are in one component, when the fibre of `U` over `b` has connected loops and the homotopy fibre
of the comparison at the restriction of the second is connected. -/
theorem π₀_mk_eq_of_value
    (hloops : ∀ w : Δ[0] ⟶ pullback U.hom (SSet.const (X := Δ[0]) b),
      Subsingleton (SSet.π₀ (hoPullback w w)))
    {z z' : (mapOver p (pathFibreProduct f g).hom) _⦋0⦌}
    (h : Subsingleton (SSet.π₀ (hoPullback (HigherCat.hoPullback.lift
        (mapOver.postcomp_evalTo _ f.left (Over.w f) hv).symm)
      ((SSet.const ((toMapOverHoPullback f g p).app _ z') : Δ[0] ⟶ _) ≫
        HigherCat.restrictionPoint (mapOver.postcomp_evalTo _ f.left (Over.w f) hv)))))
    (h₁ : SSet.π₀.mk ((mapOver.postcomp p (snd f g).left (Over.w _)).app _ z) =
      SSet.π₀.mk ((mapOver.postcomp p (snd f g).left (Over.w _)).app _ z'))
    (h₀ : SSet.π₀.mk ((mapOver.evalTo (pathFibreProduct f g).hom hv).app _ z) =
      SSet.π₀.mk ((mapOver.evalTo (pathFibreProduct f g).hom hv).app _ z')) :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  have := hX.kanComplex_mapOver p
  have := hU.kanComplex_mapOver p
  have := hV.kanComplex_mapOver p
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hU b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV b
  have := mapOver.fibration_evalTo hU hv
  let T := toFibreHoPullback f g b
  let F := toMapOverHoPullback f g p
  have hsnd : ∀ t, (HigherCat.hoPullback.snd _ _).app _ (F.app _ t) =
      (mapOver.postcomp p (snd f g).left (Over.w _)).app _ t := fun t =>
    congrArg (fun m => m.app (op ⦋0⦌) t) (toMapOverHoPullback_snd f g p)
  have hev := fun t => congrArg (fun m => m.app (op ⦋0⦌) t) (evalTo_toFibreHoPullback f g p hv)
  have key : SSet.π₀.mk (F.app _ z) = SSet.π₀.mk (F.app _ z') := by
    refine HigherCat.π₀_mk_eq_of_restriction (mapOver.postcomp_evalTo _ f.left (Over.w f) hv)
      (mapOver.postcomp_evalTo _ g.left (Over.w g) hv) ?_ ?_ (hloops _) h
    · exact (congrArg SSet.π₀.mk (hev z)).trans
        ((congrArg (SSet.mapπ₀ T) h₀).trans (congrArg SSet.π₀.mk (hev z').symm))
    · rw [hsnd, hsnd, h₁]
  have e := congrArg (SSet.mapπ₀ (inv F)) key
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  have hF : ∀ t, (inv F).app _ (F.app _ t) = t := fun t =>
    congrArg (fun m => m.app (op ⦋0⦌) t) (IsIso.hom_inv_id F)
  rwa [hF, hF] at e

end InfinityCat.pathFibreProduct

end

/-
The closed-up 3-manifold of a horizontal composite as free sides along the middle cylinder.
-/
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.JoinedSmooth
import Canon.Lemmas.BordismPresentation.Signature.Laws.OuterPieces
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.RimPatch

/-!
# Free sides of a joined closed-up 3-manifold

The rim of a cylinder over a bounding surface is its boundary.  So for collared gluings the two
maps of a joined closed-up 3-manifold are free sides along the middle cylinder
(`BordismPresentation.Signature.IsFreeSides`): the data from which the bounding 4-manifold of a
horizontal composite is glued.

## Main results

* `BordismB.CSig.mem_boundary_cylinder_iff`: the boundary of the cylinder is its rim.
* `BordismB.CSig.IsJoinedClosedUp.isFreeSides`.
-/

open scoped Manifold ContDiff
open Set Function Manifold
open BordismPresentation.Signature (IsFreeSides offInner)

noncomputable section

namespace BordismB.CSig

open ClosedOrientedManifold (empty)

variable {A B C : Obj}

/-- The boundary of the cylinder over the bounding surface of `B` is its rim. -/
theorem mem_boundary_cylinder_iff {q : Icc (0 : ℝ) 1 × B.bounding.carrier} :
    q ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (Icc (0 : ℝ) 1 × B.bounding.carrier) ↔ InRim B q := by
  refine ⟨fun h => ?_, InRim.mem_boundary⟩
  rw [ModelWithCorners.boundary_prod] at h
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · rw [B.bounding.boundary_eq] at h
    rcases h with ⟨p, -, -⟩ | ⟨p, hp, hq⟩
    · exact isEmptyElim p.2
    · exact Or.inr (Or.inr ⟨p.2, (congrArg _ (eq_halfLineMk_zero_prod hp)).symm.trans hq⟩)
  · rw [boundary_Icc] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

variable {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}
  {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
  {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
  {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
  {l₁ : f'.bounding.carrier → h'.bounding.carrier} {l₂ : g'.bounding.carrier → h'.bounding.carrier}
  {x : TwoHom f f'} {y : TwoHom g g'} {Z : TwoBordism h.bordism h'.bordism}
  {V : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
  {iS : h.bounding.carrier → V.carrier}
  {iIn : (TwoBordism.cylinder A.bounding).carrier → V.carrier} {iX : Z.carrier → V.carrier}
  {iOut : (TwoBordism.cylinder C.bounding.reverse).carrier → V.carrier}
  {iT : h'.bounding.carrier → V.carrier}
  {j : x.bordism.carrier → Z.carrier} {j' : y.bordism.carrier → Z.carrier}
  {β : x.closed.carrier → V.carrier} {γ : y.closed.carrier → V.carrier}

/-- The points of `x` off the interior of its outgoing cylinder. -/
theorem offInner_inclOut (x : TwoHom f f') :
    offInner ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      (fun q : (TwoBordism.cylinder B.bounding).carrier => x.inclOut q) = offOut x := by
  ext d
  refine ⟨fun hd q hq => ?_, fun hd ⟨q, hq, he⟩ => ?_⟩
  · by_contra hr
    exact hd ⟨q, fun h => hr (mem_boundary_cylinder_iff.1 h), hq⟩
  · exact hq (mem_boundary_cylinder_iff.2 (hd q he))

/-- The points of `y` off the interior of its incoming cylinder. -/
theorem offInner_inclIn (y : TwoHom g g') :
    offInner ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) y.inclIn = offIn y := by
  ext d
  refine ⟨fun hd q hq => ?_, fun hd ⟨q, hq, he⟩ => ?_⟩
  · by_contra hr
    exact hd ⟨q, fun h => hr (mem_boundary_cylinder_iff.1 h), hq⟩
  · exact hq (mem_boundary_cylinder_iff.2 (hd q he))

/-- **The maps of a joined closed-up 3-manifold are free sides** along the middle cylinder, when
the gluings of the sources and of the targets are collared. -/
theorem IsJoinedClosedUp.isFreeSides (hh : f.IsCollaredGluing g h a₁ a₂ k₁ k₂)
    (hh' : f'.IsCollaredGluing g' h' b₁ b₂ l₁ l₂)
    (hZ : TwoBordism.IsHorizontalGluing x.bordism y.bordism Z a₁ a₂ b₁ b₂ j j')
    (hV : IsClosedUpBordism Z V iS iIn iX iOut iT)
    (hJ : IsJoinedClosedUp x y V iS iIn iX iOut iT k₁ k₂ l₁ l₂ j j' β γ) :
    IsFreeSides (J := (𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.closed.orientation y.closed.orientation
      V.orientation (fun q : (TwoBordism.cylinder B.bounding).carrier => x.inclOut q) y.inclIn
      β γ where
  free_left _ hd := hJ.locally_left hh hh' hZ hV fun ⟨q, hq⟩ => hd ⟨q, hq⟩
  free_right _ he := hJ.locally_right hh hh' hZ hV he
  rim q hq := hJ.rim q (mem_boundary_cylinder_iff.1 hq)
  injOn_left := offInner_inclOut x ▸ hJ.injOn_left
  injOn_right := offInner_inclIn y ▸ hJ.injOn_right
  meet d hd e he hde :=
    let ⟨q, hq, hd', he'⟩ :=
      hJ.meet d (offInner_inclOut x ▸ hd) e (offInner_inclIn y ▸ he) hde
    ⟨q, mem_boundary_cylinder_iff.2 hq, hd', he'⟩
  cover v := (hJ.cover v).imp
    (fun ⟨d, hd, he⟩ => ⟨d, (offInner_inclOut x).symm ▸ hd, he⟩)
    (fun ⟨e, he, hv⟩ => ⟨e, (offInner_inclIn y).symm ▸ he, hv⟩)

end BordismB.CSig

end

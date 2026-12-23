import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.Directions
import Canon.FurtherTheorems.TangleHypothesis.Proofs.IndexPower

/-!
# Edges of exponentials are invertible when their values are

A simplicial object of indices turns the exponential of a diagram `Z` by a diagram `A` into a
simplicial space.  When those of the exponentials by corepresented diagrams are complete Segal
spaces, an edge is invertible as soon as its restrictions to the points of `A` are.

## Main results

* `FurtherTheorems.TangleHypothesis.isInvertibleEdge_diagramExp`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace FurtherTheorems.TangleHypothesis

open Canon CobordismProgram.Powers

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {J : Type} [SmallCategory J] {Z : J ⥤ SSet.{0}} (s : SimplexCategoryᵒᵖ ⥤ J)

/-- The exponential by a diagram along a simplicial object of indices, as a simplicial space. -/
abbrev expAlong (A Z : J ⥤ SSet.{0}) : SimplicialSpace.{0} := s ⋙ diagramExp A Z

/-- The restriction of the exponential along a map of diagrams. -/
abbrev expAlongMap {A' A : J ⥤ SSet.{0}} (x : A' ⟶ A) (Z : J ⥤ SSet.{0}) :
    expAlong s A Z ⟶ expAlong s A' Z :=
  Functor.whiskerLeft s ((MonoidalClosed.pre x).app Z)

/-- The levels of the powers by indices along a simplicial object are the exponentials by
corepresented diagrams along it. -/
def flipIndexPowerIso (p : J) :
    (s ⋙ indexPower Z).flip.obj p ≅ expAlong s (mapSpace.corep p) Z :=
  NatIso.ofComponents (fun a => powerLevel Z p (s.obj a))
    fun f => map_app_comp_powerLevel Z p (s.map f)

/-- An edge in the component of the image of a degenerate one is invertible. -/
theorem isInvertibleEdge_of_mapπ₀_eq {L : SimplicialSpace.{0}} {S₀ S₁ : SSet.{0}} {d : S₀ ⟶ S₁}
    {e₁ : S₁ ⟶ L _⦋1⦌} {e₀ : S₀ ⟶ L _⦋0⦌} (w : d ≫ e₁ = e₀ ≫ L.degeneracy ⦋1⦌)
    {c : SSet.π₀ S₀} {x : S₁ _⦋0⦌} (h : SSet.mapπ₀ d c = SSet.π₀.mk x) :
    L.IsInvertibleEdge (e₁.app (op ⦋0⦌) x) := by
  obtain ⟨z, rfl⟩ := c.mk_surjective
  refine isInvertibleEdge_of_π₀_eq_degeneracy (z := e₀.app (op ⦋0⦌) z) ?_
  have := congrArg (SSet.mapπ₀ e₁) h
  rw [← SSet.mapπ₀_comp_apply, w, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  exact this

/-- **Invertibility is a pointwise property.** An edge of an exponential is invertible as soon as
its restrictions to the points of the exponent are. -/
theorem isInvertibleEdge_diagramExp (hZ : IsInjectivelyFibrant Z)
    (hC : ∀ p, (expAlong s (mapSpace.corep p) Z).IsCompleteSegalSpace) {A : J ⥤ SSet.{0}}
    (f : ((expAlong s A Z) _⦋1⦌) _⦋0⦌)
    (h : ∀ p (x : mapSpace.corep p ⟶ A), (expAlong s (mapSpace.corep p) Z).IsInvertibleEdge
      (((expAlongMap s x Z).app _).app (op ⦋0⦌) f)) :
    (expAlong s A Z).IsInvertibleEdge f := by
  let M := s ⋙ indexPower Z
  have hM : ∀ p, SimplicialSpace.IsCompleteSegalSpace (M.flip.obj p) := fun p =>
    (isCompleteSegalSpace_iff_of_levelwise (F := (flipIndexPowerIso s p).hom)
      (fun a => canon_isWeakEquivalence_of_isIso ((flipIndexPowerIso (Z := Z) s p).hom.app a))
      (fun _ => kanComplex_obj (isInjectivelyFibrant_diagramExp _ hZ) p) (hC p).isKan).2 (hC p)
  obtain ⟨x, hx⟩ := ((isIso_iff_bijective
    ((powerMaps Z A (s.obj (op ⦋1⦌))).hom.app (op ⦋0⦌))).1 inferInstance).2 f
  obtain ⟨u, rfl⟩ := ofHom_surjective x
  subst hx
  obtain ⟨c, hc⟩ := exists_π₀_eq_postcomp_degeneracy M (isInjectivelyFibrant_diagramExp _ hZ)
    (isInjectivelyFibrant_diagramExp _ hZ) hM u fun p t => by
      obtain ⟨x, hx⟩ := ofHom_surjective ((mapSpace.evalCorep p A).inv.app (op ⦋0⦌) t)
      have ht : (x.app p).app (op ⦋0⦌) (𝟙 p) = t :=
        (congrArg ((mapSpace.evalCorep p A).hom.app (op ⦋0⦌)) hx).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (mapSpace.evalCorep p A).inv_hom_id (op ⦋0⦌)) t)
      have key := isInvertibleEdge_map (Y := M.flip.obj p) (flipIndexPowerIso s p).inv (h p x)
      refine (congrArg (SimplicialSpace.IsInvertibleEdge (M.flip.obj p)) ?_).mp key
      have e := (powerLevel_hom_app Z A u x).symm
      rw [ht] at e
      refine (congrArg ((powerLevel Z p _).inv.app (op ⦋0⦌)) e).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (powerLevel Z p (s.obj (op ⦋1⦌))).hom_inv_id (op ⦋0⦌)) _
  exact isInvertibleEdge_of_mapπ₀_eq (L := expAlong s A Z)
    (postcomp_comp_powerMaps Z A (s.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)) hc

/-- The restriction of an edge to a point only depends on the component of the point. -/
theorem isInvertibleEdge_expAlongMap_congr {A : J ⥤ SSet.{0}} (f : ((expAlong s A Z) _⦋1⦌) _⦋0⦌)
    {p : J} {x x' : mapSpace.corep p ⟶ A}
    (e : SSet.π₀.mk ((x.app p).app (op ⦋0⦌) (𝟙 p)) = SSet.π₀.mk ((x'.app p).app (op ⦋0⦌) (𝟙 p)))
    (h : (expAlong s (mapSpace.corep p) Z).IsInvertibleEdge
      (((expAlongMap s x' Z).app _).app (op ⦋0⦌) f)) :
    (expAlong s (mapSpace.corep p) Z).IsInvertibleEdge
      (((expAlongMap s x Z).app _).app (op ⦋0⦌) f) := by
  obtain ⟨y, hy⟩ := ((isIso_iff_bijective
    ((powerMaps Z A (s.obj (op ⦋1⦌))).hom.app (op ⦋0⦌))).1 inferInstance).2 f
  obtain ⟨u, rfl⟩ := ofHom_surjective y
  subst hy
  have key := congrArg (SSet.mapπ₀ (u.app p ≫ (powerLevel Z p _).hom)) e.symm
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at key
  exact isInvertibleEdge_congr (((congrArg SSet.π₀.mk (powerLevel_hom_app Z A u x')).symm.trans
    key).trans (congrArg SSet.π₀.mk (powerLevel_hom_app Z A u x))) h

end FurtherTheorems.TangleHypothesis

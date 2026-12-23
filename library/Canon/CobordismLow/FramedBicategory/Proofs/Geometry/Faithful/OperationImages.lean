import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ConnectedValues
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Separation
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ShadowConnected
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ShadowInstance

/-!
# The images of connected composites

When the operations of a rotating Frobenius structure lie, up to isomorphisms of the circles, over
those of the oriented circle, the product, the disc and the pairs reach above and the counit is
connected. So every connected composite goes to a connected surface with points, which reaches
below if it has a leg.

## Main results

* `CobordismLow.FramedFrobenius.OverCircle.hasConnectedRep_eval`
* `CobordismLow.FramedFrobenius.OverCircle.hasReachingRep_eval`
* `CobordismLow.FramedFrobenius.OverCircle.hasConnectedRep_torus`
-/

universe v u

open Set CategoryTheory MonoidalCategory
open Canon Canon.Bord2 SymmetricMonoidalBicategoryData

noncomputable section

namespace CobordismLow

/-- The monoidal category of closed framed 1-bordisms. -/
private abbrev Closed := ((FramedPoints.empty : FramedPoints) ⟶ FramedPoints.empty)

/-- Isomorphic closed bordisms both have points or neither. -/
theorem FramedBordism.nonempty_of_iso {M N : Closed} (e : M ≅ N)
    (hM : M.toSurface.carrier.Nonempty) : N.toSurface.carrier.Nonempty := by
  by_contra hN
  rw [not_nonempty_iff_eq_empty] at hN
  obtain ⟨S, hS⟩ := FramedTwoCell.exists_rep e.hom
  obtain ⟨b, hb⟩ := S.exists_bottom
  obtain ⟨q, hq⟩ := hM
  exact (S.carrier_eq_empty (FramedTwoCell.reachesAbove_of_isIso e.hom S hS) hN).le
    ((hb (b - 1, q.2) (sub_one_lt b)).1.2 ((M.isHeightInvariant.mem_iff _ q).1 hq))

/-- A glued bordism has points if its first part has. -/
theorem FramedBordism.nonempty_comp_left {M : Closed} (N : Closed)
    (hM : M.toSurface.carrier.Nonempty) : (M.comp N).toSurface.carrier.Nonempty := by
  obtain ⟨q, hq⟩ := hM
  obtain ⟨δ, hδ, -, hafter⟩ := M.exists_collar
  have hle : q.2.1 ≤ M.length - δ := not_lt.1 fun h ↦
    Finset.notMem_empty _ ((hafter q h).1.1 hq)
  exact ⟨q, (FramedSurface.agreeOn_glueTime_of_le (M.exists_agreeOn N) q
    (show q.2.1 ≤ M.length by linarith)).1.2 hq⟩

namespace FramedFrobenius.OverCircle

open FramedModel FramedTwoCell
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

attribute [local instance] orientedCircleMonObj orientedCircleComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {F : FramedFrobenius C} {Φ : C ⥤ Closed} [Φ.Monoidal] {c : ℤ → Closed}
  {e : ∀ q, Φ.obj (F.X q) ≅ c q} (H : F.OverCircle Φ e)
include H

/-- The image of a product reaches above. -/
theorem reachesAbove_mul {p q s : ℤ} (h : p + q = s) : ReachesAbove (Φ.map (F.mul h)) := by
  have := Oriented.connectedSpace_circle_pointCellData (1 : ℤˣ)
  have he : Φ.map (F.mul h) = (δ Φ (F.X p) (F.X q) ≫ ((e p).hom ⊗ₘ (e q).hom)) ≫
      ((((e p).inv ⊗ₘ (e q).inv) ≫ μ Φ (F.X p) (F.X q) ≫ Φ.map (F.mul h) ≫ (e s).hom :
        c p ⊗ c q ⟶ c s)) ≫ (e s).inv := by
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
      id_tensorHom_id, Category.id_comp, Category.comp_id, Functor.Monoidal.δ_μ_assoc]
  rw [he]
  exact (reachesAbove_of_isIso _).comp
    ((reachesAbove_of_underlies_mul (H.mul h)).comp (reachesAbove_of_isIso _))

/-- The image of the disc reaches above. -/
theorem reachesAbove_one : ReachesAbove (Φ.map F.one) := by
  have := Oriented.connectedSpace_circle_pointCellData (1 : ℤˣ)
  have he : Φ.map F.one = η Φ ≫ (ε Φ ≫ Φ.map F.one ≫ (e 0).hom) ≫ (e 0).inv := by simp
  rw [he]
  exact (reachesAbove_of_isIso _).comp
    ((reachesAbove_of_underlies_one H.one).comp (reachesAbove_of_isIso _))

/-- The image of a pair reaches above. -/
theorem reachesAbove_pair {p q : ℤ} (h : p + q = 2) : ReachesAbove (Φ.map (F.pair h)) := by
  have := Oriented.connectedSpace_circle_pointCellData (1 : ℤˣ)
  have he : Φ.map (F.pair h) =
      η Φ ≫ (ε Φ ≫ Φ.map (F.pair h) ≫ δ Φ (F.X p) (F.X q) ≫ ((e p).hom ⊗ₘ (e q).hom)) ≫
        (((e p).inv ⊗ₘ (e q).inv) ≫ μ Φ (F.X p) (F.X q)) := by
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
      id_tensorHom_id, Category.id_comp, Category.comp_id, Functor.Monoidal.η_ε_assoc,
      Functor.Monoidal.δ_μ]
  rw [he]
  exact (reachesAbove_of_isIso _).comp
    ((reachesAbove_of_underlies_one_comul (H.pair h)).comp (reachesAbove_of_isIso _))

/-- The image of the counit is connected. -/
theorem hasConnectedSurface_counit : HasConnectedSurface (Φ.map F.counit) := by
  have := Oriented.connectedSpace_circle_pointCellData (1 : ℤˣ)
  refine HasConnectedSurface.of_conj (e 2) (Functor.Monoidal.εIso Φ).symm
    carrier_tensorUnit ?_
  simpa using hasConnectedSurface_of_underlies_counit H.counit

/-- The image of every circle has points. -/
theorem nonempty_obj (q : ℤ) : (Φ.obj (F.X q)).toSurface.carrier.Nonempty := by
  have := Oriented.connectedSpace_circle_pointCellData (1 : ℤˣ)
  exact FramedBordism.nonempty_of_iso (e q).symm (nonempty_carrier_of_underlies (H.obj q))

/-- The image of a connected composite is connected and has points. -/
theorem hasConnectedRep_eval (ps : List ℤ) (x : HandleMoves.Params (Fin ps.length))
    (hx : 2 * (x.handles.length : ℤ) + ps.sum = 2) :
    HasConnectedRep (Φ.map (F.eval ps x hx) ≫ η Φ) := by
  obtain ⟨S, hS⟩ := exists_rep (Φ.map (F.eval ps x hx))
  obtain ⟨U, hU⟩ := exists_rep (Φ.map (F.eval ps x hx) ≫ η Φ)
  refine ⟨U, hU, ?_, ?_⟩
  · refine hasPoints_mk_iff.1 ?_
    rw [hU]
    exact HasPoints.comp_right ⟨S, hS, nonempty_eval (H.nonempty_obj 2) ps x hx hS⟩ _
  · exact (HasConnectedSurface.eval H.reachesAbove_mul H.reachesAbove_one H.reachesAbove_pair
      H.hasConnectedSurface_counit ps x hx).comp_of_empty (reachesAbove_of_isIso _)
        carrier_tensorUnit U hU

/-- The image of a connected composite with a leg reaches below. -/
theorem hasReachingRep_eval (p : ℤ) (ps : List ℤ)
    (x : HandleMoves.Params (Fin (p :: ps).length))
    (hx : 2 * (x.handles.length : ℤ) + (p :: ps).sum = 2) :
    HasReachingRep (Φ.map (F.eval (p :: ps) x hx) ≫ η Φ) := by
  obtain ⟨S, hS, hc⟩ := H.hasConnectedRep_eval (p :: ps) x hx
  refine ⟨S, hS, S.reachesBelow_of_isPreconnected hc.isPreconnected ?_⟩
  exact FramedBordism.nonempty_of_iso (Functor.Monoidal.μIso Φ (F.X p) (F.legsObj ps))
    (FramedBordism.nonempty_comp_left _ (H.nonempty_obj p))

/-- The image of a torus, read on the unit, is connected. -/
theorem hasConnectedRep_torus (h : ℤ × ℤ) :
    HasConnectedRep (ε Φ ≫ Φ.map (F.torus h) ≫ η Φ) :=
  (H.hasConnectedRep_eval [] _ _).iso_comp (Functor.Monoidal.εIso Φ)

end FramedFrobenius.OverCircle

end CobordismLow

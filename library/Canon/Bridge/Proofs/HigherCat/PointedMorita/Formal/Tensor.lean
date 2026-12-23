import Canon.HigherCat.HoInvertible.Witnesses.EdgeClass
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.HigherCat.LoopingPi
import Canon.HigherCat.HoMonoidal
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.HigherCat.MultiplicativeZigzag
import Canon.Lemmas.HigherCat.HoPullbackPi

/-!
# Homotopy categories of products

Maps `p i : Z ⟶ W i` of Segal spaces that exhibit `Z`, level by level, as a product up to weak
equivalence induce an equivalence of homotopy categories onto the product category.

## Main definitions and results

* `HigherCat.HoPoint.piFunctor`, `HigherCat.HoPoint.isEquivalence_pi'`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

namespace HoPoint

variable {ι : Type} {Z : SimplicialObject SSet.{u}} {W : ι → SimplicialObject SSet.{u}}
  (hZ : IsSegalSpace Z) (hW : ∀ i, IsSegalSpace (W i))

/-- The functor to families given by a family of maps. -/
noncomputable def piFunctor (p : ∀ i, Z ⟶ W i) : HoPoint hZ ⥤ ∀ i, HoPoint (hW i) :=
  Functor.pi' fun i => map (p i)

/-- Maps exhibiting a Segal space as a finite product, level by level, give an equivalence of
homotopy categories. -/
theorem isEquivalence_pi' [Finite ι] (p : ∀ i, Z ⟶ W i)
    (h : ∀ b, IsWeakEquivalence (Pi.lift fun i => (p i).app b)) :
    (piFunctor hZ hW p).IsEquivalence := by
  have hbij : ∀ x y : (Z _⦋0⦌) _⦋0⦌, Function.Bijective fun (c : SSet.π₀ (mapSpace Z x y)) i =>
      SSet.mapπ₀ (mapSpace.map (p i) x y) c := fun x y => by
    have := hZ.1 0
    have := hZ.1 1
    have : ∀ i, SSet.KanComplex (W i _⦋0⦌) := fun i => (hW i).1 0
    have : ∀ i, SSet.KanComplex (W i _⦋1⦌) := fun i => (hW i).1 1
    have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
    have : ∀ i, SSet.KanComplex (W i _⦋0⦌ ⊗ W i _⦋0⦌) := fun i =>
      kanComplex_tensor (W i _⦋0⦌) (W i _⦋0⦌)
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
    refine bijective_π₀_of_pi_lift (fun i => mapSpace.map (p i) x y) ?_
    exact isWeakEquivalence_pi_lift_hoPullback_map _ _ _ _ _ (h (op ⦋1⦌))
      (isWeakEquivalence_pi_lift_of_isTerminal SSet.stdSimplex.isTerminalObj₀
        (fun _ => SSet.stdSimplex.isTerminalObj₀) _)
      (isWeakEquivalence_pi_lift_tensorHom _ _ (h (op ⦋0⦌)) (h (op ⦋0⦌)))
  refine { faithful := ⟨fun {x y} f g hfg => (hbij x.point y.point).1 hfg⟩,
           full := ⟨fun {x y} φ => (hbij x.point y.point).2 φ⟩,
           essSurj := ⟨fun v => ?_⟩ }
  obtain ⟨c, hc⟩ := (bijective_π₀_of_pi_lift (fun i => (p i).app (op ⦋0⦌)) (h _)).2
    fun i => SSet.π₀.mk (v i).point
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨⟨z⟩, ⟨Pi.isoMk fun i =>
    (nonempty_iso_of_π₀_eq ((SSet.mapπ₀_mk _ _).symm.trans (congrFun hc i))).some⟩⟩

end HoPoint

end HigherCat

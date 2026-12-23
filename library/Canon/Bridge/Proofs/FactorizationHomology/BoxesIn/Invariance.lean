/-
Diagrams of values on opens of naturally equivalent maps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.OpensDiagram
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Tracks
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagramPreservation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMaps

/-!
# Diagrams of values of naturally equivalent maps

Naturally equivalent maps over a base into a fibre are equivalent maps to the fibre.  So naturally
equivalent maps out of families of opens have equivalent diagrams of values on opens, which are
then extended from boxes together.

## Main results

* `InfinityCat.areEquivalentMaps_of_comp_fibre`
* `FactorizationHomology.BoxesIn.IsExtendedFromBoxes.of_areEquivalentMaps`
* `FactorizationHomology.BoxesIn.areEquivalentMaps_opensDiagram`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open TopologicalSpace InfinityCat

noncomputable section

namespace InfinityCat

/-- Maps into a fibre that are naturally equivalent over the base in the total space are
equivalent maps to the fibre. -/
theorem areEquivalentMaps_of_comp_fibre {D S K : SSet.{u}} {q : D ⟶ S} {s : S _⦋0⦌}
    [Quasicategory (fibre q s : SSet.{u})] {f g : K ⟶ (fibre q s : SSet.{u})}
    (h : AreNaturallyEquivalentOver q (f ≫ (fibre q s).ι) (g ≫ (fibre q s).ι)) :
    AreEquivalentMaps f g := by
  obtain ⟨-, H, h₀, h₁, hH, hh⟩ := h
  have hf : (f ≫ (fibre q s).ι) ≫ q = const s := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff s _).1 (f.app m x).2
    exact hφ.symm.trans (congrArg (fun φ => S.map (Quiver.Hom.op φ) s)
      (SimplexCategory.isTerminalZero.hom_ext φ _))
  have hc : H ≫ q = const s := by rw [hH, hf, SSet.comp_const]
  let L : K ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}) := Subcomplex.lift H (range_le_fibre q s H hc)
  have hL₀ : ι₀ ≫ L = f := (cancel_mono (fibre q s).ι).1 h₀
  have hL₁ : ι₁ ≫ L = g := (cancel_mono (fibre q s).ι).1 h₁
  refine AreEquivalentMaps.of_homotopy (Homotopy.ofCylinder L hL₀ hL₁) fun y => ?_
  obtain ⟨e, he, hi⟩ := hh y
  have hs : ((f ≫ (fibre q s).ι) ≫ q).app _ y = s := by
    rw [hf]
    exact (congrArg (fun φ => S.map (Quiver.Hom.op φ) s)
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans (S.map_id_apply _ s)
  have hfin : ∀ (s' : S _⦋0⦌) (e' : (fibre q s' : SSet.{u}) _⦋1⦌), s' = s →
      IsInvertibleEdge (Edge.mk' e') → e'.1 = track H y →
      IsEquivalenceEdge_o (Edge.mk' (track L y)) := by
    rintro _ e' rfl hi' he'
    refine (isInvertibleEdge_iff_isEquivalenceEdge _).1 (isInvertibleEdge_of_edge_eq ?_ hi')
    exact Subtype.ext he'
  exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
    (hfin _ e hs hi (he.trans (yonedaEquiv_component_eq_track H y)))

end InfinityCat

namespace FactorizationHomology.BoxesIn

variable {n : ℕ} {L : Set (RnBox n)} {Y : SSet.{u}} [SSet.Quasicategory Y]

/-- A diagram equivalent to one extended from boxes is extended from boxes. -/
theorem IsExtendedFromBoxes.of_areEquivalentMaps
    {G G' : SSet.uliftFunctor.{u, 0}.obj (nerve (Opens (Fin n → ℝ))) ⟶ Y}
    (hG : IsExtendedFromBoxes L G) (h : AreEquivalentMaps G G') : IsExtendedFromBoxes L G' := by
  intro U
  let j := spanFunctor (boxesInside L (U : Set (Fin n → ℝ)))
  let c := Canon.nerveCylinder.{u} _ ≫
    SSet.uliftFunctor.{u, 0}.map (nerveMap (Canon.coneFunctor j fun s => span_le U s))
  have hc : SSet.ι₁ ≫ c = SSet.const (show (SSet.uliftFunctor.{u, 0}.obj
      (nerve (Opens (Fin n → ℝ)))) _⦋0⦌ from ⟨ComposableArrows.mk₀ U⟩) := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨x⟩ => ?_
    exact ULift.ext _ _ (Canon.functor_ext_thin fun _ => rfl)
  exact (IsColimitCylinder.comp_iff_of_equivalent hc h).1 (hG U)

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- Naturally equivalent maps have equivalent diagrams of values on opens. -/
theorem areEquivalentMaps_opensDiagram {A B : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total}
    (hA : A ≫ C.proj = OpenFam.proj _) (hB : B ≫ C.proj = OpenFam.proj _)
    (h : AreNaturallyEquivalentOver C.proj A B) :
    AreEquivalentMaps (opensDiagram A hA) (opensDiagram B hB) := by
  have : InnerFibration (show C.total ⟶ nerve FinPtd.{u} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total :=
    quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u} from C.proj)
  refine areEquivalentMaps_of_comp_fibre ?_
  rw [opensDiagram_ι, opensDiagram_ι]
  exact h.precomp_of_quasicategory (opensToFamilies n)

end FactorizationHomology.BoxesIn

end

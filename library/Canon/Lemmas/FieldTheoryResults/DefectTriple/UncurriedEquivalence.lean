/-
Natural equivalences of families of maps over a base as natural equivalences of maps of two
variables.
-/
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# Families of maps over a fixed map to the base

Naturally equivalent families of maps, all over one map to the base, are naturally equivalent
over the base as maps of two variables (Lurie, *Higher topos theory*, 1.2.7.3, with a base).

## Main results

* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_uncurry`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {A K X V S : SSet.{u}}

/-- Naturally equivalent families over one map to the base are naturally equivalent over the
base. -/
theorem areNaturallyEquivalentOver_uncurry {q : V ⟶ S} [InnerFibration q]
    (m : A ⟶ (ihom X).obj V) (c : ((ihom X).obj S) _⦋0⦌)
    (hm : m ≫ (ihom X).map q = SSet.const c) {f g : K ⟶ A} (h : AreNaturallyEquivalent f g) :
    AreNaturallyEquivalentOver q (MonoidalClosed.uncurry (f ≫ m))
      (MonoidalClosed.uncurry (g ≫ m)) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  let U : X ⊗ (K ⊗ Δ[1]) ⟶ V := MonoidalClosed.uncurry (H ≫ m)
  have e₀ : (ι₀ : X ⊗ K ⟶ _) ≫ (α_ X K Δ[1]).hom = X ◁ ι₀ := by
    ext d x <;> rfl
  have e₁ : (ι₁ : X ⊗ K ⟶ _) ≫ (α_ X K Δ[1]).hom = X ◁ ι₁ := by
    ext d x <;> rfl
  refine areNaturallyEquivalentOver_of_transformation ((α_ X K Δ[1]).hom ≫ U) ?_ ?_ ?_ fun k => ?_
  · rw [← Category.assoc, e₀, ← MonoidalClosed.uncurry_natural_left, ← Category.assoc, h₀]
  · rw [← Category.assoc, e₁, ← MonoidalClosed.uncurry_natural_left, ← Category.assoc, h₁]
  · have hc : ∀ {Z : SSet.{u}} (φ : Z ⟶ A), MonoidalClosed.uncurry (φ ≫ m) ≫ q =
        MonoidalClosed.uncurry (SSet.const c : Z ⟶ (ihom X).obj S) := fun φ => by
      rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, hm, comp_const]
    rw [Category.assoc, hc H, hc f, ← comp_const (fst K Δ[1]) c,
      MonoidalClosed.uncurry_natural_left, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext d x <;> rfl
  · refine isInvertibleEdge_of_edge_eq ?_ ((IsInvertibleEdge.of_prod
      (e := Edge.mk' (X := (X ⊗ (ihom X).obj V : SSet.{u}))
        (X.σ 0 k.1, m.app _ (SSet.yonedaEquiv (lift (SSet.const k.2) (𝟙 Δ[1]) ≫ H))))
      (isInvertibleEdge_of_edge_eq (f := Edge.id k.1) rfl (isInvertibleEdge_id _))
      (isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map m) rfl ((hH k.2).map m))).map ((ihom.ev X).app V))
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv
      (congrArg (lift (SSet.const k) (𝟙 Δ[1]) ≫ (α_ X K Δ[1]).hom ≫ ·)
        (MonoidalClosed.uncurry_eq (H ≫ m)))).symm
    change ((ihom.ev X).app V).app (op ⦋1⦌) (_, _) = ((ihom.ev X).app V).app (op ⦋1⦌) (_, _)
    refine congrArg (((ihom.ev X).app V).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
    · change X.map _ k.1 = X.map _ k.1
      exact congrArg (fun t => X.map (Quiver.Hom.op t) k.1) (Subsingleton.elim _ _)
    · rfl

end FieldTheoryResults.DefectTriple

end

import Canon.Lemmas.CobordismProgram.Models.ConeTerminal

/-!
# Limit cones of the image of a diagram in a localisation

Let `L` be a localisation of the nerve of a category `A` with finite products at a class stable
under them, and `P` a map to that nerve.  If edges `e β : k₀ ⟶ k₁` of its source go to morphisms
that exhibit a product of copies up to the class, their images in the localisation exhibit the
image of `k₀` as a product of copies of the image of `k₁`.

## Main results

* `InfinityCat.ProductLocalization.exists_isLimitOfDiagram_map`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
  CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat.ProductLocalization

variable {A : Type (u + 1)} [Category.{u} A] [HasFiniteProducts A] {W : MorphismProperty A}
  [W.ContainsIdentities] [W.IsStableUnderFiniteProducts] {C : SSet.{u + 1}} [Quasicategory C]
  {L : nerve A ⟶ C}

/-- **Products of an image**: edges that go to a product up to the class give the legs of a limit
cone in the localisation. -/
theorem exists_isLimitOfDiagram_map {N : SSet.{u + 1}} (P : N ⟶ nerve A)
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L) {m : ℕ}
    {k₀ k₁ : N _⦋0⦌} (e : Fin m → Edge k₀ k₁)
    (he : W (Pi.lift fun β => nerve.homEquiv ((e β).map P))) :
    ∃ c : ConeOver (discreteDiagram fun _ : ULift.{u + 1} (Fin m) => (P ≫ L).app (op ⦋0⦌) k₁),
      IsLimitOfDiagram _ c ∧ coneApex c = (P ≫ L).app (op ⦋0⦌) k₀ ∧
        ∀ β : Fin m, edgeOfArrowVertex ((evalAt ((ihom Δ[1]).obj C) (point (ULift.up β))).app _
          (coneLegs c)) = (P ≫ L).app (op ⦋1⦌) (e β).edge := by
  obtain ⟨c, hc, ha, hl⟩ :=
    exists_isLimitOfDiagram_of_mem hL (fun β => nerve.homEquiv ((e β).map P)) he
  have hv : ∀ k, L.app (op ⦋0⦌) (nerveEquiv.symm (nerveEquiv (P.app (op ⦋0⦌) k))) =
      (P ≫ L).app (op ⦋0⦌) k := fun k =>
    congrArg (L.app (op ⦋0⦌)) (nerveEquiv.symm_apply_apply _)
  rw [← hv k₁, ← hv k₀]
  refine ⟨c, hc, ha, fun β => (hl β).trans (congrArg (L.app (op ⦋1⦌)) ?_)⟩
  exact congrArg Edge.edge (nerve.homEquiv.symm_apply_apply ((e β).map P))

end InfinityCat.ProductLocalization

end

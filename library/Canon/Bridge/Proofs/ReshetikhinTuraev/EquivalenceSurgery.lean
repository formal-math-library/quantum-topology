/-
Surgery values of modular categories along braided equivalences.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.EquivalenceValue
import Canon.Bridge.Proofs.ReshetikhinTuraev.Surgery
import Canon.Lemmas.ReshetikhinTuraev.ValueMap

/-!
# Surgery values along equivalences

A braided linear equivalence of modular categories with positive dimensions keeps the values of
surgery presentations.

## Main result

* `Canon.IsReshetikhinTuraevValue.eq_of_equivalence`: the values agree.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped Manifold ContDiff

universe v₁ v₂ u₁ u₂

namespace Canon

variable {U : Type u₁} [Category.{v₁} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
  [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
  [RibbonCategory U] [IsModularCategory ℂ U] [Fintype (SimpleClass U)]
  {Q : Type u₂} [Category.{v₂} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [BraidedCategory Q]
  [RibbonCategory Q] [IsModularCategory ℂ Q] [Fintype (SimpleClass Q)]
  (F : U ⥤ Q) [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ]

include F in
/-- A braided linear equivalence of modular categories with positive dimensions keeps the value
of every connected manifold. -/
theorem IsReshetikhinTuraevValue.eq_of_equivalence (hpU : HasPositiveDimensions U)
    (hpQ : HasPositiveDimensions Q) {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {D x y : ℂ}
    (hx : IsReshetikhinTuraevValue ℂ U D o x) (hy : IsReshetikhinTuraevValue ℂ Q D o y) :
    y = x := by
  rw [← Manifold.Orientation.toOther_ofOther o] at hx hy
  obtain ⟨n, w, hw⟩ := Braid.exists_isClosureSurgery (Manifold.Orientation.ofOther o)
  obtain ⟨σ, hσ⟩ := exists_simpleClassEquiv_of_isEquivalence F
  let e := (Fintype.equivFin (SimpleClass U)).symm
  have := Abelian.hasFiniteBiproducts (C := Q)
  have := Abelian.hasFiniteBiproducts (C := U)
  rw [← ReshetikhinTuraev.ofFamily_eq_of_isClosureSurgery
      (θ := NatIso.ofComponents (F := 𝟭 Q) (G := 𝟭 Q)
      RibbonCategory.twist RibbonCategory.twist_naturality)
      (V := fun i => F.obj (e i).rep) (fun f => rfl) (fun _ => rfl) (e.trans σ)
      (fun i => hσ (e i)) hy.1 hw hy,
    ← ReshetikhinTuraev.ofFamily_eq_of_isClosureSurgery
        (θ := NatIso.ofComponents (F := 𝟭 U) (G := 𝟭 U)
      RibbonCategory.twist RibbonCategory.twist_naturality)
      (V := fun i => (e i).rep) (fun f => rfl) (fun _ => rfl) e (fun _ => ⟨Iso.refl _⟩)
      hx.1 hw hx]
  exact ReshetikhinTuraev.ofFamily_map F
    (fun X => map_twist_of_braided hpU hpQ F X) (fun i => (e i).rep) D w

end Canon

end

import Canon.Lemmas.DerivedGeometry.SimplicialModules.LevelLift

/-!
# Lifts given by a bijection of generators

A map of tuples of semifree modules that sends the tuples of generators over each position
bijectively to the generators there is a coCartesian lift at that level.

## Main results

* `DerivedGeometry.ModuleTuple.isLevelLift_of_generators`.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleTuple

variable {k : Type v} [CommRing k] {A B : CommDGAlgCat.{u} k} {n m : FinPtd.{u}}
  (P : Fin n.card → SemifreeModule A.obj) (Q : Fin m.card → SemifreeModule B.obj)

/-- A map with a bijection of generators with tuples of generators, as values, is a lift. -/
theorem isLevelLift_of_generators
    (ε : (⟨A, n, fun a => (P a).toDGModule⟩ : ModuleTuple.{u} k) ⟶
      ⟨B, m, fun j => (Q j).toDGModule⟩)
    (e : ∀ j, (Q j).basis ≃ Gens P (fibre ε.indexHom j))
    (hval : ∀ j b, (ε.maps j).value (genTuple (e j b)) = (Q j).gen b) :
    IsLevelLift ε := by
  obtain ⟨φ, α, f₀⟩ := ε
  intro Z ψ β h h₁ h₂
  obtain ⟨a, γ, F⟩ := h
  obtain rfl : a = φ ≫ ψ := h₁
  obtain rfl : γ = α ≫ β := h₂
  choose G hG huniq using fun l => existsUnique_comp_eq (ψ := ψ.hom) (M₀ := P) (Y := Q) f₀ e hval
    (isPreimage_fibre α β l) (F l)
  refine ⟨⟨ψ, β, G⟩, ⟨rfl, rfl, Hom.ext rfl rfl fun l x => ?_⟩, ?_⟩
  · have := congrArg (fun K : MultilinearMap _ _ _ _ => K.toFun x) (hG l)
    exact this
  · rintro ⟨ψ', β', G'⟩ ⟨hψ, hβ, hcomp⟩
    obtain rfl : ψ' = ψ := hψ
    obtain rfl : β' = β := hβ
    have : G' = G := funext fun l => huniq l (G' l) (MultilinearMap.ext fun x => by
      have := congrArg (fun K : Hom _ _ => (K.maps l).toFun x) hcomp
      exact this)
    subst this
    rfl

end DerivedGeometry.ModuleTuple

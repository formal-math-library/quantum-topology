/-
The maps of the shells over births and deaths.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Maps
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Unique.Shells

/-!
# The maps of the shells over births and deaths

If all shells over each generator have one map, a shell over a pair birth has the map of the birth,
and a shell over a pair death that of the death.
-/

open scoped DirectSum Manifold

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {k : Type} [Field k] {A : Lasagna.Theory.{0} k 2} {T : Knot.Tube L} {m : Fin n → ℕ} {i : Fin n}
  {j : ℕ}

/-- **Every shell over a pair birth has the map of the birth.** -/
theorem totalMap_eq_birthMap (hU : HasUniqueGeneratorShells A T)
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))}
    {E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T (addPair m i))}
    (hS : IsPairBirth T m i j S) (hE : E.IsShellOver S) :
    A.totalMap E = birthMap A T hS.1 rfl := by
  obtain ⟨p, l, y, h, S₀, E₀, hS₀, hE₀, e⟩ := exists_birth_shell A T (m := m) (i := i) hS.1
  exact (hU.birth _ _ _ S S₀ E E₀ hS hE hS₀ hE₀).trans (e.trans (h.map_eq_birthMap A T rfl))

/-- **Every shell over a pair death has the map of the death.** -/
theorem totalMap_eq_deathMap (hU : HasUniqueGeneratorShells A T)
    {S : Knot.LinkCobordism (alternatingCable T (addPair m i)) (alternatingCable T m)}
    {E : Lasagna.Diagram (fun _ : Unit => framedCable T (addPair m i)) (framedCable T m)}
    (hS : IsPairDeath T m i j S) (hE : E.IsShellOver S) :
    A.totalMap E = deathMap A T hS.1 rfl := by
  obtain ⟨p, l, y, h, S₀, E₀, hS₀, hE₀, e⟩ := exists_death_shell A T (m := m) (i := i) hS.1
  exact (hU.death _ _ _ S S₀ E E₀ hS hE hS₀ hE₀).trans (e.trans (h.map_flip_eq_deathMap A T rfl))

end FoamCat.KirbyColour

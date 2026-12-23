import Canon.Lemmas.Braid.HolonomyClosure

/-!
# The closures of a braid are the links that run around the axis along it

A link that runs around the vertical axis counterclockwise meets the half-planes at the axis in a
loop of configurations, a geometric braid closed up.  The closures of a braid `β` are the links that
are isotopic to one whose geometric braid is `β`.

## Main results

* `Braid.isClosure_iff_exists_isBraided`
-/

open scoped Manifold

namespace Braid

/-- **A link is a closure of the braid `β` exactly when it is isotopic to a link that runs around
the axis counterclockwise and whose strands over one turn form the geometric braid `β`.** -/
theorem isClosure_iff_exists_isBraided {n k : ℕ} {β : BraidGroup (n + 1)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} :
    IsClosure β L ↔
      ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        IsBraided K ∧ IsHolonomyOf (fun c => K c) β ∧ K.IsotopicB L := by
  constructor
  · rintro ⟨w, K, rfl, hK, hKL⟩
    exact ⟨K, hK.isBraided, hK.isHolonomyOf, hKL⟩
  · rintro ⟨K, hK, hβ, hKL⟩
    obtain ⟨w, K', hw, hK', hKK'⟩ := hK.isClosure_of_isHolonomyOf hβ
    exact ⟨w, K', hw, hK', hKK'.trans hKL⟩

end Braid

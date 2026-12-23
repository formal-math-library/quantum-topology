import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum

/-!
# The dominance order through the simple coroots

For a connected reductive group in characteristic zero `l ≤ m` in the dominance order on
cocharacters exactly when `m - l` is a combination of simple coroots with coefficients in the
natural numbers.

## Main results

* `HopfAlgebra.BorelTorus.dominanceLE_iff_simpleCoroots`
-/

namespace HopfAlgebra.BorelTorus

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- For a connected reductive group `l ≤ m` in the dominance order means that `m - l` is a
combination of the coroots of the simple roots with coefficients in the natural numbers. -/
theorem dominanceLE_iff_simpleCoroots (hH : IsReductive k H) (P : BorelTorus k H X)
    {l m : X →+ ℤ} :
    P.DominanceLE l m ↔
      m - l ∈ AddSubmonoid.closure {c | ∃ α ∈ P.simpleRoots, P.IsCoroot α c} := by
  have := hH.1
  obtain ⟨ι, _, D, b, F, -, -, -, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hH
  rw [dominanceLE_iff hev hbrd hpos, ← hbrd.image_support]
  refine iff_of_eq (congrArg (fun S => m - l ∈ AddSubmonoid.closure S) (Set.ext fun c => ?_))
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, isCoroot_coroot hev hbrd i⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, hc⟩
    exact ⟨i, hi, (isCoroot_coroot hev hbrd i).unique P hc⟩

end HopfAlgebra.BorelTorus

/-
The number of spin structures on a closed surface.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Surface.PlanarHomotopy
import Canon.Lemmas.Surface.SpinExistence
import Canon.Lemmas.Surface.SpinTorsorGeneral
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.Surface.TorusType

/-!
# Counting spin structures

A spin structure on a closed surface is a class of the frame bundle that restricts to the generator
on each fibre (Klug, p. 21).  Such classes exist, and they form a torsor under the first cohomology
group of the surface with coefficients mod `2`.  So a closed oriented surface of genus `g` has
`2 ^ (2 * g)` of them.

## Main result

* `Checks.SpinCount.card_spinStructureB`
-/

open scoped Manifold ContDiff

namespace Checks.SpinCount

open Surface

/-- The homomorphisms from the group of a closed surface of genus `g` to a commutative group `A` are
the families of `2 * g` elements of `A`. -/
theorem card_monoidHom (g : ℕ) (A : Type*) [CommGroup A] :
    Nat.card (PresentedGroup {surfaceRelator g} →* A) = Nat.card A ^ (2 * g) := by
  have h (f : Fin g ⊕ Fin g → A) : ∀ r ∈ ({surfaceRelator g} : Set _), FreeGroup.lift f r = 1 := by
    rintro _ rfl
    rw [surfaceRelator, map_list_prod]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    simp
  let e : (PresentedGroup {surfaceRelator g} →* A) ≃ (Fin g ⊕ Fin g → A) :=
    { toFun := fun φ i => φ (PresentedGroup.of i)
      invFun := fun f => PresentedGroup.toGroup (h f)
      left_inv := fun φ => PresentedGroup.ext fun i => PresentedGroup.toGroup.of _
      right_inv := fun f => funext fun i => PresentedGroup.toGroup.of _ }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_sum, Nat.card_fin, two_mul]

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [ConnectedSpace S]

/-- **A closed oriented surface of genus `g` has `2 ^ (2 * g)` spin structures.** -/
theorem card_spinStructureB {g : ℕ} (hS : IsOfType S g 0 0) (o : Manifold.Orientation I S)
    (v₀ : Manifold.PuncturedTangentBundle I S) :
    Nat.card (SpinStructureB I S v₀) = 2 ^ (2 * g) := by
  obtain ⟨j, N, hj, hN, hinj, htr⟩ := hS.exists_immersion_transverse o
  let ξ := Skein.FrameSign.immersionSpin hj hN hinj htr ⟨o⟩ v₀
  have hπ := Manifold.PuncturedTangentBundle.surjective_fundamentalGroup_map_proj (I := I)
    (Module.lt_rank_of_lt_finrank (R := ℝ) (M := E) (n := 1)
      (by rw [Fact.out (p := Module.finrank ℝ E = 2)]; norm_num)) v₀
  have hξ : Function.Bijective ξ.twist :=
    ⟨fun α β h => MonoidHom.ext fun γ => by
      obtain ⟨x, rfl⟩ := hπ γ
      exact mul_left_cancel (DFunLike.congr_fun (congrArg SpinStructureB.toMonoidHom h) x),
      fun ξ' => (ξ.exists_twist_eq ξ').imp fun _ h => h.symm⟩
  obtain ⟨f⟩ := hS.nonempty_homotopyEquiv (isOfType_of_homeomorph_standard (Homeomorph.refl _)) rfl
  obtain ⟨e⟩ := nonempty_fundamentalGroup_standard_mulEquiv g
    (f (Manifold.PuncturedTangentBundle.proj v₀))
  rw [← Nat.card_congr (Equiv.ofBijective _ hξ), Nat.card_congr
    ((FundamentalGroup.mulEquivOfHomotopyEquiv f _).trans e).monoidHomCongrLeftEquiv,
    card_monoidHom, Nat.card_eq_fintype_card, Fintype.card_units_int]

end Checks.SpinCount

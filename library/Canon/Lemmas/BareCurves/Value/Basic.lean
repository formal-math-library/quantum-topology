/-
The value of a function of holomorphic curves.
-/
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.Index
import Canon.Lemmas.BareCurves.TameCurves

/-!
# The value of a function of curves

A function of the holomorphic curves of given classes has a value: the sum over the solutions of a
small regular perturbation, each with its weight.

## Main definitions

* `BareCurves.StaticFamily σ J L`: perturbations without parameters.
* `BareCurves.IsRegularFor closes 𝒜 n Λ`: regular perturbations.
* `BareCurves.IsValue closes 𝒜 n σ J f x`: the value of the function `f` is `x`.

## Main results

* `BareCurves.isFrozenNear_iff`: frozen branches of perturbations without parameters.
* `BareCurves.IsValue.unique`: a function has at most one value.
* `BareCurves.IsValue.add`, `BareCurves.IsValue.map`: the value is linear.
* `BareCurves.IsValue.congr`: the value depends on the clean curves only.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The perturbations of the almost complex structure `J`, without parameters. -/
abbrev StaticFamily (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) (L : Set X) : Type 1 :=
  Family (T := Unit) (fun _ => σ) (fun _ => J) (fun _ => J) L

/-- The branches of a perturbation without parameters are frozen on an open set of maps. -/
theorem isFrozenNear_iff {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {L : Set X}
    {Λ : StaticFamily σ J L} {u : BareMap L} {J' : Fin Λ.number → Unit → EndoField E X} :
    Λ.IsFrozenNear () u J' ↔
      (∀ k, u.IsHolomorphic (Λ.branch () u k) → IsAlmostComplexStructure (J' k ())) ∧
      ∃ O : Set (BareMap L), u ∈ O ∧ (∀ v ∈ O, ∀ P, ∀ᶠ q in nearly σ J v P, q.1 ∈ O) ∧
        ∀ v ∈ O, ∃ π : Equiv.Perm (Fin Λ.number), ∀ k, u.IsHolomorphic (Λ.branch () u k) →
          ∀ p, ∀ x ∈ connectedComponent (v.toFun p), Λ.branch () v (π k) p x = J' k () x := by
  refine and_congr (by simp)
    ⟨fun ⟨O, hu, hO, h⟩ => ⟨{v | ((), v) ∈ O}, hu, fun v hv P => ?_, fun v hv => h _ hv⟩,
      fun ⟨O, hu, hO, h⟩ => ⟨Prod.snd ⁻¹' O, hu, fun q hq P => ?_, fun q hq => h _ hq⟩⟩
  · have h1 := hO _ hv P
    rwa [nhds_discrete, pure_prod, eventually_map] at h1
  · exact tendsto_snd.eventually (hO _ hq P)

variable [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Orientation (𝓡 3) M}
  (closes : C(Circle, OrientedFrameBundle o) → Prop)
  (𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)) (n : ℤ)

/-- The perturbation is **regular**: its solutions with a class in `𝒜` and Euler characteristic at
least `n` are clean and have a weight. -/
def IsRegularFor {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (Λ : StaticFamily σ J (range i)) : Prop :=
  ∀ u ∈ Λ.solutions 𝒜 n (), IsClean E u ∧ ∃ w, HasWeight closes Λ () u w

/-- The element `x` of `V` is **the value** of the function `f` of bare maps, for the form `σ` and
the almost complex structure `J`: the sum of the values of `f` at the solutions with a class in `𝒜`
and Euler characteristic at least `n`, each with its weight, is `x` for all small regular
perturbations, and there are such perturbations as small as wished. -/
def IsValue {V : Type*} [AddCommGroup V] [Module ℚ V] (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : EndoField E X) (f : BareMap (range i) → V) (x : V) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧ IsRegularFor closes 𝒜 n Λ) ∧
    ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall ε → IsRegularFor closes 𝒜 n Λ →
      (∃ (m : ℕ) (u : Fin m → BareMap (range i)), IsListFor (Λ.solutions 𝒜 n ()) u) ∧
        ∀ (m : ℕ) (u : Fin m → BareMap (range i)) (w : Fin m → ℚ),
          IsListFor (Λ.solutions 𝒜 n ()) u → (∀ k, HasWeight closes Λ () (u k) (w k)) →
            ∑ k, w k • f (u k) = x

variable {closes 𝒜 n} {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {V V' : Type*}
  [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V'] {f g : BareMap (range i) → V}
  {x y : V}

/-- A function has at most one value. -/
theorem IsValue.unique (hx : IsValue closes 𝒜 n σ J f x) (hy : IsValue closes 𝒜 n σ J f y) :
    x = y := by
  obtain ⟨ε, ⟨⟨Λ, h1, h2⟩, hx⟩, -, hy⟩ := (hx.and hy).exists
  obtain ⟨⟨m, u, hu⟩, hx⟩ := hx Λ h1 h2
  choose w hw using fun k => (h2 (u k) (hu.1 k)).2
  exact (hx m u w hu hw).symm.trans ((hy Λ h1 h2).2 m u w hu hw)

/-- The value of a sum. -/
theorem IsValue.add (hx : IsValue closes 𝒜 n σ J f x) (hy : IsValue closes 𝒜 n σ J g y) :
    IsValue closes 𝒜 n σ J (f + g) (x + y) :=
  (hx.and hy).mono fun _ h => ⟨h.1.1, fun Λ h1 h2 => ⟨(h.1.2 Λ h1 h2).1, fun m u w hu hw => by
    rw [← (h.1.2 Λ h1 h2).2 m u w hu hw, ← (h.2.2 Λ h1 h2).2 m u w hu hw,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => smul_add _ _ _⟩⟩

/-- The value of the composite with a linear map. -/
theorem IsValue.map (hx : IsValue closes 𝒜 n σ J f x) (T : V →ₗ[ℚ] V') :
    IsValue closes 𝒜 n σ J (fun u => T (f u)) (T x) :=
  hx.mono fun _ h => ⟨h.1, fun Λ h1 h2 => ⟨(h.2 Λ h1 h2).1, fun m u w hu hw => by
    simp [← (h.2 Λ h1 h2).2 m u w hu hw]⟩⟩

/-- The value depends only on the clean curves of the given classes. -/
theorem IsValue.congr (hx : IsValue closes 𝒜 n σ J f x)
    (h : ∀ u : BareMap (range i), IsClean E u → n ≤ eulerCharacteristic u.carrier →
      (∃ A ∈ 𝒜, HasClass (range i) u.toFun A) → f u = g u) : IsValue closes 𝒜 n σ J g x :=
  hx.mono fun _ h' => ⟨h'.1, fun Λ h1 h2 => ⟨(h'.2 Λ h1 h2).1, fun m u w hu hw => by
    rw [← (h'.2 Λ h1 h2).2 m u w hu hw]
    exact Finset.sum_congr rfl fun k _ => by
      rw [h (u k) (h2 _ (hu.1 k)).1 (hu.1 k).2.1 (hu.1 k).2.2]⟩⟩

end BareCurves

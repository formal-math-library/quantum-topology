/-
Shells over births, deaths and a handled cylinder that lie in the cone over the solid tori.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Handle.Existence
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.HandleValue
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Strip.Basic
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Flipped

/-!
# Tubular shells of the generators

The generators of a cabling functor take place in the tubes of the components.  Shells over births
and deaths are therefore tubular shells, and so is one shell over a cylinder with a handle on a
given parallel.  As all shells over such cylinders have one map in an algebra of `gl₂`
Khovanov–Rozansky homology, this one gives the map of the handle in every such algebra.

## Main results

* `FoamCat.KirbyColour.isTubularShell_of_isShellOver`: shells over cobordisms in the solid tori.
* `FoamCat.KirbyColour.isTubularShell_of_isPairBirth`,
  `FoamCat.KirbyColour.isTubularShell_of_isPairDeath`: births and deaths.
* `FoamCat.KirbyColour.exists_tubularHandle`: one tubular shell with the map of the handle.
-/

open scoped Manifold ContDiff
open Set Metric
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m m' : Fin n → ℕ}

/-- The points of a framed cable are those of the cable of space. -/
theorem mem_framedCable_carrier {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    p ∈ (framedCable T m).carrier ↔ ∃ x ∈ (alternatingCable T m).carrier, Knot.stereoInv x = p := by
  constructor
  · rintro ⟨_, ⟨i, t, c, -, rfl⟩, rfl⟩
    exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩

/-- **A shell over a cobordism in the closed solid tori** is tubular. -/
theorem isTubularShell_of_isShellOver
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m')}
    {E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m')}
    (hE : E.IsShellOver S) (hS : ∀ q ∈ S.carrier, ∃ i t w, ‖w‖ ≤ 1 ∧ q.1 = T i (t, w)) :
    E.IsTubularShell T.toSphere := by
  have hn : ∀ (r : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), 0 ≤ r →
      ‖r • (p : EuclideanSpace ℝ (Fin 4))‖ = r := fun r p hr => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr]
  have key : ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ∀ r ∈ Icc (1 / 2 : ℝ) 1,
      r • (p : EuclideanSpace ℝ (Fin 4)) ∈ E.surface.carrier ↔
        ∃ x, (x, 2 * r - 1) ∈ S.carrier ∧ Knot.stereoInv x = p := fun p r hr => by
    rw [hE.2]
    constructor
    · rintro ⟨q, ⟨hq, h0, -⟩, e⟩
      have h0' : (0 : ℝ) ≤ q.2 := h0
      have hr' : (1 + q.2) / 2 = r := by
        have e' := congrArg norm e
        rwa [Lasagna.radialPoint, hn _ _ (by linarith), hn _ _ (by linarith [hr.1])] at e'
      have hr0 : r ≠ 0 := by linarith [hr.1]
      rw [Lasagna.radialPoint, hr'] at e
      exact ⟨q.1, by rwa [show 2 * r - 1 = q.2 by linarith],
        Subtype.ext (smul_right_injective _ hr0 e)⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(x, 2 * r - 1), ⟨hx, ?_, ?_⟩, ?_⟩
      · show (0 : ℝ) ≤ 2 * r - 1
        linarith [hr.1]
      · show 2 * r - 1 ≤ (1 : ℝ)
        linarith [hr.2]
      · rw [Lasagna.radialPoint, show (1 + (2 * r - 1)) / 2 = r by ring]
  obtain ⟨ε, hε, hbot⟩ := S.bottom'
  obtain ⟨ε', hε', htop⟩ := S.top'
  refine ⟨hE.1, ⟨min ε 1 / 4, by positivity, fun p r hr => ?_⟩,
    ⟨min ε' 1 / 4, by positivity, fun p r hr => ?_⟩, fun y hy => ?_⟩
  · have h1 := min_le_left ε 1
    have h2 := min_le_right ε 1
    rw [key p r ⟨hr.1, by linarith [hr.2]⟩, mem_framedCable_carrier]
    exact exists_congr fun x => and_congr_left' ((hbot _ (by linarith [hr.2])).1 x)
  · have h1 := min_le_left ε' 1
    have h2 := min_le_right ε' 1
    rw [key p r ⟨by linarith [hr.1], hr.2⟩, mem_framedCable_carrier]
    exact exists_congr fun x => and_congr_left' ((htop _ (by linarith [hr.1])).1 x)
  · rw [hE.2] at hy
    obtain ⟨q, ⟨hq, h0, -⟩, rfl⟩ := hy
    obtain ⟨i, t, w, hw, e⟩ := hS q hq
    have h0' : (0 : ℝ) ≤ q.2 := h0
    refine ⟨i, t, w, hw, ?_⟩
    rw [Lasagna.radialPoint, hn _ _ (by linarith), e]
    rfl

/-- The points of a birth and of a death lie in the solid tori. -/
private theorem exists_of_mem_parts {i : Fin n} {j : ℕ} {γ : Parallel m → ℝ → ℝ}
    {c : ℝ → ℝ × ℝ} (h : IsBirthPicture m i j γ c) {q : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hq : q ∈ strandPart T γ ∪ arcPart T i c) : ∃ i t w, ‖w‖ ≤ 1 ∧ q.1 = T i (t, w) := by
  have hn : ∀ r ∈ Ioo (0 : ℝ) 1, ‖(r : ℂ)‖ ≤ 1 := fun r hr => by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2.le
  rcases hq with ⟨a, t, e⟩ | ⟨u, t, -, e⟩
  · exact ⟨a.1, t, _, hn _ ((h.1 a).2 _), e⟩
  · exact ⟨i, t, _, hn _ (h.2.2.2.2.2.2.2.1 u).1, e⟩

/-- **Shells over births** are tubular. -/
theorem isTubularShell_of_isPairBirth {i : Fin n} {j : ℕ}
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))}
    {E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T (addPair m i))}
    (hS : IsPairBirth T m i j S) (hE : E.IsShellOver S) : E.IsTubularShell T.toSphere := by
  obtain ⟨-, γ, c, h, hc⟩ := hS
  exact isTubularShell_of_isShellOver hE fun q hq => exists_of_mem_parts h (hc ▸ hq)

/-- **Shells over deaths** are tubular. -/
theorem isTubularShell_of_isPairDeath {i : Fin n} {j : ℕ}
    {S : Knot.LinkCobordism (alternatingCable T (addPair m i)) (alternatingCable T m)}
    {E : Lasagna.Diagram (fun _ : Unit => framedCable T (addPair m i)) (framedCable T m)}
    (hS : IsPairDeath T m i j S) (hE : E.IsShellOver S) : E.IsTubularShell T.toSphere := by
  obtain ⟨-, γ, c, h, hc⟩ := hS
  exact isTubularShell_of_isShellOver hE fun q hq =>
    exists_of_mem_parts h (q := (q.1, 1 - q.2)) (hc.subset hq)

variable (T) in
/-- **One tubular shell has the map of a handle** on a given parallel in every algebra of `gl₂`
Khovanov–Rozansky homology. -/
theorem exists_tubularHandle (m : Fin n → ℕ) (a : Parallel m) :
    ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m),
      E.IsTubularShell T.toSphere ∧
      ∀ {k : Type} [Field k] [CharZero k] (A : Lasagna.Theory.{0} k 2), A.IsKhRTwo →
        ∀ S E₀, IsHandledCylinder T m a S → E₀.IsShellOver S → A.totalMap E = A.totalMap E₀ := by
  obtain ⟨S, E, hS, hE, hT⟩ := exists_isHandledCylinder_shell T m a
  refine ⟨E, isTubularShell_of_isShellOver hE hT, fun A hA S₀ E₀ hS₀ hE₀ => ?_⟩
  obtain ⟨x, -, hx⟩ := exists_isHandleValue hA
  exact (hasUniqueGeneratorShells_of_cap hA hx T).handle m a S S₀ E E₀ hS hE hS₀ hE₀

end FoamCat.KirbyColour

end

/-
The colourings of a circle and the space of the torus.
-/
import Canon.Lemmas.Checks.WRT.TorusSpace
import Canon.WRT.Colouring

/-!
# The colourings of a circle index a basis of the space of the torus

The solid torus retracts to its core, a circle without vertices.  At an odd level `N` the vectors
of the core coloured by the even colours up to `N - 3`, the colourings of the circle, form a basis
of the space of the torus.  So their number is the dimension of the space.

## Main results

* `Checks.TorusSpace.exists_basis_colourings`: the basis indexed by the colourings.
* `Checks.TorusSpace.ncard_colourings`: the number of the colourings.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Checks.TorusSpace

open WRT Export.CliffordTorus

variable {K : Type*} [Field K] {A : Kˣ} (s : HeegaardSplitting Surface.torusOrientation 1)
  {N : ℕ} (hN : Odd N) (h3 : 3 ≤ N) (hA : IsPrimitiveRoot ((A : K) ^ 2) N)
  (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar)
include hN h3 hA hl hb

/-- The even colours `0, 2, …, N - 3` form a basis: the colours `n` and `N - 2 - n` have one
vector, and one of the two is even. -/
theorem exists_basis_even :
    ∃ b : Module.Basis (Fin ((N - 1) / 2)) K (BHMVSpace s K A),
      ∀ i, b i = colour s A ((2 * (i : ℕ) : ℕ) : ℤ) := by
  obtain ⟨b, hb'⟩ := exists_basis s hN h3 hA hl hb
  have hcol := colour_sub_two_sub s hN h3 hA hl hb
  obtain ⟨d, hd⟩ := hN
  let τ : Fin ((N - 1) / 2) → Fin ((N - 1) / 2) := fun i =>
    ⟨if 2 * (i : ℕ) < d then 2 * i else N - 2 - 2 * i, by
      have := i.2
      split_ifs <;> omega⟩
  have hτ : Function.Bijective τ := by
    refine Finite.injective_iff_bijective.1 fun i j hij => Fin.ext ?_
    have h := congrArg Fin.val hij
    have hi := i.2
    have hj := j.2
    simp only [τ] at h
    split_ifs at h <;> omega
  refine ⟨b.reindex (Equiv.ofBijective τ hτ).symm, fun i => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.ofBijective_apply, hb']
  have hi := i.2
  by_cases h : 2 * (i : ℕ) < d
  · simp only [τ, if_pos h]
  · simp only [τ, if_neg h]
    rw [← hcol]
    congr 1
    omega

/-- **The colourings of the circle index a basis** of the space of the torus. -/
theorem exists_basis_colourings (ends : Empty → Fin 3 → Unit) (leg : Empty → Unit)
    (c : Empty → ℕ) :
    ∃ b : Module.Basis (colourings N ends leg c) K (BHMVSpace s K A),
      ∀ σ, b σ = colour s A ((σ : Unit → ℕ) () : ℤ) := by
  obtain ⟨b, hb'⟩ := exists_basis_even s hN h3 hA hl hb
  have hlev : colourLevel N = N := if_pos hN
  let e : Fin ((N - 1) / 2) → colourings N ends leg c := fun i =>
    ⟨fun _ => 2 * i, fun _ => ⟨by
      show 2 * (i : ℕ) + 2 ≤ colourLevel N
      have := i.2
      omega, fun _ => even_two_mul _⟩, fun v => v.elim, fun x => x.elim⟩
  have he : Function.Bijective e := by
    refine ⟨fun i j hij => Fin.ext ?_, fun σ => ?_⟩
    · have h : 2 * (i : ℕ) = 2 * j := congrFun (congrArg Subtype.val hij) ()
      omega
    · obtain ⟨h1, h2⟩ := σ.2.1 ()
      obtain ⟨m, hm⟩ := h2 hN
      obtain ⟨d, hd⟩ := hN
      refine ⟨⟨m, by omega⟩, Subtype.ext (funext fun _ => ?_)⟩
      show 2 * m = σ.1 ()
      omega
  refine ⟨b.reindex (Equiv.ofBijective e he), fun σ => ?_⟩
  obtain ⟨i, rfl⟩ := he.2 σ
  rw [Module.Basis.reindex_apply, ← Equiv.ofBijective_apply e he i, Equiv.symm_apply_apply, hb']
  rfl

/-- The number of the colourings of the circle is the dimension of the space of the torus. -/
theorem ncard_colourings (ends : Empty → Fin 3 → Unit) (leg : Empty → Unit) (c : Empty → ℕ) :
    (colourings N ends leg c).ncard = Module.finrank K (BHMVSpace s K A) := by
  obtain ⟨b, -⟩ := exists_basis_colourings s hN h3 hA hl hb ends leg c
  rw [Module.finrank_eq_nat_card_basis b, Nat.card_coe_set_eq]

end Checks.TorusSpace

end

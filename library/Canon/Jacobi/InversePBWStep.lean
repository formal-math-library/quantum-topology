import Canon.Jacobi.Telescoping
import Canon.Jacobi.TangleSpace
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The inductive step of the inverse of the Poincaré–Birkhoff–Witt map for diagrams

Bar-Natan proves that the space of diagrams on a directed line and the space `B` of Chinese
characters are isomorphic by constructing the inverse of the map `χ` that sends a character to
the sum of the diagrams that place its legs on the line in all orders. The inverse is built by
induction on the number `k` of external vertices: from a linear map `σ_{k-1}` on the
combinations of diagrams with at most `k - 1` external vertices, a map `σ_k` on the combinations
of diagrams with at most `k`. A diagram `D` with exactly `k` external vertices is sent to
`(1/k!) (D^CC + ∑_{π ∈ S_k} σ_{k-1}(Γ_D(U_π)))`, where `D^CC` is `D` without its line, `Γ_D` is
the telescoping map and `U_π` is a word in the transpositions of neighbours that presents `π`.
The map `χ` of this construction is a sum of `k!` diagrams and not their average, and this is
why `D^CC` stands inside the factor `1/k!`.

## Main definitions

* `Jacobi.inversePBWStep k n σ`: the map `σ_{n+1}` made from `σ = σ_n`.
-/

noncomputable section

namespace Jacobi

open TangleDiagram

/-- Every permutation of the places `0, …, n` is the product of the transpositions of
neighbouring places given by the letters of some word. -/
theorem exists_placePerm_eq {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    ∃ U : FreeMonoid (Fin n), placePerm U.toList = π := by
  have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top π
  induction hπ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨FreeMonoid.of i, mul_one _⟩
  | one => exact ⟨1, rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨U, rfl⟩ := hx
    obtain ⟨V, rfl⟩ := hy
    refine ⟨U * V, ?_⟩
    rw [FreeMonoid.toList_mul, placePerm, List.map_append, List.prod_append]
    rfl

/-- A word `U_π` in the transpositions `U_i = (i, i + 1)` of neighbouring places that presents
the permutation `π` of the places: one of the words with product `π`, fixed once and for all. -/
def adjacentWord {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : FreeMonoid (Fin n) :=
  (exists_placePerm_eq π).choose

/-- The value of `σ_{n+1}` on a diagram `D`, given `σ = σ_n`. For `D` with exactly `n + 1` legs
it is `(1/(n + 1)!) (D^CC + ∑_π σ(Γ_D(U_π)))`, the sum being over the permutations `π` of the
`n + 1` places, with `D^CC` the class of `D` as a Chinese character, `Γ_D` the
telescoping sum of presentations and `U_π` the fixed word that presents `π`. For `D` with at
most `n` legs it is `σ(D)`. A diagram with more than `n + 1` legs, which is outside the domain of
`σ_{n+1}`, is given `0`. -/
def inversePBWValue (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (σ : formalLegsLE k n →ₗ[k] OpenSpace k) (D : TangleDiagram Unit) : OpenSpace k :=
  if h : D.numLegs () = n + 1 then
    ((n + 1).factorial : k)⁻¹ • (TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) D +
      ∑ π : Equiv.Perm (Fin (n + 1)), σ
          ⟨telescope k D ((adjacentWord π).toList.map Fin.val), telescope_mem k D h _⟩)
  else if h' : D.numLegs () ≤ n then
    σ ⟨Finsupp.single D 1, Submodule.subset_span ⟨D, h', rfl⟩⟩
  else 0

/-- The map `σ_k : D_k → B` of Bar-Natan's inductive construction of the inverse of the
Poincaré–Birkhoff–Witt map `χ`, for `k = n + 1 ≥ 1`, made from a linear map
`σ_{k-1} : D_{k-1} → B`. Here `D_m` is the space of the formal combinations of the diagrams on a
directed line with at most `m` external vertices, `B` is the space of Chinese characters modulo
AS and IHX, and `χ` sends a Chinese character with `m` external vertices to the sum, not the
average, of the `m!` diagrams that place these vertices on the line: Bar-Natan's values of `χ` on
p.29 have the coefficient `2 = 2!` for two vertices and `16 + 8 = 4!` for four, and his proof of
(Σ1) on p.32 uses `χ(C) = ∑_ρ ρD`. The map
`σ_k` is the linear extension of the following values on the diagrams `D` of `D_k`. If `D` has
exactly `k` external vertices, then `σ_k(D) = (1/k!) (D^CC + ∑_{π ∈ S_k} Λ_D(π))`, where `D^CC`
is the class in `B` of the Chinese character that remains when the line of `D` is deleted, the
sum is over the permutations `π` of the `k` places of the external vertices along the line, and
`Λ_D(π) = σ_{k-1}(Γ_D(U_π))` is the value of `σ_{k-1}` on the sum of presentations whose
diagrams make up the telescoping map `Γ_D` at a word `U_π` in the transpositions
`U_i = (i, i + 1)` that presents `π`. If `D` has fewer than `k`
external vertices, then `σ_k(D) = σ_{k-1}(D)`. The term `D^CC` stands inside the factor `1/k!`
because `χ` is a sum: the `k!` orderings `ρD` of a character `C = D^CC` all have the character
`C`, their terms `Λ` cancel in the sum, and `σ_k(χ(C)) = (1/k!) k! C = C`, which is (Σ1) for
`σ_k`.

In the source `σ_{k-1}` has the properties (Σ1)–(Σ5) of the induction. By (Σ4) it vanishes on
the STU, IHX and AS relations in which no diagram has more than `k - 1` external vertices, and
then `Λ_D(π)` is the same for all words that present `π`.

See more: bar-natan-vassiliev-invariants p.32
See more: bar-natan-vassiliev-invariants p.32
See more: bar-natan-vassiliev-invariants p.29

Convention: k is n + 1, the field has characteristic zero; the map is defined for every linear σ_{k-1}, with one fixed presentation U_π of each π (without (Σ4) its values depend on that choice); a diagram on the line and its Chinese character are the same data, read in the span of all diagrams and in B. -/
def inversePBWStep (k : Type*) [Field k] [CharZero k] (n : ℕ)
    (σ : formalLegsLE k n →ₗ[k] OpenSpace k) :
    formalLegsLE k (n + 1) →ₗ[k] OpenSpace k :=
  (Finsupp.linearCombination k (inversePBWValue k σ)).domRestrict (formalLegsLE k (n + 1))

end Jacobi

end

import Canon.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup

universe u u'

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- The source's filtration `Z_n ⊆ J(U, U')` for `U = ⊕ₖ (V_k)^∞`, `U' = ⊕ₖ (V'_k)^∞`, with
`V a b` the `b`-th copy of the `a`-th type in `U` (likewise `V' a b`): isometries carrying, for
every `k`, each `V a b` with `a, b ≤ k` into the finite sum of the `V' a' b'` with `a' ≤ k` and
`b' < n(k + 1)` (the target type bounded independently of `n`). The wide notion `LinearIsometrySpace.boundedFiltration` contains it for every `n`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remarks VI.2.19.
Catalogue: ht-con-the-space-z-of-bounded-linear-isometries-u-u-and-its-g-homot. -/
def LinearIsometrySpace.boundedFiltrationLMS (V : ℕ → ℕ → Submodule ℝ U)
    (V' : ℕ → ℕ → Submodule ℝ U') (n : ℕ) : Set (LinearIsometrySpace U U') :=
  {f | ∀ k, ∀ a ≤ k, ∀ b ≤ k, ∀ v ∈ V a b,
    f v ∈ ⨆ (a' : Fin (k + 1)) (b' : Fin (n * (k + 1))), V' a' b'}

/-- The source's `Z_n` lies in the wide `Z_n`, for every `n`: a summand `V k i` lies in the
source's block `max k i`, whose target types `≤ max k i` and copies `< n(max k i + 1)` are within
`n(k + i + 1)` (for `n = 0` the source's block sum is `0`).
Catalogue: ht-con-the-space-z-of-bounded-linear-isometries-u-u-and-its-g-homot. -/
theorem LinearIsometrySpace.boundedFiltrationLMS_subset_boundedFiltration
    (V : ℕ → ℕ → Submodule ℝ U) (V' : ℕ → ℕ → Submodule ℝ U') (n : ℕ) :
    boundedFiltrationLMS V V' n ⊆ boundedFiltration V V' n := by
  intro f hf k i v hv
  refine (iSup₂_le fun a' b' => ?_ : (⨆ (a' : Fin _) (b' : Fin _), V' a' b') ≤ _)
    (hf (max k i) k (le_max_left k i) i (le_max_right k i) v hv)
  have ha := a'.2
  have hb := b'.2
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hb
  have h1 : n * (max k i + 1) ≤ n * (k + i + 1) := Nat.mul_le_mul_left n (by omega)
  have h2 : k + i + 1 ≤ n * (k + i + 1) := Nat.le_mul_of_pos_left _ hn
  exact fun w hw => Submodule.mem_iSup_of_mem (⟨a', by omega⟩ : Fin (n * (k + i + 1) + 1))
    (Submodule.mem_iSup_of_mem (⟨b', by omega⟩ : Fin (n * (k + i + 1) + 1)) hw)

end CoordinateFree

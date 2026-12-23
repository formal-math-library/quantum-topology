import Canon.GroupTheory.LowerCentralQuotient

/-!
# The graded pieces of the lower central series

Garoufalidis and Levine number the lower central series of a group from `1`: `G_1 = G` and
`G_{n+1} = [G, G_n]`. The pieces `G_n / G_{n+1}` of their exact sequences are quotients of the
subgroups `G_n`; the library has them as subgroups of `G / G_{n+1}`. The two agree.

* `Checks.LowerCentralPiece.eq_lowerCentralSeries`: the two numberings of the series.
* `Checks.LowerCentralPiece.exists_mulEquiv`: `G_n / G_{n+1}` is the library's piece.
-/

namespace Checks.LowerCentralPiece

variable {G : Type*} [Group G] {Γ : ℕ → Subgroup G}

/-- The series with `G_1 = G` and `G_{n+1} = [G, G_n]` is the lower central series, counted
from `1`. -/
theorem eq_lowerCentralSeries (h₁ : Γ 1 = ⊤)
    (hs : ∀ n, 1 ≤ n → Γ (n + 1) = ⁅(⊤ : Subgroup G), Γ n⁆) (k : ℕ) :
    Γ (k + 1) = (⊤ : Subgroup G).lowerCentralSeries k := by
  induction k with
  | zero => exact h₁
  | succ k ih =>
    rw [hs (k + 1) (Nat.le_add_left 1 k), ih, Subgroup.commutator_comm]
    rfl

/-- For the series with `G_1 = G` and `G_{n+1} = [G, G_n]`, the group `G_{k+1} / G_{k+2}` is the
piece of index `k`: the class of an element of `G_{k+1}` goes to its class in `G / G_{k+2}`. -/
theorem exists_mulEquiv [∀ n, (Γ n).Normal] (h₁ : Γ 1 = ⊤)
    (hs : ∀ n, 1 ≤ n → Γ (n + 1) = ⁅(⊤ : Subgroup G), Γ n⁆) (k : ℕ) :
    ∃ e : Γ (k + 1) ⧸ (Γ (k + 2)).subgroupOf (Γ (k + 1)) ≃* Group.lowerCentralPiece G k,
      ∀ x : Γ (k + 1), (e x : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) =
        QuotientGroup.mk (x : G) := by
  let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 1))
  have hk := eq_lowerCentralSeries h₁ hs k
  let f : Γ (k + 1) →* Group.lowerCentralPiece G k :=
    (π.comp (Γ (k + 1)).subtype).codRestrict _ fun x =>
      Subgroup.mem_map_of_mem π (hk.le x.2)
  have hf : Function.Surjective f := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hk.ge hx⟩, rfl⟩
  have hker : (Γ (k + 2)).subgroupOf (Γ (k + 1)) = f.ker := by
    ext x
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff,
      eq_lowerCentralSeries h₁ hs (k + 1)]
    exact (QuotientGroup.eq_one_iff (x : G)).symm
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf), fun _ => rfl⟩

end Checks.LowerCentralPiece

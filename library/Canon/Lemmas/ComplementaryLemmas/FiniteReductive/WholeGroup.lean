import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.LefschetzNumber

/-!
# Deligne–Lusztig induction from the whole group

For the parabolic subgroup `G` itself, with trivial unipotent radical, the variety is the finite set
`G^F`, and Deligne–Lusztig induction is the identity on class functions.
-/

noncomputable section

namespace ComplementaryLemmas

variable {G : Type*} [Group G] (F : G →* G)

theorem mem_deligneLusztigVariety_bot {x : G} : x ∈ F.deligneLusztigVariety ⊥ ↔ F x = x := by
  rw [MonoidHom.deligneLusztigVariety, Set.mem_ofPred_eq, MonoidHom.langMap, Subgroup.mem_bot,
    inv_mul_eq_one, eq_comm]

/-- The trace of `(g, l)` is the number of `x ∈ G^F` with `g x l = x`. -/
theorem deligneLusztigTrace_bot (g l : G) :
    deligneLusztigTrace F ⊥ g l = Nat.card {x : G // F x = x ∧ g * x * l = x} := by
  refine IsLefschetzNumber.lefschetzNumber_eq ?_
  convert isLefschetzNumber_const _ using 2 with n
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  rw [mem_deligneLusztigVariety_bot]
  refine and_congr_right fun hx ↦ ?_
  rw [Function.iterate_fixed hx]

variable [Finite (F.eqLocus (MonoidHom.id G))] {K : Type*} [Field K] [CharZero K]

/-- An element of `G^F` as a fixed point in the Levi subgroup `G`. -/
def toTopFixed (g : F.eqLocus (MonoidHom.id G)) :
    (⊤ : Subgroup G).subgroupOf (F.eqLocus (MonoidHom.id G)) :=
  ⟨g, Subgroup.mem_subgroupOf.2 (Subgroup.mem_top _)⟩

/-- Deligne–Lusztig induction from `G` to `G` does not change a class function. -/
theorem deligneLusztigInduction_bot_top
    {f : (⊤ : Subgroup G).subgroupOf (F.eqLocus (MonoidHom.id G)) → K}
    (hf : ∀ x h, f (x⁻¹ * h * x) = f h) (g : F.eqLocus (MonoidHom.id G)) :
    deligneLusztigInduction F ⊥ ⊤ K f g = f (toTopFixed F g) := by
  classical
  let _ := Fintype.ofFinite ((⊤ : Subgroup G).subgroupOf (F.eqLocus (MonoidHom.id G)))
  have key (h : (⊤ : Subgroup G).subgroupOf (F.eqLocus (MonoidHom.id G))) :
      (deligneLusztigTrace F ⊥ g ((h⁻¹ : (⊤ : Subgroup G).subgroupOf _) :
        F.eqLocus (MonoidHom.id G)) : K) = ∑ x, if x⁻¹ * toTopFixed F g * x = h then 1 else 0 := by
    rw [deligneLusztigTrace_bot, Finset.sum_boole, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, Int.cast_natCast]
    congr 1
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨toTopFixed F ⟨x.1, x.2.1⟩, ?_⟩
        invFun := fun x ↦ ⟨x.1.1.1, x.1.1.2, ?_⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    · have hx := x.2.2
      refine Subtype.ext (Subtype.ext ?_)
      change x.1⁻¹ * g.1 * x.1 = h.1.1
      rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_inv_eq_iff_eq_mul]
      exact hx
    · have hx : x.1.1.1⁻¹ * g.1 * x.1.1.1 = h.1.1 := congrArg (fun y ↦ y.1.1) x.2
      rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_inv_eq_iff_eq_mul] at hx
      exact hx
  change (Fintype.card _ : K)⁻¹ * ∑ h, _ * f h = _
  simp only [key, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, hf, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) _

end ComplementaryLemmas

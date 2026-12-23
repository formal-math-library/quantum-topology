/-
A Cartan subspace of a basic classical Lie superalgebra.
-/
import Canon.Lemmas.ComparisonTheorems.BasicClassical.CentreZero
import Canon.Lemmas.LieSuper.Kac.CartanExists

/-!
# Cartan subspaces of basic classical Lie superalgebras

A finite-dimensional simple Lie superalgebra over an algebraically closed field of characteristic
zero with a reductive even part and a metrizing form `B` has a Cartan subspace.  When the Killing
form is not zero this is `LieSuperalgebraB.IsMetrized.exists_isCartanSubspace_of_isSimple`.  This
file treats the case that the Killing form is zero.

The even part has no centre (`ComparisonTheorems.BasicClassical.evenCenter_eq_bot`), so an even torus `T`
is its own centraliser in the even part.  It remains to see that no odd vector `x ≠ 0` has weight
zero.  For a root vector `e` of the even part, `u = [e, x]` satisfies `[u, x] = 0`.  For an odd `v`
of the opposite weight the Jacobi identity for `u`, `v`, `x` shows that `[x, v] = 0`, so that
`B (u, v) = B (e, [x, v]) = 0`.  Hence `u = 0`, and `x` commutes with the even part.

## Main results

* `ComparisonTheorems.BasicClassical.IsEvenTorus.isCartanSubspace`: an even torus is a Cartan subspace if
  the even part has no centre.
* `ComparisonTheorems.BasicClassical.exists_isCartanSubspace`: existence of a Cartan subspace.
-/

open LieSuperalgebraB

namespace ComparisonTheorems.BasicClassical

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  [CharZero K] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {T : Submodule K L}

/-- If the even part has no centre, its elements of weight zero for an even torus are those of the
torus. -/
theorem IsEvenTorus.mem_of_mem_weightSpace_zero (hT : IsEvenTorus g T) (hC : evenCenter g = ⊥)
    {a : L} (ha : a ∈ g.part 0) (ha0 : a ∈ g.weightSpace T 0) : a ∈ T := by
  obtain ⟨t, ht, c, hc, rfl⟩ := hT.exists_eq_add a ha ha0
  rw [hC, Submodule.mem_bot] at hc
  rwa [hc, add_zero]

/-- If the even part has no centre, an odd vector of weight zero for an even torus has bracket zero
with itself. -/
theorem IsEvenTorus.bracket_self_eq_zero (hT : IsEvenTorus g T) (hC : evenCenter g = ⊥)
    (h : g.IsMetrized B) {x : L} (hx : x ∈ g.part 1) (hx0 : x ∈ g.weightSpace T 0) :
    g.bracket x x = 0 := by
  by_contra hne
  have h0 := g.bracket_mem_part_zero_of_mem_part_one hx hx
  have h00 : g.bracket x x ∈ g.weightSpace T 0 := by
    simpa using g.bracket_mem_weightSpace hT.le_part_zero hx0 hx0
  obtain ⟨y, hy, hy0, hxy⟩ := hT.exists_form_ne_zero h h0 h00 hne
  rw [neg_zero] at hy0
  rw [hT.form_bracket_coe h (α := 0) (by rwa [neg_zero])
    ⟨y, hT.mem_of_mem_weightSpace_zero hC hy hy0⟩, LinearMap.zero_apply, zero_mul] at hxy
  exact hxy rfl

variable [FiniteDimensional K L]

/-- If the even part has no centre, an odd vector of weight zero for an even torus commutes with
the even vectors of non-zero weight. -/
theorem IsEvenTorus.bracket_eq_zero_of_mem_weightSpace_zero (hT : IsEvenTorus g T)
    (hC : evenCenter g = ⊥) (h : g.IsMetrized B) {x : L} (hx : x ∈ g.part 1)
    (hx0 : x ∈ g.weightSpace T 0) {α : Module.Dual K T} (hα : α ≠ 0) {e : L} (he : e ∈ g.part 0)
    (heα : e ∈ g.weightSpace T α) : g.bracket e x = 0 := by
  by_contra hu
  have he0 : e ≠ 0 := fun h0 => hu (by rw [h0, map_zero, LinearMap.zero_apply])
  have hu1 : g.bracket e x ∈ g.part 1 := by simpa using g.bracket_mem 0 1 e x he hx
  have huα : g.bracket e x ∈ g.weightSpace T α := by
    simpa using g.bracket_mem_weightSpace hT.le_part_zero heα hx0
  have hux : g.bracket x (g.bracket e x) = 0 := by
    have h1 := g.bracket_bracket_of_mem_part_zero he x x
    rw [hT.bracket_self_eq_zero hC h hx hx0, map_zero, bracket_comm_of_mem_part_one g hu1 hx,
      ← two_smul K] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left two_ne_zero
  obtain ⟨v, hv, hvα, huv⟩ := hT.exists_form_ne_zero h hu1 huα hu
  obtain ⟨f, hf, hfα, t, hef, ht⟩ := hT.exists_triple α hα e he heα he0
  have htri := hT.isSl2Triple he heα hf hfα hef ht
  have hf0 : f ≠ 0 := fun h0 => htri.f_ne_zero (Subtype.ext h0)
  obtain ⟨r, hr⟩ := hT.exists_eq_smul (-α) (neg_ne_zero.mpr hα) f hf hfα hf0 (g.bracket v x)
    (g.bracket_mem_part_zero_of_mem_part_one hv hx)
    (by simpa using g.bracket_mem_weightSpace hT.le_part_zero hvα hx0)
  have hvu : g.bracket (g.bracket v (g.bracket e x)) x = 0 := by
    have h1 := hT.mem_of_mem_weightSpace_zero hC (g.bracket_mem_part_zero_of_mem_part_one hv hu1)
      (by simpa using g.bracket_mem_weightSpace hT.le_part_zero hvα huα)
    rw [hx0 ⟨_, h1⟩, LinearMap.zero_apply, zero_smul]
  have hfu : r • g.bracket f (g.bracket e x) = 0 := by
    rw [← LinearMap.smul_apply, ← map_smul, ← hr, g.bracket_bracket_apply_of_mem_part_one hv hx,
      hux, map_zero, zero_add, ← neg_eq_iff_eq_neg.mpr (g.bracket_eq_neg_of_mem_part_zero
        (g.bracket_mem_part_zero_of_mem_part_one hv hu1) x), hvu, neg_zero]
  rcases smul_eq_zero.mp hfu with hr0 | hfu0
  · rw [h.invariant, bracket_comm_of_mem_part_one g hx hv, hr, hr0, zero_smul, map_zero] at huv
    exact huv rfl
  · -- a vector of positive weight is not killed by the lowering element
    have P : htri.symm.HasPrimitiveVectorWith (g.bracket e x) (-2 : K) :=
      { ne_zero := hu
        lie_h := by
          rw [neg_lie, neg_smul]
          change -g.bracket (t : L) (g.bracket e x) = _
          rw [huα t, ht]
        lie_e := hfu0 }
    obtain ⟨n, hn⟩ := P.exists_nat
    have h1 : ((n + 2 : ℕ) : K) = 0 := by
      rw [Nat.cast_add, ← hn, Nat.cast_ofNat, neg_add_cancel]
    exact absurd (Nat.cast_eq_zero.mp h1) (by lia)

/-- If the even part of a simple metrized Lie superalgebra has no centre, no odd vector other than
zero has weight zero for an even torus. -/
theorem IsEvenTorus.eq_zero_of_mem_weightSpace_zero (hT : IsEvenTorus g T)
    (hC : evenCenter g = ⊥) (h : g.IsMetrized B) (hs : g.IsSimple) {x : L} (hx : x ∈ g.part 1)
    (hx0 : x ∈ g.weightSpace T 0) : x = 0 := by
  have h2 : ∀ v : L, g.bracket v x ∈ g.part 0 := by
    intro v
    have hv : v ∈ ⨆ α : Module.Dual K T, g.weightSpace T α := by
      rw [hT.iSup_weightSpace]
      exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun v => g.bracket v x ∈ g.part 0) hv
      (fun α w hw => ?_) (by rw [map_zero]; exact zero_mem _)
      fun y z hy hz => by rw [map_add]; exact add_mem hy hz
    obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ :=
      Submodule.mem_sup.mp (weightSpace_le_inf_part_sup_inf_part hT.le_part_zero α hw)
    have h3 : g.bracket w₀ x = 0 := by
      by_cases hα : α = 0
      · rw [hα] at hw₀
        rw [hx0 ⟨w₀, hT.mem_of_mem_weightSpace_zero hC hw₀.2 hw₀.1⟩, LinearMap.zero_apply,
          zero_smul]
      · exact hT.bracket_eq_zero_of_mem_weightSpace_zero hC h hx hx0 hα hw₀.2 hw₀.1
    rw [map_add, LinearMap.add_apply, h3, zero_add]
    exact g.bracket_mem_part_zero_of_mem_part_one hw₁.2 hx
  refine eq_zero_of_forall_bracket_part_zero_eq_zero h hs hx fun a ha => ?_
  have h5 : g.bracket a x ∈ g.part 0 ⊓ g.part 1 :=
    ⟨h2 a, by simpa using g.bracket_mem 0 1 a x ha hx⟩
  rwa [g.isCompl.inf_eq_bot, Submodule.mem_bot] at h5

/-- If the even part of a simple metrized Lie superalgebra has no centre, an even torus is a Cartan
subspace. -/
theorem IsEvenTorus.isCartanSubspace (hT : IsEvenTorus g T) (hC : evenCenter g = ⊥)
    (h : g.IsMetrized B) (hs : g.IsSimple) : g.IsCartanSubspace T := by
  refine ⟨hT.le_part_zero, hT.bracket_eq_zero, hT.iSup_weightSpace, le_antisymm ?_ ?_⟩
  · intro v hv
    obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ :=
      Submodule.mem_sup.mp (weightSpace_le_inf_part_sup_inf_part hT.le_part_zero 0 hv)
    rw [hT.eq_zero_of_mem_weightSpace_zero hC h hs hv₁.2 hv₁.1, add_zero]
    exact hT.mem_of_mem_weightSpace_zero hC hv₀.2 hv₀.1
  · intro v hv t
    rw [hT.bracket_eq_zero t t.2 v hv, LinearMap.zero_apply, zero_smul]

/-- **Existence of a Cartan subspace**: a finite-dimensional simple Lie superalgebra over an
algebraically closed field of characteristic zero with a reductive even part and a metrizing form
has a Cartan subspace. -/
theorem exists_isCartanSubspace [IsAlgClosed K] [LieAlgebra.HasCentralRadical K (g.part 0)]
    (h : g.IsMetrized B) (hs : g.IsSimple) : ∃ H : Submodule K L, g.IsCartanSubspace H := by
  by_cases hK : ∃ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) ≠ 0
  · obtain ⟨-, -, -, -, hH⟩ := h.exists_isCartanSubspace_of_isSimple hs hK
    exact hH
  · push Not at hK
    obtain ⟨T, hT⟩ := exists_isEvenTorus g
    refine ⟨T, hT.isCartanSubspace ?_ h hs⟩
    by_cases h1 : g.part 1 = ⊥
    · refine eq_bot_iff.mpr fun c hc => eq_zero_of_bracket_eq_zero hs (LinearMap.ext fun x => ?_)
      obtain ⟨a, ha, y, hy, rfl⟩ := LieSuper.exists_add_part g 0 x
      have hy0 : y = 0 := by
        rwa [zero_add, h1, Submodule.mem_bot] at hy
      rw [hy0, add_zero, hc.2 a ha, LinearMap.zero_apply]
    · exact evenCenter_eq_bot h hs h1 hK

end ComparisonTheorems.BasicClassical

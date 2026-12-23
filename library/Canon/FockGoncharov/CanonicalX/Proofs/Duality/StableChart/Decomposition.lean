import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Minimal.Classes
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Minimal.LaneClass

/-!
# Decomposition into compatible points with one leg

For coordinates without negative corners a positive multiple of the shear is a sum of shears of
compatible points, each with one leg in a chart reached by flips on the support. In a chart of
least total width twice the widest edges are, for the shear, the sum of the classes of their legs;
these are compatible with each other and with the rest, which has a smaller total width. So every
graph has stable charts.

## Main results

* `exists_decomposition`: the decomposition.
* `hasStableCharts`: stable charts exist.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph AtomicX

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E}

omit [DecidableEq E] in
/-- The shear is additive over finite sums. -/
theorem shear_sum {ι : Type*} (s : Finset ι) (f : ι → E → ℤ) :
    shear Γ (∑ i ∈ s, f i) = ∑ i ∈ s, shear Γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shear_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, shear_add, ih]

/-- The charts of the `A`-space commute with multiples that are not negative. -/
theorem tropAChart_natCast_smul (n : ℕ) (a : E → ℤ) (w : List E) :
    tropAChart Γ ((n : ℤ) • a) w = (n : ℤ) • tropAChart Γ a w := by
  induction w generalizing Γ a with
  | nil => rfl
  | cons k w ih =>
    have h : tropAFlip Γ k ((n : ℤ) • a) = (n : ℤ) • tropAFlip Γ k a := by
      by_cases hk : Γ.IsLoop k
      · rw [tropAFlip_of_isLoop Γ k hk, tropAFlip_of_isLoop Γ k hk]
      funext e
      by_cases he : e = k
      · subst he
        simp only [Pi.smul_apply, smul_eq_mul, tropAFlip_self Γ e hk, mul_sub,
          mul_max_of_nonneg _ _ (Int.natCast_nonneg n), mul_add]
      · simp only [Pi.smul_apply, tropAFlip_of_ne Γ k _ e he]
    simp only [tropAChart]
    rw [h, ih]

/-- A positive multiple of a point with one leg has one leg. -/
theorem OneLeg.natCast_smul {a : E → ℤ} {u : E × Bool} {M : ℤ} (h : OneLeg Γ a u M) {n : ℕ}
    (hn : 0 < n) : OneLeg Γ ((n : ℤ) • a) u (n * M) := by
  refine ⟨h.not_isLoop, mul_pos (by exact_mod_cast hn) h.pos, fun e => ?_⟩
  rw [shear_smul, Pi.smul_apply, smul_eq_mul, h.shear_eq, mul_sub, mul_ite, mul_ite, mul_zero]

variable [Fintype E]

/-- Compatibility sees only the shears. -/
theorem Compatible.congr_right {a b b' : E → ℤ} (h : Compatible Γ a b)
    (he : shear Γ b' = shear Γ b) : Compatible Γ a b' :=
  .of_leftRightNonneg (by rw [he]; exact h.left) (by rw [he]; exact h.right)

/-- A point compatible with another one: so are their multiples. -/
theorem Compatible.natCast_smul {a b : E → ℤ} (h : Compatible Γ a b) (m n : ℕ) :
    Compatible Γ ((m : ℤ) • a) ((n : ℤ) • b) :=
  ((h.smul_right n).symm.smul_right m).symm

/-- A point compatible with the sum of a compatible family is compatible with each member. -/
theorem Compatible.of_sum {n : ℕ} {a : E → ℤ} {g : Fin n → E → ℤ}
    (hg : ∀ i j, Compatible Γ (g i) (g j)) (h : Compatible Γ a (∑ i, g i)) (i : Fin n) :
    Compatible Γ a (g i) := by
  refine Compatible.of_list_sum (L := List.ofFn g) ?_ (by rwa [List.sum_ofFn]) _ ?_
  · simp only [List.forall_mem_ofFn_iff]
    exact hg
  · exact List.mem_ofFn.2 ⟨i, rfl⟩

/-- The widest edges have the classes of the legs for their shear, and these are compatible with
each other and with the rest. -/
theorem exists_classes {g : E → ℤ} {M : ℤ} (hu : ∀ e, g e ≤ M) (hM0 : 0 < M)
    (hmin : Least Γ g) :
    ∃ (m : ℕ) (c : Fin m → E → ℤ), (2 : ℤ) • shear Γ (widest g M) = ∑ i, shear Γ (c i) ∧
      (∀ i j, Compatible Γ (c i) (c j)) ∧ (∀ i, Compatible Γ (c i) (g - widest g M)) ∧
      ∀ i, ∃ u N, OneLeg Γ (c i) u N := by
  classical
  let S : Finset (E × Bool) := Finset.univ.filter fun y => IsLeg Γ g M y
  have hmem : ∀ y, y ∈ S ↔ IsLeg Γ g M y := fun y => by simp [S]
  choose c hc using fun y : S =>
    hmin.exists_oneLeg hu hM0 ((hmem y).1 y.2).lt ((hmem y).1 y.2).eq ((hmem y).1 y.2).not_isLoop
  refine ⟨S.card, fun i => c (S.equivFin.symm i), ?_, fun i j => ?_, fun i => ?_,
    fun i => ⟨_, _, hc _⟩⟩
  · rw [Equiv.sum_comp S.equivFin.symm fun y => shear Γ (c y)]
    funext e
    rw [Pi.smul_apply, smul_eq_mul, shear_widest hu hM0 hmin, Finset.sum_apply,
      Finset.sum_congr rfl fun y _ => (hc y).shear_at e]
    conv_rhs => rw [Finset.sum_coe_sort S fun y : E × Bool =>
      (if e = (Γ.rot y).1 then (2 : ℤ) else 0) - if e = (Γ.rot (Γ.rot y)).1 then 2 else 0]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : g y.1 < M ∧ g (Γ.rot y).1 = M
    · by_cases hl : Γ.IsLoop (Γ.rot y).1
      · rw [if_neg (fun hy : IsLeg Γ g M y => hy.not_isLoop hl), if_pos h,
          rot_rot_eq_otherEnd_of_isLoop h.1 h.2 hl,
          show (otherEnd (Γ.rot y)).1 = (Γ.rot y).1 from rfl, sub_self, mul_zero]
      · rw [if_pos (⟨h.1, h.2, hl⟩ : IsLeg Γ g M y), if_pos h]
        simp only [eq_comm (a := e), mul_sub, mul_ite, mul_one, mul_zero]
    · rw [if_neg h, if_neg (fun hy : IsLeg Γ g M y => h ⟨hy.lt, hy.eq⟩), mul_zero]
  · exact compatible_of_isLeg hu hM0 hmin ((hmem _).1 (S.equivFin.symm i).2)
      ((hmem _).1 (S.equivFin.symm j).2) (hc _) (hc _)
  · exact compatible_sub_widest hu hM0 hmin ((hmem _).1 (S.equivFin.symm i).2) (hc _)

/-- `g` has, up to a positive multiple, the shear of a sum of compatible points, each with one
leg in a chart reached inside `U`. -/
def IsDecomposable (Γ : TrivalentRibbonGraph E) (U : Set E) (g : E → ℤ) : Prop :=
  ∃ (N n : ℕ) (h : Fin n → E → ℤ), 0 < N ∧ (N : ℤ) • shear Γ g = ∑ i, shear Γ (h i) ∧
    (∀ i j, Compatible Γ (h i) (h j)) ∧
    ∀ i, ∃ (W : List E) (u : E × Bool) (M : ℤ), (∀ e ∈ W, e ∈ U) ∧
      OneLeg (flips Γ W) (tropAChart Γ (h i) W) u M

variable {U : Set E} {g : E → ℤ}

/-- A decomposition in a chart gives one in the first chart. -/
theorem IsDecomposable.of_chart {w : List E} (hw : ∀ e ∈ w, e ∈ U)
    (h : IsDecomposable (flips Γ w) U (tropAChart Γ g w)) : IsDecomposable Γ U g := by
  obtain ⟨N, n, h, hN, hsum, hcomp, hleg⟩ := h
  set Δ := flips Γ w
  have hg : flips Δ (undo w) = Γ := by rw [← flips_append, flips_append_undo]
  have hback : tropAChart Δ (tropAChart Γ g w) (undo w) = g := by
    rw [← tropAChart_append, tropAChart_append_undo]
  refine ⟨N, n, fun i => tropAChart Δ (h i) (undo w), hN, ?_, fun i j => ?_, fun i => ?_⟩
  · have h1 : tropXChart Δ ((N : ℤ) • shear Δ (tropAChart Γ g w)) (undo w) =
        (N : ℤ) • shear Γ g := by
      have := tropXChart_sum (c := fun _ : Unit => (N : ℤ)) (fun _ => Int.natCast_nonneg N)
        (undo w) (g := fun _ => tropAChart Γ g w) fun _ _ => compatible_self Δ _
      simpa [hg, hback] using this
    rw [← h1, hsum]
    have := tropXChart_sum (c := fun _ : Fin n => (1 : ℤ)) (fun _ => zero_le_one) (undo w) hcomp
    simpa [hg] using this
  · exact hg ▸ (hcomp i j).chart (undo w)
  · obtain ⟨W, u, M, hW, hi⟩ := hleg i
    have hΔ : flips Γ (undo (undo w)) = Δ := by
      conv_lhs => rw [← hg]
      rw [← flips_append, flips_append_undo]
    have hi' : tropAChart Γ (tropAChart Δ (h i) (undo w)) (undo (undo w)) = h i := by
      have h1 := tropAChart_append_undo Δ (h i) (undo w)
      rwa [tropAChart_append, hg] at h1
    refine ⟨undo (undo w) ++ W, u, M, fun e he => ?_, ?_⟩
    · rcases List.mem_append.1 he with he | he
      · exact hw e (mem_undo.1 (mem_undo.1 he))
      · exact hW e he
    · rw [flips_append, tropAChart_append, hΔ, hi']
      exact hi

/-- Coordinates without negative corners that are zero outside `U` are decomposable. -/
theorem isDecomposable (hg : HasNonnegCorners Γ g) (hU : ∀ e, g e ≠ 0 → e ∈ U) :
    IsDecomposable Γ U g := by
  induction hn : (∑ e, g e).toNat using Nat.strong_induction_on generalizing Γ g with
  | _ n ih =>
  obtain ⟨w, hw, hmin, hle⟩ := exists_least hg
  refine IsDecomposable.of_chart (fun e he => hU e (hw e he)) ?_
  set Δ := flips Γ w
  set g₁ := tropAChart Γ g w
  have hg1 : HasNonnegCorners Δ g₁ := hasNonnegCorners_tropAChart w hg
  have hU1 : ∀ e, g₁ e ≠ 0 → e ∈ U := fun e he => by
    by_cases hew : e ∈ w
    · exact hU e (hw e hew)
    · exact hU e (by rwa [← tropAChart_apply_of_notMem (Γ := Γ) g w hew])
  by_cases h0 : ∀ e, g₁ e = 0
  · refine ⟨1, 0, Fin.elim0, Nat.one_pos, ?_, fun i => i.elim0, fun i => i.elim0⟩
    rw [show g₁ = 0 from funext h0, shear_zero]
    simp
  rw [not_forall] at h0
  obtain ⟨e₀, he₀⟩ := h0
  obtain ⟨em, -, hem⟩ :=
    Finset.exists_max_image Finset.univ g₁ ⟨e₀, Finset.mem_univ e₀⟩
  set M := g₁ em
  have hu : ∀ e, g₁ e ≤ M := fun e => hem e (Finset.mem_univ e)
  have hM0 : 0 < M := by
    have h1 := hg1.nonneg e₀
    have h2 := hu e₀
    omega
  obtain ⟨m, c, hsum, hcc, hcr, hleg⟩ := exists_classes hu hM0 hmin
  set r := g₁ - widest g₁ M
  have hr : HasNonnegCorners Δ r := hasNonnegCorners_sub_widest hg1 hu hM0
  have hlt : (∑ e, r e).toNat < n := by
    have h1 : ∑ e, r e < ∑ e, g₁ e := by
      refine Finset.sum_lt_sum (fun e _ => ?_) ⟨em, Finset.mem_univ em, ?_⟩
      · simp only [r, Pi.sub_apply, widest]
        split_ifs <;> omega
      · simp only [r, Pi.sub_apply, widest]
        rw [if_pos rfl]
        omega
    have h2 : 0 ≤ ∑ e, r e := Finset.sum_nonneg fun e _ => hr.nonneg e
    omega
  obtain ⟨N, k, h, hN, hN', hhh, hhleg⟩ := ih _ hlt hr (fun e he => hU1 e fun h0 => he (by
    simp only [r, Pi.sub_apply, widest, h0, zero_sub, neg_eq_zero, ite_eq_right_iff,
      one_ne_zero, imp_false]
    exact hM0.ne)) rfl
  -- the classes are compatible with the members of the rest
  have hch : ∀ i j, Compatible Δ (c i) (h j) := fun i =>
    Compatible.of_sum hhh (((hcr i).smul_right N).congr_right
      (by rw [shear_sum, ← hN', shear_smul]))
  refine ⟨2 * N, k + m, Fin.append (fun j => ((2 : ℕ) : ℤ) • h j) (fun i => (N : ℤ) • c i),
    by omega, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, shear_smul, ← Finset.smul_sum, ← hN', ← hsum,
      smul_smul]
    rw [show shear Δ g₁ = shear Δ r + shear Δ (widest g₁ M) by rw [← shear_add, sub_add_cancel],
      smul_add]
    push_cast
    rw [mul_comm (N : ℤ) 2]
  · refine Fin.addCases (fun i => Fin.addCases (fun j => ?_) fun j => ?_)
      (fun i => Fin.addCases (fun j => ?_) fun j => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [(hhh i j).natCast_smul 2 2, (hch j i).symm.natCast_smul 2 N,
      (hch i j).natCast_smul N 2, (hcc i j).natCast_smul N N]
  · refine Fin.addCases (fun j => ?_) fun i => ?_
    · obtain ⟨W, u, M', hW, hleg'⟩ := hhleg j
      refine ⟨W, u, ((2 : ℕ) : ℤ) * M', hW, ?_⟩
      rw [Fin.append_left, tropAChart_natCast_smul]
      exact hleg'.natCast_smul two_pos
    · obtain ⟨u, M', hleg'⟩ := hleg i
      refine ⟨[], u, (N : ℤ) * M', by simp, ?_⟩
      rw [Fin.append_right]
      exact hleg'.natCast_smul hN

/-- **Decomposition into compatible points with one leg.** -/
theorem exists_decomposition (a : E → ℤ) (ha : HasNonnegCorners Γ a) :
    ∃ (N n : ℕ) (g : Fin n → E → ℤ), 0 < N ∧
      (N : ℤ) • shear Γ a = ∑ i, shear Γ (g i) ∧ (∀ i j, Compatible Γ (g i) (g j)) ∧
      ∀ i, ∃ (W : List E) (u : E × Bool) (M : ℤ), (∀ e ∈ W, a e ≠ 0) ∧
        OneLeg (flips Γ W) (tropAChart Γ (g i) W) u M :=
  isDecomposable (U := {e | a e ≠ 0}) ha fun _ he => he

/-- **Stable charts exist.** -/
theorem hasStableCharts (Γ : TrivalentRibbonGraph E) : HasStableCharts Γ :=
  hasStableCharts_of_forall_decomposition fun a ha => exists_decomposition a ha

end ConjectureProofs.FGDuality.StableChart

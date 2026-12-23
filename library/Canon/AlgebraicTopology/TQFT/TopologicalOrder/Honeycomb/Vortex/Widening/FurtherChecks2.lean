import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex.Sanity
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex.Widening.Agreement

noncomputable section

namespace HoneycombLattice

open Complex Matrix HoneycombVortexSanity

variable {L M : ℕ}

/-- In the module `Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex`: the rotation
`X = diag(1, -i)` of the horizontal spins fixes `σ^z`: `X σ^z X† = σ^z`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (38), p. 21.
Catalogue: qt-con-unitary-spin-rotation-transformation-u-mapping-heff-to-the-t. -/
theorem toricRotation_zero_conj_z : toricRotation 0 * P 2 * (toricRotation 0)ᴴ = P 2 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [toricRotation, P, mul_apply, Fin.sum_univ_two]

/-- Conjugating a site Pauli operator by a tensor product of single-spin unitaries `u` acts at its
site alone.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (38), p. 21.
Catalogue: qt-con-unitary-spin-rotation-transformation-u-mapping-heff-to-the-t. -/
theorem tensorOp_conj_pauliAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → Matrix (Fin 2) (Fin 2) ℂ) (hu : ∀ r, u r * (u r)ᴴ = 1) (j : ι) {α β : Fin 3}
    (h : u j * P α * (u j)ᴴ = P β) :
    tensorOp u * pauliAt j α * (tensorOp u)ᴴ = pauliAt j β := by
  rw [pauliAt_eq_tensorOp, pauliAt_eq_tensorOp, tensorOp_conjTranspose, tensorOp_mul,
    tensorOp_mul]
  congr 1
  funext r
  by_cases hr : r = j
  · subst hr
    simp only [Function.update_self, h]
  · simp only [Function.update_of_ne hr, mul_one, hu]

/-- In the module `Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex`: the `z`-link
`(r, 2)` joins the even vertex `(r, 0)` to the odd vertex `(r, 1)` of the cell `r`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §5.1, unnumbered, pp. 19–20.
Catalogue: qt-con-effective-spin-space-from-strongly-coupled-z-link-pairs. -/
theorem linkEnds_zLink (r : EffectiveSpin L M) :
    linkEnds ((r, 2) : Link L M) = s((r, 0), (r, 1)) := by
  simp [linkEnds, evenEnd, oddEnd, linkShift]

/-- In the module `Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex`: `r ↦ (r, 2)` is
a bijection from the effective spins `EffectiveSpin L M` onto the `z`-links of the library.
See more: Kitaev, Anyons in an exactly solved model and beyond, §5.1, unnumbered, pp. 19–20.
Catalogue: qt-con-effective-spin-space-from-strongly-coupled-z-link-pairs. -/
theorem effectiveSpin_zLink_bijective :
    Function.Bijective
      fun r : EffectiveSpin L M => (⟨(r, 2), rfl⟩ : {e : Link L M // e.2 = 2}) := by
  refine ⟨fun r r' h => congrArg Prod.fst (congrArg Subtype.val h), fun ⟨⟨r, α⟩, hα⟩ => ?_⟩
  simp only at hα
  subst hα
  exact ⟨r, rfl⟩

/-- In the module `Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex`: the ends of the
`z`-links are exactly the pairs `{(r, 0), (r, 1)}`, `r : EffectiveSpin L M`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §5.1, unnumbered, pp. 19–20.
Catalogue: qt-con-effective-spin-space-from-strongly-coupled-z-link-pairs. -/
theorem linkEnds_image_zLinks :
    linkEnds '' {e : Link L M | e.2 = 2} =
      Set.range fun r : EffectiveSpin L M => s(((r, 0) : Vertex L M), (r, 1)) := by
  ext x
  constructor
  · rintro ⟨⟨r, α⟩, hα, rfl⟩
    obtain rfl : α = 2 := hα
    exact ⟨r, (linkEnds_zLink r).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨(r, 2), rfl, linkEnds_zLink r⟩

section Embedding

variable [NeZero L] [NeZero M]

/-- In the module `Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex`: the value of
`Υ` for `J_z > 0`: `⟨σ|Υ|m⟩ = 1` exactly when `σ = |mm⟩` (both ends of the `z`-link `r` carry
`m r`), and `0` otherwise.
See more: Kitaev, Anyons in an exactly solved model and beyond, §5.1, unnumbered, pp. 19–20.
Catalogue: qt-con-effective-spin-space-from-strongly-coupled-z-link-pairs. -/
theorem effectiveSpinEmbedding_apply_of_pos {Jz : ℝ} (hJ : 0 < Jz) (σ : Vertex L M → Fin 2)
    (m : EffectiveSpin L M → Fin 2) :
    effectiveSpinEmbedding Jz σ m = if ∀ r, σ (r, 0) = m r ∧ σ (r, 1) = m r then 1 else 0 := by
  simp only [effectiveSpinEmbedding, of_apply]
  congr 1
  simp only [funext_iff, Prod.forall, Fin.forall_fin_two, hJ.le, or_true, if_true]

/-- In the module `Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex`: the value of
`Υ` for `J_z < 0`: `⟨σ|Υ|m⟩ = 1` exactly when `σ = |m m̄⟩`, even end first (the even end of the
`z`-link `r` carries `m r`, the odd end `m r + 1`), and `0` otherwise.
See more: Kitaev, Anyons in an exactly solved model and beyond, §5.1, unnumbered, pp. 19–20.
Catalogue: qt-con-effective-spin-space-from-strongly-coupled-z-link-pairs. -/
theorem effectiveSpinEmbedding_apply_of_neg {Jz : ℝ} (hJ : Jz < 0) (σ : Vertex L M → Fin 2)
    (m : EffectiveSpin L M → Fin 2) :
    effectiveSpinEmbedding Jz σ m =
      if ∀ r, σ (r, 0) = m r ∧ σ (r, 1) = m r + 1 then 1 else 0 := by
  have h1 : ¬ ((1 : Fin 2) = 0 ∨ 0 ≤ Jz) := by
    rintro (h | h)
    · exact absurd h (by decide)
    · linarith
  simp only [effectiveSpinEmbedding, of_apply]
  congr 1
  simp only [funext_iff, Prod.forall, Fin.forall_fin_two, if_neg h1, true_or, if_true]

/-- The sign `1, -1` of a spin state `0, 1` (the eigenvalue of `σ^z`). -/
def zSign (a : Fin 2) : ℝ := if a = 0 then 1 else -1

/-- The energy `-J_z ∑_r s(σ(r, 0)) s(σ(r, 1))` of a configuration under `H₀`. -/
def zEnergy (Jz : ℝ) (σ : Vertex L M → Fin 2) : ℝ :=
  -∑ r : EffectiveSpin L M, Jz * (zSign (σ (r, 0)) * zSign (σ (r, 1)))

/-- `σ^z_j` is diagonal with entries `s(σ j)`. -/
theorem pauliAt_two_eq_diagonal {J : Type*} [Fintype J] [DecidableEq J] (j : J) :
    pauliAt j 2 = diagonal fun σ : J → Fin 2 => ((zSign (σ j) : ℝ) : ℂ) := by
  ext σ τ
  by_cases hστ : σ = τ
  · subst hστ
    simp only [pauliAt, of_apply, diagonal_apply_eq, zSign, implies_true, if_true]
    generalize σ j = a
    fin_cases a <;> simp
  · rw [diagonal_apply_ne _ hστ]
    simp only [pauliAt, of_apply]
    split_ifs with h
    · have hj : σ j ≠ τ j := fun hj =>
        hστ (funext fun k => by
          by_cases hk : k = j
          · subst hk; exact hj
          · exact h k hk)
      generalize σ j = a at hj
      generalize τ j = b at hj
      fin_cases a <;> fin_cases b <;> simp_all
    · rfl

/-- The configuration `Υ|m⟩`: `|mm⟩` for `J_z ≥ 0`, `|m m̄⟩` (even end first) for `J_z < 0`. -/
def zGroundConfig (Jz : ℝ) (m : EffectiveSpin L M → Fin 2) : Vertex L M → Fin 2 :=
  fun v => if v.2 = 0 ∨ 0 ≤ Jz then m v.1 else m v.1 + 1

/-- `Υ` is the matrix of the map `m ↦ zGroundConfig Jz m` on basis states. -/
theorem effectiveSpinEmbedding_eq_ite (Jz : ℝ) (σ : Vertex L M → Fin 2)
    (m : EffectiveSpin L M → Fin 2) :
    effectiveSpinEmbedding Jz σ m = if σ = zGroundConfig Jz m then 1 else 0 := rfl

/-- Each term of `H₀` is at least `-|J_z|`. -/
theorem zSign_term_le (Jz : ℝ) (a b : Fin 2) : Jz * (zSign a * zSign b) ≤ |Jz| := by
  fin_cases a <;> fin_cases b <;> simp [zSign, le_abs_self, neg_le_abs]

/-- `∑_r |J_z| = L M |J_z|`. -/
theorem sum_const_abs_effectiveSpin (Jz : ℝ) :
    ∑ _r : EffectiveSpin L M, |Jz| = (L : ℝ) * M * |Jz| := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- Every configuration has energy at least `-L M |J_z|`. -/
theorem zEnergy_ge (Jz : ℝ) (σ : Vertex L M → Fin 2) : -((L : ℝ) * M * |Jz|) ≤ zEnergy Jz σ := by
  rw [zEnergy, neg_le_neg_iff, ← sum_const_abs_effectiveSpin]
  exact Finset.sum_le_sum fun r _ => zSign_term_le Jz _ _

/-- The configurations `Υ|m⟩` have energy `-L M |J_z|`. -/
theorem zEnergy_zGroundConfig (Jz : ℝ) (m : EffectiveSpin L M → Fin 2) :
    zEnergy Jz (zGroundConfig Jz m) = -((L : ℝ) * M * |Jz|) := by
  rw [zEnergy, ← sum_const_abs_effectiveSpin]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [zGroundConfig]
  rcases le_or_gt 0 Jz with h | h
  · have hs : zSign (m r) * zSign (m r) = 1 := by
      generalize m r = a; fin_cases a <;> simp [zSign]
    simp [h, abs_of_nonneg h, hs]
  · have hs : zSign (m r) * zSign (m r + 1) = -1 := by
      generalize m r = a; fin_cases a <;> norm_num [zSign]; decide
    have h1 : ¬ ((1 : Fin 2) = 0 ∨ 0 ≤ Jz) := by
      rintro (h' | h')
      · exact absurd h' (by decide)
      · linarith
    rw [if_pos (Or.inl trivial), if_neg h1, hs, abs_of_neg h]
    ring

/-- For `J_z ≠ 0` a configuration of energy `-L M |J_z|` is `Υ|m⟩`, `m` its even ends. -/
theorem eq_zGroundConfig_of_zEnergy {Jz : ℝ} (hJ : Jz ≠ 0) {σ : Vertex L M → Fin 2}
    (h : zEnergy Jz σ = -((L : ℝ) * M * |Jz|)) :
    σ = zGroundConfig Jz fun r => σ (r, 0) := by
  rw [zEnergy, ← sum_const_abs_effectiveSpin, neg_inj] at h
  have hall := (Finset.sum_eq_sum_iff_of_le fun r _ => zSign_term_le Jz (σ (r, 0)) (σ (r, 1))).mp h
  funext v
  obtain ⟨r, i⟩ := v
  have hr := hall r (Finset.mem_univ _)
  fin_cases i
  · simp [zGroundConfig]
  · rcases lt_or_gt_of_ne hJ with hneg | hpos
    · have hx : zSign (σ (r, 0)) * zSign (σ (r, 1)) = -1 := by
        rw [abs_of_neg hneg] at hr
        exact mul_left_cancel₀ hJ (hr.trans (by ring))
      have h1 : ¬ ((1 : Fin 2) = 0 ∨ 0 ≤ Jz) := by
        rintro (h' | h')
        · exact absurd h' (by decide)
        · linarith
      show σ (r, 1) = if ((1 : Fin 2) = 0 ∨ 0 ≤ Jz) then σ (r, 0) else σ (r, 0) + 1
      rw [if_neg h1]
      revert hx
      generalize σ (r, 0) = a
      generalize σ (r, 1) = b
      fin_cases a <;> fin_cases b <;> norm_num [zSign]
      decide
    · have hx : zSign (σ (r, 0)) * zSign (σ (r, 1)) = 1 := by
        rw [abs_of_pos hpos] at hr
        exact mul_left_cancel₀ hJ (hr.trans (by ring))
      show σ (r, 1) = if ((1 : Fin 2) = 0 ∨ 0 ≤ Jz) then σ (r, 0) else σ (r, 0) + 1
      rw [if_pos (Or.inr hpos.le)]
      revert hx
      generalize σ (r, 0) = a
      generalize σ (r, 1) = b
      fin_cases a <;> fin_cases b <;> norm_num [zSign]

end Embedding

end HoneycombLattice

import Canon.Geometry.Manifold.FlatConnection.Toeplitz.CirclePresentation

noncomputable section

namespace FlatConnection.CirclePresentation.Sanity

open Matrix

local notation "SU₂" => specialUnitaryGroup (Fin 2) ℂ

/-- The quaternion `i = diag(i, -i)` in `SU(2)`. -/
def quatI : SU₂ := ⟨!![Complex.I, 0; 0, -Complex.I], by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two]⟩

/-- The quaternion `j` in `SU(2)`. -/
def quatJ : SU₂ := ⟨!![0, 1; -1, 0], by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two]⟩

/-- `-1` in `SU(2)`. -/
def negOneSU : SU₂ := ⟨-1, by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  simp [Matrix.det_neg]⟩

/-- The tuple `(a₁, b₁, a₂, b₂; t) = (i, j, j, i; -1)` on the generators of `π₁(Σ₂ × S¹)`. -/
def quatCircleTuple : Option (Fin 2 × Fin 2) → SU₂
  | none => negOneSU
  | some (0, 0) => quatI
  | some (1, 1) => quatI
  | some _ => quatJ

/-- A line `ℂ v` (`v ≠ 0`) of `ℂ²` is neither `0` nor `ℂ²`. -/
theorem span_not_bot_or_top {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ¬ (Submodule.span ℂ {v} = ⊥ ∨ Submodule.span ℂ {v} = ⊤) := by
  rintro (h | h)
  · exact hv (Submodule.span_singleton_eq_bot.mp h)
  · have h1 := finrank_span_singleton (K := ℂ) hv
    rw [h, finrank_top, Module.finrank_fin_fun] at h1
    norm_num at h1

/-- A tuple in `SU(2)` taking the values `i` and `j` is irreducible: no line of `ℂ²` is
invariant under both. -/
theorem isIrreducible_of_quat {X : Type*} (ρ : X → SU₂) {a b : X} (ha : ρ a = quatI)
    (hb : ρ b = quatJ) : IsIrreducible ρ := by
  refine ⟨two_pos, fun W hW => ?_⟩
  by_cases hW0 : W = ⊥
  · exact Or.inl hW0
  right
  obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hW0
  have hA : ∀ w ∈ W, ![Complex.I * w 0, -Complex.I * w 1] ∈ W := fun w hw => by
    have := hW a w hw
    rw [ha] at this
    convert this using 1
    ext i
    fin_cases i <;> simp [quatI, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hJ : ∀ w ∈ W, ![w 1, -w 0] ∈ W := fun w hw => by
    have := hW b w hw
    rw [hb] at this
    convert this using 1
    ext i
    fin_cases i <;> simp [quatJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hI := Complex.I_ne_zero
  have hscale : ∀ (c : ℂ) (u : Fin 2 → ℂ), c ≠ 0 → c • u ∈ W → u ∈ W := fun c u hc h => by
    simpa [smul_smul, inv_mul_cancel₀ hc] using W.smul_mem c⁻¹ h
  have he : ![1, 0] ∈ W ∨ ![0, 1] ∈ W := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv0 (by ext i; fin_cases i <;> simp [h0, h1])
      right
      refine hscale (-2 * Complex.I * v 1) _ (by simp [hI, h1]) ?_
      convert W.sub_mem (hA v hvW) (W.smul_mem Complex.I hvW) using 1
      ext i
      fin_cases i <;> simp [h0]
      ring
    · left
      refine hscale (2 * Complex.I * v 0) _ (by simp [hI, h0]) ?_
      convert W.add_mem (W.smul_mem Complex.I hvW) (hA v hvW) using 1
      ext i
      fin_cases i <;> simp
      ring
  have h01 : ![1, 0] ∈ W ∧ ![0, 1] ∈ W := by
    rcases he with h | h
    · refine ⟨h, ?_⟩
      convert W.neg_mem (hJ _ h) using 1
      ext i
      fin_cases i <;> simp
    · refine ⟨?_, h⟩
      convert hJ _ h using 1
      ext i
      fin_cases i <;> simp
  rw [eq_top_iff]
  intro w _
  have hw : w = w 0 • ![1, 0] + w 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [hw]
  exact W.add_mem (W.smul_mem _ h01.1) (W.smul_mem _ h01.2)

/-- The tuple `(i, j, j, i; -1)` lies in `circleProductVariety 2 SU(2)`: `[i, j][j, i] = 1` and
`-1` is central. -/
theorem quatCircleTuple_mem : quatCircleTuple ∈ circleProductVariety 2 SU₂ := by
  refine ⟨?_, fun x => ?_⟩
  · change ConjClasses.mk _ = _
    congr 1
    have hw : FreeGroup.mk (surfaceWord 2) =
        FreeGroup.of (0, 0) * FreeGroup.of (0, 1) * (FreeGroup.of (0, 0))⁻¹ *
          (FreeGroup.of (0, 1))⁻¹ * (FreeGroup.of (1, 0) * FreeGroup.of (1, 1) *
            (FreeGroup.of (1, 0))⁻¹ * (FreeGroup.of (1, 1))⁻¹) := rfl
    rw [hw]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Function.comp_apply]
    rw [show quatCircleTuple (some (0, 0)) = quatI from rfl,
      show quatCircleTuple (some (0, 1)) = quatJ from rfl,
      show quatCircleTuple (some (1, 0)) = quatJ from rfl,
      show quatCircleTuple (some (1, 1)) = quatI from rfl]
    group
  · show negOneSU * quatCircleTuple (some x) = quatCircleTuple (some x) * negOneSU
    exact Subtype.ext (by simp [negOneSU])

/-- The representation `π₁(Σ₂ × S¹) → SU(2)`, `(a₁, b₁, a₂, b₂; t) ↦ (i, j, j, i; -1)`. -/
def quatHom : surfaceCircleGroup 2 →* SU₂ :=
  (homEquivCircleProductVariety 2 SU₂).symm ⟨quatCircleTuple, quatCircleTuple_mem⟩

/-- Characterisation: the homomorphism of a tuple `ρ` takes the value `ρ(o)` on the generator
`o` (the inverse of `homEquivCircleProductVariety` is evaluation's inverse). -/
theorem homEquivCircleProductVariety_symm_apply_of {g : ℕ} {G : Type*} [Group G]
    (ρ : circleProductVariety g G) (o : Option (Fin g × Fin 2)) :
    (homEquivCircleProductVariety g G).symm ρ (PresentedGroup.of o) = ρ.1 o := by
  have h := congrArg (fun ρ' : circleProductVariety g G => ρ'.1 o)
    ((homEquivCircleProductVariety g G).apply_symm_apply ρ)
  simp only [homEquivCircleProductVariety_apply] at h
  exact h

/-- `quatHom` sends the circle generator `t` to `-1`. -/
theorem quatHom_t : quatHom (PresentedGroup.of none) = negOneSU :=
  homEquivCircleProductVariety_symm_apply_of _ none

/-- Test (the group is not degenerate): `t ≠ 1` in `surfaceCircleGroup 2`, since `quatHom`
sends it to `-1 ≠ 1`. -/
theorem of_none_ne_one : (PresentedGroup.of none : surfaceCircleGroup 2) ≠ 1 := by
  intro h
  have h1 := congrArg (fun m : SU₂ => (m : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    ((congrArg quatHom h).symm.trans quatHom_t)
  simp [negOneSU] at h1
  norm_num at h1

/-- Test (the group is not abelian): `a₁` and `b₁` do not commute in `surfaceCircleGroup 2`,
since their images `i`, `j` under `quatHom` do not. -/
theorem not_commute_a_b :
    ¬ Commute (PresentedGroup.of (some (0, 0)) : surfaceCircleGroup 2)
      (PresentedGroup.of (some (0, 1))) := by
  intro h
  have hc := (h.map quatHom).eq
  simp only [quatHom, homEquivCircleProductVariety_symm_apply_of] at hc
  have hc' : quatI * quatJ = quatJ * quatI := hc
  have h1 := congrArg (fun m : SU₂ => (m : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hc'
  simp [quatI, quatJ] at h1
  exact Complex.I_ne_zero (by linear_combination h1 / 2)

/-- The representation of `π₁(Σ₂ × S¹)` on `ℂ²` through `quatHom` is irreducible (its
generator tuple `(i, j, j, i; -1)` is `IsIrreducible`). -/
theorem quatHom_rep_isIrreducible :
    Representation.IsIrreducible
      ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
        ((specialUnitaryGroup (Fin 2) ℂ).subtype.comp quatHom)) := by
  refine (isIrreducible_iff_rep_irreducible quatHom).mp ?_
  simp only [quatHom, Equiv.apply_symm_apply]
  exact isIrreducible_of_quat quatCircleTuple (a := some (0, 0)) (b := some (0, 1)) rfl rfl

/-- Degenerate: the trivial homomorphism `π₁(Σ_g × S¹) → SU(2)` gives a reducible
representation: every line of `ℂ²` is invariant. -/
theorem one_rep_not_isIrreducible (g : ℕ) :
    ¬ Representation.IsIrreducible
      ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
        ((specialUnitaryGroup (Fin 2) ℂ).subtype.comp (1 : surfaceCircleGroup g →* SU₂))) := by
  rw [← isIrreducible_iff_rep_irreducible]
  have hv : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  rintro ⟨_, h⟩
  refine span_not_bot_or_top hv (h _ fun x w hw => ?_)
  rw [homEquivCircleProductVariety_apply, MonoidHom.one_apply, OneMemClass.coe_one,
    Matrix.one_mulVec]
  exact hw

/-- Equivariance, checked on `quatHom`: conjugating by `k` conjugates the tuple `(i, j, j, i; -1)`
by `k`. -/
theorem homEquivCircleProductVariety_conj_quatHom (k : ConjAct SU₂) :
    homEquivCircleProductVariety 2 SU₂
        ((MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp quatHom) =
      k • (⟨quatCircleTuple, quatCircleTuple_mem⟩ : circleProductVariety 2 SU₂) := by
  rw [homEquivCircleProductVariety_conj, quatHom, Equiv.apply_symm_apply]

end FlatConnection.CirclePresentation.Sanity

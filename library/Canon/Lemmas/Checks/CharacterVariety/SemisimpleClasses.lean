/-
Classes of semisimple representations in `SL₂(ℂ)`, their characters and the points of the
universal character ring.
-/
import Canon.AlgebraicGeometry.CharacterVariety.OutAction
import Canon.Lemmas.CharacterVariety.CharRingTraces
import Canon.Lemmas.CharacterVariety.CharacterSetAlgebraic
import Canon.Lemmas.CharacterVariety.Reducibility
import Canon.Lemmas.Checks.CharacterVariety.SLnSemisimple

/-!
# Semisimple representations, characters and points of the universal character ring

For a group `G`, Sikora (Proposition 2.1) puts three sets in correspondence: the conjugacy classes
of semisimple representations of `G`, the homomorphisms of algebras from the universal character
ring of `G` to the ground field, and the characters of `G`.  This file proves the proposition for
`SL₂(ℂ)` and any group, finitely generated or not, with the classes read in
`CharacterVariety.HomConj`, the ring `CharacterVariety.CharRing` and the set of characters
`CharacterVariety.characterSet`.

## Main results

* `Checks.Characters.isSemisimple_iff`: a representation is semisimple exactly when it is
  conjugate to a diagonal one or has no common eigenvector.
* `Checks.Characters.bijOn_classCharacter`: taking characters is a bijection from the classes of
  semisimple representations to the set of characters.
* `Checks.Characters.bijOn_classPoint`: taking points is a bijection from the classes of semisimple
  representations to the complex points of the universal character ring.
-/

open Matrix CharacterVariety

noncomputable section

namespace Checks.Characters

open CharacterPoints (standardRep)

variable {G : Type*} [Group G]

/-- A group element `g` acts on a vector of the plane by multiplication with the matrix `ρ g`. -/
theorem standardRep_apply (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) (g : G) (v : Fin 2 → ℂ) :
    standardRep ρ g v = (ρ g).1 *ᵥ v :=
  rfl

/-- Two vectors of the plane with non-zero determinant span it. -/
theorem exists_eq_add_of_det_ne_zero {v w : Fin 2 → ℂ} (h : v 0 * w 1 - v 1 * w 0 ≠ 0)
    (u : Fin 2 → ℂ) : ∃ a b : ℂ, u = a • v + b • w := by
  refine ⟨(u 0 * w 1 - u 1 * w 0) / (v 0 * w 1 - v 1 * w 0),
    (v 0 * u 1 - v 1 * u 0) / (v 0 * w 1 - v 1 * w 0), ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  fin_cases i
  · change u 0 * (v 0 * w 1 - v 1 * w 0) = _ * v 0 + _ * w 0
    ring
  · change u 1 * (v 0 * w 1 - v 1 * w 0) = _ * v 1 + _ * w 1
    ring

/-- A subspace of the plane with two vectors of non-zero determinant is the plane. -/
theorem eq_top_of_det_ne_zero {U : Submodule ℂ (Fin 2 → ℂ)} {v w : Fin 2 → ℂ} (hv : v ∈ U)
    (hw : w ∈ U) (h : v 0 * w 1 - v 1 * w 0 ≠ 0) : U = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  obtain ⟨a, b, rfl⟩ := exists_eq_add_of_det_ne_zero h u
  exact U.add_mem (U.smul_mem a hv) (U.smul_mem b hw)

/-- Two lines of the plane spanned by vectors of non-zero determinant meet in zero. -/
theorem eq_zero_of_smul_eq_smul {v w : Fin 2 → ℂ} (h : v 0 * w 1 - v 1 * w 0 ≠ 0) {a b : ℂ}
    (hab : a • v = b • w) : a • v = 0 := by
  have h0 : a * v 0 = b * w 0 := congrFun hab 0
  have h1 : a * v 1 = b * w 1 := congrFun hab 1
  have ha : a * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination w 1 * h0 - w 0 * h1
  rw [(mul_eq_zero.1 ha).resolve_right h, zero_smul]

/-- A vector that every matrix of `ρ` sends to a multiple of itself spans a
subrepresentation. -/
def lineSub (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) (v : Fin 2 → ℂ)
    (hv : ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v) : Subrepresentation (standardRep ρ) where
  toSubmodule := Submodule.span ℂ {v}
  apply_mem_toSubmodule g u hu := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    obtain ⟨μ, hμ⟩ := hv g
    rw [map_smul, standardRep_apply, hμ]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

/-- A subrepresentation of the plane other than `0` and the plane is a line spanned by a common
eigenvector. -/
theorem exists_eigenvector_of_ne {ρ : G →* SpecialLinearGroup (Fin 2) ℂ}
    (U : Subrepresentation (standardRep ρ)) (h0 : U ≠ ⊥) (h1 : U ≠ ⊤) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ U.toSubmodule = Submodule.span ℂ {v} ∧
      ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v := by
  have hb : U.toSubmodule ≠ ⊥ := fun h => h0 (Subrepresentation.toSubmodule_injective h)
  have ht : U.toSubmodule ≠ ⊤ := fun h => h1 (Subrepresentation.toSubmodule_injective h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have key : ∀ u ∈ U.toSubmodule, ∃ μ : ℂ, u = μ • v := fun u hu =>
    exists_eq_smul_of_det_eq_zero hv0 (by
      by_contra h
      exact ht (eq_top_of_det_ne_zero hv hu h))
  refine ⟨v, hv0, le_antisymm (fun u hu => ?_) ?_, fun g => key _ (U.apply_mem_toSubmodule g hv)⟩
  · obtain ⟨μ, rfl⟩ := key u hu
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact hv

/-- Two common eigenvectors of non-zero determinant span complementary subrepresentations. -/
theorem isCompl_lineSub {ρ : G →* SpecialLinearGroup (Fin 2) ℂ} {v w : Fin 2 → ℂ}
    (hv : ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v) (hw : ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ w = μ • w)
    (h : v 0 * w 1 - v 1 * w 0 ≠ 0) : IsCompl (lineSub ρ v hv) (lineSub ρ w hw) := by
  refine ⟨disjoint_iff.2 (Subrepresentation.toSubmodule_injective ?_),
    codisjoint_iff.2 (Subrepresentation.toSubmodule_injective ?_)⟩
  · refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hu
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2
    rw [← ha]
    exact eq_zero_of_smul_eq_smul h (ha.trans hb.symm)
  · exact eq_top_of_det_ne_zero
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)) h

/-- A non-zero vector of the plane is the first of two vectors of determinant one. -/
theorem exists_det_eq_one {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃ u : Fin 2 → ℂ, v 0 * u 1 - v 1 * u 0 = 1 := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
    exact ⟨![-(v 1)⁻¹, 0], by simp [h1]⟩
  · exact ⟨![0, (v 0)⁻¹], by simp [h0]⟩

/-- A semisimple representation with a common eigenvector has a second one, and the two have
determinant one. -/
theorem exists_eigenvector_det_eq_one {ρ : G →* SpecialLinearGroup (Fin 2) ℂ}
    (h : (standardRep ρ).IsSemisimpleRepresentation) {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (hρ : ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v) :
    ∃ w : Fin 2 → ℂ, v 0 * w 1 - v 1 * w 0 = 1 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ w = μ • w := by
  obtain ⟨W, hW⟩ := h.exists_isCompl (lineSub ρ v hρ)
  obtain ⟨u, hu⟩ := exists_det_eq_one hv
  have hsup : (lineSub ρ v hρ).toSubmodule ⊔ W.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hW.sup_eq_top
  have htop : u ∈ (lineSub ρ v hρ).toSubmodule ⊔ W.toSubmodule := hsup ▸ Submodule.mem_top
  obtain ⟨v', hv', w, hw, rfl⟩ := Submodule.mem_sup.1 htop
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv'
  have hdet : v 0 * w 1 - v 1 * w 0 = 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu
    linear_combination hu
  refine ⟨w, hdet, fun g => exists_eq_smul_of_det_eq_zero (fun h0 => ?_) ?_⟩
  · rw [h0] at hdet
    simp at hdet
  · by_contra hne
    have hWt : W.toSubmodule = ⊤ := eq_top_of_det_ne_zero hw (W.apply_mem_toSubmodule g hw) hne
    have hbot : (lineSub ρ v hρ).toSubmodule ⊓ W.toSubmodule = ⊥ :=
      congrArg Subrepresentation.toSubmodule hW.inf_eq_bot
    have hvb : v ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) := hbot ▸
      Submodule.mem_inf.2 ⟨Submodule.mem_span_singleton_self v, hWt ▸ Submodule.mem_top⟩
    exact hv ((Submodule.mem_bot ℂ).1 hvb)

/-- A representation with two common eigenvectors of determinant one is conjugate to a
representation by diagonal matrices. -/
theorem exists_conjRep_diagonal {ρ : G →* SpecialLinearGroup (Fin 2) ℂ} {v w : Fin 2 → ℂ}
    (h : v 0 * w 1 - v 1 * w 0 = 1) (hv : ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v)
    (hw : ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ w = μ • w) :
    ∃ P : SpecialLinearGroup (Fin 2) ℂ,
      ∀ g : G, (conjRep P ρ g).1 0 1 = 0 ∧ (conjRep P ρ g).1 1 0 = 0 := by
  obtain ⟨R, hR⟩ : ∃ R : SpecialLinearGroup (Fin 2) ℂ, R.1 = !![v 0, w 0; v 1, w 1] :=
    ⟨⟨!![v 0, w 0; v 1, w 1], by rw [Matrix.det_fin_two_of]; linear_combination h⟩, rfl⟩
  refine ⟨R⁻¹, fun g => ?_⟩
  obtain ⟨μ, hμ⟩ := hv g
  obtain ⟨ν, hν⟩ := hw g
  have h0 : (ρ g).1 0 0 * v 0 + (ρ g).1 0 1 * v 1 = μ * v 0 := by
    rw [← mulVec_fin_two_apply, hμ]; rfl
  have h1 : (ρ g).1 1 0 * v 0 + (ρ g).1 1 1 * v 1 = μ * v 1 := by
    rw [← mulVec_fin_two_apply, hμ]; rfl
  have h2 : (ρ g).1 0 0 * w 0 + (ρ g).1 0 1 * w 1 = ν * w 0 := by
    rw [← mulVec_fin_two_apply, hν]; rfl
  have h3 : (ρ g).1 1 0 * w 0 + (ρ g).1 1 1 * w 1 = ν * w 1 := by
    rw [← mulVec_fin_two_apply, hν]; rfl
  rw [conjRep_apply_eq, inv_inv]
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, hR,
    Matrix.adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  exact ⟨by linear_combination w 1 * h2 - w 0 * h3, by linear_combination -v 1 * h0 + v 0 * h1⟩

/-- The columns of the conjugating matrix of a representation that is conjugate to a diagonal one
are common eigenvectors. -/
theorem exists_eigenvectors_of_diagonal {ρ : G →* SpecialLinearGroup (Fin 2) ℂ}
    {P : SpecialLinearGroup (Fin 2) ℂ}
    (hP : ∀ g : G, (conjRep P ρ g).1 0 1 = 0 ∧ (conjRep P ρ g).1 1 0 = 0) :
    ∃ v w : Fin 2 → ℂ, v 0 * w 1 - v 1 * w 0 = 1 ∧ (∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v) ∧
      ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ w = μ • w := by
  have hρ : ∀ g, (ρ g).1 * (P⁻¹).1 = (P⁻¹).1 * (conjRep P ρ g).1 := fun g => by
    rw [conjRep_apply_eq, ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul]
    rw [mul_assoc, inv_mul_cancel_left]
  refine ⟨fun i => (P⁻¹).1 i 0, fun i => (P⁻¹).1 i 1, ?_, fun g => ⟨(conjRep P ρ g).1 0 0, ?_⟩,
    fun g => ⟨(conjRep P ρ g).1 1 1, ?_⟩⟩
  · have := (P⁻¹).2
    rw [Matrix.det_fin_two] at this
    linear_combination this
  · funext i
    have h := congrFun (congrFun (hρ g) i) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two (f := fun j => (P⁻¹).1 i j * _),
      (hP g).2, mul_zero, add_zero, mul_comm] at h
    exact h
  · funext i
    have h := congrFun (congrFun (hρ g) i) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two (f := fun j => (P⁻¹).1 i j * _),
      (hP g).1, mul_zero, zero_add, mul_comm] at h
    exact h

/-- **Semisimple representations in `SL₂(ℂ)`**: a representation is semisimple exactly when it is
conjugate to a representation by diagonal matrices or has no common eigenvector. -/
theorem isSemisimple_iff (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) :
    (standardRep ρ).IsSemisimpleRepresentation ↔
      (∃ P : SpecialLinearGroup (Fin 2) ℂ,
        ∀ g : G, (conjRep P ρ g).1 0 1 = 0 ∧ (conjRep P ρ g).1 1 0 = 0) ∨
      ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v := by
  constructor
  · intro h
    by_cases hv : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v
    · obtain ⟨v, hv0, hv⟩ := hv
      obtain ⟨w, hdet, hw⟩ := exists_eigenvector_det_eq_one h hv0 hv
      exact Or.inl (exists_conjRep_diagonal hdet hv hw)
    · exact Or.inr hv
  · intro h
    refine ⟨fun U => ?_⟩
    by_cases h0 : U = ⊥
    · exact ⟨⊤, h0 ▸ isCompl_bot_top⟩
    by_cases h1 : U = ⊤
    · exact ⟨⊥, h1 ▸ isCompl_top_bot⟩
    obtain ⟨u, hu0, hU, hu⟩ := exists_eigenvector_of_ne U h0 h1
    have hUu : U = lineSub ρ u hu := Subrepresentation.toSubmodule_injective hU
    rcases h with ⟨P, hP⟩ | h
    · obtain ⟨v, w, hdet, hv, hw⟩ := exists_eigenvectors_of_diagonal hP
      by_cases huv : u 0 * v 1 - u 1 * v 0 = 0
      · have huw : u 0 * w 1 - u 1 * w 0 ≠ 0 := by
          intro huw
          refine hu0 (funext fun i => ?_)
          fin_cases i
          · change u 0 = 0
            linear_combination (-u 0) * hdet + v 0 * huw - w 0 * huv
          · change u 1 = 0
            linear_combination (-u 1) * hdet + v 1 * huw - w 1 * huv
        exact ⟨lineSub ρ w hw, hUu ▸ isCompl_lineSub hu hw huw⟩
      · exact ⟨lineSub ρ v hv, hUu ▸ isCompl_lineSub hu hv huv⟩
    · exact absurd ⟨u, hu0, hu⟩ h

/-! ### Classes, characters and points -/

/-- The character of a conjugacy class of representations. -/
def classCharacter : HomConj G (SpecialLinearGroup (Fin 2) ℂ) → G → ℂ :=
  Quotient.lift character fun ρ _ ⟨P, h⟩ => by
    rw [h]
    exact (character_conjRep P ρ).symm

/-- The map from the universal character ring to `ℂ` given by a conjugacy class of
representations: the restriction of the map from the universal representation ring. -/
def classPoint : HomConj G (SpecialLinearGroup (Fin 2) ℂ) → CharRing ℂ G →ₐ[ℂ] ℂ :=
  Quotient.lift (fun ρ => (RepRing.liftHom ρ).comp (CharRing ℂ G).val) fun ρ _ ⟨P, h⟩ => by
    refine AlgHom.ext_of_adjoin_eq_top (CharRing.adjoin_range_tr ℂ G) ?_
    rintro _ ⟨γ, rfl⟩
    rw [h]
    exact (RepRing.liftHom_trace_univMatrix ρ γ).trans
      ((congrFun (character_conjRep P ρ) γ).symm.trans
        (RepRing.liftHom_trace_univMatrix (conjRep P ρ) γ).symm)

/-- The value of the point of a class at the trace of the universal matrix of `γ` is the value of
the character at `γ`. -/
theorem classPoint_tr (x : HomConj G (SpecialLinearGroup (Fin 2) ℂ)) (γ : G) :
    classPoint x (CharRing.tr ℂ G γ) = classCharacter x γ :=
  Quotient.inductionOn x fun ρ => RepRing.liftHom_trace_univMatrix ρ γ

variable (G) in
/-- The conjugacy classes of the semisimple representations. -/
def semisimpleClasses : Set (HomConj G (SpecialLinearGroup (Fin 2) ℂ)) :=
  HomConj.mk '' {ρ | (standardRep ρ).IsSemisimpleRepresentation}

/-- Conjugate representations have the same class. -/
theorem mk_conjRep (P : SpecialLinearGroup (Fin 2) ℂ) (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) :
    HomConj.mk (conjRep P ρ) = HomConj.mk ρ :=
  (Quotient.sound ⟨P, rfl⟩ : HomConj.mk ρ = HomConj.mk (conjRep P ρ)).symm

/-- **Semisimple representations with the same character are conjugate.** -/
theorem mk_eq_mk_of_character_eq {ρ η : G →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : (standardRep ρ).IsSemisimpleRepresentation)
    (hη : (standardRep η).IsSemisimpleRepresentation)
    (h : character ρ = character η) : HomConj.mk ρ = HomConj.mk η := by
  rcases (isSemisimple_iff ρ).1 hρ with ⟨P, hP⟩ | hρ
  · rcases (isSemisimple_iff η).1 hη with ⟨Q, hQ⟩ | hη
    · have hχ : character (conjRep P ρ) = character (conjRep Q η) := by
        rw [character_conjRep, character_conjRep, h]
      rw [← mk_conjRep P ρ, ← mk_conjRep Q η]
      rcases eq_or_eq_conjRep_sl2Swap_of_diagonal hP hQ hχ with h | h
      · rw [h]
      · rw [h]
        exact (mk_conjRep sl2Swap _).symm
    · obtain ⟨A, hA⟩ := exists_conjRep_eq_of_character_eq h.symm hη
      rw [← hA, mk_conjRep]
  · obtain ⟨A, hA⟩ := exists_conjRep_eq_of_character_eq h hρ
    rw [← hA, mk_conjRep]

/-- Every character is the character of a semisimple representation. -/
theorem exists_isSemisimple_character_eq (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) :
    ∃ σ : G →* SpecialLinearGroup (Fin 2) ℂ,
      (standardRep σ).IsSemisimpleRepresentation ∧ character σ = character ρ := by
  by_cases h : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v
  · obtain ⟨v, hv0, hv⟩ := h
    obtain ⟨σ, hσ, hχ, -⟩ := exists_diagonal_mem_closure_range_conjRep hv0 hv
    exact ⟨σ, (isSemisimple_iff σ).2 (Or.inl ⟨1, by rwa [conjRep_one_eq]⟩), hχ⟩
  · exact ⟨ρ, (isSemisimple_iff ρ).2 (Or.inr h), rfl⟩

/-- **Semisimple representations and characters**: sending a conjugacy class to its character is a
bijection from the classes of the semisimple representations to the set of characters. -/
theorem bijOn_classCharacter :
    Set.BijOn classCharacter (semisimpleClasses G) (characterSet G) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨ρ, -, rfl⟩
    exact ⟨ρ, rfl⟩
  · rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨η, hη, rfl⟩ h
    exact mk_eq_mk_of_character_eq hρ hη h
  · rintro _ ⟨ρ, rfl⟩
    obtain ⟨σ, hσ, h⟩ := exists_isSemisimple_character_eq ρ
    exact ⟨HomConj.mk σ, ⟨σ, hσ, rfl⟩, h⟩

/-- **Semisimple representations and points of the universal character ring** (Sikora,
Proposition 2.1, for `SL₂(ℂ)`): every homomorphism of algebras from the universal character ring to
`ℂ` comes from exactly one class of semisimple representations. -/
theorem bijOn_classPoint : Set.BijOn classPoint (semisimpleClasses G) Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _, fun x hx y hy h => ?_, fun φ _ => ?_⟩
  · refine bijOn_classCharacter.injOn hx hy (funext fun γ => ?_)
    rw [← classPoint_tr, h, classPoint_tr]
  · have hφ : (fun γ => φ (CharRing.tr ℂ G γ)) ∈ characterSet G := by
      refine (mem_characterSet_iff_traceIdentity _).2 ⟨?_, fun g h => ?_⟩
      · rw [CharRing.tr_one, map_ofNat]
      · rw [← map_add, ← map_mul, CharRing.tr_mul_tr]
    obtain ⟨x, hx, h⟩ := bijOn_classCharacter.surjOn hφ
    refine ⟨x, hx, AlgHom.ext_of_adjoin_eq_top (CharRing.adjoin_range_tr ℂ G) ?_⟩
    rintro _ ⟨γ, rfl⟩
    rw [classPoint_tr, h]

end Checks.Characters

end

/-
A genus two splitting of a lens space on which the isotopy changes the correction term.
-/
import Canon.Lemmas.Walker.Exchange.TwistJump
import Canon.Lemmas.Walker.Frames.Handlebody

/-!
# A correction term that depends on the isotopy

The words below describe a Heegaard splitting of genus two of a lens space of order three.  The
twists along the curve `⁅a 0, b 0⁆` of the surface pass one meeting that is not clean, at the time
`1 / 3`, and make the correction term smaller by one.

## Main results

* `ComparisonTheorems.Walker.exists_correctionValues_handleTwist`
* `ComparisonTheorems.Walker.exists_isStratifiedIsotopy_correctionValues_ne`
-/

open Function Matrix Set SU2Rep WittenVolume
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {F Γ G G₁ G₂ : Type*} [Group F] [Group Γ] [Group G] [Group G₁] [Group G₂]

/-- The normal vectors of the representations that extend to a free group. -/
theorem normalParts_extendableReps {ι : Type*} [Fintype ι] {j : Γ →* G} (hj : Surjective j)
    (x : FreeGroupBasis ι G) (η : G →* Circle) :
    normalVectors (extendableReps j) (η.comp j) = (fun z => z ∘ j) '' {z | IsCrossed η z} := by
  rw [← normalVectors_univ x, ← normalVectors_image_comp hj, image_univ]
  rfl

variable {a b : Fin 2 → Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂} {x : FreeGroupBasis (Fin 2) G₁}
  {y : FreeGroupBasis (Fin 2) G₂} {χ : Γ →* Circle}

/-- The value of a crossed homomorphism at an inverse. -/
theorem IsCrossed.apply_inv {z : Γ → ℂ} (hz : IsCrossed χ z) (γ : Γ) :
    z γ⁻¹ = -((χ γ⁻¹ : ℂ) ^ 2 * z γ) := by
  have h := hz γ⁻¹ γ
  rw [inv_mul_cancel, hz.apply_one] at h
  linear_combination -h

/-- A crossed homomorphism comes from a free group if its values at standard generators do. -/
theorem mem_image_comp_isCrossed_iff (hab : IsStandardGenerators a b) {η : G₁ →* Circle}
    (hη : η.comp j₁ = χ) {γ : Fin 2 → Γ} (hγ : ∀ i, j₁ (γ i) = x i) {z : Γ → ℂ} :
    z ∈ (fun w => w ∘ j₁) '' {w | IsCrossed η w} ↔
      IsCrossed χ z ∧ ∀ k, z (standardTuple a b k) =
        crossedHom x η (z ∘ γ) (j₁ (standardTuple a b k)) := by
  subst hη
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun γ δ => (congrArg w (map_mul j₁ γ δ)).trans (hw _ _), fun k =>
      congrFun (?_ : w = crossedHom x η ((w ∘ j₁) ∘ γ)) _⟩
    exact isCrossed_ext x hw (isCrossed_crossedHom _ _ _) fun i => by simp [crossedHom_basis, hγ]
  · rintro ⟨hz, h⟩
    refine ⟨_, isCrossed_crossedHom x η (z ∘ γ), (hz.ext_of_surjective
      (surjective_lift_standardTuple hab) (fun γ δ => ?_) h).symm⟩
    exact (congrArg _ (map_mul j₁ γ δ)).trans (isCrossed_crossedHom _ _ _ _ _)

section Words

variable {η₁ : G₁ →* Circle} {η₂ : G₂ →* Circle} (hab : IsStandardGenerators a b)
  (h₁ : Surjective j₁) (h₂ : Surjective j₂)
  (hx : j₁ (a 0) = x 0 ∧ j₁ (b 0) = x 1 ∧ j₁ (a 1) = x 1 ∧ j₁ (b 1) = x 0)
  (hy : j₂ (a 0) = y 1 ∧ j₂ (b 0) = y 0 ∧ j₂ (a 1) = y 0 * y 1 * (y 0)⁻¹ * (y 0)⁻¹ ∧
    j₂ (b 1) = (y 0)⁻¹) (hη₁ : η₁.comp j₁ = χ) (hη₂ : η₂.comp j₂ = χ)

include hx hy hη₁ hη₂ in
/-- The common characters of the two handlebodies have order three. -/
theorem characters_eq : χ (a 0) = (χ (b 0))⁻¹ ∧ χ (a 1) = χ (b 0) ∧ χ (b 1) = (χ (b 0))⁻¹ ∧
    χ (b 0) ^ 3 = 1 := by
  have e₁ (γ) : χ γ = η₁ (j₁ γ) := (DFunLike.congr_fun hη₁ γ).symm
  have e₂ (γ) : χ γ = η₂ (j₂ γ) := (DFunLike.congr_fun hη₂ γ).symm
  have k₁ : χ (a 1) = χ (b 0) := by rw [e₁, e₁, hx.2.2.1, hx.2.1]
  have k₂ : χ (b 1) = χ (a 0) := by rw [e₁, e₁, hx.2.2.2, hx.1]
  have k₃ : χ (b 1) = (χ (b 0))⁻¹ := by rw [e₂, e₂ (b 0), hy.2.2.2, hy.2.1, map_inv]
  have k₄ : χ (a 1) = χ (a 0) * (χ (b 0))⁻¹ := by
    rw [e₂, e₂ (b 0), e₂ (a 0), hy.2.2.1, hy.2.1, hy.1]
    simp only [map_mul, map_inv]
    rw [mul_comm (η₂ (y 0)), mul_inv_cancel_right]
  refine ⟨k₂.symm.trans k₃, k₁, k₃, ?_⟩
  rw [k₁, ← k₂, k₃] at k₄
  rw [pow_succ, pow_two]
  nth_rw 1 [k₄]
  group

/-- The square of a character of order three is a primitive third root of unity. -/
theorem sq_add_add_one {β : Circle} (h3 : β ^ 3 = 1) (h1 : β ≠ 1) :
    ((β : ℂ) ^ 2) ^ 2 + (β : ℂ) ^ 2 + 1 = 0 := by
  have h4 : (β : ℂ) ^ 3 = 1 := by exact_mod_cast congrArg Subtype.val h3
  have h5 : (β : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h => h1 (Circle.ext h)
  refine (mul_eq_zero.1 (?_ : ((β : ℂ) - 1) * _ = 0)).resolve_left h5
  linear_combination ((β : ℂ) ^ 2 - β + 1) * h4

include hab h₁ hx hη₁ in
/-- The normal vectors of the first handlebody. -/
theorem mem_normalParts_fst {z : Γ → ℂ} : z ∈ normalVectors (extendableReps j₁) χ ↔
    IsCrossed χ z ∧ z (a 1) = z (b 0) ∧ z (b 1) = z (a 0) := by
  rw [← hη₁, normalParts_extendableReps h₁ x, mem_image_comp_isCrossed_iff hab rfl
    (γ := ![a 0, b 0]) (Fin.forall_fin_two.2 ⟨hx.1, hx.2.1⟩)]
  refine and_congr_right fun _ => ?_
  simp [Prod.forall, Fin.forall_fin_two, hx, crossedHom_basis]

include hab h₂ hx hy hη₁ hη₂ in
/-- The normal vectors of the second handlebody. -/
theorem mem_normalParts_snd (hχ : χ (b 0) ≠ 1) {z : Γ → ℂ} :
    z ∈ normalVectors (extendableReps j₂) χ ↔ IsCrossed χ z ∧
      z (a 1) = 2 * z (b 0) + (χ (b 0) : ℂ) ^ 2 * z (a 0) ∧
      z (b 1) = -((χ (b 0) : ℂ) ^ 2) ^ 2 * z (b 0) := by
  obtain ⟨k₁, -, -, k₄⟩ := characters_eq hx hy hη₁ hη₂
  have hq := sq_add_add_one k₄ hχ
  have h4 : (χ (b 0) : ℂ) ^ 3 = 1 := by exact_mod_cast congrArg Subtype.val k₄
  have h5 : (((χ (b 0))⁻¹ : Circle) : ℂ) = (χ (b 0) : ℂ) ^ 2 := by
    rw [Circle.coe_inv]
    exact inv_eq_of_mul_eq_one_left (by linear_combination h4)
  have e₂ (γ) : η₂ (j₂ γ) = χ γ := DFunLike.congr_fun hη₂ γ
  have e₀ : η₂ (y 0) = χ (b 0) := by rw [← hy.2.1, e₂]
  have e₁ : η₂ (y 1) = (χ (b 0))⁻¹ := by rw [← hy.1, e₂, k₁]
  rw [← hη₂, normalParts_extendableReps h₂ y, mem_image_comp_isCrossed_iff hab rfl
    (γ := ![b 0, a 0]) (Fin.forall_fin_two.2 ⟨hy.2.1, hy.1⟩), hη₂]
  refine and_congr_right fun _ => ?_
  have hc := isCrossed_crossedHom y η₂ (z ∘ ![b 0, a 0])
  have c₀ : crossedHom y η₂ (z ∘ ![b 0, a 0]) (y 0) = z (b 0) := crossedHom_basis _ _ _ _
  have c₁ : crossedHom y η₂ (z ∘ ![b 0, a 0]) (y 1) = z (a 0) := crossedHom_basis _ _ _ _
  have c₂ : crossedHom y η₂ (z ∘ ![b 0, a 0]) (y 0)⁻¹ = -((χ (b 0) : ℂ) ^ 2) ^ 2 * z (b 0) := by
    rw [hc.apply_inv, map_inv, e₀, h5, c₀]
    ring
  have c₃ : crossedHom y η₂ (z ∘ ![b 0, a 0]) (y 0 * y 1 * (y 0)⁻¹ * (y 0)⁻¹) =
      2 * z (b 0) + (χ (b 0) : ℂ) ^ 2 * z (a 0) := by
    rw [hc, hc, hc, c₀, c₁, c₂]
    simp only [map_mul, map_inv, e₀, e₁, Circle.coe_mul, h5]
    generalize (χ (b 0) : ℂ) = t at *
    linear_combination -z (b 0) * (hq + (t ^ 4 * (t ^ 3 + 1) +
      t ^ 2 * (t ^ 9 + t ^ 6 + t ^ 3 + 1)) * h4)
  simp [Prod.forall, Fin.forall_fin_two, hy, c₀, c₁, c₂, c₃]

include h₁ h₂ hx hy hη₁ hη₂ in
/-- The twists along the curve `⁅a 0, b 0⁆` pass one meeting that is not clean, at the time
`1 / 3`. -/
theorem meetCleanly_handleTwist_iff (hχ : χ (b 0) ≠ 1) (s : ℝ) :
    MeetCleanly (handleTwist hab 0 s '' extendableReps j₁) (extendableReps j₂) χ ↔ s ≠ 1 / 3 := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := characters_eq hx hy hη₁ hη₂
  have hq := sq_add_add_one k₄ hχ
  have h4 : (χ (b 0) : ℂ) ^ 3 = 1 := by exact_mod_cast congrArg Subtype.val k₄
  have h5 : (((χ (b 0))⁻¹ : Circle) : ℂ) = (χ (b 0) : ℂ) ^ 2 := by
    rw [Circle.coe_inv]
    exact inv_eq_of_mul_eq_one_left (by linear_combination h4)
  obtain ⟨e, he⟩ := exists_isHandleDirection hab 0 χ
  have e₀ := he.2 (0, 0)
  have e₁ := he.2 (0, 1)
  have e₂ := he.2 (1, 0)
  have e₃ := he.2 (1, 1)
  simp only [standardTuple_zero, standardTuple_one, if_true, one_ne_zero, if_false, k₁, h5]
    at e₀ e₁ e₂ e₃
  rw [MeetCleanly, normalVectors_image_handleTwist hab 0 s he]
  -- the twist of a normal vector of the first handlebody
  have hm₁ {z : Γ → ℂ} := mem_normalParts_fst (z := z) hab h₁ hx hη₁
  have hm₂ {z : Γ → ℂ} := mem_normalParts_snd (z := z) hab h₂ hx hy hη₁ hη₂ hχ
  have hc {z : Γ → ℂ} (hz : IsCrossed χ z) : z (handle (standardTuple a b) 0) =
      (1 - (χ (b 0) : ℂ) ^ 2) * z (a 0) - (1 - ((χ (b 0) : ℂ) ^ 2) ^ 2) * z (b 0) := by
    rw [handle, hz.apply_commutator]
    simp only [standardTuple_zero, standardTuple_one, k₁, h5]
  generalize hβ : (χ (b 0) : ℂ) ^ 2 = q at *
  have hq1 : q - 1 ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h] at hq
    norm_num at hq
  constructor
  · rintro h rfl
    let w := crossedHom x η₁ ![1, 0] ∘ j₁
    have hw : IsCrossed χ w := fun γ δ => by
      rw [← hη₁]
      exact (congrArg _ (map_mul j₁ γ δ)).trans (isCrossed_crossedHom _ _ _ _ _)
    have w₀ : w (a 0) = 1 := by simp [w, hx, crossedHom_basis]
    have w₁ : w (b 0) = 0 := by simp [w, hx, crossedHom_basis]
    have w₂ : w (a 1) = 0 := by simp [w, hx, crossedHom_basis]
    have w₃ : w (b 1) = 1 := by simp [w, hx, crossedHom_basis]
    obtain ⟨k, hk⟩ := h.subset ⟨⟨w, hm₁.2 ⟨hw, w₂.trans w₁.symm, w₃.trans w₀.symm⟩, rfl⟩, hm₂.2
      ⟨hw.add (he.1.smul _), by
        simp only [hc hw, w₀, w₁, w₂, e₀, e₁, e₂]
        push_cast
        linear_combination -(q ^ 2 / 3 - 2 * q / 3 + 2 / 3) * hq, by
        simp only [hc hw, w₀, w₁, w₃, e₁, e₃]
        push_cast
        linear_combination (q ^ 2 / 3 - q + 1) * hq⟩⟩
    have h₁ := congrFun hk (a 1)
    have h₂ := congrFun hk (b 1)
    simp only [k₂, k₃, h5, hβ, w₂, w₃, e₂, e₃, mul_zero, add_zero, mul_eq_zero, hq1, or_false]
      at h₁ h₂
    simp [h₁] at h₂
  · intro hs
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨w, hw, rfl⟩, hz⟩
      obtain ⟨hw, w₁, w₂⟩ := hm₁.1 hw
      obtain ⟨-, -, z₂⟩ := hm₂.1 hz
      have hs' : 1 - 3 * (s : ℂ) ≠ 0 := fun h => hs (by
        have h1 : (s : ℂ) = (1 / 3 : ℝ) := by
          push_cast
          linear_combination -h / 3
        exact_mod_cast h1)
      simp only [hc hw, w₂, e₁, e₃] at z₂
      have hκ : (1 - q) * w (a 0) - (1 - q ^ 2) * w (b 0) = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left hs'
        linear_combination (1 - q) * z₂ - ((1 - q) * w (b 0) + s * ((1 - q) * w (a 0) -
          (1 - q ^ 2) * w (b 0)) * (q ^ 2 - 3 * q + 3)) * hq
      have hu : w (a 0) = (1 + q) * w (b 0) := by
        refine mul_left_cancel₀ hq1 ?_
        linear_combination -hκ
      have hκ' : w (handle (standardTuple a b) 0) = 0 := (hc hw).trans hκ
      refine ⟨w (b 0) / (q - 1), IsCrossed.ext_of_surjective (surjective_lift_standardTuple hab)
        ((isCrossed_sq_sub_one χ).smul _) (hw.add (he.1.smul _)) ?_⟩
      have h6 : w (b 0) / (q - 1) * (q - 1) = w (b 0) := div_mul_cancel₀ _ hq1
      have h7 : w (b 0) / (q - 1) * (q ^ 2 - 1) = w (a 0) := by
        rw [hu]
        linear_combination (q + 1) * h6
      rw [Prod.forall, Fin.forall_fin_two]
      simp only [Fin.forall_fin_two, standardTuple_zero, standardTuple_one, k₁, k₂, k₃, h5, hβ, h6,
        h7, hκ', w₁, w₂, mul_zero, zero_mul, add_zero]
      simp
    · rintro _ ⟨k, rfl⟩
      have hk : IsCrossed χ fun γ => k * ((χ γ : ℂ) ^ 2 - 1) := (isCrossed_sq_sub_one χ).smul k
      refine ⟨⟨_, hm₁.2 ⟨hk, by rw [k₂], by rw [k₃, k₁]⟩, ?_⟩, hm₂.2 ⟨hk, ?_, ?_⟩⟩
      · funext γ
        have h6 : k * ((χ (handle (standardTuple a b) 0) : ℂ) ^ 2 - 1) = 0 :=
          (hc hk).trans (by simp only [k₁, h5, hβ]; ring)
        change k * ((χ γ : ℂ) ^ 2 - 1) + s * (k * ((χ (handle _ 0) : ℂ) ^ 2 - 1)) * e γ = _
        rw [h6]
        simp
      · simp only [k₁, k₂, h5, hβ]
        linear_combination -k * (q - 1) * hq
      · simp only [k₃, h5, hβ]
        linear_combination k * (q - 1) * hq

end Words

/-- **The isotopy changes the correction term.**  In the splitting of genus two with these words the
twists along the curve `⁅a 0, b 0⁆` make the correction term of each class of order three smaller by
one. -/
theorem exists_correctionValues_handleTwist {c : FreeGroupBasis (Fin (2 * 2)) F} {p : F →* Γ}
    (hp : IsStandardGenerators (p ∘ evenTerms c) (p ∘ oddTerms c))
    (hx : j₁ (p (c 0)) = x 0 ∧ j₁ (p (c 1)) = x 1 ∧ j₁ (p (c 2)) = x 1 ∧ j₁ (p (c 3)) = x 0)
    (hy : j₂ (p (c 0)) = y 1 ∧ j₂ (p (c 1)) = y 0 ∧
      j₂ (p (c 2)) = y 0 * y 1 * (y 0)⁻¹ * (y 0)⁻¹ ∧ j₂ (p (c 3)) = (y 0)⁻¹)
    (hχ : abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂) (h1 : χ ≠ 1) :
    ∃ r, correctionValues c p j₁ j₂ (fun _ => 1) (RepSpace.mk (abelianRep χ)) = {r + 1} ∧
      correctionValues c p j₁ j₂ (handleTwist hp 0) (RepSpace.mk (abelianRep χ)) = {r} := by
  have hΦ := isStratifiedIsotopy_handleTwist hp 0
  obtain ⟨hp', -⟩ := surjective_and_ker_eq_of_isStandardGenerators c p hp
  have hR : p (commutatorProd (evenTerms c) (oddTerms c) 2) = 1 :=
    (map_commutatorProd _ _ _ _).trans hp.commutatorProd_eq_one
  have h₁ : Surjective j₁ := MonoidHom.range_eq_top.1 <| top_le_iff.1 <| by
    rw [← closure_range_freeGroupBasis x, Subgroup.closure_le, range_subset_iff,
      Fin.forall_fin_two]
    exact ⟨⟨_, hx.1⟩, _, hx.2.1⟩
  have h₂ : Surjective j₂ := MonoidHom.range_eq_top.1 <| top_le_iff.1 <| by
    rw [← closure_range_freeGroupBasis y, Subgroup.closure_le, range_subset_iff,
      Fin.forall_fin_two]
    exact ⟨⟨_, hy.2.1⟩, _, hy.1⟩
  have hχ' := (abelianRep_comp_mem_iff (Φ := fun _ => 1) .one hp').2 hχ
  obtain ⟨η₁, hη₁⟩ := exists_comp_eq_of_abelianRep_mem hp' h₁ hχ'.1
  obtain ⟨η₂, hη₂⟩ := exists_comp_eq_of_abelianRep_mem hp' h₂ hχ'.2
  have hη₁ : η₁.comp j₁ = χ := ((MonoidHom.cancel_right hp').1 hη₁).symm
  have hη₂ : η₂.comp j₂ = χ := ((MonoidHom.cancel_right hp').1 hη₂).symm
  obtain ⟨k₁, k₂, k₃, -⟩ :=
    characters_eq (a := p ∘ evenTerms c) (b := p ∘ oddTerms c) hx hy hη₁ hη₂
  have hb : χ ((p ∘ oddTerms c) 0) ≠ 1 := fun h => h1 <| hp.hom_ext_tuple <| funext fun k => by
    rw [h, inv_one] at k₁ k₃
    obtain ⟨i, l⟩ := k
    fin_cases i <;> fin_cases l
    exacts [k₁, h, k₂.trans h, k₃]
  have h := meetCleanly_handleTwist_iff hp h₁ h₂ hx hy hη₁ hη₂ hb
  have hv {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ) :
      ∃ r, IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id)
        (χ.comp p) r := by
    first
      | exact exists_isCorrectionTerm hΦ hp' hR h₁ h₂ x y ((abelianRep_comp_mem_iff hΦ hp').2 hχ)
      | exact exists_isCorrectionTerm hΦ hp' hR h₁ h₂ x y (by rw [hΦ.1]; exact hχ')
      | exact exists_isCorrectionTerm hΦ hp' hR h₁ h₂ x y hχ
      | exact exists_isCorrectionTerm hΦ c hp' hR h₁ h₂ x y hχ
      | exact exists_isCorrectionTerm hΦ c hp' hR h₁ h₂ x y (by rw [hΦ.1]; exact hχ')
      | exact exists_isCorrectionTerm hΦ c hp' hR h₁ h₂ x y
          ((abelianRep_comp_mem_iff hΦ hp').2 hχ)
      | ((first
          | apply exists_isCorrectionTerm
          | apply IsStratifiedIsotopy.exists_isCorrectionTerm
          | apply IsCorrectionTerm.exists
          | apply exists_correctionTerm) <;>
        first
          | assumption
          | exact (abelianRep_comp_mem_iff hΦ hp').2 hχ
          | (rw [hΦ.1]; exact hχ'))
  have ht {r r' : ℝ} (hr : IsCorrectionTerm c (fun _ => movedRestrictions p j₁
        (1 : Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ))) (movedRestrictions p j₂ id)
        (χ.comp p) r)
      (hr' : IsCorrectionTerm c (fun s => movedRestrictions p j₁ (handleTwist hp 0 s))
        (movedRestrictions p j₂ id) (χ.comp p) r') : r = r' + 1 :=
    IsCorrectionTerm.eq_add_one_of_twist hp' hp (T := ⟨_, _, hp, 0⟩) (fun _ => rfl)
      h₁ h₂ x y hχ (by norm_num) h hr hr'
  obtain ⟨r, hr⟩ := hv (Φ := fun _ => 1) .one
  obtain ⟨r', hr'⟩ := hv hΦ
  obtain rfl := ht hr hr'
  exact ⟨r', (correctionValues_eq_singleton_iff .one hp' h₁ h₂ x y).2 fun t =>
      ⟨fun h' => ht h' hr', by rintro rfl; exact hr⟩,
    (correctionValues_eq_singleton_iff hΦ hp' h₁ h₂ x y).2 fun t =>
      ⟨fun h' => (add_right_cancel (ht hr h')).symm, by rintro rfl; exact hr'⟩⟩

/-- The correction term depends on the isotopy. -/
theorem exists_isStratifiedIsotopy_correctionValues_ne :
    ∃ (j₁ j₂ : SurfaceGroup 2 →* FreeGroup (Fin 2))
      (Φ : ℝ → Equiv.Perm (SurfaceGroup 2 →* specialUnitaryGroup (Fin 2) ℂ))
      (x : RepSpace (SurfaceGroup 2)) (r : ℝ), IsStratifiedIsotopy Φ ∧
      correctionValues (FreeGroupBasis.ofFreeGroup (Fin (2 * 2)))
        (PresentedGroup.mk {boundaryWord 2}) j₁ j₂ (fun _ => 1) x = {r + 1} ∧
      correctionValues (FreeGroupBasis.ofFreeGroup (Fin (2 * 2)))
        (PresentedGroup.mk {boundaryWord 2}) j₁ j₂ Φ x = {r} := by
  have h : ∀ w : Fin (2 * 2) → FreeGroup (Fin 2), FreeGroup.lift w (boundaryWord 2) =
      w 0 * w 1 * (w 0)⁻¹ * (w 1)⁻¹ * (w 2 * w 3 * (w 2)⁻¹ * (w 3)⁻¹) := fun w => by
    rw [boundaryWord, ← Casson.map_commutatorWord]
    simp [commutatorWord, List.ofFn_succ]
  let x : Fin 2 → FreeGroup (Fin 2) := FreeGroup.of
  let j₁ : SurfaceGroup 2 →* _ := wordHom ![x 0, x 1, x 1, x 0] (by rw [h]; simp; group)
  let j₂ : SurfaceGroup 2 →* _ := wordHom ![x 1, x 0, x 0 * x 1 * (x 0)⁻¹ * (x 0)⁻¹, (x 0)⁻¹]
    (by rw [h]; simp; group)
  have hp := isStandardGenerators_surfaceGroup 2
  let ω : Circle := ZMod.toCircle (1 : ZMod 3)
  have hω : ω ^ 3 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    exact AddChar.map_zero_eq_one _
  let η₁ : FreeGroup (Fin 2) →* Circle := FreeGroup.lift ![ω⁻¹, ω]
  let η₂ : FreeGroup (Fin 2) →* Circle := FreeGroup.lift ![ω, ω⁻¹]
  have e₁ (k) : j₁ (PresentedGroup.mk {boundaryWord 2} (FreeGroup.of k)) =
      ![x 0, x 1, x 1, x 0] k := FreeGroup.lift_apply_of
  have e₂ (k) : j₂ (PresentedGroup.mk {boundaryWord 2} (FreeGroup.of k)) =
      ![x 1, x 0, x 0 * x 1 * (x 0)⁻¹ * (x 0)⁻¹, (x 0)⁻¹] k := FreeGroup.lift_apply_of
  have hη : η₂.comp j₂ = η₁.comp j₁ := PresentedGroup.ext fun k => by
    change η₂ (j₂ (PresentedGroup.mk _ _)) = η₁ (j₁ (PresentedGroup.mk _ _))
    rw [e₁, e₂]
    have : ω⁻¹ * ω⁻¹ = ω := by rw [← mul_inv, inv_eq_iff_mul_eq_one, ← hω, pow_succ, pow_two]
    fin_cases k <;> simp [η₁, η₂, x, this]
  obtain ⟨r, hr⟩ := exists_correctionValues_handleTwist (c := FreeGroupBasis.ofFreeGroup _)
    (x := FreeGroupBasis.ofFreeGroup _) (y := FreeGroupBasis.ofFreeGroup _) (j₁ := j₁) (j₂ := j₂)
    (p := PresentedGroup.mk {boundaryWord 2}) (χ := η₁.comp j₁) hp
    ⟨e₁ 0, e₁ 1, e₁ 2, e₁ 3⟩ ⟨e₂ 0, e₂ 1, e₂ 2, e₂ 3⟩
    ⟨⟨abelianRep η₁, rfl⟩, abelianRep η₂, congrArg abelianRep hη⟩ fun h1 => by
      have h2 := DFunLike.congr_fun h1 (PresentedGroup.mk {boundaryWord 2} (FreeGroup.of 1))
      rw [MonoidHom.comp_apply, e₁] at h2
      have h3 : ω = 1 := by simpa [η₁, x] using h2
      exact one_ne_zero (ZMod.injective_toCircle (h3.trans (AddChar.map_zero_eq_one _).symm))
  exact ⟨j₁, j₂, _, _, r, isStratifiedIsotopy_handleTwist hp 0, hr⟩

end ComparisonTheorems.Walker

end

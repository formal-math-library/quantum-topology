/-
The place of a measured or exchanged pair matters.
-/
import Canon.Lemmas.Anyon.FusionTreeWitness
import Canon.Lemmas.Anyon.LineProtocol

/-!
# Different pairs of three anyons

An anyon `x` with a component in the charge `1` and one in a non-trivial simple charge `t` gives a
state of three anyons of total charge `t` whose last two are in joint charge `1` for certain and
whose first two never are: the projections of the two pairs differ.  The exchange of the last two
fixes that state and the exchange of the first two moves it.

## Main results

* `Anyon.exists_adjacentProj_position`, `Anyon.exists_lineExchange_position`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- Some state of three anyons has its last two in joint charge `1` for certain and its first two
in joint charge `1` with probability zero. -/
theorem exists_adjacentProj_position (x t : C) [Simple t] (ht : IsEmpty (𝟙_ C ≅ t))
    (i₀ : 𝟙_ C ⟶ x) (p₀ : x ⟶ 𝟙_ C) (i₁ : t ⟶ x) (p₁ : x ⟶ t) (h₀ : i₀ ≫ p₀ = 𝟙 _)
    (h₁ : i₁ ≫ p₁ = 𝟙 _) :
    ∃ Φ : TotalState (chargeTensor (List.replicate 3 x)), Φ ≠ 0 ∧
      applyTotal (adjacentProj (SimpleClass.unit ℂ C) 1 (List.replicate 3 x)) Φ = Φ ∧
      applyTotal (adjacentProj (SimpleClass.unit ℂ C) 0 (List.replicate 3 x)) Φ = 0 := by
  classical
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso t
  obtain ⟨e₁⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  let u : SimpleClass C := SimpleClass.unit ℂ C
  have hu : chargeProj u (𝟙_ C) = 𝟙 _ := (cancel_epi e₁.hom).1
    ((comp_chargeProj _ e₁.hom).trans (Category.comp_id _).symm)
  have hut : chargeProj u t = 0 := (cancel_epi e.hom).1
    ((comp_chargeProj_of_ne (fun h => ht.false (eqToIso (congrArg SimpleClass.out h.symm) |>
      fun a => e₁.symm ≪≫ a ≪≫ e)) e.hom).trans Limits.comp_zero.symm)
  have hone : (i₀ ⊗ₘ i₀) ≫ chargeProj u (x ⊗ x) = i₀ ⊗ₘ i₀ := by
    rw [chargeProj_natural]
    refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
    rw [← cancel_mono (λ_ (𝟙_ C)).hom, ← chargeProj_natural, hu, Category.id_comp, Category.comp_id]
  have hzero : (i₁ ⊗ₘ i₀) ≫ chargeProj u (x ⊗ x) = 0 := by
    rw [chargeProj_natural]
    refine (congrArg (· ≫ _) ?_).trans Limits.zero_comp
    rw [← cancel_mono (ρ_ t).hom, ← chargeProj_natural, hut, Limits.comp_zero, Limits.zero_comp]
  let v : t ⟶ x ⊗ (x ⊗ (x ⊗ 𝟙_ C)) :=
    (ρ_ t).inv ≫ t ◁ (λ_ (𝟙_ C)).inv ≫ t ◁ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫
      (i₁ ⊗ₘ (i₀ ⊗ₘ (i₀ ⊗ₘ 𝟙 (𝟙_ C))))
  have hback : v ≫ x ◁ ((α_ x x (𝟙_ C)).inv ≫ chargeProj u (x ⊗ x) ▷ 𝟙_ C ≫
      (α_ x x (𝟙_ C)).hom) = v := by
    simp only [v, Category.assoc, ← id_tensorHom, ← tensorHom_id]
    rw [tensorHom_comp_tensorHom, Category.comp_id, associator_inv_naturality_assoc,
      tensorHom_comp_tensorHom_assoc ((i₀ ⊗ₘ i₀)), hone, Category.comp_id,
      ← associator_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id,
      tensorHom_comp_tensorHom_assoc]
  have hfront : v ≫ (α_ x x (x ⊗ 𝟙_ C)).inv ≫ chargeProj u (x ⊗ x) ▷ (x ⊗ 𝟙_ C) ≫
      (α_ x x (x ⊗ 𝟙_ C)).hom = 0 := by
    simp only [v, Category.assoc, ← tensorHom_id]
    rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc, hzero]
    simp
  have hv : v ≠ 0 := fun h => id_nonzero t <| by
    have h' := congrArg (· ≫ (p₁ ⊗ₘ (p₀ ⊗ₘ (p₀ ⊗ₘ 𝟙 (𝟙_ C)))) ≫
      t ◁ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ t ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ t).hom) h
    simpa only [v, Category.assoc, Limits.zero_comp, tensorHom_comp_tensorHom_assoc, h₀, h₁,
      Category.comp_id, id_tensorHom_id, Category.id_comp, whiskerLeft_inv_hom_assoc,
      tensorHom_comp_tensorHom, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id] using h'
  refine ⟨Pi.single (SimpleClass.mk t) (e.hom ≫ v), fun h => hv ?_, funext fun c => ?_,
    funext fun c => ?_⟩
  · have h' := congrFun h (SimpleClass.mk t)
    rw [Pi.single_eq_same] at h'
    exact (cancel_epi e.hom).1 (h'.trans Limits.comp_zero.symm)
  · by_cases hc : c = SimpleClass.mk t
    · subst hc
      simp only [applyTotal, Pi.single_eq_same]
      exact (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) hback)
    · simp only [applyTotal, Pi.single_eq_of_ne hc, Limits.zero_comp]
  · by_cases hc : c = SimpleClass.mk t
    · subst hc
      simp only [applyTotal, Pi.single_eq_same, Pi.zero_apply]
      exact (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) hfront).trans Limits.comp_zero)
    · simp only [applyTotal, Pi.single_eq_of_ne hc, Limits.zero_comp, Pi.zero_apply]

variable [BraidedCategory C]

omit [DaggerCategory C] [IsCStarFusion C] in
/-- Some state of three anyons is fixed by the exchange of the last two and not by that of the
first two. -/
theorem exists_lineExchange_position (x t : C) [Simple t] (i₀ : 𝟙_ C ⟶ x) (p₀ : x ⟶ 𝟙_ C)
    (i₁ : t ⟶ x) (p₁ : x ⟶ t) (h₀ : i₀ ≫ p₀ = 𝟙 _) (h₁ : i₁ ≫ p₁ = 𝟙 _) (h₀₁ : i₀ ≫ p₁ = 0) :
    ∃ Φ : TotalState (chargeTensor (List.replicate 3 x)), Φ ≠ 0 ∧
      applyTotal (lineExchange x (N := 3) 1 true) Φ = Φ ∧
      applyTotal (lineExchange x (N := 3) 0 true) Φ ≠ Φ := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso t
  have hex : ∀ i : Fin 2, lineExchange x (N := 3) i true ≍ (crossAt i.val [x, x, x]).hom := by
    intro i
    simp only [lineExchange, if_pos]
    obtain ⟨e', he⟩ := braidMor_σ i (fun _ : Fin 3 => x) (fun _ => x) (fun _ => rfl)
    rw [he]
    exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _))
  let v : t ⟶ x ⊗ (x ⊗ (x ⊗ 𝟙_ C)) :=
    (ρ_ t).inv ≫ t ◁ (λ_ (𝟙_ C)).inv ≫ t ◁ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫
      (i₁ ⊗ₘ (i₀ ⊗ₘ (i₀ ⊗ₘ 𝟙 (𝟙_ C))))
  have hone : (i₀ ⊗ₘ i₀) ≫ (β_ x x).hom = i₀ ⊗ₘ i₀ := by
    rw [BraidedCategory.braiding_naturality]
    refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
    simp [← unitors_equal]
  have hback : v ≫ x ◁ ((α_ x x (𝟙_ C)).inv ≫ (β_ x x).hom ▷ 𝟙_ C ≫
      (α_ x x (𝟙_ C)).hom) = v := by
    simp only [v, Category.assoc, ← id_tensorHom, ← tensorHom_id]
    rw [tensorHom_comp_tensorHom, Category.comp_id, associator_inv_naturality_assoc,
      tensorHom_comp_tensorHom_assoc (i₀ ⊗ₘ i₀), hone, Category.comp_id,
      ← associator_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id,
      tensorHom_comp_tensorHom_assoc]
  have hfront : v ≫ ((α_ x x (x ⊗ 𝟙_ C)).inv ≫ (β_ x x).hom ▷ (x ⊗ 𝟙_ C) ≫
      (α_ x x (x ⊗ 𝟙_ C)).hom) ≠ v := fun h => id_nonzero t <| by
    have h' := congrArg (· ≫ (p₁ ⊗ₘ (p₀ ⊗ₘ (p₀ ⊗ₘ 𝟙 (𝟙_ C)))) ≫
      t ◁ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ t ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ t).hom) h
    simp only [v, Category.assoc, ← tensorHom_id] at h'
    rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      BraidedCategory.braiding_naturality, Category.comp_id, ← associator_naturality_assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.assoc,
      tensorHom_comp_tensorHom, h₀₁] at h'
    simpa only [MonoidalPreadditive.zero_tensor, Limits.comp_zero, Limits.zero_comp, h₀, h₁,
      Category.comp_id, tensorHom_comp_tensorHom,
      id_tensorHom_id, whiskerLeft_inv_hom_assoc, ← whiskerLeft_comp_assoc, whiskerLeft_id,
      Category.id_comp, Iso.inv_hom_id, eq_comm] using h'
  have hv : v ≠ 0 := fun h => hfront (by simp [h])
  refine ⟨Pi.single (SimpleClass.mk t) (e.hom ≫ v), fun h => ?_, funext fun c => ?_, fun h => ?_⟩
  · have h' := congrFun h (SimpleClass.mk t)
    rw [Pi.single_eq_same] at h'
    exact hv ((cancel_epi e.hom).1 (h'.trans Limits.comp_zero.symm))
  · by_cases hc : c = SimpleClass.mk t
    · subst hc
      simp only [applyTotal, Pi.single_eq_same, eq_of_heq (hex 1)]
      exact (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) hback)
    · simp only [applyTotal, Pi.single_eq_of_ne hc, Limits.zero_comp]
  · have h' := congrFun h (SimpleClass.mk t)
    simp only [applyTotal, Pi.single_eq_same, eq_of_heq (hex 0)] at h'
    exact hfront ((cancel_epi e.hom).1 ((Category.assoc _ _ _).symm.trans h'))

end Anyon

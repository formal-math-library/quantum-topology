import Canon.Lemmas.ComplementaryLemmas.Koszul.Cochain

/-!
# Mapping cones of complexes with an action of the Koszul complex
-/

open CategoryTheory Limits CochainComplex CochainComplex.HomComplex

namespace ComplementaryLemmas.Koszul

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {C : Type*} [Category C] [Preadditive C] [Linear k C]

/-- Natural endomorphisms of the identity commute with cochains. -/
theorem natEnd_comp_cochain (a : 𝟭 C ⟶ 𝟭 C) {K L : CochainComplex C ℤ} {n : ℤ}
    (z : Cochain K L n) :
    (Cochain.ofHom (CochainComplex.natEnd a K)).comp z (zero_add n) =
      z.comp (Cochain.ofHom (CochainComplex.natEnd a L)) (add_zero n) := by
  refine Cochain.ext _ _ fun p q h => ?_
  rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.ofHom_v]
  exact (a.naturality (z.v p q h)).symm

variable [HasBinaryBiproducts C] {ρ : V →ₗ[k] (𝟭 C ⟶ 𝟭 C)} {F G : KoszulModule ρ} (φ : F ⟶ G)

/-- The action on a mapping cone: minus the action on the shifted source, and the action on the
target. -/
noncomputable def coneAct (x : V) : Cochain (mappingCone φ.1) (mappingCone φ.1) (-1) :=
  mappingCone.descCochain φ.1
    (-(act F x).comp (mappingCone.inl φ.1) (by lia : (-1 : ℤ) + (-1) = -2))
    ((act G x).comp (Cochain.ofHom (mappingCone.inr φ.1)) (add_zero (-1))) (by lia)

/-- The differential of the action of a vector `x` on a mapping cone is `ρ(x)`. -/
theorem δ_coneAct (x : V) :
    δ (-1) 0 (coneAct φ x) =
      Cochain.ofHom (CochainComplex.natEnd (ρ x) (mappingCone φ.1)) := by
  have h₁ : δ (-2) (-1) (-(act F x).comp (mappingCone.inl φ.1) (by lia : (-1 : ℤ) + (-1) = -2)) +
      (0 : ℤ).negOnePow • (Cochain.ofHom φ.1).comp
        ((act G x).comp (Cochain.ofHom (mappingCone.inr φ.1)) (add_zero (-1))) (zero_add (-1)) =
      (Cochain.ofHom (CochainComplex.natEnd (ρ x) F.complex)).comp (mappingCone.inl φ.1)
        (zero_add (-1)) := by
    rw [δ_neg, δ_comp _ _ (by lia : (-1 : ℤ) + (-1) = -2) 0 0 (-1) (by lia) (by lia) (by lia),
      mappingCone.δ_inl, δ_act, Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain,
      ← Cochain.comp_assoc_of_first_is_zero_cochain, act_comp_hom, Int.negOnePow_zero, one_smul,
      Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]
    abel
  have h₂ : δ (-1) 0 ((act G x).comp (Cochain.ofHom (mappingCone.inr φ.1)) (add_zero (-1))) =
      (Cochain.ofHom (CochainComplex.natEnd (ρ x) G.complex)).comp
        (Cochain.ofHom (mappingCone.inr φ.1)) (zero_add 0) := by
    rw [δ_comp_ofHom, δ_act]
  rw [coneAct, mappingCone.δ_descCochain _ _ _ _ _ (by lia), h₁, h₂, natEnd_comp_cochain,
    natEnd_comp_cochain, ← Cochain.comp_assoc_of_third_is_zero_cochain,
    ← Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.add_comp, mappingCone.id,
    Cochain.id_comp]

/-- The action of a vector on a mapping cone has square zero. -/
theorem coneAct_comp_coneAct (x : V) :
    (coneAct φ x).comp (coneAct φ x) (by lia : (-1 : ℤ) + (-1) = -2) = 0 := by
  refine Cochain.ext _ _ fun p q h => ?_
  have hF := Cochain.congr_v (act_comp_act F x) (p + 1) (p - 1) (by lia)
  have hG := Cochain.congr_v (act_comp_act G x) p q h
  rw [Cochain.comp_v _ _ _ (p + 1) p (p - 1) (by lia) (by lia), Cochain.zero_v] at hF
  rw [Cochain.comp_v _ _ _ p (p - 1) q (by lia) (by lia), Cochain.zero_v] at hG ⊢
  refine mappingCone.ext_from φ.1 (p + 1) p rfl ?_ ?_
  · rw [coneAct, comp_zero, mappingCone.inl_v_descCochain_v_assoc, Cochain.neg_v,
      Cochain.comp_v _ _ _ (p + 1) p (p - 1) (by lia) (by lia), Preadditive.neg_comp,
      Category.assoc, mappingCone.inl_v_descCochain_v, Cochain.neg_v,
      Cochain.comp_v _ _ _ p (p - 1) q (by lia) (by lia), Preadditive.comp_neg, reassoc_of% hF,
      zero_comp, neg_zero, neg_zero]
  · rw [coneAct, comp_zero, mappingCone.inr_f_descCochain_v_assoc, Cochain.comp_zero_cochain_v,
      Cochain.ofHom_v, Category.assoc, mappingCone.inr_f_descCochain_v,
      Cochain.comp_zero_cochain_v, reassoc_of% hG, zero_comp]

/-- The mapping cone of a morphism of complexes with an action. -/
noncomputable def cone : KoszulModule ρ :=
  ofCochain (mappingCone φ.1) (coneAct φ) (δ_coneAct φ)
    (fun x y => by
      simp only [coneAct, mappingCone.descCochain, act_add, Cochain.add_comp, Cochain.comp_add,
        neg_add]
      abel)
    (fun c x => by
      simp only [coneAct, mappingCone.descCochain, act_smul, Cochain.smul_comp, Cochain.comp_smul,
        smul_add, smul_neg, Cochain.comp_neg])
    (coneAct_comp_coneAct φ)

/-- The action on the mapping cone. -/
theorem act_cone (x : V) : act (cone φ) x = coneAct φ x :=
  act_ofCochain _ _ _ _ _ _ x

end ComplementaryLemmas.Koszul

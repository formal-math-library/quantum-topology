/-
The Hamiltonian reduction is not the algebra of endomorphisms for every object at a marked point.
-/
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Compact
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.RelativeTensor

/-!
# A Hamiltonian reduction that is not an algebra of endomorphisms

Let `O` be an object of a module category over the graded vector spaces whose endomorphisms are the
scalars, as the distinguished object of the sphere without a point.  Then the Hamiltonian reduction
of the internal endomorphisms of `O` with those of `N` is not for every compact graded vector space
`N` with an automorphism the algebra of endomorphisms of the image of `N` under a given right exact
functor `i`; there is not even a linear bijection.

Let `R` be the group algebra of the integers and `K` its quotient at the character by which the
coend algebra acts on `O`.  The reduction for `N = K ⊞ R` has dimension at most three, as there is
no map from `K` to `R`.  The image of `K` is a quotient of that of `R`.  If it is not zero and the
endomorphisms of the image of `K ⊞ R` have dimension at most three, those of the image of `R` are
scalars and there is no map from the image of `K` to that of `R`; but then the two images are
isomorphic.  So the image of `K` is zero, and the reduction for `N = K` is not.

* `GradedShift.id_map_character_eq_zero`: this argument for a right exact functor.
* `GradedShift.exists_isEmpty_end_linearEquiv`: this theorem.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction FurtherNotions.ModuliAlgebra
open scoped MonObj MonoidAlgebra

noncomputable section

namespace FactorizationHomology.GradedShift

attribute [local instance] gradedBraided loopsAction

section Unit

universe u

variable {M : Type u} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalRightAction Graded M]
  {O : M} [(actionLeft Graded O).IsLeftAdjoint] [(actionLeft Graded O).Linear ℂ]

/-- When the endomorphisms of `O` are the scalars, so are the internal ones of degree `0`. -/
theorem exists_eq_smul_one_internalEnd
    (hO : ∀ f : O ⟶ O, ∃ z : ℂ, f = z • 𝟙 O) {b : (internalEnd (A := Graded) O).X.obj.V}
    (hb : b ∈ (internalEnd (A := Graded) O).X.obj.weight 0) :
    ∃ z : ℂ, b = z • (1 : Carrier (internalEnd (A := Graded) O).X) := by
  obtain ⟨z, hz⟩ := hO ((ρᵣ O).inv ≫ O ⊴ᵣ ofUnit hb ≫ internalHomEv O O)
  have h : ofUnit hb = z • η[(internalEnd O).X] := hom_ext_evaluation O (by
    refine ((Iso.inv_comp_eq _).1 hz).trans ?_
    rw [show O ⊴ᵣ (z • η[(internalEnd O).X]) = z • O ⊴ᵣ η[(internalEnd O).X] from
      (actionLeft Graded O).map_smul z _]
    refine ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg (z • ·) ?_)).trans
      (Linear.smul_comp _ _ _ z _ _).symm
    exact (Category.comp_id _).trans (one_evaluation O).symm)
  exact ⟨z, (one_smul ℂ b).symm.trans (LinearMap.congr_fun (congrArg lin h) (1 : ℂ))⟩

theorem one_internalEnd_ne_zero (hO : 𝟙 O ≠ 0) :
    (1 : Carrier (internalEnd (A := Graded) O).X) ≠ 0 := fun h => by
  have h1 : η[(internalEnd O).X] = (0 : ℂ) • (0 : 𝟙_ Graded ⟶ (internalEnd O).X) :=
    lin_ext (LinearMap.ext_ring (h.trans (zero_smul ℂ _).symm))
  have h2 := one_evaluation (A := Graded) O
  rw [h1, show O ⊴ᵣ ((0 : ℂ) • _) = _ from (actionLeft Graded O).map_smul _ _, zero_smul] at h2
  have h3 : (ρᵣ[Graded] O).hom = 0 := h2.symm.trans zero_comp
  exact hO (by rw [← (ρᵣ[Graded] O).inv_hom_id, h3, comp_zero])

end Unit

section Sum

universe v u

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D]

/-- The morphisms between two summands are part of the endomorphisms of the sum. -/
theorem finite_and_finrank_add_le {X Y T : D} {iX : X ⟶ T} {pX : T ⟶ X} {iY : Y ⟶ T} {pY : T ⟶ Y}
    (hX : iX ≫ pX = 𝟙 X) (hY : iY ≫ pY = 𝟙 Y) (hXY : iX ≫ pY = 0) (hYX : iY ≫ pX = 0)
    [Module.Finite ℂ (T ⟶ T)] :
    (Module.Finite ℂ (X ⟶ X) ∧ Module.Finite ℂ (X ⟶ Y) ∧ Module.Finite ℂ (Y ⟶ X) ∧
      Module.Finite ℂ (Y ⟶ Y)) ∧
    Module.finrank ℂ (X ⟶ X) + Module.finrank ℂ (X ⟶ Y) + Module.finrank ℂ (Y ⟶ X) +
      Module.finrank ℂ (Y ⟶ Y) ≤ Module.finrank ℂ (T ⟶ T) := by
  let Ψ : ((X ⟶ X) × (X ⟶ Y)) × (Y ⟶ X) × (Y ⟶ Y) →ₗ[ℂ] (T ⟶ T) :=
    { toFun := fun m => pX ≫ (m.1.1 ≫ iX + m.1.2 ≫ iY) + pY ≫ (m.2.1 ≫ iX + m.2.2 ≫ iY)
      map_add' := fun m n => by
        simp only [Prod.fst_add, Prod.snd_add, Preadditive.add_comp, Preadditive.comp_add]
        abel
      map_smul' := fun z m => by
        simp only [Prod.smul_fst, Prod.smul_snd, Linear.smul_comp, Linear.comp_smul, smul_add,
          Preadditive.comp_add, RingHom.id_apply] }
  have hΨ : Function.Injective Ψ := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun m hm => ?_)
    have hm' : pX ≫ (m.1.1 ≫ iX + m.1.2 ≫ iY) + pY ≫ (m.2.1 ≫ iX + m.2.2 ≫ iY) = 0 := hm
    have h1 := congrArg (fun f => iX ≫ f ≫ pX) hm'
    have h2 := congrArg (fun f => iX ≫ f ≫ pY) hm'
    have h3 := congrArg (fun f => iY ≫ f ≫ pX) hm'
    have h4 := congrArg (fun f => iY ≫ f ≫ pY) hm'
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, hX, hY, hXY, hYX,
      reassoc_of% hX, reassoc_of% hY, reassoc_of% hXY, reassoc_of% hYX, comp_zero, zero_comp,
      Category.comp_id, add_zero, zero_add] at h1 h2 h3 h4
    exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
  have h0 : Module.Finite ℂ (((X ⟶ X) × (X ⟶ Y)) × (Y ⟶ X) × (Y ⟶ Y)) := .of_injective Ψ hΨ
  have h1 : Module.Finite ℂ ((X ⟶ X) × (X ⟶ Y)) :=
    .of_surjective (LinearMap.fst ℂ _ ((Y ⟶ X) × (Y ⟶ Y))) Prod.fst_surjective
  have h2 : Module.Finite ℂ ((Y ⟶ X) × (Y ⟶ Y)) :=
    .of_surjective (LinearMap.snd ℂ ((X ⟶ X) × (X ⟶ Y)) _) Prod.snd_surjective
  have hXX : Module.Finite ℂ (X ⟶ X) :=
    .of_surjective (LinearMap.fst ℂ _ (X ⟶ Y)) Prod.fst_surjective
  have hXY : Module.Finite ℂ (X ⟶ Y) :=
    .of_surjective (LinearMap.snd ℂ (X ⟶ X) _) Prod.snd_surjective
  have hYX : Module.Finite ℂ (Y ⟶ X) :=
    .of_surjective (LinearMap.fst ℂ _ (Y ⟶ Y)) Prod.fst_surjective
  have hYY : Module.Finite ℂ (Y ⟶ Y) :=
    .of_surjective (LinearMap.snd ℂ (Y ⟶ X) _) Prod.snd_surjective
  refine ⟨⟨hXX, hXY, hYX, hYY⟩, ?_⟩
  have := LinearMap.finrank_le_finrank_of_injective hΨ
  rwa [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, ← add_assoc] at this

variable (χ : Multiplicative ℤ →* ℂ)

/-- A right exact functor is zero on the character when the endomorphisms of the image of its sum
with the group algebra have dimension at most `3`. -/
theorem id_map_character_eq_zero (F : Reps ⥤ D) [F.Additive] [F.Linear ℂ]
    [PreservesColimitsOfShape WalkingParallelPair F]
    [Module.Finite ℂ (F.obj (total χ) ⟶ F.obj (total χ))]
    (h3 : Module.finrank ℂ (F.obj (total χ) ⟶ F.obj (total χ)) ≤ 3) :
    𝟙 (F.obj (character χ)) = 0 := by
  let X := F.obj regular
  let Y := F.obj (character χ)
  let q : X ⟶ Y := F.map (toCharacter χ)
  let s : X ⟶ X := F.map (difference χ regular)
  have hsq : s ≫ q = 0 := by rw [← F.map_comp, difference_comp_toCharacter, F.map_zero]
  have hc : IsColimit (CokernelCofork.ofπ q hsq) :=
    CokernelCofork.mapIsColimit _ (exact_toCharacter χ).gIsCokernel F
  have hq : Epi q := epi_of_isColimit_cofork hc
  obtain ⟨⟨hXX, hXY, hYX, hYY⟩, hle⟩ := finite_and_finrank_add_le (X := X) (Y := Y)
    (T := F.obj (total χ)) (iX := F.map biprod.inr) (pX := F.map biprod.snd)
    (iY := F.map biprod.inl) (pY := F.map biprod.fst)
    (by rw [← F.map_comp, biprod.inr_snd, F.map_id])
    (by rw [← F.map_comp, biprod.inl_fst, F.map_id])
    (by rw [← F.map_comp, biprod.inr_fst, F.map_zero])
    (by rw [← F.map_comp, biprod.inl_snd, F.map_zero])
  by_contra hY
  have hq0 : q ≠ 0 := fun h => hY ((cancel_epi q).1 (by rw [h, zero_comp, zero_comp]))
  have hX : 𝟙 X ≠ 0 := fun h => hq0 (by rw [← Category.id_comp q, h, zero_comp])
  have h1 : 0 < Module.finrank ℂ (X ⟶ X) := Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hX⟩
  have h2 : 0 < Module.finrank ℂ (X ⟶ Y) := Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hq0⟩
  have h4 : 0 < Module.finrank ℂ (Y ⟶ Y) := Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hY⟩
  have h5 : Module.finrank ℂ (X ⟶ X) = 1 := by omega
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 X) hX).1 h5 s
  have hz0 : z = 0 := by
    refine (smul_eq_zero.1 ?_).resolve_right hq0
    rw [← hsq, ← hz, Linear.smul_comp, Category.id_comp]
  obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hc (𝟙 X)
    (by rw [← hz, hz0, zero_smul, zero_comp])
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact hX (hl.symm.trans comp_zero)
  have h6 : 0 < Module.finrank ℂ (Y ⟶ X) := Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hl0⟩
  omega

end Sum

variable [HasCoequalizers Graded] [∀ X : Graded, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Graded, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {F : BraidedCategory.CoendAlgebra Graded}

/-- **Our formalisation of the Hamiltonian reduction fails in Lean for some compact object**: the endomorphisms of its image are
not even in linear bijection with the invariants of the relative tensor product. -/
theorem exists_isEmpty_end_linearEquiv {M : Type*} [Category.{0} M] [Preadditive M] [Linear ℂ M]
    [MonoidalRightAction Graded M] {O : M} [(actionLeft Graded O).IsLeftAdjoint]
    [(actionLeft Graded O).Linear ℂ] (hO : 𝟙 O ≠ 0)
    (hO' : ∀ f : O ⟶ O, ∃ z : ℂ, f = z • 𝟙 O) {D : Type*} [Category D] [Preadditive D] [Linear ℂ D]
    (i : (Loops ⥤ Graded) ⥤ D) [i.Additive] [i.Linear ℂ]
    [PreservesColimitsOfShape WalkingParallelPair i] (φ : F.toMon ⟶ internalEnd (A := Graded) O) :
    ∃ N : Loops ⥤ Graded, IsFinitelyPresentable.{0} N ∧
      ∀ (_ : (actionLeft Graded N).IsLeftAdjoint)
        (ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd (A := Graded) N)),
        IsMomentMap F N monodromy.aut ρ.hom →
          IsEmpty (End (i.obj N) ≃ₗ[ℂ] (𝟙_ Graded ⟶ (Bimod.relTensor φ ρ).X)) := by
  by_contra! H
  have hB := fun b => exists_eq_smul_one_internalEnd (b := b) hO'
  have hB1 := one_internalEnd_ne_zero hO
  obtain ⟨χ, hφ⟩ := exists_character φ hB hB1
  obtain ⟨_, ρ, hρ, ⟨e⟩⟩ := H (inZero.obj (character χ)) inferInstance
  obtain ⟨_, ρ', hρ', ⟨e'⟩⟩ := H (inZero.obj (total χ)) inferInstance
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_surjective_invariants hρ' hφ hB
  obtain ⟨hfin, h3⟩ := finite_and_finrank_le χ hΦ fun f => by
    rw [difference, Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, map_sub, map_smul,
      hΦ', sub_self]
  have hfin' : Module.Finite ℂ ((inZero ⋙ i).obj (total χ) ⟶ (inZero ⋙ i).obj (total χ)) :=
    Module.Finite.equiv e'.symm
  have h0 : 𝟙 (i.obj (inZero.obj (character χ))) = 0 :=
    id_map_character_eq_zero χ (inZero ⋙ i) (e'.finrank_eq.trans_le h3)
  refine relTensorOne_ne_zero hρ hφ hB1 (f := LinearMap.id) (v := (1 : ℂ)) rfl
    (fun n w => congrArg (fun g => χ g * w) (inv_inv (Multiplicative.ofAdd n))) ?_
  have h1 : e.symm (Bimod.relTensorOne φ ρ) = 0 :=
    (Category.id_comp _).symm.trans ((congrArg (· ≫ _) h0).trans zero_comp)
  exact (e.apply_symm_apply _).symm.trans ((congrArg e h1).trans (map_zero e))

end FactorizationHomology.GradedShift

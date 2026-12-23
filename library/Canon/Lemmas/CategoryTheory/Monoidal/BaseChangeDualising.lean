import Canon.Lemmas.CategoryTheory.Monoidal.BaseChangeProjection
import Canon.Lemmas.CategoryTheory.Monoidal.DualOfRetract
import Canon.Lemmas.CategoryTheory.Monoidal.DualOfUniversalPairings
import Canon.Lemmas.CategoryTheory.Monoidal.ExchangeProjection
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Base change of the dualising object

Let `P ⊣ R ⊣ S` be adjunctions with `P` monoidal and with the projection formula. The object
`D = S 1` is a dual of `R 1` relative to the trace `R D ⟶ 1`: maps from `P c` to it are maps from
`c ⊗ R 1` to the unit. If `R 1` has a dual, this property is kept by a monoidal base change, so the
dualising object of the base change is the base change of the dualising object.

## Main results

* `CategoryTheory.Adjunction.bijective_squareTrace`: base change of relative duals.
* `CategoryTheory.Adjunction.isIso_homEquiv_squareTrace`: base change of the dualising object.
* `CategoryTheory.Adjunction.exists_exactPairing_of_iso_map`: duals of dualising objects.
-/

namespace CategoryTheory.Adjunction

open Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
  {P : A ⥤ B} {Q : A ⥤ A'} {P' : A' ⥤ B'} {Q' : B ⥤ B'}
  [P.Monoidal] [Q.Monoidal] [P'.Monoidal] [Q'.Monoidal]
  {R : B ⥤ A} {R' : B' ⥤ A'}

section

variable (adjP : P ⊣ R) {D : B} (ε : R.obj D ⟶ 𝟙_ A)

/-- The pairing of the values at an object and at the unit of a right adjoint of a monoidal functor,
from a map of the first to the unit. -/
def tracePairing : R.obj D ⊗ R.obj (𝟙_ B) ⟶ 𝟙_ A :=
  adjP.homEquiv _ _ (δ P _ _ ≫ (adjP.counit.app D ⊗ₘ adjP.counit.app (𝟙_ B)) ≫ (ρ_ D).hom) ≫ ε

variable {ε} in
/-- The pairing is universal if the map is so and the projection formula holds. -/
theorem isTransposeUniversal_tracePairing
    (hε : ∀ c, Function.Bijective fun g : c ⟶ D => R.map g ≫ ε)
    [∀ c, IsIso (adjP.projectionMap c (𝟙_ B))] : IsTransposeUniversal (adjP.tracePairing ε) := by
  intro c
  let i : c ⊗ R.obj (𝟙_ B) ≅ R.obj (P.obj c) :=
    asIso (adjP.projectionMap c (𝟙_ B)) ≪≫ R.mapIso (ρ_ _)
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((i.symm.homFromEquiv.bijective.comp (hε (P.obj c))).comp (adjP.homEquiv c D).symm.bijective)
  change i.hom ≫ R.map ((adjP.homEquiv c D).symm g) ≫ ε = _
  dsimp only [i, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
  rw [projectionMap, tracePairing, ← assoc, ← assoc, assoc _ (R.map _) (R.map _), ← R.map_comp,
    ← adjP.homEquiv_naturality_right, ← adjP.homEquiv_naturality_left, adjP.homEquiv_counit]
  congr 2
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [← δ_natural_left_assoc, tensorHom_def', assoc, assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality, rightUnitor_naturality_assoc]

end

variable (adjP : P ⊣ R) (adjP' : P' ⊣ R') (e : Q ⋙ P' ≅ P ⋙ Q') {D : B}

/-- The trace of the base change of a relative dual. -/
noncomputable def squareTrace [IsIso (exchangeMap adjP adjP' e.hom D)] (ε : R.obj D ⟶ 𝟙_ A) :
    R'.obj (Q'.obj D) ⟶ 𝟙_ A' :=
  inv (exchangeMap adjP adjP' e.hom D) ≫ Q.map ε ≫ η Q

/-- **Base change of relative duals.** -/
theorem bijective_squareTrace [NatTrans.IsMonoidal e.hom] {ε : R.obj D ⟶ 𝟙_ A}
    (hε : ∀ c, Function.Bijective fun g : c ⟶ D => R.map g ≫ ε)
    [∀ c, IsIso (adjP.projectionMap c (𝟙_ B))] {V : A} [ExactPairing (R.obj (𝟙_ B)) V]
    [IsIso (exchangeMap adjP adjP' e.hom D)] [IsIso (exchangeMap adjP adjP' e.hom (𝟙_ B))]
    [∀ b, IsIso (adjP'.projectionMap b (Q'.obj (𝟙_ B)))] (b : A') :
    Function.Bijective fun f : P'.obj b ⟶ Q'.obj D => R'.map f ≫ squareTrace adjP adjP' e ε := by
  obtain ⟨E, hE⟩ := exists_exactPairing_of_pairingAt (adjP.tracePairing ε) fun W =>
    (adjP.isTransposeUniversal_tracePairing hε).pairingAt_of_exactPairing (d := V) W
  let := Functor.Monoidal.mapExactPairing Q (R.obj (𝟙_ B)) (R.obj D)
  have h : IsTransposeUniversal (mapUnitPairing Q (adjP.tracePairing ε)) := by
    refine (isTransposeUniversal_pairingAt (Q.obj (R.obj (𝟙_ B))) (Q.obj (R.obj D)) (𝟙_ A')).of_iso
      (λ_ _).inv (𝟙 _) ?_
    rw [pairingAt_unit, comp_id, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      id_comp, ← hE]
    rfl
  let c : P.obj (R.obj D) ⟶ D := adjP.counit.app D
  let c₁ : P.obj (R.obj (𝟙_ B)) ⟶ 𝟙_ B := adjP.counit.app (𝟙_ B)
  let θ := δ P _ _ ≫ (c ⊗ₘ c₁) ≫ (ρ_ D).hom
  let w : P'.obj (Q.obj (R.obj D)) ⟶ Q'.obj (P.obj (R.obj D)) := e.hom.app (R.obj D)
  let w₁ : P'.obj (Q.obj (R.obj (𝟙_ B))) ⟶ Q'.obj (P.obj (R.obj (𝟙_ B))) := e.hom.app (R.obj (𝟙_ B))
  let x := exchangeMap adjP adjP' e.hom D
  have := adjP.isIso_tensor_baseChange adjP' e.hom b (𝟙_ B)
  let i : b ⊗ Q.obj (R.obj (𝟙_ B)) ≅ R'.obj (P'.obj b) :=
    asIso (adjP'.homEquiv (b ⊗ Q.obj (R.obj (𝟙_ B))) (P'.obj b ⊗ Q'.obj (𝟙_ B))
      (δ P' b (Q.obj (R.obj (𝟙_ B))) ≫ P'.obj b ◁ (w₁ ≫ Q'.map c₁))) ≪≫
    R'.mapIso (whiskerLeftIso _ (Functor.Monoidal.εIso Q').symm) ≪≫ R'.mapIso (ρ_ _)
  refine (Function.Bijective.of_comp_iff' i.symm.homFromEquiv.bijective _).1 ?_
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    (((h b).comp (asIso x).symm.homToEquiv.bijective).comp
      (adjP'.homEquiv b (Q'.obj D)).bijective)
  obtain ⟨g, rfl⟩ : ∃ g : b ⟶ Q.obj (R.obj D), P'.map g ≫ w ≫ Q'.map c = f :=
    ⟨adjP'.homEquiv b _ f ≫ inv x, by
      have hx : (adjP'.homEquiv _ _).symm x = w ≫ Q'.map c := Equiv.symm_apply_apply _ _
      rw [← hx, ← adjP'.homEquiv_naturality_left_symm, assoc, IsIso.inv_hom_id, comp_id,
        Equiv.symm_apply_apply]⟩
  have hf : adjP'.homEquiv b (Q'.obj D) (P'.map g ≫ w ≫ Q'.map c) = g ≫ x :=
    adjP'.homEquiv_naturality_left g (w ≫ Q'.map c)
  have hθ : P.map (adjP.homEquiv _ _ θ) ≫ c = θ :=
    (adjP.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have ht := app_tensor_comp_δ e.hom (R.obj D) (R.obj (𝟙_ B))
  have hn := e.hom.naturality (adjP.homEquiv _ _ θ)
  have key : g ▷ _ ≫ μ Q _ _ ≫ Q.map (adjP.homEquiv _ _ θ) ≫ x =
      i.hom ≫ R'.map (P'.map g ≫ w ≫ Q'.map c) := by
    have hi : i.hom ≫ R'.map (P'.map g ≫ w ≫ Q'.map c) = adjP'.homEquiv _ _ (δ P' _ _ ≫
        P'.obj b ◁ (w₁ ≫ Q'.map c₁ ≫ η Q') ≫ (ρ_ _).hom ≫ P'.map g ≫ w ≫ Q'.map c) := by
      simp only [i, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, assoc, ← R'.map_comp]
      rw [← adjP'.homEquiv_naturality_right]
      simp
    rw [hi]
    apply (adjP'.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    have hx : (adjP'.homEquiv _ _).symm x = w ≫ Q'.map c := Equiv.symm_apply_apply _ _
    rw [adjP'.homEquiv_naturality_left_symm, adjP'.homEquiv_naturality_left_symm,
      adjP'.homEquiv_naturality_left_symm, hx]
    dsimp only [Functor.comp_obj, Functor.comp_map] at hn ht
    have hρ : Q'.map θ = Q'.map (δ P (R.obj D) (R.obj (𝟙_ B))) ≫ δ Q' _ _ ≫
        (Q'.map c ⊗ₘ Q'.map c₁) ≫ Q'.obj D ◁ η Q' ≫ (ρ_ _).hom := by
      rw [Q'.map_comp, Q'.map_comp, Functor.Monoidal.map_rightUnitor, ← δ_natural_assoc]
    rw [reassoc_of% hn, ← Q'.map_comp, hθ, hρ, reassoc_of% ht, ← P'.map_comp_assoc (μ Q _ _),
      Functor.Monoidal.μ_δ, P'.map_id, id_comp, ← δ_natural_left_assoc]
    refine congrArg (_ ≫ ·) ?_
    change P'.map g ▷ _ ≫ (w ⊗ₘ w₁) ≫ _ = _
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, id_comp, comp_id]
    rw [tensorHom_def', assoc, rightUnitor_naturality]
    simp
  change (adjP'.homEquiv b (Q'.obj D) (P'.map g ≫ w ≫ Q'.map c) ≫ inv x) ▷ _ ≫ _ =
    i.hom ≫ R'.map _ ≫ _
  rw [hf, assoc, IsIso.hom_inv_id, comp_id, ← reassoc_of% key, mapUnitPairing, tracePairing,
    squareTrace, IsIso.hom_inv_id_assoc, Q.map_comp, assoc]

variable {S : A ⥤ B} {S' : A' ⥤ B'} (adjS : R ⊣ S) (adjS' : R' ⊣ S')

/-- **Base change of the dualising object.** -/
theorem isIso_homEquiv_squareTrace [NatTrans.IsMonoidal e.hom] [R'.ReflectsIsomorphisms]
    [∀ c, IsIso (adjP.projectionMap c (𝟙_ B))] {V : A} [ExactPairing (R.obj (𝟙_ B)) V]
    [IsIso (exchangeMap adjP adjP' e.hom (S.obj (𝟙_ A)))]
    [IsIso (exchangeMap adjP adjP' e.hom (𝟙_ B))]
    [∀ b, IsIso (adjP'.projectionMap b (Q'.obj (𝟙_ B)))] :
    IsIso (adjS'.homEquiv _ _ (squareTrace adjP adjP' e (adjS.counit.app (𝟙_ A)))) := by
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ R'
    ((isIso_iff_yoneda_map_bijective _).2 fun b => ?_) _
  have h := bijective_squareTrace adjP adjP' e (V := V) (ε := adjS.counit.app (𝟙_ A))
    (fun c => (congrArg Function.Bijective (funext fun g => adjS.homEquiv_counit _ _ g)).mp
      (adjS.homEquiv c (𝟙_ A)).symm.bijective) b
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    (((adjP'.homEquiv _ _).bijective.comp (adjS'.homEquiv _ _).bijective).comp
      (h.comp (adjP'.homEquiv _ _).symm.bijective))
  change adjP'.homEquiv _ _ (adjS'.homEquiv _ _ (R'.map ((adjP'.homEquiv _ _).symm g) ≫ _)) = _
  rw [adjS'.homEquiv_naturality_left, adjP'.homEquiv_naturality_right, Equiv.apply_symm_apply]

/-- **The dualising object has a dual** if it is in the image of the monoidal functor. -/
theorem exists_exactPairing_of_iso_map [BraidedCategory A] [IsIdempotentComplete B]
    (adjP : P ⊣ R) (adjS : R ⊣ S) [∀ c, IsIso (adjP.projectionMap c (𝟙_ B))] {V : A}
    [ExactPairing (R.obj (𝟙_ B)) V] {N : A} (e : P.obj N ≅ S.obj (𝟙_ A)) :
    ∃ X, Nonempty (ExactPairing (S.obj (𝟙_ A)) X) := by
  let D := S.obj (𝟙_ A)
  have hε (c : B) : Function.Bijective fun g : c ⟶ D => R.map g ≫ adjS.counit.app (𝟙_ A) :=
    (congrArg Function.Bijective (funext fun g => adjS.homEquiv_counit _ _ g)).mp
      (adjS.homEquiv c (𝟙_ A)).symm.bijective
  obtain ⟨_, -⟩ := exists_exactPairing_of_pairingAt (adjP.tracePairing (adjS.counit.app (𝟙_ A)))
    fun W => (adjP.isTransposeUniversal_tracePairing hε).pairingAt_of_exactPairing (d := V) W
  let := BraidedCategory.exactPairing_swap (R.obj (𝟙_ B)) (R.obj D)
  let := Functor.Monoidal.mapExactPairing P (R.obj D) (R.obj (𝟙_ B))
  exact exists_exactPairing_of_retract (b := P.obj (R.obj D))
    { i := e.inv ≫ P.map (adjP.unit.app N ≫ R.map e.hom)
      r := adjP.counit.app D
      retract := by
        have h : P.map (R.map e.hom) ≫ adjP.counit.app D = adjP.counit.app (P.obj N) ≫ e.hom :=
          adjP.counit.naturality e.hom
        rw [P.map_comp, Category.assoc, Category.assoc, h, adjP.left_triangle_components_assoc,
          e.inv_hom_id] } (P.obj (R.obj (𝟙_ B)))

end CategoryTheory.Adjunction

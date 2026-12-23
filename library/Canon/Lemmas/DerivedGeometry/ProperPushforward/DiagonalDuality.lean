import Canon.Lemmas.DerivedGeometry.ProperPushforward.PairingBoxes

/-!
# Relative duality at the diagonal

Let `Δ : T ⥤ X` be monoidal with right adjoint `Δ'` and let `p' : T ⥤ X` be such that
`Δ' ⋙ p'` is the identity.  If a trace `p' Y ⟶ 1` makes `Y` represent `M ↦ (p' M ⟶ 1)` and
`Δ' 1` has a dual `D'`, then `Δ' 1` is `Y ⊗ D'`, by an isomorphism that carries the unit to the
map `Δ' 1 ⟶ Y` of trace one (Verdier).

For `X` smooth and proper and `Y` the pullback of the dualising object to `X × X` this
determines the dualising object on every affine open, from the Koszul complex of the diagonal.

## Main results

* `ProperPushforward.exists_iso_tensor_dual`: the isomorphism.
-/

noncomputable section

namespace ProperPushforward

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {T : Type u₂} [Category.{v₂} T]
  [MonoidalCategory T] {Δ : T ⥤ X} [Δ.Monoidal] {Δ' : X ⥤ T} (adj : Δ ⊣ Δ')

/-- The projection map at the unit in the first variable. -/
theorem projectionMap_leftUnitor (N : X) :
    adj.projectionMap (𝟙_ T) N ≫ Δ'.map (η Δ ▷ N ≫ (λ_ N).hom) = (λ_ (Δ'.obj N)).hom := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.projectionMap, adj.homEquiv_naturality_right_symm,
    Equiv.symm_apply_apply, adj.homEquiv_counit, Functor.Monoidal.map_leftUnitor]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc]
  simp

/-- **Relative duality at the diagonal.** -/
theorem exists_iso_tensor_dual {p' : T ⥤ X} (j : Δ' ⋙ p' ≅ 𝟭 X) {Y : T} (tr : p'.obj Y ⟶ 𝟙_ X)
    (hΦ : ∀ M : T, Function.Bijective fun f : M ⟶ Y => p'.map f ≫ tr) (D' : T)
    [ExactPairing (Δ'.obj (𝟙_ X)) D'] [∀ c, IsIso (adj.projectionMap c (𝟙_ X))] :
    ∃ (τ : Δ'.obj (𝟙_ X) ⟶ Y) (ψ : Y ⊗ D' ≅ Δ'.obj (𝟙_ X)),
      p'.map τ ≫ tr = j.hom.app (𝟙_ X) ∧
        tensorRightHomEquiv (𝟙_ T) (Δ'.obj (𝟙_ X)) D' Y ((λ_ _).hom ≫ τ) ≫ ψ.hom =
          adj.homEquiv _ _ (η Δ) := by
  obtain ⟨τ, hτ⟩ := (hΦ (Δ'.obj (𝟙_ X))).2 (j.hom.app (𝟙_ X))
  replace hτ : p'.map τ ≫ tr = j.hom.app (𝟙_ X) := hτ
  let P : ∀ c : T, c ⊗ Δ'.obj (𝟙_ X) ≅ Δ'.obj (Δ.obj c) := fun c =>
    asIso (adj.projectionMap c (𝟙_ X)) ≪≫ Δ'.mapIso (ρ_ (Δ.obj c))
  let Q : ∀ c : T, p'.obj (c ⊗ Δ'.obj (𝟙_ X)) ≅ Δ.obj c := fun c =>
    p'.mapIso (P c) ≪≫ j.app (Δ.obj c)
  let B : ∀ c : T, (c ⟶ Y ⊗ D') ≃ (c ⟶ Δ'.obj (𝟙_ X)) := fun c =>
    (tensorRightHomEquiv c _ D' Y).symm.trans ((Equiv.ofBijective _ (hΦ _)).trans
      ((Q c).homFromEquiv.trans (adj.homEquiv c (𝟙_ X))))
  have hB : ∀ {Z Z' : T} (f : Z' ⟶ Z) (g : Z ⟶ Y ⊗ D'), B Z' (f ≫ g) = f ≫ B Z g := by
    intro Z Z' f g
    have hP : f ▷ Δ'.obj (𝟙_ X) ≫ (P Z).hom = (P Z').hom ≫ Δ'.map (Δ.map f) := by
      simp only [P, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc,
        reassoc_of% (adj.projectionMap_naturality_left f (𝟙_ X)), ← Δ'.map_comp,
        rightUnitor_naturality]
    have hQ : p'.map (f ▷ Δ'.obj (𝟙_ X)) ≫ (Q Z).hom = (Q Z').hom ≫ Δ.map f := by
      simp only [Q, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc,
        ← p'.map_comp_assoc, hP]
      rw [p'.map_comp_assoc]
      exact congrArg _ (j.hom.naturality (Δ.map f))
    simp only [B, Equiv.trans_apply, Equiv.ofBijective_apply, Iso.homFromEquiv_apply,
      ← adj.homEquiv_naturality_left, tensorRightHomEquiv_symm_naturality, p'.map_comp,
      Category.assoc]
    congr 1
    rw [← cancel_epi (Q Z').hom, Iso.hom_inv_id_assoc, ← reassoc_of% hQ, Iso.hom_inv_id_assoc]
  let ψ : Y ⊗ D' ≅ Δ'.obj (𝟙_ X) :=
    Yoneda.ext (Y ⊗ D') _ (fun g => B _ g) (fun g => (B _).symm g)
      (fun g => (B _).symm_apply_apply g) (fun g => (B _).apply_symm_apply g)
      fun f g => hB f g
  refine ⟨τ, ψ, hτ, ?_⟩
  let z := tensorRightHomEquiv (𝟙_ T) (Δ'.obj (𝟙_ X)) D' Y ((λ_ _).hom ≫ τ)
  have hψ : z ≫ ψ.hom = B _ z := (hB z (𝟙 _)).symm.trans (congrArg _ (Category.comp_id z))
  change z ≫ ψ.hom = _
  rw [hψ]
  simp only [B, z, Equiv.trans_apply, Equiv.ofBijective_apply, Iso.homFromEquiv_apply,
    Equiv.symm_apply_apply]
  congr 1
  have hP : (P (𝟙_ T)).hom ≫ Δ'.map (η Δ) = (λ_ _).hom := by
    rw [← projectionMap_leftUnitor adj (𝟙_ X)]
    simp only [P, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc, ← Δ'.map_comp]
    rw [← rightUnitor_naturality, unitors_equal]
  rw [← cancel_epi (Q (𝟙_ T)).hom, Iso.hom_inv_id_assoc, p'.map_comp, Category.assoc, hτ]
  simp only [Q, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [← hP, p'.map_comp, Category.assoc]
  exact (congrArg _ (j.hom.naturality (η Δ)))

end ProperPushforward

end

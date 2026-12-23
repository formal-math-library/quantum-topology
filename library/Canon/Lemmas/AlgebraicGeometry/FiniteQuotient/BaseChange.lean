import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Free
import Canon.Lemmas.RingTheory.InvariantBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Finite quotients commute with flat base change

The flat base change of a quotient by a finite group is the quotient of the base change. Over a
field this gives the quotient of a product with any scheme.

## Main results

* `AlgebraicGeometry.Scheme.IsInvariantQuotient.of_isPullback`.
* `AlgebraicGeometry.Scheme.IsInvariantQuotient.pullbackMap`: the quotient of a fibre product.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.IsInvariantQuotient

variable {X Y X' T : Scheme.{u}} {G : Type*} [Group G] [Finite G] {σ : G →* Aut X} {q : X ⟶ Y}

/-- The flat base change of the quotient by a finite group is the quotient of the base change. -/
theorem of_isPullback (hq : IsInvariantQuotient σ q) {q' : X' ⟶ T} {f' : X' ⟶ X} {f : T ⟶ Y}
    [Flat f] (H : IsPullback f' q' q f) (σ' : G →* Aut X') (h₁ : ∀ g : G, (σ' g).hom ≫ q' = q')
    (h₂ : ∀ g : G, (σ' g).hom ≫ f' = f' ≫ (σ g).hom) : IsInvariantQuotient σ' q' := by
  have := hq.isAffineHom
  have haff : IsAffineHom q' := MorphismProperty.of_isPullback H inferInstance
  have key (V : T.Opens) (hV : IsAffineOpen V) (W : Y.Opens) (hW : IsAffineOpen W)
      (hVW : V ≤ f ⁻¹ᵁ W) :
      Function.Injective (q'.app V) ∧
        ∀ s ∈ (isStableOpen_preimage σ' h₁ V).invariantSections, ∃ t, q'.app V t = s := by
    have hU : f' ⁻¹ᵁ (q ⁻¹ᵁ W) ⊓ q' ⁻¹ᵁ V = q' ⁻¹ᵁ V := by
      refine inf_eq_right.2 fun x hx => ?_
      change q (f' x) ∈ W
      rw [← Scheme.Hom.comp_apply, H.w]
      exact hVW hx
    have hle : q' ⁻¹ᵁ V ≤ f' ⁻¹ᵁ (q ⁻¹ᵁ W) := inf_eq_right.1 hU
    have hpush := (isIso_pushoutSection_iff H hVW le_rfl hU.symm).1
      (isIso_pushoutSection_of_isAffineOpen H hVW le_rfl hU.symm hW hV
        (hq.isAffineOpen_preimage hW))
    let := (q.appLE W (q ⁻¹ᵁ W) le_rfl).hom.toAlgebra
    let := (f.appLE W V hVW).hom.toAlgebra
    let := (q'.appLE V (q' ⁻¹ᵁ V) le_rfl).hom.toAlgebra
    let := (f'.appLE (q ⁻¹ᵁ W) (q' ⁻¹ᵁ V) hle).hom.toAlgebra
    let := ((f'.appLE (q ⁻¹ᵁ W) (q' ⁻¹ᵁ V) hle).hom.comp (q.appLE W (q ⁻¹ᵁ W) le_rfl).hom).toAlgebra
    have : IsScalarTower Γ(Y, W) Γ(X, q ⁻¹ᵁ W) Γ(X', q' ⁻¹ᵁ V) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower Γ(Y, W) Γ(T, V) Γ(X', q' ⁻¹ᵁ V) :=
      IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hpush.w)
    have : Algebra.IsPushout Γ(Y, W) Γ(T, V) Γ(X, q ⁻¹ᵁ W) Γ(X', q' ⁻¹ᵁ V) :=
      CommRingCat.isPushout_iff_isPushout.1 hpush.flip
    have : Module.Flat Γ(Y, W) Γ(T, V) := f.flat_appLE hW hV hVW
    have : FaithfulSMul Γ(Y, W) Γ(X, q ⁻¹ᵁ W) := (faithfulSMul_iff_algebraMap_injective _ _).2 <| by
      rw [RingHom.algebraMap_toAlgebra, ← Scheme.Hom.app_eq_appLE]
      exact hq.injective_app W
    refine ⟨?_, fun s hs => ?_⟩
    · rw [Scheme.Hom.app_eq_appLE]
      exact Algebra.IsPushout.injective_algebraMap_of_flat Γ(Y, W) Γ(X, q ⁻¹ᵁ W) Γ(T, V)
    let φ (g : G) : Γ(X, q ⁻¹ᵁ W) →ₐ[Γ(Y, W)] Γ(X, q ⁻¹ᵁ W) :=
      { toRingHom := ((hq.isStableOpen W).translate g).hom
        commutes' := fun a => by
          simp only [RingHom.algebraMap_toAlgebra, ← Scheme.Hom.app_eq_appLE]
          exact IsStableOpen.mem_invariantSections.1 (hq.app_mem_invariantSections W a) g }
    let ψ (g : G) : Γ(X', q' ⁻¹ᵁ V) →ₐ[Γ(T, V)] Γ(X', q' ⁻¹ᵁ V) :=
      { toRingHom := ((isStableOpen_preimage σ' h₁ V).translate g).hom
        commutes' := fun a => by
          change (q'.appLE V (q' ⁻¹ᵁ V) le_rfl ≫ (isStableOpen_preimage σ' h₁ V).translate g) a = _
          rw [IsStableOpen.translate, Scheme.Hom.appLE_comp_appLE]
          simp only [h₁ g]
          rfl }
    have hψ (g : G) (b : Γ(X, q ⁻¹ᵁ W)) : ψ g (algebraMap _ _ b) = algebraMap _ _ (φ g b) := by
      change (f'.appLE (q ⁻¹ᵁ W) (q' ⁻¹ᵁ V) hle ≫ (isStableOpen_preimage σ' h₁ V).translate g) b =
        ((hq.isStableOpen W).translate g ≫ f'.appLE (q ⁻¹ᵁ W) (q' ⁻¹ᵁ V) hle) b
      rw [IsStableOpen.translate, IsStableOpen.translate, Scheme.Hom.appLE_comp_appLE,
        Scheme.Hom.appLE_comp_appLE]
      simp only [h₂ g]
    obtain ⟨t, ht⟩ := Algebra.IsPushout.exists_algebraMap_eq_of_forall_apply_eq φ
      (fun b hb => (hq.exists_app_eq W b (IsStableOpen.mem_invariantSections.2 hb)).imp
        fun a ha => by rwa [RingHom.algebraMap_toAlgebra, ← Scheme.Hom.app_eq_appLE])
      ψ hψ (d := s) (fun g => IsStableOpen.mem_invariantSections.1 hs g)
    exact ⟨t, by rw [Scheme.Hom.app_eq_appLE]; exact ht⟩
  refine isInvariantQuotient_of_basis σ' h₁ haff
    (fun V => IsAffineOpen V ∧ ∃ W : Y.Opens, IsAffineOpen W ∧ V ≤ f ⁻¹ᵁ W) (fun Z y hy => ?_)
    (fun V ⟨hV, W, hW, hVW⟩ => (key V hV W hW hVW).1)
    fun V ⟨hV, W, hW, hVW⟩ => (key V hV W hW hVW).2
  obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (x := f y) (U := ⊤) trivial
  obtain ⟨V, hV, hyV, hVle⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := Z ⊓ f ⁻¹ᵁ W) ⟨hy, hyW⟩
  exact ⟨V, ⟨hV, W, hW, fun z hz => (hVle hz).2⟩, hyV, fun z hz => (hVle hz).1⟩

end AlgebraicGeometry.Scheme.IsInvariantQuotient

namespace AlgebraicGeometry.Scheme

variable {X Y S T : Scheme.{u}} {G : Type*} [Group G] {σ : G →* Aut X}

/-- The action on a fibre product given by an action on the first factor over the base. -/
noncomputable def pullbackAction {p : X ⟶ S} (hp : ∀ g : G, (σ g).hom ≫ p = p) (f : T ⟶ S) :
    G →* Aut (pullback p f) :=
  MonoidHom.mk'
    (fun g =>
      { hom := pullback.lift (pullback.fst p f ≫ (σ g).hom) (pullback.snd p f)
          (by rw [Category.assoc, hp, pullback.condition])
        inv := pullback.lift (pullback.fst p f ≫ (σ g).inv) (pullback.snd p f)
          (by rw [Category.assoc, (σ g).inv_comp_eq.2 (hp g).symm, pullback.condition])
        hom_inv_id := pullback.hom_ext
          (by simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
              erw [(σ g).hom_inv_id, Category.comp_id])
          (by simp only [Category.assoc, pullback.lift_snd, Category.id_comp])
        inv_hom_id := pullback.hom_ext
          (by simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
              erw [(σ g).inv_hom_id, Category.comp_id])
          (by simp only [Category.assoc, pullback.lift_snd, Category.id_comp]) })
    fun g h => Iso.ext <| pullback.hom_ext
      (by
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        simp only [pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc, hom_map_mul])
      (by
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        simp only [pullback.lift_snd])

@[reassoc (attr := simp)]
theorem pullbackAction_fst {p : X ⟶ S} (hp : ∀ g : G, (σ g).hom ≫ p = p) (f : T ⟶ S) (g : G) :
    (pullbackAction hp f g).hom ≫ pullback.fst p f = pullback.fst p f ≫ (σ g).hom :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pullbackAction_snd {p : X ⟶ S} (hp : ∀ g : G, (σ g).hom ≫ p = p) (f : T ⟶ S) (g : G) :
    (pullbackAction hp f g).hom ≫ pullback.snd p f = pullback.snd p f :=
  pullback.lift_snd _ _ _

/-- The action on a fibre product is free if the action on the factor is. -/
theorem IsFreeAction.pullbackAction (hσ : IsFreeAction σ) {p : X ⟶ S}
    (hp : ∀ g : G, (σ g).hom ≫ p = p) (f : T ⟶ S) :
    IsFreeAction (Scheme.pullbackAction hp f) := fun g hg K _ r hr =>
  hσ g hg K (r ≫ pullback.fst p f) <| by
    rw [Category.assoc, ← pullbackAction_fst hp f g, ← Category.assoc, hr]

namespace IsInvariantQuotient

variable [Finite G] {q : X ⟶ Y} (hq : IsInvariantQuotient σ q) (d : Y ⟶ S) (f : T ⟶ S) [Flat f]

include hq

/-- A finite quotient over a base commutes with the product by a flat scheme over the base. -/
theorem pullbackMap {p : X ⟶ S} (hd : q ≫ d = p) :
    IsInvariantQuotient
      (pullbackAction (p := p) (fun g => by rw [← hd, ← Category.assoc, hq.comp_eq g]) f)
      (pullback.map p f d f q (𝟙 T) (𝟙 S) (by simp [hd]) (by simp)) := by
  subst hd
  refine hq.of_isPullback (f' := pullback.fst (q ≫ d) f) (f := pullback.fst d f) ?_ _ (fun g => ?_)
    fun g => pullbackAction_fst _ f g
  · refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback d f)
    simp only [pullback.map, pullback.lift_snd, Category.comp_id]
    exact IsPullback.of_hasPullback (q ≫ d) f
  · ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [pullbackAction_fst_assoc, hq.comp_eq g]
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [pullbackAction_snd]

end IsInvariantQuotient

end AlgebraicGeometry.Scheme

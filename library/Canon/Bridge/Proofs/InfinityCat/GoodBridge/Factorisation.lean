import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedTransfer

/-!
# Factorisations of cofinal maps

A cofinal map is a right anodyne map followed by a map with a right anodyne section: in a
factorisation by a right anodyne map and a right fibration the fibration is cofinal, so has
contractible fibres. Hence cofinal maps stay cofinal in a larger universe and restriction along
them keeps colimit cylinders.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.3 and Corollary 4.1.1.12.

## Main results

* `SSet.IsRightFibration_o.isWeakEquivalence_vertexFibre_of_isCofinal`
* `SSet.IsCofinal.exists_factorisation`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Limits Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {S T X : SSet.{u}}

/-- The fibres of a cofinal right fibration are weakly contractible: a section composed with the
fibration is joined to the identity by vertical homotopies. -/
theorem IsRightFibration_o.isWeakEquivalence_vertexFibre_of_isCofinal {q : X ⟶ T}
    (hq : IsRightFibration_o q) (hc : IsCofinal q) (σ : (Δ[0] : SSet.{u}) ⟶ T) :
    Canon.IsWeakEquivalence (terminal.from (vertexFibre q σ : SSet.{u})) := by
  let F := vertexFibre q σ
  let Y := sectionSpace_o (q ≫ 𝟙 T) q
  have hY : uncurry Y.ι ≫ q = fst X _ ≫ q ≫ 𝟙 T := by
    have := sectionSpace_o.uncurry_ι_comp (𝟙 (Y : SSet.{u}))
    rwa [Category.id_comp] at this
  -- restriction of vertical maps to the fibre
  let r : (Y : SSet.{u}) ⟶ (ihom (F : SSet.{u})).obj F :=
    curry (Subcomplex.lift (F.ι ▷ _ ≫ uncurry Y.ι) (by
      rintro m - ⟨⟨y, s⟩, rfl⟩
      change q.app m ((uncurry Y.ι).app m ((y.1, s) : (X ⊗ (Y : SSet.{u})).obj m)) ∈
        (Subcomplex.range σ).obj m
      rw [show q.app m ((uncurry Y.ι).app m ((y.1, s) : (X ⊗ (Y : SSet.{u})).obj m)) =
          q.app m y.1 from ConcreteCategory.congr_hom (NatTrans.congr_app hY m)
        ((y.1, s) : (X ⊗ (Y : SSet.{u})).obj m)]
      exact y.2))
  have hr : ∀ (φ : (Δ[0] : SSet.{u}) ⟶ Y) (v : (F : SSet.{u}) ⟶ F),
      F.ι ▷ Δ[0] ≫ uncurry (φ ≫ Y.ι) = fst _ _ ≫ v ≫ F.ι →
        r.app _ (yonedaEquiv φ) = Canon.ihomVertex v := fun φ v e => by
    rw [Canon.ihomVertex, ← yonedaEquiv_comp]
    refine congrArg yonedaEquiv (uncurry_injective ((cancel_mono F.ι).1 ?_))
    rw [uncurry_curry, uncurry_natural_left, uncurry_curry, Category.assoc, Category.assoc, ← e,
      uncurry_natural_left]
    change _ ≫ F.ι ▷ _ ≫ uncurry Y.ι = _
    rw [whisker_exchange_assoc]
  obtain ⟨c, hc⟩ := (hc q hq).bijective_mapπ₀.2
    (π₀.mk (yonedaEquiv (sectionSpace_o.liftHom (p := q ≫ 𝟙 T) (q := q) (fst X Δ[0]) (by simp))))
  induction c with | mk x => ?_
  rw [mapπ₀_mk] at hc
  let ψ := uncurry (yonedaEquiv.symm x ≫ (sectionSpace_o (𝟙 T) q).ι)
  have hψ : ψ ≫ q = fst T _ ≫ 𝟙 T := sectionSpace_o.uncurry_ι_comp _
  let s : (Δ[0] : SSet.{u}) ⟶ F := Subcomplex.lift (lift σ (𝟙 _) ≫ ψ) (by
    rintro m - ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    have e : (lift σ (𝟙 _) ≫ ψ) ≫ q = σ := by
      rw [Category.assoc, hψ, Category.comp_id, CartesianMonoidalCategory.lift_fst]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e m) z).symm)
  have hFσ : F.ι ≫ q = toPt_o _ ≫ σ := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
    fun ⟨y, z, hz⟩ ↦ hz.symm.trans (congrArg (σ.app m) (eq_of_stdSimplex_zero _ _))
  have h₁ : r.app _ (yonedaEquiv (yonedaEquiv.symm x ≫ sectionSpace_o.restrict q (𝟙 T) q)) =
      Canon.ihomVertex (toPt_o _ ≫ s) := hr _ _ (by
    have e : F.ι ▷ (Δ[0] : SSet.{u}) ≫ q ▷ Δ[0] = fst _ _ ≫ toPt_o _ ≫ lift σ (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [hFσ]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [sectionSpace_o.uncurry_restrict, reassoc_of% e, Category.assoc]
    rfl)
  have h₂ := hr (sectionSpace_o.liftHom (p := q ≫ 𝟙 T) (q := q) (fst X Δ[0]) (by simp)) (𝟙 _) (by
    change _ ≫ uncurry (curry (fst X Δ[0])) = _
    rw [uncurry_curry, CartesianMonoidalCategory.whiskerRight_fst, Category.id_comp])
  have key : π₀.mk (Canon.ihomVertex (toPt_o _ ≫ s)) =
      π₀.mk (Canon.ihomVertex (𝟙 (F : SSet.{u}))) := by
    rw [← h₁, ← h₂, yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact congrArg (mapπ₀ r) hc
  have hs : s ≫ toPt_o _ = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have h : Canon.IsWeakEquivalence (toPt_o (F : SSet.{u})) := fun W _ => by
    refine Function.bijective_iff_has_inverse.2
      ⟨mapπ₀ ((MonoidalClosed.pre s).app W), ?_, ?_⟩ <;>
      refine Canon.π₀_ihom_induction fun u ↦ ?_
    · rw [Canon.mapπ₀_pre_ihomVertex, Canon.mapπ₀_pre_ihomVertex, reassoc_of% hs]
    · rw [Canon.mapπ₀_pre_ihomVertex, Canon.mapπ₀_pre_ihomVertex]
      have hu : ∀ v : (F : SSet.{u}) ⟶ F, ((ihom (F : SSet.{u})).map u).app _ (Canon.ihomVertex v) =
          Canon.ihomVertex (v ≫ u) := fun v => by
        rw [Canon.ihomVertex, ← yonedaEquiv_comp, ← curry_natural_right, Category.assoc]
        rfl
      have := congrArg (mapπ₀ ((ihom (F : SSet.{u})).map u)) key
      rw [mapπ₀_mk, mapπ₀_mk, hu, hu, Category.assoc, Category.id_comp] at this
      exact this
  rw [terminal.hom_ext (terminal.from (F : SSet.{u})) (toPt_o _ ≫ terminal.from _)]
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  exact h.comp (.of_isIso _)

/-- A cofinal map is a right anodyne map followed by a map with a right anodyne section. -/
theorem IsCofinal.exists_factorisation {p : S ⟶ T} (hp : IsCofinal p) :
    ∃ (Z : SSet.{u}) (i : S ⟶ Z) (q : Z ⟶ T) (t : T ⟶ Z),
      rightAnodyne i ∧ rightAnodyne t ∧ i ≫ q = p ∧ t ≫ q = 𝟙 T := by
  obtain ⟨Z, i, q, -, hi, hq, hiq⟩ := exists_rightAnodyne_comp_isRightFibration p
  obtain ⟨t, -, ht, htq⟩ := exists_rightAnodyne_section
    (hq.rlp_of_isWeakEquivalence_vertexFibre
      (hq.isWeakEquivalence_vertexFibre_of_isCofinal
        ((isCofinal_of_rightAnodyne hi).of_comp (hiq ▸ hp))))
  exact ⟨Z, i, q, t, hi, ht, hiq, htq⟩

end SSet

/-
Trivial fibrations over the Duskin nerve.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.UniversalArrow
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.InnerHorns
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Trivial fibrations over the Duskin nerve

* `ComparisonTheorems.TCPresentation.hasLiftingProperty_boundary`: lifts against boundary inclusions in
  terms of faces.
* `ComparisonTheorems.TCPresentation.rlp_of_triangles`: a criterion for trivial fibrations over the Duskin
  nerve of a bicategory, in dimension at most two.
-/

open CategoryTheory Simplicial SSet Opposite Bicategory Published2.DuskinNerve stdSimplex

universe w v u w'

namespace ComparisonTheorems.TCPresentation

/-- A map lifts against the boundary inclusion of a simplex of positive dimension if simplices lift
with given faces. -/
theorem hasLiftingProperty_boundary {S T : SSet.{u}} (p : S ⟶ T) {n : ℕ}
    (h : ∀ (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ S) (t : T _⦋n + 1⦌),
      (∀ j, T.δ j t = p.app _ (boundaryFace σ j)) →
        ∃ s : S _⦋n + 1⦌, (∀ j, S.δ j s = boundaryFace σ j) ∧ p.app _ s = t) :
    HasLiftingProperty ∂Δ[n + 1].ι p := by
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨s, hs, hp⟩ := h σ (SSet.yonedaEquiv τ) fun j => by
    rw [← InfinityCat.yonedaEquiv_δ_comp, ← boundary.ι_ι_assoc, ← sq.w, ← Category.assoc,
      SSet.yonedaEquiv_comp]
    rfl
  refine ⟨⟨⟨SSet.yonedaEquiv.symm s, boundary_ι_comp_eq hs, SSet.yonedaEquiv.injective ?_⟩⟩⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hp]

/-- The faces of the missing face of a simplex with the other faces of a boundary. -/
theorem δ_δ_eq_boundaryFace {X : SSet.{u}} {n : ℕ} {σ : (∂Δ[n + 2] : SSet.{u}) ⟶ X} {s : X _⦋n + 2⦌}
    {i : Fin (n + 3)} (h : ∀ j, j ≠ i → X.δ j s = boundaryFace σ j) (a : Fin (n + 2)) :
    X.δ a (X.δ i s) = X.δ a (boundaryFace σ i) := by
  rcases lt_or_ge a.castSucc i with ha | ha
  · obtain ⟨k, rfl⟩ := i.eq_succ_of_ne_zero (Fin.ne_zero_of_lt ha)
    have hk : a ≤ k := Fin.castSucc_lt_succ_iff.1 ha
    rw [SSet.δ_comp_δ_apply hk, δ_boundaryFace σ hk, h _ ha.ne]
  · obtain ⟨k, rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt (ha.trans_lt a.castSucc_lt_succ))
    have hk : k ≤ a := ha
    rw [← SSet.δ_comp_δ_apply hk, ← δ_boundaryFace σ hk, h _ (Fin.castSucc_lt_succ_iff.2 hk).ne']

variable {B : Type v} [Bicategory.{w, w'} B] {S : SSet.{max v w w'}} [Quasicategory S]

/-- A map `p` from a quasicategory to the Duskin nerve of a bicategory is a trivial fibration if it
is surjective on vertices, if edges and triangles lift with given faces, triangles in only one way,
and if simplices of the quasicategory of dimension at least three are determined by their faces. -/
theorem rlp_of_triangles (p : S ⟶ duskinNerve B) (h₀ : ∀ y, ∃ x : S _⦋0⦌, p.app _ x = y)
    (h₁ : ∀ (x y : S _⦋0⦌) (t : (duskinNerve B) _⦋1⦌), (duskinNerve B).δ 1 t = p.app _ x →
      (duskinNerve B).δ 0 t = p.app _ y → ∃ s : S _⦋1⦌, S.δ 1 s = x ∧ S.δ 0 s = y ∧ p.app _ s = t)
    (h₂ : ∀ (a b c : S _⦋1⦌) (t : (duskinNerve B) _⦋2⦌), S.δ 0 a = S.δ 1 b → S.δ 1 a = S.δ 1 c →
      S.δ 0 b = S.δ 0 c → (duskinNerve B).δ 2 t = p.app _ a → (duskinNerve B).δ 0 t = p.app _ b →
        (duskinNerve B).δ 1 t = p.app _ c →
          ∃ s : S _⦋2⦌, S.δ 2 s = a ∧ S.δ 0 s = b ∧ S.δ 1 s = c ∧ p.app _ s = t)
    (h₃ : ∀ s s' : S _⦋2⦌, (∀ j, S.δ j s = S.δ j s') → p.app _ s = p.app _ s' → s = s')
    (h₄ : ∀ {n : ℕ} (s s' : S _⦋n + 3⦌), (∀ j, S.δ j s = S.δ j s') → s = s') :
    (MorphismProperty.monomorphisms SSet.{max v w w'}).rlp p := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  match n with
  | 0 =>
    refine ⟨fun {σ τ} sq => ?_⟩
    obtain ⟨x, hx⟩ := h₀ (SSet.yonedaEquiv τ)
    refine ⟨⟨⟨SSet.yonedaEquiv.symm x, ?_, SSet.yonedaEquiv.injective ?_⟩⟩⟩
    · have : Limits.IsInitial (∂Δ[0] : SSet.{max v w w'}) :=
        boundary_zero.{max v w w'} ▸ Subcomplex.isInitialBot
      exact this.hom_ext _ _
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
  | 1 =>
    refine hasLiftingProperty_boundary p fun σ t ht => ?_
    obtain ⟨s, hs, hs', hp⟩ := h₁ _ _ t (ht 1) (ht 0)
    refine ⟨s, fun j => ?_, hp⟩
    fin_cases j
    · exact hs'
    · exact hs
  | 2 =>
    refine hasLiftingProperty_boundary p fun σ t ht => ?_
    obtain ⟨s, k₂, k₀, k₁, hp⟩ := h₂ _ _ _ t (δ_boundaryFace σ (a := 0) (b := 1) (by decide))
      (δ_boundaryFace σ (a := 1) (b := 1) (by decide))
      (δ_boundaryFace σ (a := 0) (b := 0) (by decide)).symm (ht 2) (ht 0) (ht 1)
    refine ⟨s, fun j => ?_, hp⟩
    fin_cases j
    · exact k₀
    · exact k₁
    · exact k₂
  | n + 3 =>
    refine hasLiftingProperty_boundary p fun σ t ht => ?_
    have h1 : (1 : Fin (n + 4)) < Fin.last (n + 3) := by
      rw [Fin.lt_def, Fin.val_one, Fin.val_last]
      omega
    obtain ⟨s, hs⟩ := exists_simplex_of_innerHorn (Fin.succ_pos 0) h1 (boundaryFace σ)
      fun a b hab _ _ => δ_boundaryFace σ hab
    have hp : p.app _ s = t := eq_of_innerHorn (Fin.succ_pos 0) h1 fun j hj =>
      (SSet.δ_naturality_apply p j s).symm.trans ((congrArg (p.app _) (hs j hj)).trans (ht j).symm)
    refine ⟨s, fun j => ?_, hp⟩
    by_cases hj : j = 1
    swap
    · exact hs j hj
    subst hj
    have hδ := δ_δ_eq_boundaryFace hs
    cases n with
    | zero =>
      refine h₃ _ _ hδ ((SSet.δ_naturality_apply p 1 s).trans ?_)
      rw [hp, ht]
    | succ n => exact h₄ _ _ hδ

end ComparisonTheorems.TCPresentation

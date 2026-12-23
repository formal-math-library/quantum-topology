import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Functions on a scheme covered by open immersions

Functions on an open `W` of a scheme are determined by their inverse images along jointly
surjective open immersions, and compatible functions on the preimages of `W` glue.

## Main results

* `AlgebraicGeometry.Scheme.eq_of_app_eq_of_iSup_opensRange`: uniqueness.
* `AlgebraicGeometry.Scheme.exists_appLE_eq_of_iSup_opensRange`: gluing.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
  [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) {W : X.Opens}

include hf in
/-- The parts of an open inside the ranges of a cover cover it. -/
theorem le_iSup_inf_opensRange (W : X.Opens) : W ≤ ⨆ i, W ⊓ (f i).opensRange := by
  rw [← inf_iSup_eq, hf, inf_top_eq]

include hf in
/-- Functions with the same inverse images on a cover by open immersions are equal. -/
theorem eq_of_app_eq_of_iSup_opensRange {s t : Γ(X, W)}
    (h : ∀ i, (f i).app W s = (f i).app W t) : s = t := by
  refine X.sheaf.eq_of_locally_eq' (fun i => W ⊓ (f i).opensRange) W
    (fun i => homOfLE inf_le_left) (le_iSup_inf_opensRange f hf W) s t fun i => ?_
  have := (f i).isIso_app _ (inf_le_right : W ⊓ (f i).opensRange ≤ _)
  refine (ConcreteCategory.bijective_of_isIso ((f i).app (W ⊓ (f i).opensRange))).1 ?_
  have hnat := fun r => ConcreteCategory.congr_hom
    ((f i).naturality (homOfLE (inf_le_left : W ⊓ (f i).opensRange ≤ W)).op) r
  exact (hnat s).trans ((congrArg _ (h i)).trans (hnat t).symm)

include hf in
/-- Functions on the preimages of `W`, compatible on the overlaps, come from a function on `W`. -/
theorem exists_appLE_eq_of_iSup_opensRange {O : ∀ i, (Y i).Opens} (hO : ∀ i, O i = f i ⁻¹ᵁ W)
    (c : ∀ i, Γ(Y i, O i))
    (hc : ∀ i l, ∃ (Z : Scheme.{u}) (a : Z ⟶ Y i) (b : Z ⟶ Y l) (_ : IsOpenImmersion a),
      a ≫ f i = b ≫ f l ∧ (f i).opensRange ⊓ (f l).opensRange ≤ (a ≫ f i).opensRange ∧
      ∀ hb : a ⁻¹ᵁ O i ≤ b ⁻¹ᵁ O l,
        a.appLE (O i) (a ⁻¹ᵁ O i) le_rfl (c i) = b.appLE (O l) (a ⁻¹ᵁ O i) hb (c l)) :
    ∃ c₀ : Γ(X, W), ∀ i, (f i).appLE W (O i) (hO i).le c₀ = c i := by
  obtain rfl : O = fun i => f i ⁻¹ᵁ W := funext hO
  let N : ι → X.Opens := fun i => W ⊓ (f i).opensRange
  have hNW : ∀ i, N i ≤ W := fun i => inf_le_left
  have hs : ∀ i, ∃ s : Γ(X, N i), (f i).appLE (N i) (f i ⁻¹ᵁ N i) le_rfl s =
      (Y i).presheaf.map (homOfLE ((f i).preimage_mono (hNW i))).op (c i) := fun i => by
    have := (f i).isIso_app _ (inf_le_right : N i ≤ _)
    rw [← Hom.app_eq_appLE]
    exact (ConcreteCategory.bijective_of_isIso ((f i).app (N i))).2 _
  choose s hs using hs
  -- the chosen function, pulled back along a map through a member of the cover
  have key : ∀ (i : ι) {Z : Scheme.{u}} (a : Z ⟶ Y i) (k : Z ⟶ X), a ≫ f i = k →
      ∀ (P : Z.Opens) (h : P ≤ k ⁻¹ᵁ N i) (h' : P ≤ a ⁻¹ᵁ (f i ⁻¹ᵁ W)),
      k.appLE (N i) P h (s i) = a.appLE (f i ⁻¹ᵁ W) P h' (c i) := by
    rintro i Z a _ rfl P h h'
    rw [← Hom.appLE_comp_appLE a (f i) (N i) (f i ⁻¹ᵁ N i) P le_rfl h, ConcreteCategory.comp_apply,
      hs, ← ConcreteCategory.comp_apply, Hom.map_appLE]
  obtain ⟨c₀, hc₀, -⟩ := X.sheaf.existsUnique_gluing' N W (fun i => homOfLE (hNW i))
    (le_iSup_inf_opensRange f hf W) s fun i l => by
      obtain ⟨Z, a, b, ha, hab, hrange, hval⟩ := hc i l
      let k := a ≫ f i
      have hkl : k ⁻¹ᵁ W = b ⁻¹ᵁ (f l ⁻¹ᵁ W) := by
        simp only [k, hab, Hom.comp_preimage]
      have := k.isIso_app (N i ⊓ N l) ((inf_le_inf inf_le_right inf_le_right).trans hrange)
      refine (ConcreteCategory.bijective_of_isIso (k.app (N i ⊓ N l))).1 ?_
      change k.app _ (X.presheaf.map (homOfLE inf_le_left).op (s i)) =
        k.app _ (X.presheaf.map (homOfLE inf_le_right).op (s l))
      rw [Hom.app_eq_appLE, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        Hom.map_appLE, Hom.map_appLE]
      have hle : k ⁻¹ᵁ (N i ⊓ N l) ≤ a ⁻¹ᵁ (f i ⁻¹ᵁ W) := k.preimage_mono (inf_le_left.trans (hNW i))
      rw [key i a k rfl _ _ hle, key l b k hab.symm _ _
        ((k.preimage_mono (inf_le_right.trans (hNW l))).trans hkl.le)]
      have h := congrArg (Z.presheaf.map (homOfLE hle).op) (hval hkl.le)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Hom.appLE_map,
        Hom.appLE_map] at h
      exact h
  refine ⟨c₀, fun i => ?_⟩
  have hle : f i ⁻¹ᵁ W ≤ f i ⁻¹ᵁ N i := fun z hz => ⟨hz, z, rfl⟩
  refine (ConcreteCategory.congr_hom ((f i).map_appLE hle (homOfLE (hNW i)).op) c₀).symm.trans
    ((congrArg _ (hc₀ i)).trans ((key i (𝟙 _) (f i) (Category.id_comp _) _ hle le_rfl).trans ?_))
  simp [Hom.appLE]
  exact ConcreteCategory.congr_hom ((Y i).presheaf.map_id _) (c i)

end AlgebraicGeometry.Scheme

end

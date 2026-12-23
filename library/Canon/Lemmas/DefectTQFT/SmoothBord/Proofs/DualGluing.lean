/-
Duals of glued triangulated bordisms.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.GluedDuals
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.FullGluing

/-!
# Duals of glued bordisms with full ends

The dual of a gluing of triangulated bordisms is the composite of their duals.

## Main results

* `DefectTQFT.SmoothedBordism.exists_comp`: two bordisms with full ends.
* `DefectTQFT.SmoothedBordism.exists_pad`: any bordism between two with full ends.
-/

open CategoryTheory

namespace DefectTQFT.SmoothedBordism

universe u

variable {m : ℕ} {X Y P : BordismB.ClosedOrientedManifold m} {s : SmoothedTriangulation X}
  {t : SmoothedTriangulation Y} {r : SmoothedTriangulation P} {L : Fin (m + 2) → Type u}
  {F : (adjacencyLevel.{u} (m + 1)).Maps L} {Λ : DualLabels L}

/-- The dual of a gluing is the composite of the duals. -/
theorem IsGlued.toHom_dual {W₁ : BordismB X Y} {W₂ : BordismB Y P} {V : BordismB X P}
    {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (hG : BordismB.IsGluing W₁ W₂ V j₁ j₂) {u : SmoothedBordism V s r} {u₁ : SmoothedBordism W₁ s t}
    {u₂ : SmoothedBordism W₂ t r} {g₁ : _} {g₂ : _} (h : u.IsGlued u₁ u₂ j₁ j₂ g₁ g₂)
    (hΛ : Λ.HasDualModels F) : (u.dual hΛ).toHom = (u₁.dual hΛ).toHom ≫ (u₂.dual hΛ).toHom :=
  (dual_comp_dual hΛ hG u₁ u₂ u h.isAmalgam.strictMono₀ h.isAmalgam.strictMono₁ h.coord_left
    h.coord_right).symm

/-- Triangulated bordisms with full ends have a gluing, and its dual is the composite of theirs. -/
theorem exists_comp {W₁ : BordismB X Y} {W₂ : BordismB Y P} {V : BordismB X P}
    {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (hG : BordismB.IsGluing W₁ W₂ V j₁ j₂) (u₁ : SmoothedBordism W₁ s t)
    (u₂ : SmoothedBordism W₂ t r) (h₁ : u₁.toBordismTriangulation.IsFull)
    (h₂ : u₂.toBordismTriangulation.IsFull) (hΛ : Λ.HasDualModels F) :
    ∃ u : SmoothedBordism V s r, u.toBordismTriangulation.IsFull ∧
      (u.dual hΛ).toHom = (u₁.dual hΛ).toHom ≫ (u₂.dual hΛ).toHom := by
  obtain ⟨u, g₁, g₂, hu⟩ := exists_isGlued hG u₁ u₂ (.inl h₁)
  exact ⟨u, hu.isFull h₁ h₂, hu.toHom_dual hG hΛ⟩

/-- A triangulated bordism between two with full ends is a part of one with full ends. -/
theorem exists_pad {A : BordismB X X} {B : BordismB Y Y} {W : BordismB X Y}
    {a : SmoothedBordism A s s} {b : SmoothedBordism B t t} (ha : a.toBordismTriangulation.IsFull)
    (u : SmoothedBordism W s t) (hb : b.toBordismTriangulation.IsFull) (hΛ : Λ.HasDualModels F) :
    ∃ (M : BordismB X Y) (μ : SmoothedBordism M s t), μ.toBordismTriangulation.IsFull ∧
      @Eq (X ⟶ Y) (BordismB.Hom.mk M)
        ((BordismB.Hom.mk A ≫ (BordismB.Hom.mk W : X ⟶ Y)) ≫ BordismB.Hom.mk B) ∧
      (μ.dual hΛ).toHom = ((a.dual hΛ).toHom ≫ (u.dual hΛ).toHom) ≫ (b.dual hΛ).toHom := by
  obtain ⟨G, j₁, j₂, hG⟩ := BordismB.exists_isGluing A W
  obtain ⟨M, k₁, k₂, hM⟩ := BordismB.exists_isGluing G B
  obtain ⟨v, g₁, g₂, hv⟩ := exists_isGlued hG a u (.inl ha)
  obtain ⟨μ, h₁, h₂, hμ⟩ := exists_isGlued hM v b (.inr hb)
  refine ⟨M, μ, hv.isFull_of_isGlued hμ ha hb, ?_, by rw [hμ.toHom_dual hM hΛ, hv.toHom_dual hG hΛ]⟩
  exact (BordismB.Hom.mk_comp_mk_eq_of_isGluing hM).symm.trans
    (congrArg (BordismB.Hom.comp · (BordismB.Hom.mk B))
      (BordismB.Hom.mk_comp_mk_eq_of_isGluing hG).symm)

end DefectTQFT.SmoothedBordism

/-
Decorated duals of families of functions on a disjoint union.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedDual
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Decorated duals on a disjoint union

The dual of a family of functions on a disjoint union is the disjoint union of the duals, when the
largest functions are those of the parts.

## Main results

* `DefectTQFT.isIso_sum_closedDual`: for closed manifolds.
* `BordismB.IsTransverseFamily.sum_dual_comp_homeoHom`: for bordisms.
-/

open Set Filter Topology MaximalAtlas Manifold OrientedStratified CategoryTheory SignedModel
  MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

universe u v v₁ v₂ v' v₁' v₂' w w₁ w₂

namespace DefectTQFT

variable {m : ℕ} {L : Fin (m + 2) → Type u} {A : DualLabels L}
  {F : (adjacencyLevel.{u} (m + 1)).Maps L}
  {X Y X' Y' Q P : BordismB.ClosedOrientedManifold m} {W : BordismB X Y} {W' : BordismB X' Y'}
  {B : BordismB Q P}
  {V₁ : Type v₁} {V₂ : Type v₂} {V : Type v} [Fintype V₁] [LinearOrder V₁] [Fintype V₂]
  [LinearOrder V₂] [Fintype V] [LinearOrder V] {l₁ : X.carrier → V₁ → ℝ} {l₂ : Y.carrier → V₂ → ℝ}
  {l : W.carrier → V → ℝ}
  {V₁' : Type v₁'} {V₂' : Type v₂'} {V' : Type v'} [Fintype V₁'] [LinearOrder V₁'] [Fintype V₂']
  [LinearOrder V₂'] [Fintype V'] [LinearOrder V'] {l₁' : X'.carrier → V₁' → ℝ}
  {l₂' : Y'.carrier → V₂' → ℝ} {l' : W'.carrier → V' → ℝ}
  {U₁ : Type w₁} {U₂ : Type w₂} {U : Type w} [Fintype U₁] [LinearOrder U₁] [Fintype U₂]
  [LinearOrder U₂] [Fintype U] [LinearOrder U] {k₁ : Q.carrier → U₁ → ℝ}
  {k₂ : P.carrier → U₂ → ℝ} {k : B.carrier → U → ℝ}
  (hA : A.HasDualModels F)
  (h₁ : ∀ x, IsTransverseAt (ofOrientation (endOrientation X.orientation)) l₁ x)
  (h₂ : ∀ x, IsTransverseAt (ofOrientation (endOrientation Y.orientation)) l₂ x)
  (h₁' : ∀ x, IsTransverseAt (ofOrientation (endOrientation X'.orientation)) l₁' x)
  (h₂' : ∀ x, IsTransverseAt (ofOrientation (endOrientation Y'.orientation)) l₂' x)
  (g₁ : ∀ x, IsTransverseAt (ofOrientation (endOrientation Q.orientation)) k₁ x)
  (g₂ : ∀ x, IsTransverseAt (ofOrientation (endOrientation P.orientation)) k₂ x)

/-- **The dual on a disjoint union**: a diffeomorphism from the disjoint union of two manifolds that
keeps the largest functions is an isomorphism from the disjoint union of the duals. -/
theorem isIso_sum_closedDual (f : (X.sum X').carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Q.carrier)
    (hf : (X.sum X').orientation.Preserves Q.orientation f)
    (hl : ∀ x, KeepsLargest l₁ k₁ (f ∘ Sum.inl) x)
    (hl' : ∀ x, KeepsLargest l₁' k₁ (f ∘ Sum.inr) x) :
    DecoratedClosed.IsIso ((closedDual hA h₁).sum (closedDual hA h₁')) (closedDual hA g₁)
      f.toHomeomorph := by
  have h1 (x : X.carrier) := isIsoAt_closedDual hA h₁ g₁
    (isLocalDiffeomorphAt_comp_inl_iff.2 (f.isLocalDiffeomorph (.inl x)))
    ((Orientation.preservesAt_comp_inl_iff _ _ _ _ x).2 (hf (.inl x))) (hl x)
  have h2 (x : X'.carrier) := isIsoAt_closedDual hA h₁' g₁
    (isLocalDiffeomorphAt_comp_inr_iff.2 (f.isLocalDiffeomorph (.inr x)))
    ((Orientation.preservesAt_comp_inr_iff _ _ _ _ x).2 (hf (.inr x))) (hl' x)
  refine ⟨Stratification.isOrientedIsoAt_sum (fun x => (h1 x).1) fun x => (h2 x).1, ?_⟩
  rintro (x | x)
  exacts [(h1 x).2, (h2 x).2]

/-- Near the ends the collars of the dual are those of the bordism. -/
theorem _root_.BordismB.IsTransverseFamily.exists_dual_collar (h : W.IsTransverseFamily l₁ l₂ l) :
    ∃ δ > 0, (∀ p : X.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) < δ →
      (h.dual hA h₁ h₂).inCollar.toFun p = W.inCollar (halfLineMk p.2, p.1)) ∧
        ∀ p : Y.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) < δ →
          (h.dual hA h₁ h₂).outCollar.toFun p = W.outCollar (halfLineMk p.2, p.1) := by
  have hδ := (h.exists_isCollared ((-1) ^ m) h₁ h₂).choose_spec.1
  have hlow : ∀ {Z T : Type} {c : EuclideanHalfSpace 1 × Z → T} {ε : ℝ} {p : Z × (Ici 0 : Set ℝ)},
      0 < ε → (p.2 : ℝ) < ε / 4 → lowCollar c ε p = c (halfLineMk p.2, p.1) := fun hε hp => by
    unfold lowCollar
    rw [SmoothReparam.shrink_of_le hε hp.le]
  exact ⟨_, div_pos hδ four_pos, fun p hp => hlow hδ hp, fun p hp => hlow hδ hp⟩

/-- **The dual on a disjoint union of bordisms**: a diffeomorphism from the disjoint union of two
bordisms that keeps the largest functions and the collars gives an isomorphism from the disjoint
union of the duals. -/
theorem _root_.BordismB.IsTransverseFamily.sum_dual_comp_homeoHom
    (h : W.IsTransverseFamily l₁ l₂ l) (h' : W'.IsTransverseFamily l₁' l₂' l')
    (hB : B.IsTransverseFamily k₁ k₂ k) {e : (X.sum X').carrier ≃ₜ Q.carrier}
    (he : DecoratedClosed.IsIso ((closedDual hA h₁).sum (closedDual hA h₁')) (closedDual hA g₁) e)
    {e' : (Y.sum Y').carrier ≃ₜ P.carrier}
    (he' : DecoratedClosed.IsIso ((closedDual hA h₂).sum (closedDual hA h₂')) (closedDual hA g₂) e')
    (Φ : (W.sum W').carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier)
    (hΦ : (W.sum W').orientation.Preserves B.orientation Φ)
    (hl : ∀ x, KeepsLargest l k (Φ ∘ Sum.inl) x) (hl' : ∀ x, KeepsLargest l' k (Φ ∘ Sum.inr) x)
    (hin : ∀ p, Φ ((W.sum W').inCollar p) = B.inCollar (p.1, e p.2))
    (hout : ∀ p, Φ ((W.sum W').outCollar p) = B.outCollar (p.1, e' p.2)) :
    ((h.dual hA h₁ h₂).toHom ⊗ₘ (h'.dual hA h₁' h₂').toHom) ≫
        DecoratedClosed.homeoHom (N := closedDual hA g₂) e' he' =
      DecoratedClosed.homeoHom (M := closedDual hA h₁ ⊗ closedDual hA h₁') (N := closedDual hA g₁)
        e he ≫ (hB.dual hA g₁ g₂).toHom := by
  obtain ⟨δ, hδ, h1, h2⟩ := h.exists_dual_collar hA h₁ h₂
  obtain ⟨δ', hδ', h1', h2'⟩ := h'.exists_dual_collar hA h₁' h₂'
  obtain ⟨ε, hε, h3, h4⟩ := hB.exists_dual_collar hA g₁ g₂
  have h5 (x : W.carrier) (hx : x ∈ (h.dual hA h₁ h₂).strat.interior) :=
    h.isIsoAt_dual hA h₁ h₂ g₁ g₂ hB (f := Φ ∘ Sum.inl)
      (range_innerVal.le
        ((h.exists_isCollared ((-1) ^ m) h₁ h₂).choose_spec.2.interior_strat.le hx))
      (isLocalDiffeomorphAt_comp_inl_iff.2 (Φ.isLocalDiffeomorph (.inl x)))
      ((Orientation.preservesAt_comp_inl_iff _ _ _ _ x).2 (hΦ (.inl x))) (hl x)
  have h5' (x : W'.carrier) (hx : x ∈ (h'.dual hA h₁' h₂').strat.interior) :=
    h'.isIsoAt_dual hA h₁' h₂' g₁ g₂ hB (f := Φ ∘ Sum.inr)
      (range_innerVal.le
        ((h'.exists_isCollared ((-1) ^ m) h₁' h₂').choose_spec.2.interior_strat.le hx))
      (isLocalDiffeomorphAt_comp_inr_iff.2 (Φ.isLocalDiffeomorph (.inr x)))
      ((Orientation.preservesAt_comp_inr_iff _ _ _ _ x).2 (hΦ (.inr x))) (hl' x)
  refine DecoratedBord.toHom_comp_homeoHom
    (W := (h.dual hA h₁ h₂).sum (h'.dual hA h₁' h₂')) (W' := hB.dual hA g₁ g₂) Φ.toHomeomorph ?_
    (lt_min hε (lt_min hδ hδ')) ?_ ?_
  · rintro (x | x) hx
    · have h6 := h5 x ((Bord.mem_interior_inl _ _ x).1 hx)
      exact ⟨((Stratification.isOrientedIsoAt_inl x).of_comp_right h6.1).2, h6.2⟩
    · have h6 := h5' x ((Bord.mem_interior_inr _ _ x).1 hx)
      exact ⟨((Stratification.isOrientedIsoAt_inr x).of_comp_right h6.1).2, h6.2⟩
  · rintro ⟨x | x, t⟩ ht
    · exact (congrArg (fun y => Φ (Sum.inl y)) (h1 (x, t) (ht.trans_le (by simp)))).trans
        ((hin (halfLineMk t, Sum.inl x)).trans (h3 (e (.inl x), t) (ht.trans_le (by simp))).symm)
    · exact (congrArg (fun y => Φ (Sum.inr y)) (h1' (x, t) (ht.trans_le (by simp)))).trans
        ((hin (halfLineMk t, Sum.inr x)).trans (h3 (e (.inr x), t) (ht.trans_le (by simp))).symm)
  · rintro ⟨x | x, t⟩ ht
    · exact (congrArg (fun y => Φ (Sum.inl y)) (h2 (x, t) (ht.trans_le (by simp)))).trans
        ((hout (halfLineMk t, Sum.inl x)).trans (h4 (e' (.inl x), t) (ht.trans_le (by simp))).symm)
    · exact (congrArg (fun y => Φ (Sum.inr y)) (h2' (x, t) (ht.trans_le (by simp)))).trans
        ((hout (halfLineMk t, Sum.inr x)).trans (h4 (e' (.inr x), t) (ht.trans_le (by simp))).symm)

end DefectTQFT

end

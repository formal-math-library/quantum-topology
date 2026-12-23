/-
Decorated duals of families of functions.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Decorated
import Canon.Lemmas.DefectTQFT.SmoothBord.Category
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedStrata
import Canon.Lemmas.Manifold.InnerMap
import Canon.Lemmas.OrientedStratified.Labelled.Interior

/-!
# Decorated duals of families of functions

Smooth functions on an oriented manifold or bordism such that the differentials of the largest ones
are affinely independent have a decorated dual, whose strata are the sets where given functions are
the largest ones.

## Main definitions

* `DefectTQFT.closedDual`, `BordismB.IsTransverseFamily.dual`: the duals of a family.
* `DefectTQFT.SmoothedTriangulation.dual`, `DefectTQFT.SmoothedBordism.dual`: the duals of a
  triangulation with smoothed coordinates.

## Main results

* `DefectTQFT.isIso_closedDual`: a diffeomorphism that keeps the largest functions is an isomorphism
  of the duals.
* `DefectTQFT.isIsoAt_closedDual`, `BordismB.IsTransverseFamily.isIsoAt_dual`: the same near a point
  of a closed manifold or a bordism.
* `BordismB.IsTransverseFamily.dual_comp_homeoHom`, `BordismB.IsTransverseFamily.toHom_dual_eq`: the
  same for bordisms with their ends.
-/

open Set Filter Topology MaximalAtlas Manifold OrientedStratified CategoryTheory SignedModel
open scoped Manifold ContDiff

noncomputable section

universe u v v₁ v₂ v' v₁' v₂'

namespace OrientedStratified.IsCollared

variable {n : ℕ} {M N M' N' : Closed.{u} n} {X U X' U' : Type u} [TopologicalSpace X]
  [TopologicalSpace U] [TopologicalSpace X'] [TopologicalSpace U'] [T2Space X]
  [SecondCountableTopology X] [T2Space X'] [SecondCountableTopology X']
  {T : Stratification fullSpace (n + 1) U} {f : U → X} {c : M.carrier × (Ici 0 : Set ℝ) → X}
  {d : N.carrier × (Ici 0 : Set ℝ) → X} {T' : Stratification fullSpace (n + 1) U'} {f' : U' → X'}
  {c' : M'.carrier × (Ici 0 : Set ℝ) → X'} {d' : N'.carrier × (Ici 0 : Set ℝ) → X'}

/-- A local isomorphism of the interiors is one of the bordisms. -/
theorem isOrientedIsoAt_of_eventuallyEq (h : IsCollared T f c d) (h' : IsCollared T' f' c' d')
    {φ : U → U'} {x : U} (hφ : T.IsOrientedIsoAt T' φ x) {Φ : X → X'}
    (hΦ : f' ∘ φ =ᶠ[𝓝 x] Φ ∘ f) : h.strat.IsOrientedIsoAt h'.strat Φ (f x) :=
  (h.isOrientedIsoAt x).of_comp_right ((hφ.toHalf.comp (h'.isOrientedIsoAt (φ x))).congr hΦ.symm)

end OrientedStratified.IsCollared

namespace DefectTQFT

variable {m : ℕ} {L : Fin (m + 2) → Type u} {A : DualLabels L}
  {F : (adjacencyLevel.{u} (m + 1)).Maps L}

/-- A homeomorphism between decorated bordisms that respects the strata and labels of the interior
and near the boundary carries collars to collars. -/
theorem DecoratedBord.toHom_comp_homeoHom {M N M' N' : DecoratedClosed F} {W : DecoratedBord M N}
    {W' : DecoratedBord M' N'} {e : M.carrier ≃ₜ M'.carrier} {he : DecoratedClosed.IsIso M M' e}
    {e' : N.carrier ≃ₜ N'.carrier} {he' : DecoratedClosed.IsIso N N' e'}
    (Φ : W.carrier ≃ₜ W'.carrier)
    (hi : ∀ x ∈ W.strat.interior, W.strat.IsIsoAt W'.strat Φ x ∧ W'.label (Φ x) = W.label x) {δ : ℝ}
    (hδ : 0 < δ) (hin : ∀ p : M.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) < δ →
      Φ (W.inCollar.toFun p) = W'.inCollar.toFun (e p.1, p.2))
    (hout : ∀ p : N.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) < δ →
      Φ (W.outCollar.toFun p) = W'.outCollar.toFun (e' p.1, p.2)) :
    W.toHom ≫ DecoratedClosed.homeoHom e' he' = DecoratedClosed.homeoHom e he ≫ W'.toHom :=
  DecoratedClosed.toHom_comp_homeoHom (LabelledBord.equiv_of_interior Φ hi hδ hin fun p hp =>
    (hout (e'.symm p.1, p.2) hp).trans (by rw [e'.apply_symm_apply]; rfl))

variable {X Y X' Y' : BordismB.ClosedOrientedManifold m} {W : BordismB X Y} {W' : BordismB X' Y'}
  {V₁ : Type v₁} {V₂ : Type v₂} {V : Type v} [Fintype V₁] [LinearOrder V₁] [Fintype V₂]
  [LinearOrder V₂] [Fintype V] [LinearOrder V] {l₁ : X.carrier → V₁ → ℝ} {l₂ : Y.carrier → V₂ → ℝ}
  {l : W.carrier → V → ℝ}
  {V₁' : Type v₁'} {V₂' : Type v₂'} {V' : Type v'} [Fintype V₁'] [LinearOrder V₁'] [Fintype V₂']
  [LinearOrder V₂'] [Fintype V'] [LinearOrder V'] {l₁' : X'.carrier → V₁' → ℝ}
  {l₂' : Y'.carrier → V₂' → ℝ} {l' : W'.carrier → V' → ℝ}

/-- The dual of functions on a closed manifold: the strata of the largest ones, decorated by `A`. -/
def closedDual (hA : A.HasDualModels F)
    (h₁ : ∀ x, IsTransverseAt (ofOrientation (endOrientation X.orientation)) l₁ x) :
    DecoratedClosed F :=
  .ofLargest hA _ l₁ h₁

variable (hA : A.HasDualModels F)
  (h₁ : ∀ x, IsTransverseAt (ofOrientation (endOrientation X.orientation)) l₁ x)
  (h₂ : ∀ x, IsTransverseAt (ofOrientation (endOrientation Y.orientation)) l₂ x)
  (h₁' : ∀ x, IsTransverseAt (ofOrientation (endOrientation X'.orientation)) l₁' x)
  (h₂' : ∀ x, IsTransverseAt (ofOrientation (endOrientation Y'.orientation)) l₂' x)

/-- Where a map of closed manifolds preserves the orientation and keeps the largest functions it is
an isomorphism of the duals. -/
theorem isIsoAt_closedDual {f : X.carrier → X'.carrier} {x : X.carrier}
    (hf : IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ f x)
    (ho : X.orientation.PreservesAt X'.orientation f x) (hl : KeepsLargest l₁ l₁' f x) :
    (closedDual hA h₁).strat.IsOrientedIsoAt (closedDual hA h₁').strat f x ∧
      (closedDual hA h₁').label (f x) = (closedDual hA h₁).label x := by
  have ho' : (endOrientation X.orientation).PreservesAt (endOrientation X'.orientation) f x := by
    unfold endOrientation
    split_ifs
    exacts [ho, Orientation.preservesAt_neg_neg_iff.2 ho]
  obtain ⟨e, h2, h3, μ, h4⟩ := hl
  have h5 := isOrientedIsoAt_ofLargest (s := (-1) ^ m) h₁ h₁' (isIsoAt_ofOrientation hf ho') h2 h3
    h4
  exact ⟨h5, A.labelAt_eq h5.2⟩

/-- A diffeomorphism that keeps the largest functions is an isomorphism of the duals. -/
theorem isIso_closedDual (f : X.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ X'.carrier)
    (hf : X.orientation.Preserves X'.orientation f) (hl : ∀ x, KeepsLargest l₁ l₁' f x) :
    DecoratedClosed.IsIso (closedDual hA h₁) (closedDual hA h₁') f.toHomeomorph :=
  have h := fun x => isIsoAt_closedDual hA h₁ h₁' (f.isLocalDiffeomorph x) (hf x) (hl x)
  ⟨fun x => (h x).1, fun x => (h x).2⟩

/-- The dual of a transverse family of functions on a bordism: the strata of the largest ones,
decorated by `A`. -/
def _root_.BordismB.IsTransverseFamily.dual (h : W.IsTransverseFamily l₁ l₂ l) :
    DecoratedBord (closedDual hA h₁) (closedDual hA h₂) :=
  .ofLargest hA (fun _ => rfl) (fun _ => rfl) _ (h.exists_isCollared ((-1) ^ m) h₁ h₂).choose_spec.2
    (h.isFrontierFinite _ h₁ h₂)

/-- Where a map of bordisms preserves the orientation and keeps the largest functions it is an
isomorphism of the duals. -/
theorem _root_.BordismB.IsTransverseFamily.isIsoAt_dual (h : W.IsTransverseFamily l₁ l₂ l)
    (h' : W'.IsTransverseFamily l₁' l₂' l') {f : W.carrier → W'.carrier} {x : W.carrier}
    (hx : x ∈ (𝓡∂ (m + 1)).interior W.carrier)
    (hf : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ f x)
    (ho : W.orientation.PreservesAt W'.orientation f x) (hl : KeepsLargest l l' f x) :
    (h.dual hA h₁ h₂).strat.IsOrientedIsoAt (h'.dual hA h₁' h₂').strat f x ∧
      (h'.dual hA h₁' h₂').label (f x) = (h.dual hA h₁ h₂).label x := by
  obtain ⟨x, rfl⟩ := range_innerVal.ge hx
  obtain ⟨φ, h1, h2, h3⟩ := exists_innerMap hf ho
  obtain ⟨e, h4, h5, μ, h6⟩ := hl.comp
    (.of_forall fun y => (isLocalDiffeomorph_innerVal y).contMDiffAt.continuousAt)
  have h7 := (h.exists_isCollared ((-1) ^ m) h₁ h₂).choose_spec.2.isOrientedIsoAt_of_eventuallyEq
    (h'.exists_isCollared ((-1) ^ m) h₁' h₂').choose_spec.2
    (isOrientedIsoAt_ofLargest h.isTransverseAt h'.isTransverseAt (isIsoAt_ofOrientation h2 h3) h4
      ((congrArg (fun z => largest (l' z)) h1.self_of_nhds).trans h5) (μ := μ)
      (by
        filter_upwards [h1, h6] with y hy hy'
        rwa [show innerVal (φ y) = f (innerVal y) from hy])) h1
  exact ⟨h7, A.labelAt_eq h7.2⟩

/-- A homeomorphism of bordisms that in the interior is smooth, preserves the orientation and keeps
the largest functions, and that near the boundary carries collars to collars. -/
theorem _root_.BordismB.IsTransverseFamily.dual_comp_homeoHom (h : W.IsTransverseFamily l₁ l₂ l)
    (h' : W'.IsTransverseFamily l₁' l₂' l')
    {e : (closedDual hA h₁).carrier ≃ₜ (closedDual hA h₁').carrier}
    (he : DecoratedClosed.IsIso _ _ e)
    {e' : (closedDual hA h₂).carrier ≃ₜ (closedDual hA h₂').carrier}
    (he' : DecoratedClosed.IsIso _ _ e') (Φ : W.carrier ≃ₜ W'.carrier)
    (hi : ∀ x ∈ (𝓡∂ (m + 1)).interior W.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ Φ x ∧
        W.orientation.PreservesAt W'.orientation Φ x ∧ KeepsLargest l l' Φ x) {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ p, p.1.1 0 < δ → Φ (W.inCollar p) = W'.inCollar (p.1, e p.2))
    (hout : ∀ p, p.1.1 0 < δ → Φ (W.outCollar p) = W'.outCollar (p.1, e' p.2)) :
    (h.dual hA h₁ h₂).toHom ≫ DecoratedClosed.homeoHom e' he' =
      DecoratedClosed.homeoHom e he ≫ (h'.dual hA h₁' h₂').toHom := by
  obtain ⟨hδ₁, hc⟩ := (h.exists_isCollared ((-1) ^ m) h₁ h₂).choose_spec
  obtain ⟨hδ₂, -⟩ := (h'.exists_isCollared ((-1) ^ m) h₁' h₂').choose_spec
  have hlow : ∀ {Z T : Type} {c : EuclideanHalfSpace 1 × Z → T} {ε : ℝ} {p : Z × (Ici 0 : Set ℝ)},
      0 < ε → (p.2 : ℝ) < ε / 4 → lowCollar c ε p = c (halfLineMk p.2, p.1) := fun hε hp => by
    unfold lowCollar
    rw [SmoothReparam.shrink_of_le hε hp.le]
  refine DecoratedBord.toHom_comp_homeoHom Φ (fun x hx => ?_)
    (lt_min hδ (lt_min (div_pos hδ₁ four_pos) (div_pos hδ₂ four_pos))) (fun p hp => ?_)
    fun p hp => ?_
  · have hx' := hi x (range_innerVal.le (hc.interior_strat.le hx))
    have h1 := h.isIsoAt_dual hA h₁ h₂ h₁' h₂' h' (range_innerVal.le (hc.interior_strat.le hx))
      hx'.1 hx'.2.1 hx'.2.2
    exact ⟨h1.1.2, h1.2⟩
  · obtain ⟨h1, h2, h3⟩ := lt_min_iff.1 hp |>.imp_right lt_min_iff.1
    exact (congrArg Φ (hlow hδ₁ h2)).trans (.trans (hin (halfLineMk p.2, p.1)
      ((halfLineCoord_mk_of_nonneg p.2.2).trans_lt h1)) (hlow (p := (e p.1, p.2)) hδ₂ h3).symm)
  · obtain ⟨h1, h2, h3⟩ := lt_min_iff.1 hp |>.imp_right lt_min_iff.1
    exact (congrArg Φ (hlow hδ₁ h2)).trans (.trans (hout (halfLineMk p.2, p.1)
      ((halfLineCoord_mk_of_nonneg p.2.2).trans_lt h1)) (hlow (p := (e' p.1, p.2)) hδ₂ h3).symm)

/-- Bordisms with the same ends have equal duals if some homeomorphism of them is smooth in the
interior, preserves the orientation and keeps the largest functions there, and near the boundary
carries collars to collars. -/
theorem _root_.BordismB.IsTransverseFamily.toHom_dual_eq {W' : BordismB X Y}
    {l' : W'.carrier → V' → ℝ} (h : W.IsTransverseFamily l₁ l₂ l)
    (h' : W'.IsTransverseFamily l₁ l₂ l') (Φ : W.carrier ≃ₜ W'.carrier)
    (hi : ∀ x ∈ (𝓡∂ (m + 1)).interior W.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ Φ x ∧
        W.orientation.PreservesAt W'.orientation Φ x ∧ KeepsLargest l l' Φ x) {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ p, p.1.1 0 < δ → Φ (W.inCollar p) = W'.inCollar p)
    (hout : ∀ p, p.1.1 0 < δ → Φ (W.outCollar p) = W'.outCollar p) :
    (h.dual hA h₁ h₂).toHom = (h'.dual hA h₁ h₂).toHom := by
  have h3 := h.dual_comp_homeoHom hA h₁ h₂ h₁ h₂ h'
    (LabelledClosed.isIso_refl (closedDual hA h₁).toLabelledClosed)
    (LabelledClosed.isIso_refl (closedDual hA h₂).toLabelledClosed) Φ hi hδ hin hout
  rwa [DecoratedClosed.homeoHom_eq_id fun _ => rfl, DecoratedClosed.homeoHom_eq_id fun _ => rfl,
    Category.comp_id, Category.id_comp] at h3

/-- The dual of a triangulation with smoothed coordinates. -/
def SmoothedTriangulation.dual (s : SmoothedTriangulation X) (hA : A.HasDualModels F) :
    DecoratedClosed F :=
  closedDual hA (s.isTransverseAt (endOrientation X.orientation))

/-- The dual of a triangulated bordism with smoothed coordinates. -/
def SmoothedBordism.dual {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y}
    (u : SmoothedBordism W s t) (hA : A.HasDualModels F) : DecoratedBord (s.dual hA) (t.dual hA) :=
  u.isTransverseFamily.dual hA _ _

end DefectTQFT

end

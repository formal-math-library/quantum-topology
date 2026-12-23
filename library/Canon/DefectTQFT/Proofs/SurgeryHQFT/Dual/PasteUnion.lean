/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.FreeFace
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteFigure
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Disjoint unions of regular systems

Regular systems in two bordisms make one in a disjoint union of them, and the decorated
cobordism of its dual graph is a disjoint union of theirs.

## Main results

* `DefectTQFT.TetraSystem.canPaste_of_union`: the two systems paste.
* `DefectTQFT.TetraSystem.DualData.marksMatch_union`: the marked points are those of both.
* `DefectTQFT.TetraSystem.DualData.isDisjointUnion_paste`: the decorated cobordisms are united.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB DGGPR

noncomputable section

universe v u

namespace DefectTQFT.TetraSystem

section Collar

variable {P Q P' Q' : ClosedOrientedManifold 2} {V : BordismB P Q} {U : BordismB P' Q'}
  {R : TetraSystem U.carrier ((𝓡∂ (2 + 1)).boundary U.carrier)} {k : U.carrier → V.carrier}

/-- Maps that agree near height zero with a collar over a map of surfaces carry marks along. -/
theorem tangentMap_collarFlow_comp {F F' : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F.carrier → U.carrier}
    {c' : EuclideanHalfSpace 1 × F'.carrier → V.carrier} {i : F.carrier → F'.carrier}
    (hk : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k x)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c')
    (hi : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ i)
    (he : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × F.carrier, p.1.1 0 < ε →
      k (c p) = c' (p.1, i p.2))
    (x : F.carrier) (w : TangentSpace (𝓡 2) x) :
    tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k (CGP.collarFlow c x w 0) =
      CGP.collarFlow c' (i x) (mfderiv (𝓡 2) (𝓡 2) i x w) 0 := by
  have hprod : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (c' ∘ Prod.map id i) := fun p =>
    (IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1) (hi p.2)).comp
      _ _ (hc' _)
  rw [tangentMap_collarFlow (c' := c' ∘ Prod.map id i) hk hc he]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  refine (CGP.collarFlow_snd hprod _ _ _).trans (Eq.trans ?_ (CGP.collarFlow_snd hc' _ _ _).symm)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L w)
    (mfderiv_comp x (g := fun y => c' (Manifold.halfLineMk 0, y))
      ((hc'.mdifferentiable (by simp) _).comp _
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
      ((hi x).mdifferentiableAt (by simp)))

/-- A free face with its collar has one after a map that follows the collars. -/
theorem collar_regular_comp (hR : R.IsRegular) {iP : P'.carrier → P.carrier}
    {iQ : Q'.carrier → Q.carrier} (hP : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ iP)
    (hQ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ iQ)
    (heP : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P'.carrier, p.1.1 0 < ε →
      k (U.inCollar p) = V.inCollar (p.1, iP p.2))
    (heQ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Q'.carrier, p.1.1 0 < ε →
      k (U.outCollar p) = V.outCollar (p.1, iQ p.2))
    {a : Fin R.card × Fin 4} (ha : R.mate a = none) : ∃ δ > 0,
    (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
        k (R.chart a.1 (inward a.2 u v s)) = V.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
    ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
        k (R.chart a.1 (inward a.2 u v s)) = V.outCollar (Manifold.halfLineMk s, g (u, v)) := by
  obtain ⟨δ, hδ, hg⟩ := hR.collar_regular a ha
  obtain ⟨ε₀, hε₀, he₀⟩ := heP
  obtain ⟨ε₁, hε₁, he₁⟩ := heQ
  refine ⟨min δ (min ε₀ ε₁), lt_min hδ (lt_min hε₀ hε₁), ?_⟩
  have hlow : ∀ {s ε : ℝ}, 0 ≤ s → s < ε → (Manifold.halfLineMk s).1 0 < ε := fun hs hse => by
    simpa [Manifold.halfLineMk, hs] using hse
  rcases hg with ⟨g, hg, he⟩ | ⟨g, hg, he⟩
  · refine Or.inl ⟨iP ∘ g, hg.comp _ _ (hP _), fun u v s hu hv hs hs' => ?_⟩
    rw [he u v s (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)) hs
        (hs'.trans_le (min_le_left _ _)),
      he₀ _ (hlow hs (hs'.trans_le ((min_le_right _ _).trans (min_le_left _ _))))]
    rfl
  · refine Or.inr ⟨iQ ∘ g, hg.comp _ _ (hQ _), fun u v s hu hv hs hs' => ?_⟩
    rw [he u v s (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)) hs
        (hs'.trans_le (min_le_left _ _)),
      he₁ _ (hlow hs (hs'.trans_le ((min_le_right _ _).trans (min_le_right _ _))))]
    rfl

end Collar

variable {P₁ Q₁ P₂ Q₂ : ClosedOrientedManifold 2} {U₁ : BordismB P₁ Q₁} {U₂ : BordismB P₂ Q₂}
  {X : BordismB (P₁.sum P₂) (Q₁.sum Q₂)}
  (ψ : (U₁.sum U₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.carrier)

/-- The first bordism in a disjoint union. -/
def unionLeft : C(U₁.carrier, X.carrier) :=
  ⟨fun y => ψ (Sum.inl y), ψ.continuous.comp continuous_inl⟩

/-- The second bordism in a disjoint union. -/
def unionRight : C(U₂.carrier, X.carrier) :=
  ⟨fun y => ψ (Sum.inr y), ψ.continuous.comp continuous_inr⟩

theorem isLocalDiffeomorphAt_unionLeft (x : U₁.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (unionLeft ψ) x :=
  (isLocalDiffeomorphAt_inl x).comp _ _ (ψ.isLocalDiffeomorph _)

theorem isLocalDiffeomorphAt_unionRight (x : U₂.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (unionRight ψ) x :=
  (isLocalDiffeomorphAt_inr x).comp _ _ (ψ.isLocalDiffeomorph _)

theorem unionLeft_mem_boundary_iff (x : U₁.carrier) :
    unionLeft ψ x ∈ (𝓡∂ (2 + 1)).boundary X.carrier ↔
      x ∈ (𝓡∂ (2 + 1)).boundary U₁.carrier := by
  have h := (isLocalDiffeomorphAt_unionLeft ψ x).isInteriorPoint_iff (by simp)
  change (𝓡∂ (2 + 1)).IsBoundaryPoint _ ↔ (𝓡∂ (2 + 1)).IsBoundaryPoint x
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, h]

theorem unionRight_mem_boundary_iff (x : U₂.carrier) :
    unionRight ψ x ∈ (𝓡∂ (2 + 1)).boundary X.carrier ↔
      x ∈ (𝓡∂ (2 + 1)).boundary U₂.carrier := by
  have h := (isLocalDiffeomorphAt_unionRight ψ x).isInteriorPoint_iff (by simp)
  change (𝓡∂ (2 + 1)).IsBoundaryPoint _ ↔ (𝓡∂ (2 + 1)).IsBoundaryPoint x
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, h]

theorem unionLeft_ne_unionRight (x : U₁.carrier) (y : U₂.carrier) :
    unionLeft ψ x ≠ unionRight ψ y := fun h => Sum.inl_ne_inr (ψ.injective h)

variable {T₁ : TetraSystem U₁.carrier ((𝓡∂ (2 + 1)).boundary U₁.carrier)}
  {T₂ : TetraSystem U₂.carrier ((𝓡∂ (2 + 1)).boundary U₂.carrier)}

/-- Systems in two bordisms paste in a disjoint union of them. -/
theorem canPaste_of_union :
    CanPaste T₁ T₂ (unionLeft ψ) (unionRight ψ) ((𝓡∂ (2 + 1)).boundary X.carrier) where
  injective₁ := ψ.injective.comp Sum.inl_injective
  injective₂ := ψ.injective.comp Sum.inr_injective
  cover := eq_univ_of_forall fun z => by
    obtain ⟨y | y, rfl⟩ := ψ.surjective z
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  meet x y h := absurd h (unionLeft_ne_unionRight ψ x y)
  mem₁ x := (unionLeft_mem_boundary_iff ψ x).1
  mem₂ x := (unionRight_mem_boundary_iff ψ x).1
  free₁ a ha := Or.inl fun q => (unionLeft_mem_boundary_iff ψ _).2
    (T₁.free_face_mem (isClosed_boundary_bordism U₁) ha q)
  free₂ b hb := Or.inl fun q => (unionRight_mem_boundary_iff ψ _).2
    (T₂.free_face_mem (isClosed_boundary_bordism U₂) hb q)

theorem not_isSeamPair_union (a : Fin T₁.card × Fin 4) (b : Fin T₂.card × Fin 4) :
    ¬ IsSeamPair T₁ T₂ (unionLeft ψ) (unionRight ψ) a b := fun h =>
  unionLeft_ne_unionRight ψ _ _ (h.2.2.2 triangleCentre)

variable {ψ}

theorem exists_inCollar_unionLeft (hψ : CGP.IsBordismEquiv (U₁.sum U₂) X ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P₁.carrier, p.1.1 0 < ε →
      unionLeft ψ (U₁.inCollar p) = X.inCollar (p.1, Sum.inl p.2) :=
  ⟨_, hψ.2.1.choose_spec.1, fun p hp => hψ.2.1.choose_spec.2 (p.1, Sum.inl p.2) hp⟩

theorem exists_outCollar_unionLeft (hψ : CGP.IsBordismEquiv (U₁.sum U₂) X ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Q₁.carrier, p.1.1 0 < ε →
      unionLeft ψ (U₁.outCollar p) = X.outCollar (p.1, Sum.inl p.2) :=
  ⟨_, hψ.2.2.choose_spec.1, fun p hp => hψ.2.2.choose_spec.2 (p.1, Sum.inl p.2) hp⟩

theorem exists_inCollar_unionRight (hψ : CGP.IsBordismEquiv (U₁.sum U₂) X ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P₂.carrier, p.1.1 0 < ε →
      unionRight ψ (U₂.inCollar p) = X.inCollar (p.1, Sum.inr p.2) :=
  ⟨_, hψ.2.1.choose_spec.1, fun p hp => hψ.2.1.choose_spec.2 (p.1, Sum.inr p.2) hp⟩

theorem exists_outCollar_unionRight (hψ : CGP.IsBordismEquiv (U₁.sum U₂) X ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Q₂.carrier, p.1.1 0 < ε →
      unionRight ψ (U₂.outCollar p) = X.outCollar (p.1, Sum.inr p.2) :=
  ⟨_, hψ.2.2.choose_spec.1, fun p hp => hψ.2.2.choose_spec.2 (p.1, Sum.inr p.2) hp⟩

/-- The pasted system of a disjoint union is regular. -/
theorem isRegular_of_union (hψ : CGP.IsBordismEquiv (U₁.sum U₂) X ψ) (hT₁ : T₁.IsRegular)
    (hT₂ : T₂.IsRegular) : (canPaste_of_union (T₁ := T₁) (T₂ := T₂) ψ).paste.IsRegular := by
  classical
  have hpres := (Manifold.Orientation.preserves_sum_iff _ _ _ _).1 hψ.1
  exact (canPaste_of_union ψ).isRegular_paste hT₁ hT₂
    (fun x _ => ⟨isLocalDiffeomorphAt_unionLeft ψ x, hpres.1 x⟩)
    (fun x _ => ⟨isLocalDiffeomorphAt_unionRight ψ x, hpres.2 x⟩)
    (fun a b h => absurd h (not_isSeamPair_union ψ a b))
    (fun a ha _ => collar_regular_comp hT₁ (fun x => isLocalDiffeomorphAt_inl x)
      (fun x => isLocalDiffeomorphAt_inl x)
      (exists_inCollar_unionLeft hψ) (exists_outCollar_unionLeft hψ) ha)
    (fun b hb _ => collar_regular_comp hT₂ (fun x => isLocalDiffeomorphAt_inr x)
      (fun x => isLocalDiffeomorphAt_inr x)
      (exists_inCollar_unionRight hψ) (exists_outCollar_unionRight hψ) hb)

section Decorated

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S₁ S₁' S₂ S₂' : DecoratedSurface C} {U₁ : BordismB S₁.surface S₁'.surface}
  {U₂ : BordismB S₂.surface S₂'.surface} {X : BordismB (S₁.sum S₂).surface (S₁'.sum S₂').surface}
  {ψ : (U₁.sum U₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.carrier}
  {T₁ : TetraSystem U₁.carrier ((𝓡∂ (2 + 1)).boundary U₁.carrier)}
  {T₂ : TetraSystem U₂.carrier ((𝓡∂ (2 + 1)).boundary U₂.carrier)}
  (d₁ : T₁.DualData C) (d₂ : T₂.DualData C)

/-- The data of the two pieces. -/
def DualData.union : (canPaste_of_union (T₁ := T₁) (T₂ := T₂) ψ).paste.DualData C :=
  DualData.paste _ d₁ d₂ fun a b h => absurd h (not_isSeamPair_union ψ a b)

omit [RightRigidCategory C] in
/-- **The marked points of a union** are those of both pieces. -/
theorem DualData.marksMatch_union (hψ : CGP.IsBordismEquiv (U₁.sum U₂) X ψ) (hT₁ : T₁.IsRegular)
    (hT₂ : T₂.IsRegular) (hd₁ : d₁.MarksMatch) (hd₂ : d₂.MarksMatch) :
    (DualData.union (ψ := ψ) d₁ d₂).MarksMatch (S := S₁.sum S₂) (S' := S₁'.sum S₂') := by
  have hT := isRegular_of_union hψ hT₁ hT₂
  have hk₁ := fun x => (isLocalDiffeomorphAt_unionLeft ψ x).mdifferentiableAt (by simp)
  have hk₂ := fun x => (isLocalDiffeomorphAt_unionRight ψ x).mdifferentiableAt (by simp)
  let h := canPaste_of_union (T₁ := T₁) (T₂ := T₂) ψ
  have hl : ∀ {F F' : ClosedOrientedManifold 2} (p : MarkedPoint C F),
      (mfderiv (𝓡 2) (𝓡 2) (Sum.inl : F.carrier → F.carrier ⊕ F'.carrier) p.pt p.vec :
        EuclideanSpace ℝ (Fin 2)) = p.vec := fun {F F'} p =>
    (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
      ((Manifold.mfderiv_inl_comp (M' := F'.carrier) (id : F.carrier → F.carrier) p.pt).trans
        mfderiv_id))
  have hr : ∀ {F F' : ClosedOrientedManifold 2} (p : MarkedPoint C F'),
      (mfderiv (𝓡 2) (𝓡 2) (Sum.inr : F'.carrier → F.carrier ⊕ F'.carrier) p.pt p.vec :
        EuclideanSpace ℝ (Fin 2)) = p.vec := fun {F F'} p =>
    (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
      ((Manifold.mfderiv_inr_comp (M := F.carrier) (id : F'.carrier → F'.carrier) p.pt).trans
        mfderiv_id))
  refine ⟨fun c hc => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rcases CanPaste.left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨hm, -⟩ := (h.pasteMate_left_eq_none a).1 hc
      have hf := legFrame_image_free hT₁ hT hk₁ (b := CanPaste.left T₁ T₂ a) rfl
        (h.chart_paste_left a.1) hm
      rcases hd₁.free a hm with ⟨p, hp, hcol, hpos, hfr⟩ | ⟨p, hp, hcol, hpos, hfr⟩
      · refine Or.inl ⟨p.inl, Or.inl ⟨p, hp, rfl⟩,
          hcol.trans (DualData.obj_paste_left _ d₁ d₂ _ a).symm,
          hpos.trans (congrArg Bool.not (h.outgoing_paste_left a)).symm, hf.trans ?_⟩
        rw [hfr, tangentMap_collarFlow_comp hk₁ U₁.isLocalDiffeomorph_inCollar
          X.isLocalDiffeomorph_inCollar (fun x => isLocalDiffeomorphAt_inl x) (exists_inCollar_unionLeft hψ)]
        exact congrArg (fun w => CGP.collarFlow X.inCollar (Sum.inl p.pt) w 0) (hl p)
      · refine Or.inr ⟨p.inl, Or.inl ⟨p, hp, rfl⟩,
          hcol.trans (DualData.obj_paste_left _ d₁ d₂ _ a).symm,
          hpos.trans (h.outgoing_paste_left a).symm, hf.trans ?_⟩
        rw [hfr, tangentMap_collarFlow_comp hk₁ U₁.isLocalDiffeomorph_outCollar
          X.isLocalDiffeomorph_outCollar (fun x => isLocalDiffeomorphAt_inl x) (exists_outCollar_unionLeft hψ)]
        exact congrArg (fun w => CGP.collarFlow X.outCollar (Sum.inl p.pt) w 0) (hl p)
    · obtain ⟨hm, -⟩ := (h.pasteMate_right_eq_none b).1 hc
      have hf := legFrame_image_free hT₂ hT hk₂ (b := CanPaste.right T₁ T₂ b) rfl
        (h.chart_paste_right b.1) hm
      rcases hd₂.free b hm with ⟨p, hp, hcol, hpos, hfr⟩ | ⟨p, hp, hcol, hpos, hfr⟩
      · refine Or.inl ⟨p.inr, Or.inr ⟨p, hp, rfl⟩,
          hcol.trans (DualData.obj_paste_right _ d₁ d₂ _ b).symm,
          hpos.trans (congrArg Bool.not (h.outgoing_paste_right b)).symm, hf.trans ?_⟩
        rw [hfr, tangentMap_collarFlow_comp hk₂ U₂.isLocalDiffeomorph_inCollar
          X.isLocalDiffeomorph_inCollar (fun x => isLocalDiffeomorphAt_inr x) (exists_inCollar_unionRight hψ)]
        exact congrArg (fun w => CGP.collarFlow X.inCollar (Sum.inr p.pt) w 0) (hr p)
      · refine Or.inr ⟨p.inr, Or.inr ⟨p, hp, rfl⟩,
          hcol.trans (DualData.obj_paste_right _ d₁ d₂ _ b).symm,
          hpos.trans (h.outgoing_paste_right b).symm, hf.trans ?_⟩
        rw [hfr, tangentMap_collarFlow_comp hk₂ U₂.isLocalDiffeomorph_outCollar
          X.isLocalDiffeomorph_outCollar (fun x => isLocalDiffeomorphAt_inr x) (exists_outCollar_unionRight hψ)]
        exact congrArg (fun w => CGP.collarFlow X.outCollar (Sum.inr p.pt) w 0) (hr p)
  · rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨a, hm, ha⟩ := hd₁.bottom q hq
      obtain ⟨ε, hε, he⟩ := exists_inCollar_unionLeft hψ
      exact ⟨_, (h.pasteMate_left_eq_none a).2 ⟨hm, fun ⟨b, hb⟩ => not_isSeamPair_union ψ a b hb⟩,
        (h.legPoint_paste_left a 1).trans ((congrArg (unionLeft ψ) ha).trans
          (he (Manifold.halfLineMk 0, q.pt) (by simpa [Manifold.halfLineMk] using hε)))⟩
    · obtain ⟨b, hm, hb⟩ := hd₂.bottom q hq
      obtain ⟨ε, hε, he⟩ := exists_inCollar_unionRight hψ
      exact ⟨_, (h.pasteMate_right_eq_none b).2
          ⟨hm, fun ⟨a, ha⟩ => not_isSeamPair_union ψ a b ha⟩,
        (h.legPoint_paste_right b 1).trans ((congrArg (unionRight ψ) hb).trans
          (he (Manifold.halfLineMk 0, q.pt) (by simpa [Manifold.halfLineMk] using hε)))⟩
  · rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨a, hm, ha⟩ := hd₁.top q hq
      obtain ⟨ε, hε, he⟩ := exists_outCollar_unionLeft hψ
      exact ⟨_, (h.pasteMate_left_eq_none a).2 ⟨hm, fun ⟨b, hb⟩ => not_isSeamPair_union ψ a b hb⟩,
        (h.legPoint_paste_left a 1).trans ((congrArg (unionLeft ψ) ha).trans
          (he (Manifold.halfLineMk 0, q.pt) (by simpa [Manifold.halfLineMk] using hε)))⟩
    · obtain ⟨b, hm, hb⟩ := hd₂.top q hq
      obtain ⟨ε, hε, he⟩ := exists_outCollar_unionRight hψ
      exact ⟨_, (h.pasteMate_right_eq_none b).2
          ⟨hm, fun ⟨a, ha⟩ => not_isSeamPair_union ψ a b ha⟩,
        (h.legPoint_paste_right b 1).trans ((congrArg (unionRight ψ) hb).trans
          (he (Manifold.halfLineMk 0, q.pt) (by simpa [Manifold.halfLineMk] using hε)))⟩

/-- **The decorated cobordism of a union is a disjoint union** of those of the pieces. -/
theorem DualData.isDisjointUnion_paste (hψ : CGP.IsBordismEquiv (U₁.sum U₂) X ψ)
    (hT₁ : T₁.IsRegular) (hT₂ : T₂.IsRegular) (hd₁ : d₁.MarksMatch) (hd₂ : d₂.MarksMatch)
    (G₁ : CobordismGraph (S := S₁) (S' := S₁') U₁) (G₂ : CobordismGraph (S := S₂) (S' := S₂') U₂)
    (G : CobordismGraph (S := S₁.sum S₂) (S' := S₁'.sum S₂') X)
    (hG₁ : G₁.figure = (d₁.ribbons hT₁ hd₁).figure)
    (hG₂ : G₂.figure = (d₂.ribbons hT₂ hd₂).figure)
    (hG : G.figure = ((DualData.union (ψ := ψ) d₁ d₂).ribbons (isRegular_of_union hψ hT₁ hT₂)
      (DualData.marksMatch_union d₁ d₂ hψ hT₁ hT₂ hd₁ hd₂)).figure)
    {n₁ n₂ n : ℤ} (hn : n = n₁ + n₂) :
    DecoratedCobordism.IsDisjointUnion ⟨U₁, G₁, n₁⟩ ⟨U₂, G₂, n₂⟩ ⟨X, G, n⟩ := by
  refine ⟨ψ, hψ, ?_, ?_, hn⟩
  · rw [hG, hG₁, hG₂]
    refine Eq.trans ?_ (DualData.figure_paste_fst (canPaste_of_union ψ) d₁ d₂
      (fun a b h => absurd h (not_isSeamPair_union ψ a b)) hT₁ hT₂
      (isRegular_of_union hψ hT₁ hT₂) hd₁ hd₂
      (DualData.marksMatch_union d₁ d₂ hψ hT₁ hT₂ hd₁ hd₂)
      (fun x => (isLocalDiffeomorphAt_unionLeft ψ x).mdifferentiableAt (by simp))
      (fun x => (isLocalDiffeomorphAt_unionRight ψ x).mdifferentiableAt (by simp)))
    refine (Set.sep_eq_self_iff_mem_true.2 fun z hz => ?_).symm
    rintro ⟨y, hy, hyz⟩
    have hint := ((DualData.figure_ribbons_fst _ _ _ z).1 hz).1
    rw [← ModelWithCorners.compl_boundary] at hint
    exact hint (hyz ▸ (unionLeft_mem_boundary_iff ψ y).2 hy)
  · rw [hG, hG₁, hG₂]
    exact DualData.figure_paste_snd (canPaste_of_union ψ) d₁ d₂
      (fun a b h => absurd h (not_isSeamPair_union ψ a b)) hT₁ hT₂
      (isRegular_of_union hψ hT₁ hT₂) hd₁ hd₂
      (DualData.marksMatch_union d₁ d₂ hψ hT₁ hT₂ hd₁ hd₂)

end Decorated

end DefectTQFT.TetraSystem

end

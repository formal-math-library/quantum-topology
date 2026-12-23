/-
Isolated flows of the components of a sutured manifold make one on a disjoint union.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Union
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Bridge.Proofs.Sutured.PieceBridge.Model
import Canon.Lemmas.FloerApplications.Sutured.Components
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Transfer
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# One flow for all components

A piece has a connected side, so each component of a sutured manifold gets a closed manifold and
an isolated flow of its own.  In the disjoint union of these manifolds the components together
make one copy of a side, with width one across the annuli, and the flows make one isolated flow.

## Main definitions

* `FarFloer.Sutured.TautFlow.HasFlowModelOn`: part of a sutured manifold is such a copy.

## Main results

* `FarFloer.Sutured.TautFlow.IsModelOn.union`, `FarFloer.Sutured.TautFlow.HasFlowModelOn.union`
* `FarFloer.Sutured.TautFlow.exists_sideCopy_of_components`
-/

noncomputable section

open Set Filter Function Topology TopologicalSpace Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The map `e` makes the part `U` a copy of a side, with width one across the annuli. -/
structure IsModelOn (γ : Sutured.SuturedManifold o) (U : Set M) {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (oN : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ) (e : M → N) : Prop where
  /-- It is smooth. -/
  contMDiffAt : ∀ x ∈ U, ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ e x
  /-- It is an immersion. -/
  injective_mfderiv : ∀ x ∈ U, Injective (mfderiv (𝓡∂ 3) (𝓡 3) e x)
  /-- It is injective. -/
  injOn : InjOn e U
  /-- Its image is the side. -/
  image_eq : e '' U = {y | 0 ≤ h y}
  /-- The boundary goes to the edge. -/
  image_boundary : e '' (U ∩ (𝓡∂ 3).boundary M) = {y | h y = 0}
  /-- It keeps the orientation in the interior. -/
  preservesAt : ∀ x ∈ U, (𝓡∂ 3).IsInteriorPoint x → o.PreservesAt oN e x
  /-- Across the annuli the sign is the coordinate. -/
  sign_collar : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, γ.collar i (z, t) ∈ U →
    s (e (γ.collar i (z, t))) = t
  /-- On the positive half the sign is at least one. -/
  one_le_sign : ∀ x ∈ γ.rPlus, x ∈ U → 1 ≤ s (e x)
  /-- On the negative half the sign is at most minus one. -/
  sign_le_neg_one : ∀ x ∈ γ.rMinus, x ∈ U → s (e x) ≤ -1

/-- The part `U` is a copy of a side of a closed oriented manifold with an isolated flow. -/
def HasFlowModelOn (γ : Sutured.SuturedManifold o) (U : Set M) : Prop :=
  ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
    (oN : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ) (e : M → N),
    Canon.Chartwise.IsCompactSide h ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s ∧ IsModelOn γ U oN h s e ∧
      HasIsolatedFlow oN h s

variable {γ : Sutured.SuturedManifold o}

section Sum

variable {N₁ N₂ : Type} [TopologicalSpace N₁] [T2Space N₁] [CompactSpace N₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁] [IsManifold (𝓡 3) ∞ N₁]
  [TopologicalSpace N₂] [T2Space N₂] [CompactSpace N₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂] [IsManifold (𝓡 3) ∞ N₂]
  {o₁ : Manifold.Orientation (𝓡 3) N₁} {o₂ : Manifold.Orientation (𝓡 3) N₂}
  {h₁ s₁ : N₁ → ℝ} {h₂ s₂ : N₂ → ℝ}

omit [IsManifold (𝓡 3) ∞ N₁] [IsManifold (𝓡 3) ∞ N₂] [T2Space N₁] [CompactSpace N₁] [T2Space N₂]
  [CompactSpace N₂] in
/-- Two regular functions make a regular one on the disjoint union. -/
theorem mfderiv_sumElim_ne_zero (H₁ : ∀ y, h₁ y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h₁ y ≠ 0)
    (H₂ : ∀ y, h₂ y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h₂ y ≠ 0) (y : N₁ ⊕ N₂)
    (hy : Sum.elim h₁ h₂ y = 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Sum.elim h₁ h₂) y ≠ 0 := by
  rcases y with y | y
  · rw [← Manifold.mfderiv_comp_inl]
    exact H₁ y hy
  · rw [← Manifold.mfderiv_comp_inr]
    exact H₂ y hy

omit [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁]
  [IsManifold (𝓡 3) ∞ N₁] [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂]
  [IsManifold (𝓡 3) ∞ N₂] [T2Space N₁] [CompactSpace N₁] [T2Space N₂] [CompactSpace N₂] in
/-- The side of two functions is the two sides. -/
theorem side_sumElim (h₁ : N₁ → ℝ) (h₂ : N₂ → ℝ) : {y : N₁ ⊕ N₂ | 0 ≤ Sum.elim h₁ h₂ y} =
    Sum.inl '' {y | 0 ≤ h₁ y} ∪ Sum.inr '' {y | 0 ≤ h₂ y} := by
  ext (y | y) <;> simp

omit [T2Space N₁] [CompactSpace N₁] [T2Space N₂] [CompactSpace N₂] in
/-- The retraction on the left summand embeds a neighbourhood of the side of the left summand
alone, preserving the orientation and the two functions. -/
theorem retraction_left (y₀ : N₁) :
    let f : N₁ ⊕ N₂ → N₁ := Sum.elim id fun _ => y₀
    let h : N₁ ⊕ N₂ → ℝ := Sum.elim h₁ fun _ => -1
    InjOn f (range Sum.inl) ∧
      (∀ x ∈ range Sum.inl, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) ∧
      (∀ x ∈ range Sum.inl, (o₁.sum o₂).PreservesAt o₁ f x) ∧
      {x | 0 ≤ h x} ⊆ range Sum.inl ∧ {y | 0 ≤ h₁ y} = f '' {x | 0 ≤ h x} ∧
      ∀ᶠ x in 𝓝ˢ {x | 0 ≤ h x}, h₁ (f x) = h x ∧ s₁ (f x) = Sum.elim s₁ s₂ x := by
  intro f h
  have hsub : {x | 0 ≤ h x} ⊆ range Sum.inl := by
    rintro (y | y) hy
    exacts [mem_range_self y, absurd hy (by simp [h])]
  refine ⟨?_, ?_, ?_, hsub, ?_, ?_⟩
  · rintro - ⟨a, rfl⟩ - ⟨b, rfl⟩ hab
    exact congrArg Sum.inl hab
  · rintro - ⟨a, rfl⟩
    exact isLocalDiffeomorphAt_sumElim_id_const y₀ a
  · rintro - ⟨a, rfl⟩
    exact (Manifold.Orientation.preserves_inl o₁ o₂ a).of_comp_right (o₁.preservesAt_id a)
      ((isLocalDiffeomorphAt_sumElim_id_const (n := ∞) y₀ a).contMDiffAt.mdifferentiableAt
        (by simp))
      ((ContMDiff.inl (n := ∞) _).mdifferentiableAt (by simp))
  · refine Subset.antisymm (fun y hy => ⟨.inl y, hy, rfl⟩) ?_
    rintro - ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := hsub hy
    exact hy
  · refine Eventually.filter_mono (nhdsSet_mono hsub) ?_
    rw [isOpen_range_inl.nhdsSet_eq, eventually_principal]
    rintro - ⟨a, rfl⟩
    exact ⟨rfl, rfl⟩

/-- The isolated flow of the left summand, alone in the disjoint union. -/
theorem hasIsolatedFlow_sumElim_left [Nonempty N₁] (hc : Continuous h₁)
    (H : HasIsolatedFlow o₁ h₁ s₁) :
    HasIsolatedFlow (o₁.sum o₂) (Sum.elim h₁ fun _ => -1) (Sum.elim s₁ s₂) :=
  let ⟨hi, hd, ho, hsub, himage, heq⟩ := retraction_left (Classical.arbitrary N₁)
  hasIsolatedFlow_of_embedding (hc.sumElim continuous_const) isOpen_range_inl hi hd ho hsub himage
    heq H

/-- The isolated flow of the right summand, alone in the disjoint union. -/
theorem hasIsolatedFlow_sumElim_right [Nonempty N₂] (hc : Continuous h₂)
    (H : HasIsolatedFlow o₂ h₂ s₂) :
    HasIsolatedFlow (o₁.sum o₂) (Sum.elim (fun _ => -1) h₂) (Sum.elim s₁ s₂) := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty N₂)
  have hsub : {y : N₁ ⊕ N₂ | 0 ≤ Sum.elim (fun _ => -1) h₂ y} ⊆ range Sum.inr := by
    rintro (y | y) hy
    exacts [absurd hy (by simp), mem_range_self y]
  refine hasIsolatedFlow_of_embedding (o' := o₂) (f := Sum.elim (fun _ => y₀) id)
    (continuous_const.sumElim hc) isOpen_range_inr ?_ ?_ ?_ hsub ?_ ?_ H
  · rintro - ⟨a, rfl⟩ - ⟨b, rfl⟩ hab
    exact congrArg Sum.inr hab
  · rintro - ⟨a, rfl⟩
    exact isLocalDiffeomorphAt_sumElim_const_id y₀ a
  · rintro - ⟨a, rfl⟩
    exact (Manifold.Orientation.preserves_inr o₁ o₂ a).of_comp_right (o₂.preservesAt_id a)
      ((isLocalDiffeomorphAt_sumElim_const_id (n := ∞) y₀ a).contMDiffAt.mdifferentiableAt
        (by simp))
      ((ContMDiff.inr (n := ∞) _).mdifferentiableAt (by simp))
  · refine Subset.antisymm (fun y hy => ⟨.inr y, hy, rfl⟩) ?_
    rintro - ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := hsub hy
    exact hy
  · refine Eventually.filter_mono (nhdsSet_mono hsub) ?_
    rw [isOpen_range_inr.nhdsSet_eq, eventually_principal]
    rintro - ⟨a, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Isolated flows on two manifolds make one on their disjoint union. -/
theorem hasIsolatedFlow_sumElim [Nonempty N₁] [Nonempty N₂] (hc₁ : Continuous h₁)
    (hc₂ : Continuous h₂) (hs₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₂)
    (H₁ : HasIsolatedFlow o₁ h₁ s₁) (H₂ : HasIsolatedFlow o₂ h₂ s₂) :
    HasIsolatedFlow (o₁.sum o₂) (Sum.elim h₁ h₂) (Sum.elim s₁ s₂) := by
  refine hasIsolatedFlow_of_disjoint (ι := Bool) (hc₁.sumElim hc₂)
    ((hs₁.sumElim hs₂).mdifferentiable (by simp)) (C := fun _ => 1)
    (H := fun b => bif b then Sum.elim h₁ (fun _ => -1) else Sum.elim (fun _ => -1) h₂)
    (fun b => isClosed_le continuous_const ?_) ?_ ?_ ?_ (fun _ => one_pos) fun b => ?_
  · cases b
    exacts [continuous_const.sumElim hc₂, hc₁.sumElim continuous_const]
  · rintro (_ | _) (_ | _) hne
    all_goals first
      | exact absurd rfl hne
      | refine disjoint_left.2 fun y ha hb => ?_
        rcases y with y | y <;> simp at ha hb <;> linarith
  · ext (y | y) <;> simp
  · rintro (_ | _) (y | y) hy
    · simp at hy
      linarith
    · exact eventually_of_mem (isOpen_range_inr.mem_nhds (mem_range_self y))
        (by rintro - ⟨z, rfl⟩; rfl)
    · exact eventually_of_mem (isOpen_range_inl.mem_nhds (mem_range_self y))
        (by rintro - ⟨z, rfl⟩; rfl)
    · simp at hy
      linarith
  · cases b <;> simp only [one_mul]
    exacts [hasIsolatedFlow_sumElim_right hc₂ H₂, hasIsolatedFlow_sumElim_left hc₁ H₁]

end Sum

section Union

variable {N₁ N₂ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁]
  [IsManifold (𝓡 3) ∞ N₁] [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂]
  [IsManifold (𝓡 3) ∞ N₂] {o₁ : Manifold.Orientation (𝓡 3) N₁}
  {o₂ : Manifold.Orientation (𝓡 3) N₂} {h₁ s₁ : N₁ → ℝ} {h₂ s₂ : N₂ → ℝ} {e₁ : M → N₁}
  {e₂ : M → N₂} {U V : Set M}

open Classical in
/-- Models of two disjoint open parts make one in the disjoint union. -/
theorem IsModelOn.union (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (m₁ : IsModelOn γ U o₁ h₁ s₁ e₁) (m₂ : IsModelOn γ V o₂ h₂ s₂ e₂) :
    IsModelOn γ (U ∪ V) (o₁.sum o₂) (Sum.elim h₁ h₂) (Sum.elim s₁ s₂)
      fun x => if x ∈ U then .inl (e₁ x) else .inr (e₂ x) := by
  let e : M → N₁ ⊕ N₂ := fun x => if x ∈ U then .inl (e₁ x) else .inr (e₂ x)
  have hl : ∀ x ∈ U, e x = .inl (e₁ x) := fun x hx => if_pos hx
  have hr : ∀ x ∈ V, e x = .inr (e₂ x) := fun x hx => if_neg fun h => disjoint_left.1 hd h hx
  have gl : ∀ x ∈ U, e =ᶠ[𝓝 x] Sum.inl ∘ e₁ := fun x hx => eventually_of_mem (hU.mem_nhds hx) hl
  have gr : ∀ x ∈ V, e =ᶠ[𝓝 x] Sum.inr ∘ e₂ := fun x hx => eventually_of_mem (hV.mem_nhds hx) hr
  show IsModelOn γ (U ∪ V) _ _ _ e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact ((ContMDiff.inl _).comp x (m₁.contMDiffAt x hx)).congr_of_eventuallyEq (gl x hx)
    · exact ((ContMDiff.inr _).comp x (m₂.contMDiffAt x hx)).congr_of_eventuallyEq (gr x hx)
  · rintro x (hx | hx)
    · rw [(gl x hx).mfderiv_eq, Manifold.mfderiv_inl_comp]
      exact m₁.injective_mfderiv x hx
    · rw [(gr x hx).mfderiv_eq, Manifold.mfderiv_inr_comp]
      exact m₂.injective_mfderiv x hx
  · rintro x (hx | hx) y (hy | hy) hxy
    · rw [hl x hx, hl y hy] at hxy
      exact m₁.injOn hx hy (Sum.inl_injective hxy)
    · simp [hl x hx, hr y hy] at hxy
    · simp [hr x hx, hl y hy] at hxy
    · rw [hr x hx, hr y hy] at hxy
      exact m₂.injOn hx hy (Sum.inr_injective hxy)
  · rw [side_sumElim, image_union, image_congr hl, image_congr hr, ← image_image Sum.inl e₁,
      ← image_image Sum.inr e₂, m₁.image_eq, m₂.image_eq]
  · rw [union_inter_distrib_right, image_union, image_congr fun x hx => hl x hx.1,
      image_congr fun x hx => hr x hx.1, ← image_image Sum.inl e₁, ← image_image Sum.inr e₂,
      m₁.image_boundary, m₂.image_boundary]
    ext (y | y) <;> simp
  · rintro x (hx | hx) hi
    · exact (((Manifold.Orientation.preserves_inl o₁ o₂ (e₁ x)).comp (m₁.preservesAt x hx hi))
        ((ContMDiff.inl (n := ∞) _).mdifferentiableAt (by simp))
        ((m₁.contMDiffAt x hx).mdifferentiableAt (by simp))).congr_of_eventuallyEq (gl x hx).symm
    · exact (((Manifold.Orientation.preserves_inr o₁ o₂ (e₂ x)).comp (m₂.preservesAt x hx hi))
        ((ContMDiff.inr (n := ∞) _).mdifferentiableAt (by simp))
        ((m₂.contMDiffAt x hx).mdifferentiableAt (by simp))).congr_of_eventuallyEq (gr x hx).symm
  · rintro i z t ht (hx | hx)
    · rw [hl _ hx]; exact m₁.sign_collar i z t ht hx
    · rw [hr _ hx]; exact m₂.sign_collar i z t ht hx
  · rintro x hR (hx | hx)
    · rw [hl _ hx]; exact m₁.one_le_sign x hR hx
    · rw [hr _ hx]; exact m₂.one_le_sign x hR hx
  · rintro x hR (hx | hx)
    · rw [hl _ hx]; exact m₁.sign_le_neg_one x hR hx
    · rw [hr _ hx]; exact m₂.sign_le_neg_one x hR hx

end Union

/-- Two compact sides make one. -/
theorem isCompactSide_sumElim {N₁ N₂ : Type} [TopologicalSpace N₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁] [TopologicalSpace N₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂] {h₁ : N₁ → ℝ} {h₂ : N₂ → ℝ}
    (H₁ : Canon.Chartwise.IsCompactSide h₁) (H₂ : Canon.Chartwise.IsCompactSide h₂) :
    Canon.Chartwise.IsCompactSide (Sum.elim h₁ h₂) := by
  refine ⟨H₁.contMDiff.sumElim H₂.contMDiff,
    mfderiv_sumElim_ne_zero H₁.regular H₂.regular, ?_⟩
  rw [side_sumElim]
  exact (H₁.isCompact.image continuous_inl).union (H₂.isCompact.image continuous_inr)

/-- Two disjoint open parts with flows have one together. -/
theorem HasFlowModelOn.union {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hUne : U.Nonempty) (hVne : V.Nonempty) (HU : HasFlowModelOn γ U)
    (HV : HasFlowModelOn γ V) : HasFlowModelOn γ (U ∪ V) := by
  obtain ⟨N₁, _, _, _, _, _, o₁, h₁, s₁, e₁, hh₁, hs₁, m₁, F₁⟩ := HU
  obtain ⟨N₂, _, _, _, _, _, o₂, h₂, s₂, e₂, hh₂, hs₂, m₂, F₂⟩ := HV
  have : Nonempty N₁ := ⟨e₁ hUne.some⟩
  have : Nonempty N₂ := ⟨e₂ hVne.some⟩
  exact ⟨N₁ ⊕ N₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    o₁.sum o₂, _, _, _, isCompactSide_sumElim hh₁ hh₂, hs₁.sumElim hs₂, m₁.union hU hV hd m₂,
    hasIsolatedFlow_sumElim hh₁.contMDiff.continuous hh₂.contMDiff.continuous hs₁ hs₂ F₁ F₂⟩

/-- A piece model of an open and closed part is a model on it. -/
theorem exists_isModelOn_of_pieceModel (U : Opens M) [CompactSpace U] (hU : IsClosed (U : Set M))
    (hne : (U : Set M).Nonempty) {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} {P : Piece N} {e : U → N}
    (hm : (restrictPart γ U hU).IsPieceModel P e)
    (ho : ∀ x, (𝓡∂ 3).IsInteriorPoint x → (o.restrictOpens U).PreservesAt oN e x) :
    ∃ g : M → N, IsModelOn γ U oN P.height P.sign g := by
  classical
  let g : M → N := fun x => if h : x ∈ U then e ⟨x, h⟩ else e ⟨_, hne.some_mem⟩
  have hg : ∀ x (h : x ∈ U), g x = e ⟨x, h⟩ := fun x h => dif_pos h
  have hgv : g ∘ Subtype.val = e := funext fun x => hg x x.2
  have hgc : ∀ x : U, ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ g x := fun x =>
    contMDiffAt_subtype_iff.1 (hgv.symm ▸ hm.contMDiff x : ContMDiffAt _ _ _ (g ∘ Subtype.val) x)
  have hvd : ∀ x : U, MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : U → M) x := fun x =>
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have himg : ∀ A : Set M, g '' ((U : Set M) ∩ A) = e '' (Subtype.val ⁻¹' A) := fun A => by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hA⟩, rfl⟩
      exact ⟨⟨x, hx⟩, hA, (hg x hx).symm⟩
    · rintro ⟨x, hA, rfl⟩
      exact ⟨x, ⟨x.2, hA⟩, hg x x.2⟩
  refine ⟨g, ⟨fun x hx => hgc ⟨x, hx⟩, fun x hx => ?_, fun x hx y hy h => ?_, ?_, ?_,
      fun x hx hi => ?_,
      fun i z t ht hx => ?_, fun x hR hx => ?_, fun x hR hx => ?_⟩⟩
  · have h := hm.injective_mfderiv ⟨x, hx⟩
    rw [← hgv, mfderiv_comp _ ((hgc ⟨x, hx⟩).mdifferentiableAt (by simp)) (hvd _),
      Manifold.mfderiv_opens_subtype_val] at h
    exact h
  · rw [hg x hx, hg y hy] at h
    exact congrArg Subtype.val (hm.isEmbedding.injective h)
  · rw [← inter_univ (U : Set M), himg, preimage_univ, image_univ, hm.range_eq]
    rfl
  · rw [himg, ← boundary_opens]
    exact hm.image_boundary
  · exact (o.restrictOpens_preserves U ⟨x, hx⟩).of_comp_right (hgv.symm ▸ ho ⟨x, hx⟩ hi)
      ((hgc ⟨x, hx⟩).mdifferentiableAt (by simp)) (hvd _)
  · obtain ⟨k, rfl⟩ := exists_partIndex_eq γ hU hx
    rw [hg _ hx]
    exact (hm.sign_collar k (z, t)).trans
      (_root_.Sutured.Profile.saturate_of_abs_le
        (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  · rw [hg _ hx]
    exact hm.one_le_sign ⟨x, hx⟩ hR
  · rw [hg _ hx]
    exact hm.sign_le_neg_one ⟨x, hx⟩ hR

/-- A piece model of an open and closed part with an isolated flow is a flow model on it. -/
theorem hasFlowModelOn_of_pieceModel (U : Opens M) [CompactSpace U] (hU : IsClosed (U : Set M))
    (hne : (U : Set M).Nonempty) {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} {P : Piece N} {e : U → N}
    (hm : (restrictPart γ U hU).IsPieceModel P e)
    (ho : ∀ x, (𝓡∂ 3).IsInteriorPoint x → (o.restrictOpens U).PreservesAt oN e x)
    (H : HasIsolatedFlow oN P.height P.sign) : HasFlowModelOn γ U := by
  obtain ⟨g, hg⟩ := exists_isModelOn_of_pieceModel U hU hne hm ho
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oN,
    P.height, P.sign, g, P.isCompactSide, P.contMDiff_sign, hg, H⟩

/-- A model of the whole is a copy of a side. -/
theorem IsModelOn.isSideCopy {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N}
    (m : IsModelOn γ univ oN h s e) (hT : γ.tori = ∅) : γ.IsSideCopy oN h s e := by
  have hc : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ e := fun x => m.contMDiffAt x (mem_univ x)
  exact ⟨hc, fun x => m.injective_mfderiv x (mem_univ x),
    (hc.continuous.isClosedEmbedding fun a b hab =>
      m.injOn (mem_univ a) (mem_univ b) hab).isEmbedding,
    image_univ.symm.trans m.image_eq, by simpa using m.image_boundary,
    fun x => m.preservesAt x (mem_univ x), hT, 1, ⟨one_pos, le_rfl⟩,
    fun i z t ht => by rw [one_mul]; exact m.sign_collar i z t ht (mem_univ _),
    fun x hx => m.one_le_sign x hx (mem_univ x),
    fun x hx => m.sign_le_neg_one x hx (mem_univ x)⟩

/-- A flow model on the whole is a copy of a side with an isolated flow. -/
theorem exists_sideCopy_of_hasFlowModelOn (hT : γ.tori = ∅) (H : HasFlowModelOn γ univ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ) (e : M → N),
      Canon.Chartwise.IsCompactSide h ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s ∧
        γ.IsSideCopy oN h s e ∧ HasIsolatedFlow oN h s := by
  obtain ⟨N, _, _, _, _, _, oN, h, s, e, hh, hs, m, F⟩ := H
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oN, h, s,
    e, hh, hs, m.isSideCopy hT, F⟩

/-- A nonempty family of components each with a flow model has one. -/
theorem hasFlowModelOn_preimage (H : ∀ x : M, HasFlowModelOn γ (connectedComponent x))
    (S : Finset (ConnectedComponents M)) (hS : S.Nonempty) :
    HasFlowModelOn γ (ConnectedComponents.mk ⁻¹' (S : Set (ConnectedComponents M))) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have hC : ∀ c : ConnectedComponents M, HasFlowModelOn γ (ConnectedComponents.mk ⁻¹' {c}) :=
    fun c => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [connectedComponents_preimage_singleton]
      exact H x
  induction hS using Finset.Nonempty.cons_induction with
  | singleton c => simpa using hC c
  | cons c S hcS hS ih =>
    rw [Finset.coe_cons, insert_eq, preimage_union]
    refine (hC c).union ((isOpen_discrete _).preimage ConnectedComponents.continuous_coe)
      ((isOpen_discrete _).preimage ConnectedComponents.continuous_coe)
      (Disjoint.preimage _ (by simpa using hcS)) ?_ ?_ ih
    · exact (singleton_nonempty c).preimage ConnectedComponents.surjective_coe
    · exact (Finset.coe_nonempty.2 hS).preimage ConnectedComponents.surjective_coe

/-- **One flow for all components.** If each component of a sutured manifold without tori has a
flow model, the manifold is a copy of a side of one closed oriented manifold with an isolated
flow. -/
theorem exists_sideCopy_of_components [Nonempty M] (hT : γ.tori = ∅)
    (H : ∀ x : M, HasFlowModelOn γ (connectedComponent x)) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ) (e : M → N),
      Canon.Chartwise.IsCompactSide h ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s ∧
        γ.IsSideCopy oN h s e ∧ HasIsolatedFlow oN h s := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents M)
  exact exists_sideCopy_of_hasFlowModelOn hT
    (by simpa using hasFlowModelOn_preimage H Finset.univ Finset.univ_nonempty)

end FarFloer.Sutured.TautFlow

end

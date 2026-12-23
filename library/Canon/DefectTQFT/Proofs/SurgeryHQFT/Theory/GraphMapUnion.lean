/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteUnion
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMapPaste
import Canon.Lemmas.Manifold.CircleExp

/-!
# The map of a system in two pieces

If a coloured system in a bordism consists of coloured systems in two pieces that do not meet,
its map is the tensor product of the maps of the pieces, read through the decompositions of the
ends.

## Main results

* `DefectTQFT.IsSmoothingTrack.sum`: tracks on the pieces give a track on a disjoint union.
* `DefectTQFT.SurgeryHQFT.map_union`: the map of a system in two pieces.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB Set Function Filter Topology
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace DefectTQFT

variable {C : Type u}

/-- **Smoothing tracks on two surfaces** give one on their disjoint union. -/
theorem IsSmoothingTrack.sum {S₁ S₂ : DecoratedSurface C}
    {q₁ : ℝ → S₁.surface.carrier → S₁.surface.carrier}
    {q₂ : ℝ → S₂.surface.carrier → S₂.surface.carrier}
    (h₁ : IsSmoothingTrack S₁ q₁) (h₂ : IsSmoothingTrack S₂ q₂) :
    IsSmoothingTrack (S₁.sum S₂) fun t => Sum.map (q₁ t) (q₂ t) := by
  have hl : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) 1 (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ 1).isLocalDiffeomorph
  refine ⟨?_, fun t => ⟨Sum.map_injective.2 ⟨(h₁.bijective t).1, (h₂.bijective t).1⟩,
      Sum.map_surjective.2 ⟨(h₁.bijective t).2, (h₂.bijective t).2⟩⟩,
    fun t ht y => ?_, fun t ht => by rw [h₁.eq_one t ht, h₂.eq_one t ht], ?_, ?_, ?_⟩
  · have hc : Continuous ((Sum.elim
        (fun z : ℝ × S₁.surface.carrier =>
          (Sum.inl (q₁ z.1 z.2) : S₁.surface.carrier ⊕ S₂.surface.carrier))
        fun z : ℝ × S₂.surface.carrier => Sum.inr (q₂ z.1 z.2)) ∘
          Homeomorph.prodSumDistrib) :=
      ((continuous_inl.comp h₁.continuous).sumElim (continuous_inr.comp h₂.continuous)).comp
        Homeomorph.prodSumDistrib.continuous
    refine hc.congr ?_
    rintro ⟨t, y | y⟩ <;> rfl
  · rcases y with y | y
    exacts [congrArg Sum.inl (h₁.eq_id t ht y), congrArg Sum.inr (h₂.eq_id t ht y)]
  · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) t
    exacts [congrArg Sum.inl (h₁.apply_pt p hp t), congrArg Sum.inr (h₂.apply_pt p hp t)]
  · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) t v
    · show (mfderiv (𝓡 2) (𝓡 2) (Sum.map (q₁ t) (q₂ t)) (Sum.inl p.pt) v :
        EuclideanSpace ℝ (Fin 2)) = v
      rw [← Manifold.mfderiv_comp_inl,
        show Sum.map (q₁ t) (q₂ t) ∘ Sum.inl = Sum.inl ∘ q₁ t from rfl, Manifold.mfderiv_inl_comp]
      exact h₁.mfderiv_eq p hp t v
    · show (mfderiv (𝓡 2) (𝓡 2) (Sum.map (q₁ t) (q₂ t)) (Sum.inr p.pt) v :
        EuclideanSpace ℝ (Fin 2)) = v
      rw [← Manifold.mfderiv_comp_inr,
        show Sum.map (q₁ t) (q₂ t) ∘ Sum.inr = Sum.inr ∘ q₂ t from rfl, Manifold.mfderiv_inr_comp]
      exact h₂.mfderiv_eq p hp t v
  · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) t
    · refine ((hl t).prodMap (isLocalDiffeomorphAt_inl p.pt)).of_comp_right ?_
      refine (h₁.regular p hp t).comp (K := 𝓘(ℝ).prod (𝓡 2))
        (P := ℝ × (S₁.surface.carrier ⊕ S₂.surface.carrier))
        (g := (Prod.map id Sum.inl :
          ℝ × S₁.surface.carrier → ℝ × (S₁.surface.carrier ⊕ S₂.surface.carrier))) ?_
      exact (hl t).prodMap (isLocalDiffeomorphAt_inl _)
    · refine ((hl t).prodMap (isLocalDiffeomorphAt_inr p.pt)).of_comp_right ?_
      refine (h₂.regular p hp t).comp (K := 𝓘(ℝ).prod (𝓡 2))
        (P := ℝ × (S₁.surface.carrier ⊕ S₂.surface.carrier))
        (g := (Prod.map id Sum.inr :
          ℝ × S₂.surface.carrier → ℝ × (S₁.surface.carrier ⊕ S₂.surface.carrier))) ?_
      exact (hl t).prodMap (isLocalDiffeomorphAt_inr _)

namespace SurgeryHQFT

open TetraSystem

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)
  {S₁ S₁' S₂ S₂' S S' : DecoratedSurface C}
  {U₁ : BordismB S₁.surface S₁'.surface} {U₂ : BordismB S₂.surface S₂'.surface}
  {V : BordismB S.surface S'.surface}
  {T₁ : TetraSystem U₁.carrier ((𝓡∂ (2 + 1)).boundary U₁.carrier)} {d₁ : T₁.DualData C}
  {T₂ : TetraSystem U₂.carrier ((𝓡∂ (2 + 1)).boundary U₂.carrier)} {d₂ : T₂.DualData C}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData C}

include hZ

/-- **The map of a system in two pieces** is the tensor product of the maps of the pieces. -/
theorem map_union (ho₁ : T₁.IsOriented U₁.orientation)
    (hfree₁ : ∀ a, T₁.mate a = none →
      (∃ g₀ : ℝ × ℝ → S₁.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₁.chart a.1 (inward a.2 z.1 z.2 0) = U₁.inEnd (g₀ z)) ∨
      ∃ g₀ : ℝ × ℝ → S₁'.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₁.chart a.1 (inward a.2 z.1 z.2 0) = U₁.outEnd (g₀ z))
    (hd₁ : d₁.MarksMatch) (ho₂ : T₂.IsOriented U₂.orientation)
    (hfree₂ : ∀ a, T₂.mate a = none →
      (∃ g₀ : ℝ × ℝ → S₂.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₂.chart a.1 (inward a.2 z.1 z.2 0) = U₂.inEnd (g₀ z)) ∨
      ∃ g₀ : ℝ × ℝ → S₂'.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₂.chart a.1 (inward a.2 z.1 z.2 0) = U₂.outEnd (g₀ z))
    (hd₂ : d₂.MarksMatch)
    (f₀ : (S₁.sum S₂).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf₀ : (S₁.sum S₂).surface.orientation.Preserves S.surface.orientation f₀)
    (hm₀ : MarkedPoint.map f₀ '' (S₁.sum S₂).marks = S.marks)
    (h₀ : IgnoresWeights map ∨ KeepsLagrangian (S₁.sum S₂) S f₀)
    (f₁ : (S₁'.sum S₂').surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf₁ : (S₁'.sum S₂').surface.orientation.Preserves S'.surface.orientation f₁)
    (hm₁ : MarkedPoint.map f₁ '' (S₁'.sum S₂').marks = S'.marks)
    (h₁ : IgnoresWeights map ∨ KeepsLagrangian (S₁'.sum S₂') S' f₁)
    {j₁ : C(U₁.carrier, V.carrier)} {j₂ : C(U₂.carrier, V.carrier)}
    (hP : CanPaste T₁ T₂ j₁ j₂ ((𝓡∂ (2 + 1)).boundary V.carrier))
    (hne : ∀ x y, j₁ x ≠ j₂ y)
    (hin₁ : ∀ m, j₁ (U₁.inEnd m) = V.inEnd (f₀ (Sum.inl m)))
    (hin₂ : ∀ m, j₂ (U₂.inEnd m) = V.inEnd (f₀ (Sum.inr m)))
    (hout₁ : ∀ m, j₁ (U₁.outEnd m) = V.outEnd (f₁ (Sum.inl m)))
    (hout₂ : ∀ m, j₂ (U₂.outEnd m) = V.outEnd (f₁ (Sum.inr m)))
    {σ : Fin hP.paste.card ≃ Fin T.card} (hσ : IsReindex hP.paste T σ)
    (hobj : ∀ a b, IsSeamPair T₁ T₂ j₁ j₂ a b → d₁.obj a = d₂.obj b)
    (ho : ∀ a, d.obj (σ a.1, a.2) = (DualData.paste hP d₁ d₂ hobj).obj a)
    (hc : ∀ t, Arrow.mk (d.coupon (σ t)) = Arrow.mk ((DualData.paste hP d₁ d₂ hobj).coupon t))
    {n₁ n₂ n : ℤ} (hn : IgnoresWeights map ∨ n = n₁ + n₂)
    {g₁ : obj S₁ ⟶ obj S₁'} {g₂ : obj S₂ ⟶ obj S₂'} {g : obj S ⟶ obj S'}
    (hg₁ : d₁.IsGraphMap map n₁ g₁) (hg₂ : d₂.IsGraphMap map n₂ g₂)
    (hg : d.IsGraphMap map n g) :
    (g₁ ⊗ₘ g₂) ≫ (μ S₁' S₂').hom ≫ (diffeoTransport hZ f₁ hf₁ hm₁ h₁).hom =
      (μ S₁ S₂).hom ≫ (diffeoTransport hZ f₀ hf₀ hm₀ h₀).hom ≫ g := by
  classical
  -- the regular systems of the two pieces
  obtain ⟨E₁, hE₁, q₁, w₁, hq₁, hw₁, hR₁, hM₁, hi₁, hp₁⟩ :=
    DualData.exists_regular_witness ho₁ hfree₁ hd₁
  obtain ⟨E₂, hE₂, q₂, w₂, hq₂, hw₂, hR₂, hM₂, hi₂, hp₂⟩ :=
    DualData.exists_regular_witness ho₂ hfree₂ hd₂
  -- the union of the pieces
  let X : BordismB (S₁.sum S₂).surface (S₁'.sum S₂').surface := U₁.sum U₂
  let ψ : (U₁.sum U₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.carrier :=
    Diffeomorph.refl _ (U₁.sum U₂).carrier _
  have hψ : CGP.IsBordismEquiv (U₁.sum U₂) X ψ :=
    ⟨fun x => (U₁.sum U₂).orientation.preservesAt_id x, ⟨1, one_pos, fun _ _ => rfl⟩,
      ⟨1, one_pos, fun _ _ => rfl⟩⟩
  obtain ⟨Φ, hΦ₁, hΦ₂⟩ := exists_homeomorph_of_pieces (a₁ := j₁) (a₂ := j₂)
    (b₁ := (unionLeft ψ).comp ⟨E₁, E₁.continuous⟩)
    (b₂ := (unionRight ψ).comp ⟨E₂, E₂.continuous⟩) hP.injective₁ hP.injective₂
    ((canPaste_of_union (T₁ := T₁) (T₂ := T₂) ψ).injective₁.comp E₁.injective)
    ((canPaste_of_union (T₁ := T₁) (T₂ := T₂) ψ).injective₂.comp E₂.injective) hP.cover
    (by
      show range (unionLeft ψ ∘ E₁) ∪ range (unionRight ψ ∘ E₂) = univ
      rw [range_comp, range_comp, E₁.range_coe, E₂.range_coe, image_univ, image_univ]
      exact (canPaste_of_union (T₁ := T₁) (T₂ := T₂) ψ).cover)
    fun x y => iff_of_false (hne x y) (unionLeft_ne_unionRight ψ _ _)
  have hΦ : Φ '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary X.carrier :=
    Brouwer.image_boundary_of_homeomorph _ _ Φ
  obtain ⟨hP', hre⟩ := hP.exists_map (k₁ := unionLeft ψ) (k₂ := unionRight ψ) E₁ hE₁ E₂ hE₂ Φ hΦ
    hΦ₁ hΦ₂
  -- the regular system of the whole
  have hR := isRegular_of_union hψ hR₁ hR₂
  have hM := DualData.marksMatch_union (d₁.map E₁ hE₁) (d₂.map E₂ hE₂) hψ hR₁ hR₂ hM₁ hM₂
  obtain ⟨G₁, hG₁⟩ := BordismRibbons.exists_cobordismGraph ((d₁.map E₁ hE₁).ribbons hR₁ hM₁)
  obtain ⟨G₂, hG₂⟩ := BordismRibbons.exists_cobordismGraph ((d₂.map E₂ hE₂).ribbons hR₂ hM₂)
  obtain ⟨G, hG⟩ := BordismRibbons.exists_cobordismGraph
    ((DualData.union (ψ := ψ) (d₁.map E₁ hE₁) (d₂.map E₂ hE₂)).ribbons hR hM)
  have hμ := hZ.μ_natural _ _ _ (DualData.isDisjointUnion_paste _ _ hψ hR₁ hR₂ hM₁ hM₂ G₁ G₂ G
    hG₁.1 hG₂.1 hG.1 (n₁ := n₁) (n₂ := n₂) rfl)
  have e₁ : g₁ = map ⟨U₁, G₁, n₁⟩ :=
    hg₁.eq hZ ⟨E₁, hE₁, q₁, w₁, hR₁, hM₁, G₁, hq₁, hw₁, hi₁, hp₁, hG₁.1, rfl⟩
  have e₂ : g₂ = map ⟨U₂, G₂, n₂⟩ :=
    hg₂.eq hZ ⟨E₂, hE₂, q₂, w₂, hR₂, hM₂, G₂, hq₂, hw₂, hi₂, hp₂, hG₂.1, rfl⟩
  have hσ' : IsReindex (T.map Φ hΦ) hP'.paste σ.symm := fun t =>
    ⟨(hre (σ.symm t)).1.trans (ContinuousMap.ext fun y => congrArg Φ
      (DFunLike.congr_fun (hσ.symm t).1 y)), (hre (σ.symm t)).2.trans (hσ.symm t).2⟩
  have ho' : ∀ a : Fin T.card × Fin 4,
      (DualData.union (ψ := ψ) (d₁.map E₁ hE₁) (d₂.map E₂ hE₂)).obj (σ.symm a.1, a.2) =
        d.obj a := fun a => by
    refine Eq.trans ?_ ((ho (σ.symm a.1, a.2)).symm.trans
      (congrArg d.obj (Prod.ext (σ.apply_symm_apply a.1) rfl)))
    rfl
  have hc' : ∀ t, Arrow.mk
      ((DualData.union (ψ := ψ) (d₁.map E₁ hE₁) (d₂.map E₂ hE₂)).coupon (σ.symm t)) =
        Arrow.mk (d.coupon t) := by
    intro t
    obtain ⟨t, rfl⟩ := σ.surjective t
    rw [σ.symm_apply_apply, hc]
    induction t using Fin.addCases with
    | left t =>
      exact (DualData.coupon_paste_left hP' _ _ _ t).trans
        (DualData.coupon_paste_left hP d₁ d₂ hobj t).symm
    | right t =>
      exact (DualData.coupon_paste_right hP' _ _ _ t).trans
        (DualData.coupon_paste_right hP d₁ d₂ hobj t).symm
  have hin : ∀ y, Φ (V.inEnd (f₀ y)) = X.inEnd (Sum.map (q₁ 1) (q₂ 1) y) := by
    rintro (y | y)
    · rw [← hin₁, hΦ₁]
      exact congrArg (unionLeft ψ) (hi₁ y)
    · rw [← hin₂, hΦ₂]
      exact congrArg (unionRight ψ) (hi₂ y)
  have hout : ∀ y, Φ (V.outEnd (f₁ y)) = X.outEnd (Sum.map (w₁ 1) (w₂ 1) y) := by
    rintro (y | y)
    · rw [← hout₁, hΦ₁]
      exact congrArg (unionLeft ψ) (hp₁ y)
    · rw [← hout₂, hΦ₂]
      exact congrArg (unionRight ψ) (hp₂ y)
  have e := transport_comp_map_symm hZ (V := X) (V' := V) hR hM G hG.1 f₀ hf₀ hm₀ h₀ f₁ hf₁ hm₁
    h₁ Φ hΦ (hq₁.sum hq₂) (hw₁.sum hw₂) hin hout hσ' ho' hc' hn hg
  rw [e, e₁, e₂, ← Category.assoc, hμ, Category.assoc]

end SurgeryHQFT

end DefectTQFT

end

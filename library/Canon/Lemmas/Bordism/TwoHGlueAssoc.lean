/-
Horizontal gluings of oriented bordisms between bordisms are associative.
-/
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.TwoInterchange
import Canon.Lemmas.Bordism.Unoriented.TwoHGlueAssoc
import Canon.Lemmas.Bordism.FaceCollar

/-!
# Associativity of the horizontal gluing of oriented bordisms

Let `W₁`, `W₂`, `W₃` be oriented bordisms between bordisms, side by side: `W₁` between bordisms
from `M` to `N`, `W₂` between bordisms from `N` to `P`, and `W₃` between bordisms from `P` to
`Q`.  If `X₁₂` is a horizontal gluing of `W₁` and `W₂`, `X₂₃` a horizontal gluing of `W₂` and
`W₃`, and `Z` a horizontal gluing of `X₁₂` and `W₃`, then `Z` is also a horizontal gluing of `W₁`
and `X₂₃`, over the presentations of its source and of its target as gluings of three bordisms
bracketed to the right (`BordismB.IsGluing.assoc`).

The underlying statement is `Unoriented.BordismB.TwoBordism.IsHGluing.exists_assoc`, which
provides the inclusion `d` of `X₂₃` in `Z`.  This file checks the orientations, with
`Manifold.Orientation.preservesAt_of_pieces`.

## Main results

* `BordismB.TwoBordism.IsHorizontalGluing.exists_assoc`: associativity of horizontal gluings.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N P Q : ClosedOrientedManifold m}
  {S₁ T₁ : BordismB M N} {S₂ T₂ : BordismB N P} {S₃ T₃ : BordismB P Q}
  {A₁₂ B₁₂ : BordismB M P} {A₂₃ B₂₃ : BordismB N Q} {A B : BordismB M Q}
  {a₁ : S₁.carrier → A₁₂.carrier} {a₂ : S₂.carrier → A₁₂.carrier}
  {b₁ : T₁.carrier → B₁₂.carrier} {b₂ : T₂.carrier → B₁₂.carrier}
  {a₂' : S₂.carrier → A₂₃.carrier} {a₃' : S₃.carrier → A₂₃.carrier}
  {b₂' : T₂.carrier → B₂₃.carrier} {b₃' : T₃.carrier → B₂₃.carrier}
  {α₁₂ : A₁₂.carrier → A.carrier} {α₃ : S₃.carrier → A.carrier}
  {β₁₂ : B₁₂.carrier → B.carrier} {β₃ : T₃.carrier → B.carrier}
  {W₁ : TwoBordism S₁ T₁} {W₂ : TwoBordism S₂ T₂} {W₃ : TwoBordism S₃ T₃}
  {X₁₂ : TwoBordism A₁₂ B₁₂} {X₂₃ : TwoBordism A₂₃ B₂₃} {Z : TwoBordism A B}
  {i₁ : W₁.carrier → X₁₂.carrier} {i₂ : W₂.carrier → X₁₂.carrier}
  {l₂ : W₂.carrier → X₂₃.carrier} {l₃ : W₃.carrier → X₂₃.carrier}
  {k₁₂ : X₁₂.carrier → Z.carrier} {k₃ : W₃.carrier → Z.carrier}

/-- **Associativity of the horizontal gluing of oriented bordisms.**  If `X₁₂` is a horizontal
gluing of `W₁` and `W₂`, `X₂₃` a horizontal gluing of `W₂` and `W₃`, and `Z` a horizontal gluing
of `X₁₂` and `W₃`, then `Z` is also a horizontal gluing of `W₁` and `X₂₃`, the second piece being
included by a map `d` which is `k₁₂ ∘ i₂` on `W₂` and `k₃` on `W₃`.  The source and the target
of `Z` are presented as gluings of the source of `W₁` and the source of `X₂₃`, and of the
targets, by the maps of `BordismB.IsGluing.assoc`. -/
theorem IsHorizontalGluing.exists_assoc
    (h₁₂ : IsHorizontalGluing W₁ W₂ X₁₂ a₁ a₂ b₁ b₂ i₁ i₂)
    (h₂₃ : IsHorizontalGluing W₂ W₃ X₂₃ a₂' a₃' b₂' b₃' l₂ l₃)
    (h : IsHorizontalGluing X₁₂ W₃ Z α₁₂ α₃ β₁₂ β₃ k₁₂ k₃) :
    ∃ d : X₂₃.carrier → Z.carrier, (∀ w, d (l₂ w) = k₁₂ (i₂ w)) ∧ (∀ w, d (l₃ w) = k₃ w) ∧
      IsHorizontalGluing W₁ X₂₃ Z (α₁₂ ∘ a₁) (h₂₃.1.desc (α₁₂ ∘ a₂) α₃) (β₁₂ ∘ b₁)
        (h₂₃.2.1.desc (β₁₂ ∘ b₂) β₃) (k₁₂ ∘ i₁) d := by
  obtain ⟨d, hd₂, hd₃, hd⟩ : ∃ d : X₂₃.carrier → Z.carrier, (∀ w, d (l₂ w) = k₁₂ (i₂ w)) ∧
      (∀ w, d (l₃ w) = k₃ w) ∧
      Unoriented.BordismB.TwoBordism.IsHGluing W₁.forget X₂₃.forget Z.forget (α₁₂ ∘ a₁)
        (h₂₃.1.desc (α₁₂ ∘ a₂) α₃) (β₁₂ ∘ b₁) (h₂₃.2.1.desc (β₁₂ ∘ b₂) β₃) (k₁₂ ∘ i₁) d :=
    h₁₂.forget.exists_assoc h₂₃.forget h.forget
  refine ⟨d, hd₂, hd₃, ?_⟩
  obtain ⟨-, hc, hi, ⟨hcov, hmeet⟩, hl, hl', hbi, ⟨ε, hε, hs₁, hs₂, ht₁, ht₂⟩, hin, hout⟩ :=
    id hd
  replace hl : ∀ w : W₁.carrier, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (k₁₂ ∘ i₁) w := hl
  replace hl' : ∀ x : X₂₃.carrier, x ∉ X₂₃.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ d x := hl'
  -- the pieces of the three gluings
  obtain ⟨-, -, ⟨-, ⟨-, hi₂i⟩, ⟨-, hiiff⟩, hio₁, hio₂, -⟩, -, ⟨εo, hεo, hiout⟩, -, -⟩ := id h₁₂
  obtain ⟨-, -, ⟨⟨-, hl₃c⟩, -, ⟨hlcov, hliff⟩, hlo₂, hlo₃, -⟩, ⟨εi, hεi, hlin⟩, -, -, -⟩ :=
    id h₂₃
  obtain ⟨-, -, ⟨-, -, -, hko₁₂, hko₃, -⟩, -⟩ := id h
  have hz : ∀ {δ : ℝ}, 0 < δ → (Manifold.halfLineMk 0).1 0 < δ := fun {δ} hδ => by
    rw [Unoriented.BordismB.TwoBordism.halfLineMk_coord_eq, max_self]
    exact hδ
  have hmd : ∀ {Q R : Type} [TopologicalSpace Q]
      [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) Q]
      [TopologicalSpace R]
      [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) R]
      {f : Q → R} {x : Q},
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ f x →
      MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) f x :=
    fun h => h.mdifferentiableAt (by simp)
  -- the side of the first gluing over `P` is the side of its second piece
  have F : ∀ c : (BordismB.cylinder P).carrier, X₁₂.outCollar (Manifold.halfLineMk 0, c) =
      i₂ (W₂.outCollar (Manifold.halfLineMk 0, c)) := fun c =>
    (hiout (Manifold.halfLineMk 0, c) (hz hεo)).symm
  -- the first piece does not meet the side of the first gluing over `P`
  have G₁ : ∀ w : W₁.carrier, i₁ w ∉ X₁₂.outCollar '' {p | p.1.1 0 = 0} := by
    intro w hw
    obtain ⟨c, hc⟩ := (Manifold.mem_image_halfLine_zero_iff X₁₂.outCollar (i₁ w)).1 hw
    rw [F c] at hc
    obtain ⟨c', -, hc'⟩ := (hiiff _ _).1 hc
    exact Set.disjoint_left.1 W₂.disjoint_range_inCollar_outCollar ⟨_, hc'.symm⟩ ⟨_, rfl⟩
  -- a point of the second piece on the side of the first gluing over `P`
  have G₂ : ∀ w : W₂.carrier, i₂ w ∈ X₁₂.outCollar '' {p | p.1.1 0 = 0} →
      w ∈ W₂.outCollar '' {p | p.1.1 0 = 0} := by
    intro w hw
    obtain ⟨c, hc⟩ := (Manifold.mem_image_halfLine_zero_iff X₁₂.outCollar (i₂ w)).1 hw
    rw [F c] at hc
    exact (Manifold.mem_image_halfLine_zero_iff W₂.outCollar w).2 ⟨c, hi₂i hc⟩
  have hK : IsClosed (X₂₃.inCollar '' {p | p.1.1 0 = 0}) := by
    have hset : X₂₃.inCollar '' {p | p.1.1 0 = 0} =
        range fun c : (BordismB.cylinder N).carrier =>
          X₂₃.inCollar (Manifold.halfLineMk 0, c) := by
      ext x
      rw [Manifold.mem_image_halfLine_zero_iff]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
    rw [hset]
    exact (isCompact_range (X₂₃.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id))).isClosed
  refine ⟨h₁₂.1.assoc h₂₃.1 h.1, h₁₂.2.1.assoc h₂₃.2.1 h.2.1,
    ⟨hc, hi, ⟨hcov, hmeet⟩, fun w hw => ⟨hl w hw, ?_⟩, fun x hx => ⟨hl' x hx, ?_⟩, hbi,
      isFaceCollar_outCollar _, isFaceCollar_inCollar _⟩, hin,
    hout, ⟨ε, hε, fun t ht => ⟨fun p => hs₁ (t, p) ht, fun p => hs₂ (t, p) ht⟩⟩,
    ⟨ε, hε, fun t ht => ⟨fun p => ht₁ (t, p) ht, fun p => ht₂ (t, p) ht⟩⟩⟩
  · -- the first piece
    exact Manifold.Orientation.PreservesAt.comp (hko₁₂ _ (G₁ w)).2 (hio₁ w hw).2
      (hmd (hko₁₂ _ (G₁ w)).1) (hmd (hio₁ w hw).1)
  · -- the second piece
    refine Manifold.Orientation.preservesAt_of_pieces (c₁ := W₂.outCollar)
      (c₂ := W₃.inCollar) (j₁ := l₂) (j₂ := l₃) hK hlcov
      (fun c => (hliff _ _).2 ⟨c, rfl, rfl⟩)
      W₃.isLocalDiffeomorph_inCollar.contMDiff.continuous W₃.injective_inCollar hl₃c hl'
      (fun w hw hx' => ?_) (fun w hw hx' => ?_) hx
    · -- a point of `W₂` off its two sides
      have hin₂ : w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
        intro hmem
        obtain ⟨c, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff W₂.inCollar w).1 hmem
        exact hx' ((Manifold.mem_image_halfLine_zero_iff X₂₃.inCollar _).2
          ⟨c, hlin (Manifold.halfLineMk 0, c) (hz hεi)⟩)
      have hk : i₂ w ∉ X₁₂.outCollar '' {p | p.1.1 0 = 0} := fun hmem => hw (G₂ w hmem)
      refine Manifold.Orientation.PreservesAt.of_comp_right (hlo₂ w hw).2 ?_ (hmd (hl' _ hx'))
        (hmd (hlo₂ w hw).1)
      rw [show d ∘ l₂ = k₁₂ ∘ i₂ from funext hd₂]
      exact Manifold.Orientation.PreservesAt.comp (hko₁₂ _ hk).2 (hio₂ w hin₂).2
        (hmd (hko₁₂ _ hk).1) (hmd (hio₂ w hin₂).1)
    · -- a point of `W₃` off its side over `P`
      refine Manifold.Orientation.PreservesAt.of_comp_right (hlo₃ w hw).2 ?_ (hmd (hl' _ hx'))
        (hmd (hlo₃ w hw).1)
      rw [show d ∘ l₃ = k₃ from funext hd₃]
      exact (hko₃ w hw).2

end TwoBordism

end BordismB

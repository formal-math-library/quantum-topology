/-
Vertical gluings of oriented bordisms between bordisms are associative.
-/
import Canon.Lemmas.Bordism.TwoVGlue
import Canon.Lemmas.Bordism.Unoriented.TwoVGlueAssoc
import Canon.Lemmas.Bordism.FaceCollar

/-!
# Associativity of the vertical gluing of oriented bordisms

Let `W₁`, `W₂`, `W₃` be oriented bordisms between bordisms, stacked: from `S` to `T`, from `T` to
`U` and from `U` to `V`.  If `X₁₂` is a vertical gluing of `W₁` and `W₂`, `X₂₃` a vertical gluing
of `W₂` and `W₃`, and `Z` a vertical gluing of `X₁₂` and `W₃`, all over vertical gluings of the
underlying bordisms for one identification of two stacked segments with one, then `Z` is also a
vertical gluing of `W₁` and `X₂₃`.

The underlying statement is `Unoriented.BordismB.TwoBordism.IsVGluing.exists_assoc`, which
provides the inclusion `d` of `X₂₃` in `Z`: it is the inclusion of `W₂` through `X₁₂` on `W₂`, and
the inclusion of `W₃` on `W₃`.  This file checks the orientations.  Away from the face `U`, the
map `d` preserves orientation because the inclusions of `W₂` and `W₃` in `X₂₃` and in `Z` do; at
a point of `U` it is a local diffeomorphism, and the point is a limit of points of `W₃` off the
face.

## Main results

* `BordismB.TwoBordism.IsVerticalGluing.exists_assoc`: associativity of vertical gluings.
* `BordismB.TwoBordism.exists_isVerticalGluing_assoc`: three stacked bordisms have vertical
  gluings bracketed to the left and to the right, with the same total bordism.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T U V : BordismB M N}
  {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {W₃ : TwoBordism U V}
  {X₁₂ : TwoBordism S U} {X₂₃ : TwoBordism T V} {Z : TwoBordism S V}
  {i₁ : W₁.carrier → X₁₂.carrier} {i₂ : W₂.carrier → X₁₂.carrier}
  {l₂ : W₂.carrier → X₂₃.carrier} {l₃ : W₃.carrier → X₂₃.carrier}
  {k₁₂ : X₁₂.carrier → Z.carrier} {k₃ : W₃.carrier → Z.carrier}
  {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}

/-- **Associativity of the vertical gluing of oriented bordisms.**  If `X₁₂` is a vertical gluing
of `W₁` and `W₂`, `X₂₃` a vertical gluing of `W₂` and `W₃`, and `Z` a vertical gluing of `X₁₂`
and `W₃`, the underlying bordisms being vertical gluings for one pair `k₁`, `k₂` of maps of the
segment, then `Z` is also a vertical gluing of `W₁` and `X₂₃`: the first piece is included
through `X₁₂`, and the second by a map `d` which is the inclusion through `X₁₂` on `W₂` and the
inclusion of `W₃` on `W₃`. -/
theorem IsVerticalGluing.exists_assoc (h₁₂ : IsVerticalGluing W₁ W₂ X₁₂ i₁ i₂)
    (h₂₃ : IsVerticalGluing W₂ W₃ X₂₃ l₂ l₃) (h : IsVerticalGluing X₁₂ W₃ Z k₁₂ k₃)
    (g₁₂ : Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ W₁.forget W₂.forget X₁₂.forget i₁ i₂)
    (g₂₃ : Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ W₂.forget W₃.forget X₂₃.forget l₂ l₃)
    (g : Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ X₁₂.forget W₃.forget Z.forget k₁₂ k₃) :
    ∃ d : X₂₃.carrier → Z.carrier, (∀ w, d (l₂ w) = k₁₂ (i₂ w)) ∧ (∀ w, d (l₃ w) = k₃ w) ∧
      IsVerticalGluing W₁ X₂₃ Z (k₁₂ ∘ i₁) d := by
  have hM := g₁₂.2.2.2.2.2.2.2.2.1
  have hN := g₁₂.2.2.2.2.2.2.2.2.2.1
  obtain ⟨d, hd₂, hd₃, hd⟩ : ∃ d : X₂₃.carrier → Z.carrier, (∀ w, d (l₂ w) = k₁₂ (i₂ w)) ∧
      (∀ w, d (l₃ w) = k₃ w) ∧ Unoriented.BordismB.TwoBordism.IsVGluing (k₁ ∘ k₁)
        (Unoriented.BordismB.assocSegment k₁ k₂) W₁.forget X₂₃.forget Z.forget (k₁₂ ∘ i₁) d :=
    g₁₂.exists_assoc g₂₃ g
    (Unoriented.BordismB.isGluing_cylinderMap_assocSegment hM)
    (Unoriented.BordismB.isGluing_cylinderMap_assocSegment hN)
    (Unoriented.BordismB.cylinderMap_assocSegment_left hM)
    (Unoriented.BordismB.cylinderMap_assocSegment_right hM)
    (Unoriented.BordismB.cylinderMap_assocSegment_left hN)
    (Unoriented.BordismB.cylinderMap_assocSegment_right hN)
  refine ⟨d, hd₂, hd₃, ?_⟩
  obtain ⟨hc, hi, ⟨hcov, hmeet⟩, hl₁, hl₂, hbi, hsrc, htgt, -, -, ε, hε, hM₁, hM₂, hN₁, hN₂⟩ :=
    id hd
  replace hl₁ : ∀ a : W₁.carrier, a ∉ W₁.targetCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (k₁₂ ∘ i₁) a := hl₁
  replace hl₂ : ∀ b : X₂₃.carrier, b ∉ X₂₃.sourceCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ d b := hl₂
  -- the pieces of the three gluings
  obtain ⟨⟨-, -, ⟨-, hiiff⟩, hio₁, hio₂, -⟩, -, ⟨εb, hεb, hitgt⟩, -⟩ := id h₁₂
  obtain ⟨⟨⟨-, hl₃c⟩, -, ⟨hlcov, hliff⟩, hlo₂, hlo₃, -⟩, ⟨εd, hεd, hlsrc⟩, -, -⟩ := id h₂₃
  obtain ⟨⟨-, -, -, hko₁₂, hko₃, -⟩, -, -, -⟩ := id h
  -- the faces of the intermediate gluings
  have F₁ : ∀ q : U.carrier, i₂ (W₂.targetCollar (Manifold.halfLineMk 0, q)) =
      X₁₂.targetCollar (Manifold.halfLineMk 0, q) := fun q =>
    hitgt _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hεb q)
  have F₂ : ∀ q : T.carrier, l₂ (W₂.sourceCollar (Manifold.halfLineMk 0, q)) =
      X₂₃.sourceCollar (Manifold.halfLineMk 0, q) := fun q =>
    hlsrc _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hεd q)
  -- the first piece does not meet the target face of the first gluing
  have G₁ : ∀ w : W₁.carrier, i₁ w ∉ X₁₂.targetCollar '' {p | p.1.1 0 = 0} := by
    intro w hw
    obtain ⟨q, hq⟩ := (Manifold.mem_image_halfLine_zero_iff X₁₂.targetCollar (i₁ w)).1 hw
    rw [← F₁ q] at hq
    obtain ⟨q', -, hq'⟩ := (hiiff _ _).1 hq
    exact W₂.forget.sourceCollar_ne_targetCollar _ _ hq'.symm
  -- a point of the second piece on the target face of the first gluing
  have G₂ : ∀ w : W₂.carrier, i₂ w ∈ X₁₂.targetCollar '' {p | p.1.1 0 = 0} →
      w ∈ W₂.targetCollar '' {p | p.1.1 0 = 0} := by
    intro w hw
    obtain ⟨q, hq⟩ := (Manifold.mem_image_halfLine_zero_iff X₁₂.targetCollar (i₂ w)).1 hw
    rw [← F₁ q] at hq
    exact (Manifold.mem_image_halfLine_zero_iff W₂.targetCollar w).2 ⟨q, g₁₂.2.1.2 hq⟩
  have hdd : ∀ b : X₂₃.carrier, b ∉ X₂₃.sourceCollar '' {p | p.1.1 0 = 0} →
      MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) d b :=
    fun b hb => (hl₂ b hb).mdifferentiableAt (by simp)
  -- the second inclusion preserves orientation on the last piece, off its source face
  have O₃ : ∀ w : W₃.carrier, w ∉ W₃.sourceCollar '' {p | p.1.1 0 = 0} →
      l₃ w ∉ X₂₃.sourceCollar '' {p | p.1.1 0 = 0} →
      X₂₃.orientation.PreservesAt Z.orientation d (l₃ w) := by
    intro w hw hb
    refine Manifold.Orientation.PreservesAt.of_comp_right (hlo₃ w hw).2 ?_ (hdd _ hb)
      ((hlo₃ w hw).1.mdifferentiableAt (by simp))
    rw [show d ∘ l₃ = k₃ from funext hd₃]
    exact (hko₃ w hw).2
  refine ⟨⟨hc, hi, ⟨hcov, hmeet⟩, fun a ha => ⟨hl₁ a ha, ?_⟩, fun b hb => ⟨hl₂ b hb, ?_⟩, hbi,
    isFaceCollar_targetCollar _, isFaceCollar_sourceCollar _⟩,
    hsrc, htgt, k₁ ∘ k₁, Unoriented.BordismB.assocSegment k₁ k₂, ε, hε,
    fun t u x ht => ⟨hM₁ (t, (cylinderDiffeomorph M).symm (u, x)) ht,
      hM₂ (t, (cylinderDiffeomorph M).symm (u, x)) ht⟩,
    fun t u y ht => ⟨hN₁ (t, (cylinderDiffeomorph N).symm (u, y)) ht,
      hN₂ (t, (cylinderDiffeomorph N).symm (u, y)) ht⟩⟩
  · -- the first piece
    exact Manifold.Orientation.PreservesAt.comp (hko₁₂ _ (G₁ a)).2 (hio₁ a ha).2
      ((hko₁₂ _ (G₁ a)).1.mdifferentiableAt (by simp))
      ((hio₁ a ha).1.mdifferentiableAt (by simp))
  · -- the second piece
    have hseam : ∀ q : U.carrier,
        l₃ (W₃.sourceCollar (Manifold.halfLineMk 0, q)) ∉
          X₂₃.sourceCollar '' {p | p.1.1 0 = 0} →
        X₂₃.orientation.PreservesAt Z.orientation d
          (l₃ (W₃.sourceCollar (Manifold.halfLineMk 0, q))) := by
      intro q hq
      refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞)
        (by simp) (hl₂ _ hq) ?_
      have hγ : Continuous fun s : ℝ => l₃ (W₃.sourceCollar (Manifold.halfLineMk s, q)) :=
        hl₃c.comp (W₃.forget.continuous_sourceCollar.comp
          (Manifold.continuous_halfLineMk.prodMk continuous_const))
      have hopen : IsOpen (X₂₃.sourceCollar '' {p | p.1.1 0 = 0})ᶜ := by
        have hset : X₂₃.sourceCollar '' {p | p.1.1 0 = 0} =
            range fun y : T.carrier => X₂₃.sourceCollar (Manifold.halfLineMk 0, y) := by
          ext x
          rw [Manifold.mem_image_halfLine_zero_iff]
          exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
        rw [hset]
        exact (isCompact_range (X₂₃.forget.continuous_sourceCollar.comp
          (continuous_const.prodMk continuous_id))).isClosed.isOpen_compl
      have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
          l₃ (W₃.sourceCollar (Manifold.halfLineMk s, q)) ∈
            {x | X₂₃.orientation.PreservesAt Z.orientation d x} := by
        have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, l₃ (W₃.sourceCollar (Manifold.halfLineMk s, q)) ∈
            (X₂₃.sourceCollar '' {p | p.1.1 0 = 0})ᶜ :=
          nhdsWithin_le_nhds (hγ.continuousAt.preimage_mem_nhds (hopen.mem_nhds hq))
        filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
        refine O₃ _ ?_ hs
        rintro ⟨p, hp, hps⟩
        have hp' : p.1.1 0 = 0 := hp
        rw [W₃.injective_sourceCollar hps] at hp'
        have hs' : (Manifold.halfLineMk s).1 0 = s := by
          rw [Unoriented.BordismB.TwoBordism.halfLineMk_coord_eq, max_eq_left (le_of_lt hs0)]
        exact (ne_of_gt hs0) (hs'.symm.trans hp')
      exact mem_closure_of_frequently_of_tendsto hev.frequently
        ((hγ.tendsto 0).mono_left nhdsWithin_le_nhds)
    have hb' : b ∈ range l₂ ∪ range l₃ := hlcov ▸ mem_univ b
    rcases hb' with ⟨w₂, rfl⟩ | ⟨w₃, rfl⟩
    · have hin : w₂ ∉ W₂.sourceCollar '' {p | p.1.1 0 = 0} := by
        intro hw
        obtain ⟨q, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff W₂.sourceCollar w₂).1 hw
        exact hb ((Manifold.mem_image_halfLine_zero_iff X₂₃.sourceCollar _).2 ⟨q, F₂ q⟩)
      by_cases hout : w₂ ∈ W₂.targetCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨q, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff W₂.targetCollar w₂).1 hout
        have e : l₂ (W₂.targetCollar (Manifold.halfLineMk 0, q)) =
            l₃ (W₃.sourceCollar (Manifold.halfLineMk 0, q)) := (hliff _ _).2 ⟨q, rfl, rfl⟩
        rw [e] at hb ⊢
        exact hseam q hb
      · refine Manifold.Orientation.PreservesAt.of_comp_right (hlo₂ w₂ hout).2 ?_ (hdd _ hb)
          ((hlo₂ w₂ hout).1.mdifferentiableAt (by simp))
        rw [show d ∘ l₂ = k₁₂ ∘ i₂ from funext hd₂]
        have hk : i₂ w₂ ∉ X₁₂.targetCollar '' {p | p.1.1 0 = 0} := fun hw => hout (G₂ w₂ hw)
        exact Manifold.Orientation.PreservesAt.comp (hko₁₂ _ hk).2 (hio₂ w₂ hin).2
          ((hko₁₂ _ hk).1.mdifferentiableAt (by simp))
          ((hio₂ w₂ hin).1.mdifferentiableAt (by simp))
    · by_cases hin : w₃ ∈ W₃.sourceCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨q, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff W₃.sourceCollar w₃).1 hin
        exact hseam q hb
      · exact O₃ w₃ hin hb

/-- **Three stacked oriented bordisms have vertical gluings bracketed both ways.**  For oriented
bordisms `W₁`, `W₂`, `W₃` between bordisms, from `S` to `T`, from `T` to `U` and from `U` to `V`,
there are vertical gluings `X₁₂` of `W₁` and `W₂`, `X₂₃` of `W₂` and `W₃`, and one bordism `Z`
which is a vertical gluing of `X₁₂` and `W₃` and also a vertical gluing of `W₁` and `X₂₃`. -/
theorem exists_isVerticalGluing_assoc (W₁ : TwoBordism S T) (W₂ : TwoBordism T U)
    (W₃ : TwoBordism U V) :
    ∃ (X₁₂ : TwoBordism S U) (X₂₃ : TwoBordism T V) (Z : TwoBordism S V)
      (i₁ : W₁.carrier → X₁₂.carrier) (i₂ : W₂.carrier → X₁₂.carrier)
      (l₂ : W₂.carrier → X₂₃.carrier) (l₃ : W₃.carrier → X₂₃.carrier)
      (k₁₂ : X₁₂.carrier → Z.carrier) (k₃ : W₃.carrier → Z.carrier)
      (d : X₂₃.carrier → Z.carrier),
      IsVerticalGluing W₁ W₂ X₁₂ i₁ i₂ ∧ IsVerticalGluing W₂ W₃ X₂₃ l₂ l₃ ∧
        IsVerticalGluing X₁₂ W₃ Z k₁₂ k₃ ∧ IsVerticalGluing W₁ X₂₃ Z (k₁₂ ∘ i₁) d ∧
        (∀ w, d (l₂ w) = k₁₂ (i₂ w)) ∧ ∀ w, d (l₃ w) = k₃ w := by
  obtain ⟨j₁, j₂, k₁, k₂, -, hk⟩ := W₁.exists_isVerticalGluing_isVGluing_cylinder_right
  have hM := hk.2.2.2.2.2.2.2.2.1
  have hN := hk.2.2.2.2.2.2.2.2.2.1
  obtain ⟨X₁₂, i₁, i₂, h₁₂, g₁₂⟩ := exists_isVerticalGluing_isVGluing hM hN W₁ W₂
  obtain ⟨X₂₃, l₂, l₃, h₂₃, g₂₃⟩ := exists_isVerticalGluing_isVGluing hM hN W₂ W₃
  obtain ⟨Z, k₁₂, k₃, h, g⟩ := exists_isVerticalGluing_isVGluing hM hN X₁₂ W₃
  obtain ⟨d, hd₂, hd₃, hd⟩ := h₁₂.exists_assoc h₂₃ h g₁₂ g₂₃ g
  exact ⟨X₁₂, X₂₃, Z, i₁, i₂, l₂, l₃, k₁₂, k₃, d, h₁₂, h₂₃, h, hd, hd₂, hd₃⟩

end TwoBordism

end BordismB

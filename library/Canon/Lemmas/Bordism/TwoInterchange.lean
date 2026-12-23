/-
The interchange law for the vertical and the horizontal gluing of oriented bordisms between
bordisms.
-/
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.TwoVGlue
import Canon.Lemmas.Bordism.Unoriented.CylinderSqueeze
import Canon.Lemmas.Bordism.Unoriented.TwoInterchange
import Canon.Lemmas.Bordism.FaceCollar

/-!
# The interchange law for oriented bordisms between bordisms

Let `X₁` be a horizontal gluing of the oriented bordisms `W₁` and `W₁'`, let `X₂` be a horizontal
gluing of `W₂` and `W₂'`, and let `Z` be a vertical gluing of `X₁` and `X₂`.  Then `Z` is also a
horizontal gluing of a vertical gluing `Y` of `W₁` and `W₂` and a vertical gluing `Y'` of `W₁'`
and `W₂'`.

The underlying statement is `Unoriented.BordismB.TwoBordism.IsVGluing.exists_isHGluing`, which
provides the inclusions of `Y` and `Y'` in `Z`.  This file checks the orientations: away from
the seam of `Y` its inclusion preserves orientation because the inclusions of the four pieces
do, and a point of the seam off the common side is a limit of points of the second piece
(`Manifold.Orientation.preservesAt_of_pieces`).

## Main results

* `Manifold.Orientation.preservesAt_of_pieces`: a map out of a manifold glued from two pieces
  preserves orientation where it is a local diffeomorphism, if it does so on the two pieces
  off the seam.
* `BordismB.TwoBordism.IsHorizontalGluing.forget`: a horizontal gluing of oriented bordisms lies
  over a horizontal gluing of the underlying bordisms.
* `Unoriented.BordismB.exists_isGluing_cylinderMap`: one pair of maps of the segment identifies
  two stacked segments with one over every closed manifold.
* `BordismB.TwoBordism.IsVerticalGluing.exists_isHorizontalGluing`: the interchange law for
  gluings.
* `BordismB.TwoBordism.IsHorizontalGluing.exists_interchange`: the two glued rows of a square of
  bordisms have a vertical gluing which is also a horizontal gluing of the two glued columns.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] {A : Type*} {B : Type*} [TopologicalSpace B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold I' 1 Z]

/-- **A map out of a glued manifold preserves orientation if it does so on the two pieces.**  Let
`j₁ : A → X` and `j₂ : B → X` cover the oriented manifold `X` and agree on a face `F`, which has
the collars `c₁` in `A` and `c₂` in `B`, and let `K` be a closed subset of `X`.  If `e : X → Z`
is a local diffeomorphism at the points off `K`, and preserves orientation at the points `j₁ a`
and `j₂ b` off `K` with `a` and `b` off the face, then `e` preserves orientation at every point
off `K`: a point of the face is a limit of points `j₂ (c₂ (s, y))` with `s > 0`. -/
theorem Orientation.preservesAt_of_pieces {oX : Orientation I X} {oZ : Orientation I' Z}
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B} {j₁ : A → X}
    {j₂ : B → X} {e : X → Z} {K : Set X} (hK : IsClosed K)
    (hcov : range j₁ ∪ range j₂ = univ)
    (hface : ∀ y : F, j₁ (c₁ (halfLineMk 0, y)) = j₂ (c₂ (halfLineMk 0, y)))
    (hc₂ : Continuous c₂) (hc₂i : Injective c₂) (hj₂ : Continuous j₂)
    (he : ∀ x, x ∉ K → IsLocalDiffeomorphAt I I' ∞ e x)
    (h₁ : ∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → j₁ a ∉ K → oX.PreservesAt oZ e (j₁ a))
    (h₂ : ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → j₂ b ∉ K → oX.PreservesAt oZ e (j₂ b))
    {x : X} (hx : x ∉ K) : oX.PreservesAt oZ e x := by
  have seam : ∀ y : F, j₂ (c₂ (halfLineMk 0, y)) ∉ K →
      oX.PreservesAt oZ e (j₂ (c₂ (halfLineMk 0, y))) := by
    intro y hy
    refine Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (he _ hy) ?_
    have hγ : Continuous fun s : ℝ => j₂ (c₂ (halfLineMk s, y)) :=
      hj₂.comp (hc₂.comp (continuous_halfLineMk.prodMk continuous_const))
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
        j₂ (c₂ (halfLineMk s, y)) ∈ {x | oX.PreservesAt oZ e x} := by
      have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, j₂ (c₂ (halfLineMk s, y)) ∈ Kᶜ :=
        nhdsWithin_le_nhds (hγ.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hy))
      filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
      refine h₂ _ ?_ hs
      rintro ⟨p, hp, hps⟩
      have hp' : p.1.1 0 = 0 := hp
      rw [hc₂i hps] at hp'
      have hs' : (halfLineMk s).1 0 = s := by
        rw [Unoriented.BordismB.TwoBordism.halfLineMk_coord_eq, max_eq_left (le_of_lt hs0)]
      exact (ne_of_gt hs0) (hs'.symm.trans hp')
    exact mem_closure_of_frequently_of_tendsto hev.frequently
      ((hγ.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hx' : x ∈ range j₁ ∪ range j₂ := hcov ▸ mem_univ x
  rcases hx' with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · by_cases ha : a ∈ c₁ '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (mem_image_halfLine_zero_iff c₁ a).1 ha
      rw [hface y] at hx ⊢
      exact seam y hx
    · exact h₁ a ha hx
  · by_cases hb : b ∈ c₂ '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (mem_image_halfLine_zero_iff c₂ b).1 hb
      exact seam y hx
    · exact h₂ b hb hx

end Manifold

namespace Unoriented.BordismB

/-- One pair of maps of the segment identifies two stacked segments with one over every closed
manifold: it presents every cylinder as a gluing of two copies of itself. -/
theorem exists_isGluing_cylinderMap : ∃ k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
    ∀ {m : ℕ} (M : ClosedManifold m), IsGluing (cylinder M) (cylinder M) (cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂) := by
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos
  obtain ⟨β, hβ⟩ := _root_.BordismB.exists_isCylinderReparam
  exact ⟨_, _, fun M => isGluing_cylinder_squeezeOut M (δ := 1) one_pos Φ hmono hΦ0 hΦR hβ⟩

end Unoriented.BordismB

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
  {S T U : BordismB M N} {S' T' U' : BordismB N P} {A B C : BordismB M P}
  {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier}
  {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
  {c₁ : U.carrier → C.carrier} {c₂ : U'.carrier → C.carrier}
  {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {W₁' : TwoBordism S' T'} {W₂' : TwoBordism T' U'}
  {X₁ : TwoBordism A B} {X₂ : TwoBordism B C} {Y : TwoBordism S U} {Y' : TwoBordism S' U'}
  {Z : TwoBordism A C}
  {h₁ : W₁.carrier → X₁.carrier} {h₁' : W₁'.carrier → X₁.carrier}
  {h₂ : W₂.carrier → X₂.carrier} {h₂' : W₂'.carrier → X₂.carrier}
  {v₁ : W₁.carrier → Y.carrier} {v₂ : W₂.carrier → Y.carrier}
  {v₁' : W₁'.carrier → Y'.carrier} {v₂' : W₂'.carrier → Y'.carrier}
  {z₁ : X₁.carrier → Z.carrier} {z₂ : X₂.carrier → Z.carrier}

/-- A horizontal gluing of oriented bordisms between bordisms lies over a horizontal gluing of
the underlying bordisms, by the same maps. -/
theorem IsHorizontalGluing.forget (h : IsHorizontalGluing W₁ W₁' X₁ a₁ a₂ b₁ b₂ h₁ h₁') :
    Unoriented.BordismB.TwoBordism.IsHGluing W₁.forget W₁'.forget X₁.forget a₁ a₂ b₁ b₂ h₁
      h₁' := by
  obtain ⟨hA, hB, ⟨hc, hi, hcm, hl, hl', hbi, -⟩, hin, hout, ⟨ε₁, hε₁, hs⟩, ⟨ε₂, hε₂, ht⟩⟩ := h
  exact ⟨⟨hA.forget, hB.forget⟩, hc, hi, hcm, fun w hw => (hl w hw).1,
    fun w hw => (hl' w hw).1, hbi,
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
      fun p hp => (hs p.1 (hp.trans_le (min_le_left _ _))).1 p.2,
      fun p hp => (hs p.1 (hp.trans_le (min_le_left _ _))).2 p.2,
      fun p hp => (ht p.1 (hp.trans_le (min_le_right _ _))).1 p.2,
      fun p hp => (ht p.1 (hp.trans_le (min_le_right _ _))).2 p.2⟩, hin, hout⟩

/-- **The interchange law for gluings of oriented bordisms.**  If `X₁` is a horizontal gluing of
`W₁` and `W₁'`, `X₂` a horizontal gluing of `W₂` and `W₂'`, and `Z` a vertical gluing of `X₁`
and `X₂`, then `Z` is a horizontal gluing of any vertical gluing `Y` of `W₁` and `W₂` and any
vertical gluing `Y'` of `W₁'` and `W₂'`, by maps which include the four pieces as before; the
underlying bordisms of the three vertical gluings are to be vertical gluings for one pair `k₁`,
`k₂` of maps of the segment. -/
theorem IsVerticalGluing.exists_isHorizontalGluing (hY : IsVerticalGluing W₁ W₂ Y v₁ v₂)
    (hX₁ : IsHorizontalGluing W₁ W₁' X₁ a₁ a₂ b₁ b₂ h₁ h₁')
    (hX₂ : IsHorizontalGluing W₂ W₂' X₂ b₁ b₂ c₁ c₂ h₂ h₂')
    (hY' : IsVerticalGluing W₁' W₂' Y' v₁' v₂') (hZ : IsVerticalGluing X₁ X₂ Z z₁ z₂)
    (gY : Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ W₁.forget W₂.forget Y.forget v₁ v₂)
    (gY' : Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ W₁'.forget W₂'.forget Y'.forget v₁'
      v₂')
    (gZ : Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ X₁.forget X₂.forget Z.forget z₁ z₂) :
    ∃ (e : Y.carrier → Z.carrier) (e' : Y'.carrier → Z.carrier),
      (∀ w, e (v₁ w) = z₁ (h₁ w)) ∧ (∀ w, e (v₂ w) = z₂ (h₂ w)) ∧
      (∀ w, e' (v₁' w) = z₁ (h₁' w)) ∧ (∀ w, e' (v₂' w) = z₂ (h₂' w)) ∧
      IsHorizontalGluing Y Y' Z a₁ a₂ c₁ c₂ e e' := by
  obtain ⟨e, e', he₁, he₂, he₁', he₂', hH⟩ : ∃ (e : Y.carrier → Z.carrier)
      (e' : Y'.carrier → Z.carrier), (∀ w, e (v₁ w) = z₁ (h₁ w)) ∧ (∀ w, e (v₂ w) = z₂ (h₂ w)) ∧
      (∀ w, e' (v₁' w) = z₁ (h₁' w)) ∧ (∀ w, e' (v₂' w) = z₂ (h₂' w)) ∧
      Unoriented.BordismB.TwoBordism.IsHGluing Y.forget Y'.forget Z.forget a₁ a₂ c₁ c₂ e e' :=
    gY.exists_isHGluing hX₁.forget hX₂.forget gY' gZ
  refine ⟨e, e', he₁, he₂, he₁', he₂', ?_⟩
  obtain ⟨-, hc, hi, ⟨hcov, hmeet⟩, hl, hl', hbi, ⟨ε, hε, hs₁, hs₂, ht₁, ht₂⟩, hin, hout⟩ :=
    id hH
  replace hl : ∀ y : Y.carrier, y ∉ Y.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ e y := hl
  replace hl' : ∀ y : Y'.carrier, y ∉ Y'.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ e' y := hl'
  -- the pieces of the five gluings
  obtain ⟨⟨⟨-, hv₂c⟩, -, ⟨hvcov, hviff⟩, hvo₁, hvo₂, -⟩, -, -, -⟩ := id hY
  obtain ⟨⟨⟨-, hv₂c'⟩, -, ⟨hvcov', hviff'⟩, hvo₁', hvo₂', -⟩, -, -, -⟩ := id hY'
  obtain ⟨⟨-, -, -, hzo₁, hzo₂, -⟩, -, -, -⟩ := id hZ
  obtain ⟨-, -, ⟨-, -, -, hho₁, hho₁', -⟩, -⟩ := id hX₁
  obtain ⟨-, -, ⟨-, -, -, hho₂, hho₂', -⟩, -⟩ := id hX₂
  obtain ⟨-, -, -, -, -, -, -, -, -, -, εc, hεc, hvin₁, hvin₂, hvout₁, hvout₂⟩ := id gY
  obtain ⟨-, -, -, -, -, -, -, -, -, -, εc', hεc', hvin₁', hvin₂', hvout₁', hvout₂'⟩ := id gY'
  have hz : ∀ {δ : ℝ}, 0 < δ → (Manifold.halfLineMk 0).1 0 < δ := fun {δ} hδ => by
    rw [Unoriented.BordismB.TwoBordism.halfLineMk_coord_eq, max_self]
    exact hδ
  have hclosed : ∀ {F Q : Type} [TopologicalSpace F] [CompactSpace F] [TopologicalSpace Q]
      [T2Space Q] {c : EuclideanHalfSpace 1 × F → Q}, Continuous c →
      IsClosed (c '' {p | p.1.1 0 = 0}) := by
    intro F Q _ _ _ _ c hc
    have hset : c '' {p | p.1.1 0 = 0} = range fun y : F => c (Manifold.halfLineMk 0, y) := by
      ext x
      rw [Manifold.mem_image_halfLine_zero_iff]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
    rw [hset]
    exact (isCompact_range (hc.comp (continuous_const.prodMk continuous_id))).isClosed
  have hmd : ∀ {Q R : Type} [TopologicalSpace Q]
      [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) Q]
      [TopologicalSpace R]
      [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) R]
      {f : Q → R} {x : Q},
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ f x →
      MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) f x :=
    fun h => h.mdifferentiableAt (by simp)
  refine ⟨hX₁.1, hX₂.2.1, ⟨hc, hi, ⟨hcov, hmeet⟩, fun y hy => ⟨hl y hy, ?_⟩,
    fun y hy => ⟨hl' y hy, ?_⟩, hbi,
      isFaceCollar_outCollar _, isFaceCollar_inCollar _⟩, hin, hout,
    ⟨ε, hε, fun t ht => ⟨fun p => hs₁ (t, p) ht, fun p => hs₂ (t, p) ht⟩⟩,
    ⟨ε, hε, fun t ht => ⟨fun p => ht₁ (t, p) ht, fun p => ht₂ (t, p) ht⟩⟩⟩
  · -- the inclusion of `Y`
    refine Manifold.Orientation.preservesAt_of_pieces (c₁ := W₁.targetCollar)
      (c₂ := W₂.sourceCollar) (j₁ := v₁) (j₂ := v₂)
      (hclosed Y.isLocalDiffeomorph_outCollar.contMDiff.continuous) hvcov
      (fun q => (hviff _ _).2 ⟨q, rfl, rfl⟩)
      W₂.isLocalDiffeomorph_sourceCollar.contMDiff.continuous
      W₂.injective_sourceCollar hv₂c hl (fun w hw hy' => ?_) (fun w hw hy' => ?_) hy
    · -- a point of `W₁` off its target face and off the side
      have hside : w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := by
        intro hmem
        obtain ⟨c, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff W₁.outCollar w).1 hmem
        exact hy' ((Manifold.mem_image_halfLine_zero_iff Y.outCollar _).2
          ⟨_, hvout₁ (Manifold.halfLineMk 0, c) (hz hεc)⟩)
      have hface : h₁ w ∉ X₁.targetCollar '' {p | p.1.1 0 = 0} := by
        intro hmem
        obtain ⟨b, hb⟩ := (Manifold.mem_image_halfLine_zero_iff X₁.targetCollar _).1 hmem
        obtain ⟨q, -, rfl⟩ := hX₁.forget.exists_of_left_eq_targetCollar_zero hb
        exact hw ((Manifold.mem_image_halfLine_zero_iff W₁.targetCollar _).2 ⟨q, rfl⟩)
      refine Manifold.Orientation.PreservesAt.of_comp_right (hvo₁ w hw).2 ?_ (hmd (hl _ hy'))
        (hmd (hvo₁ w hw).1)
      rw [show e ∘ v₁ = z₁ ∘ h₁ from funext he₁]
      exact Manifold.Orientation.PreservesAt.comp (hzo₁ _ hface).2 (hho₁ w hside).2
        (hmd (hzo₁ _ hface).1) (hmd (hho₁ w hside).1)
    · -- a point of `W₂` off its source face and off the side
      have hside : w ∉ W₂.outCollar '' {p | p.1.1 0 = 0} := by
        intro hmem
        obtain ⟨c, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff W₂.outCollar w).1 hmem
        exact hy' ((Manifold.mem_image_halfLine_zero_iff Y.outCollar _).2
          ⟨_, hvout₂ (Manifold.halfLineMk 0, c) (hz hεc)⟩)
      have hface : h₂ w ∉ X₂.sourceCollar '' {p | p.1.1 0 = 0} := by
        intro hmem
        obtain ⟨b, hb⟩ := (Manifold.mem_image_halfLine_zero_iff X₂.sourceCollar _).1 hmem
        obtain ⟨q, -, rfl⟩ := hX₂.forget.exists_of_left_eq_sourceCollar_zero hb
        exact hw ((Manifold.mem_image_halfLine_zero_iff W₂.sourceCollar _).2 ⟨q, rfl⟩)
      refine Manifold.Orientation.PreservesAt.of_comp_right (hvo₂ w hw).2 ?_ (hmd (hl _ hy'))
        (hmd (hvo₂ w hw).1)
      rw [show e ∘ v₂ = z₂ ∘ h₂ from funext he₂]
      exact Manifold.Orientation.PreservesAt.comp (hzo₂ _ hface).2 (hho₂ w hside).2
        (hmd (hzo₂ _ hface).1) (hmd (hho₂ w hside).1)
  · -- the inclusion of `Y'`
    refine Manifold.Orientation.preservesAt_of_pieces (c₁ := W₁'.targetCollar)
      (c₂ := W₂'.sourceCollar) (j₁ := v₁') (j₂ := v₂')
      (hclosed Y'.isLocalDiffeomorph_inCollar.contMDiff.continuous) hvcov'
      (fun q => (hviff' _ _).2 ⟨q, rfl, rfl⟩)
      W₂'.isLocalDiffeomorph_sourceCollar.contMDiff.continuous
      W₂'.injective_sourceCollar hv₂c' hl' (fun w hw hy' => ?_) (fun w hw hy' => ?_) hy
    · -- a point of `W₁'` off its target face and off the side
      have hside : w ∉ W₁'.inCollar '' {p | p.1.1 0 = 0} := by
        intro hmem
        obtain ⟨c, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff W₁'.inCollar w).1 hmem
        exact hy' ((Manifold.mem_image_halfLine_zero_iff Y'.inCollar _).2
          ⟨_, hvin₁' (Manifold.halfLineMk 0, c) (hz hεc')⟩)
      have hface : h₁' w ∉ X₁.targetCollar '' {p | p.1.1 0 = 0} := by
        intro hmem
        obtain ⟨b, hb⟩ := (Manifold.mem_image_halfLine_zero_iff X₁.targetCollar _).1 hmem
        obtain ⟨q, -, rfl⟩ := hX₁.forget.exists_of_right_eq_targetCollar_zero hb
        exact hw ((Manifold.mem_image_halfLine_zero_iff W₁'.targetCollar _).2 ⟨q, rfl⟩)
      refine Manifold.Orientation.PreservesAt.of_comp_right (hvo₁' w hw).2 ?_
        (hmd (hl' _ hy')) (hmd (hvo₁' w hw).1)
      rw [show e' ∘ v₁' = z₁ ∘ h₁' from funext he₁']
      exact Manifold.Orientation.PreservesAt.comp (hzo₁ _ hface).2 (hho₁' w hside).2
        (hmd (hzo₁ _ hface).1) (hmd (hho₁' w hside).1)
    · -- a point of `W₂'` off its source face and off the side
      have hside : w ∉ W₂'.inCollar '' {p | p.1.1 0 = 0} := by
        intro hmem
        obtain ⟨c, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff W₂'.inCollar w).1 hmem
        exact hy' ((Manifold.mem_image_halfLine_zero_iff Y'.inCollar _).2
          ⟨_, hvin₂' (Manifold.halfLineMk 0, c) (hz hεc')⟩)
      have hface : h₂' w ∉ X₂.sourceCollar '' {p | p.1.1 0 = 0} := by
        intro hmem
        obtain ⟨b, hb⟩ := (Manifold.mem_image_halfLine_zero_iff X₂.sourceCollar _).1 hmem
        obtain ⟨q, -, rfl⟩ := hX₂.forget.exists_of_right_eq_sourceCollar_zero hb
        exact hw ((Manifold.mem_image_halfLine_zero_iff W₂'.sourceCollar _).2 ⟨q, rfl⟩)
      refine Manifold.Orientation.PreservesAt.of_comp_right (hvo₂' w hw).2 ?_
        (hmd (hl' _ hy')) (hmd (hvo₂' w hw).1)
      rw [show e' ∘ v₂' = z₂ ∘ h₂' from funext he₂']
      exact Manifold.Orientation.PreservesAt.comp (hzo₂ _ hface).2 (hho₂' w hside).2
        (hmd (hzo₂ _ hface).1) (hmd (hho₂' w hside).1)

/-- **Two glued rows of a square of oriented bordisms can be glued by columns.**  Let `W₁` and
`W₂` be stacked bordisms between bordisms from `M` to `N`, and `W₁'` and `W₂'` stacked bordisms
between bordisms from `N` to `P`.  If `X₁` is a horizontal gluing of `W₁` and `W₁'`, and `X₂` a
horizontal gluing of `W₂` and `W₂'`, then there are vertical gluings `Y` of `W₁`, `W₂` and `Y'`
of `W₁'`, `W₂'`, and one bordism `Z` which is a vertical gluing of `X₁` and `X₂` and also a
horizontal gluing of `Y` and `Y'`. -/
theorem IsHorizontalGluing.exists_interchange
    (hX₁ : IsHorizontalGluing W₁ W₁' X₁ a₁ a₂ b₁ b₂ h₁ h₁')
    (hX₂ : IsHorizontalGluing W₂ W₂' X₂ b₁ b₂ c₁ c₂ h₂ h₂') :
    ∃ (Y : TwoBordism S U) (Y' : TwoBordism S' U') (Z : TwoBordism A C)
      (v₁ : W₁.carrier → Y.carrier) (v₂ : W₂.carrier → Y.carrier)
      (v₁' : W₁'.carrier → Y'.carrier) (v₂' : W₂'.carrier → Y'.carrier)
      (z₁ : X₁.carrier → Z.carrier) (z₂ : X₂.carrier → Z.carrier)
      (e : Y.carrier → Z.carrier) (e' : Y'.carrier → Z.carrier),
      IsVerticalGluing W₁ W₂ Y v₁ v₂ ∧ IsVerticalGluing W₁' W₂' Y' v₁' v₂' ∧
        IsVerticalGluing X₁ X₂ Z z₁ z₂ ∧ IsHorizontalGluing Y Y' Z a₁ a₂ c₁ c₂ e e' := by
  obtain ⟨k₁, k₂, hk⟩ := Unoriented.BordismB.exists_isGluing_cylinderMap
  obtain ⟨Y, v₁, v₂, hY, gY⟩ := exists_isVerticalGluing_isVGluing (hk M.forget) (hk N.forget)
    W₁ W₂
  obtain ⟨Y', v₁', v₂', hY', gY'⟩ := exists_isVerticalGluing_isVGluing (hk N.forget)
    (hk P.forget) W₁' W₂'
  obtain ⟨Z, z₁, z₂, hZ, gZ⟩ := exists_isVerticalGluing_isVGluing (hk M.forget) (hk P.forget)
    X₁ X₂
  obtain ⟨e, e', -, -, -, -, hH⟩ := hY.exists_isHorizontalGluing hX₁ hX₂ hY' hZ gY gY' gZ
  exact ⟨Y, Y', Z, v₁, v₂, v₁', v₂', z₁, z₂, e, e', hY, hY', hZ, hH⟩

end TwoBordism

end BordismB

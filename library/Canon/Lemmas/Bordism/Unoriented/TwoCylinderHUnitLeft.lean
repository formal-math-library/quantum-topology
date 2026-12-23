/-
Gluing the cylinder over a cylinder to the side over the incoming end of a bordism between
bordisms gives back the bordism.
-/
import Canon.Bordism.Unoriented.TwoCylinder
import Canon.Lemmas.Bordism.Unoriented.CylinderSqueeze
import Canon.Lemmas.Bordism.Unoriented.TwoFacesNear

/-!
# The left unit law for the horizontal gluing of bordisms between bordisms

Let `W` be a bordism from the bordism `S` to the bordism `T`, both from `M` to `N`.  Then `W`
itself is a horizontal gluing of the cylinder over the cylinder over `M` and `W`.

Cut the collar of the side of `W` over `M` down to a width `δ` so small that this part of the
collar fits together with the collars of the source and of the target, and meets them only
along the collars of the ends of `S` and `T` over `M`.  Squeeze `W` into itself along the shrunk
collar (`Manifold.collarTwist`), and fill the room so made by the cylinder over the cylinder
over `M`, through the chart `sideChartUp β M` followed by the shrunk collar.  On the source and
on the target both maps are the maps which present `S` as a gluing of the cylinder over `M` and
`S`, squeezing `S` along its incoming collar cut down to the width `δ`
(`Unoriented.BordismB.isGluing_squeezeIn`), and likewise for `T`.

## Main definitions

* `Unoriented.BordismB.sideChartUp β N`: the chart of the cylinder over the cylinder over `N`
  which takes the coordinate along the cylinder over `N` to a half-line coordinate.

## Main results

* `Unoriented.BordismB.isGluing_squeezeIn`: a bordism is a gluing of the cylinder over its
  incoming end and itself, by the squeeze along a shrunk collar.
* `Unoriented.BordismB.TwoBordism.exists_isHGluing_cylinder_left`: the left unit law.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold
open _root_.BordismB (cylinderInCollar cylinderOutCollar cylinderChartDown cylinderChartUp
  IsCylinderReparam)

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- A bordism `W` from `M` to `N` is a gluing of the cylinder over `M` and itself: squeeze `W`
into itself along the collar of its incoming end, cut down to the width `δ`, by a shift `Φ`, and
fill the room by the cylinder through the chart `(u, x) ↦ (β u, x)`. -/
theorem isGluing_squeezeIn (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ) (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + 1) {R : ℝ}
    (hΦR : ∀ t, R ≤ t → Φ t = t) {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    IsGluing (cylinder M) W W
      (shrunkCollar W.inCollar δ ∘ (cylinderChartUp β M.carrier ∘ cylinderDiffeomorph M))
      (collarTwist (shrunkCollar W.inCollar δ) Φ) := by
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (shrunkCollar W.inCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_inCollar hδ
  have hinj : Injective (shrunkCollar W.inCollar δ) :=
    injective_shrunkCollar W.injective_inCollar hδ
  have hseam := squeeze_seam_left (c₀ := W.inCollar) (k := (cylinder M).outCollar)
    (g := cylinderChartUp β M.carrier ∘ cylinderDiffeomorph M) hc hinj
    (exists_eq_shrunkCollar _ hδ) Φ hmono one_pos hΦ0 hΦR
    ((_root_.BordismB.continuous_cylinderChartUp hβ).comp (cylinderDiffeomorph M).continuous)
    ((_root_.BordismB.injective_cylinderChartUp hβ).comp (cylinderDiffeomorph M).injective)
    (((cylinderDiffeomorph M).surjective.range_comp (cylinderChartUp β M.carrier)).trans
      (_root_.BordismB.range_cylinderChartUp hβ))
    (fun w hw => IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × M.carrier)
      ((cylinderDiffeomorph M).isLocalDiffeomorph w)
      (_root_.BordismB.isLocalDiffeomorphAt_cylinderChartUp (𝓡 m) hβ
        (_root_.BordismB.fst_lt_one_of_notMem_image_cylinderOutCollar hw)))
    ⟨1 / 14, by norm_num, fun s y hs hs' =>
      _root_.BordismB.cylinderChartUp_cylinderOutCollar hβ hs hs'.le y⟩
  refine ⟨hseam.1, hseam.2.1, hseam.2.2.1, hseam.2.2.2.1, hseam.2.2.2.2.1, hseam.2.2.2.2.2,
    ⟨min (1 / 14) (δ / 4), lt_min (by norm_num) (by linarith), fun p hp => ?_⟩,
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range ?_ Φ⟩⟩
  · change shrunkCollar W.inCollar δ
      (cylinderChartUp β M.carrier (cylinderInCollar M.carrier p)) = _
    rw [_root_.BordismB.cylinderChartUp_cylinderInCollar hβ p
      (le_of_lt (lt_of_lt_of_le hp (min_le_left _ _))),
      shrunkCollar_of_lt hδ (lt_of_lt_of_le hp (min_le_right _ _))]
  · rintro ⟨q, hq⟩
    obtain ⟨q', -, hq'⟩ := shrunkCollar_mem_image W.inCollar hδ q
    exact Set.disjoint_left.1 W.disjoint_range ⟨q', hq'.trans hq⟩ ⟨p, rfl⟩

/-- The chart of the cylinder `[0, 1] × ([0, 1] × N)` over the cylinder over `N` which takes the
coordinate `h` along the cylinder over `N` to the half-line coordinate `β h`: the point
`(v, (h, y))` goes to `(β h, (v, y))`. -/
def sideChartUp (β : ℝ → ℝ) (N : ClosedManifold m)
    (w : Icc (0 : ℝ) 1 × (cylinder N).carrier) : EuclideanHalfSpace 1 × (cylinder N).carrier :=
  ((cylinderChartUp β N.carrier (cylinderDiffeomorph N w.2)).1,
    (cylinderDiffeomorph N).symm (w.1, (cylinderDiffeomorph N w.2).2))

section SideChart

variable {β : ℝ → ℝ}

/-- The chart `sideChartUp β N` is continuous. -/
theorem continuous_sideChartUp (hβ : IsCylinderReparam β) (N : ClosedManifold m) :
    Continuous (sideChartUp β N) :=
  (continuous_fst.comp ((_root_.BordismB.continuous_cylinderChartUp hβ).comp
    ((cylinderDiffeomorph N).continuous.comp continuous_snd))).prodMk
    ((cylinderDiffeomorph N).symm.continuous.comp (continuous_fst.prodMk
      (continuous_snd.comp ((cylinderDiffeomorph N).continuous.comp continuous_snd))))

/-- The chart `sideChartUp β N` is injective. -/
theorem injective_sideChartUp (hβ : IsCylinderReparam β) (N : ClosedManifold m) :
    Injective (sideChartUp β N) := by
  intro w w' h
  have h1 : (cylinderChartUp β N.carrier (cylinderDiffeomorph N w.2)).1 =
      (cylinderChartUp β N.carrier (cylinderDiffeomorph N w'.2)).1 := (Prod.ext_iff.1 h).1
  have h2 : (w.1, (cylinderDiffeomorph N w.2).2) = (w'.1, (cylinderDiffeomorph N w'.2).2) :=
    (cylinderDiffeomorph N).symm.injective (Prod.ext_iff.1 h).2
  have h3 : cylinderChartUp β N.carrier (cylinderDiffeomorph N w.2) =
      cylinderChartUp β N.carrier (cylinderDiffeomorph N w'.2) :=
    Prod.ext h1 (Prod.ext_iff.1 h2).2
  exact Prod.ext (Prod.ext_iff.1 h2).1
    ((cylinderDiffeomorph N).injective (_root_.BordismB.injective_cylinderChartUp hβ h3))

/-- The image of the chart `sideChartUp β N` is the part `{t ≤ 1}` of `[0, ∞) × ([0, 1] × N)`. -/
theorem range_sideChartUp (hβ : IsCylinderReparam β) (N : ClosedManifold m) :
    range (sideChartUp β N) = {q | halfLineCoord q.1 ≤ 1} := by
  ext q
  constructor
  · rintro ⟨w, rfl⟩
    have h : cylinderChartUp β N.carrier (cylinderDiffeomorph N w.2) ∈
        range (cylinderChartUp β N.carrier) := ⟨_, rfl⟩
    rw [_root_.BordismB.range_cylinderChartUp hβ] at h
    exact h
  · intro hq
    have h : (q.1, (cylinderDiffeomorph N q.2).2) ∈ range (cylinderChartUp β N.carrier) := by
      rw [_root_.BordismB.range_cylinderChartUp hβ]
      exact hq
    obtain ⟨w₀, hw₀⟩ := h
    have h1 : (cylinderChartUp β N.carrier w₀).1 = q.1 := (Prod.ext_iff.1 hw₀).1
    have h2 : w₀.2 = (cylinderDiffeomorph N q.2).2 := (Prod.ext_iff.1 hw₀).2
    refine ⟨((cylinderDiffeomorph N q.2).1, (cylinderDiffeomorph N).symm w₀), Prod.ext ?_ ?_⟩
    · change (cylinderChartUp β N.carrier
        (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm w₀))).1 = q.1
      rw [Diffeomorph.apply_symm_apply]
      exact h1
    · change (cylinderDiffeomorph N).symm ((cylinderDiffeomorph N q.2).1,
        (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm w₀)).2) = q.2
      rw [Diffeomorph.apply_symm_apply, h2]
      exact (cylinderDiffeomorph N).symm_apply_apply q.2

/-- Off the side over `N` at the end `{1} × N`, the chart `sideChartUp β N` is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_sideChartUp (hβ : IsCylinderReparam β)
    {w : Icc (0 : ℝ) 1 × (cylinder N).carrier}
    (hw : w ∉ (TwoBordism.cylinder (cylinder N)).outCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (sideChartUp β N) w := by
  have hw2 : w.2 ∉ (cylinder N).outCollar '' {p | p.1.1 0 = 0} := by
    intro h2
    refine hw ?_
    change w ∈ (fun p : EuclideanHalfSpace 1 × (cylinder N).carrier =>
      _root_.BordismB.sideCollar (cylinder N).outCollar (p.1, cylinderDiffeomorph N p.2)) ''
        {p | p.1.1 0 = 0}
    rw [_root_.BordismB.image_sideCollar_comp]
    exact ⟨mem_univ _, h2⟩
  have hG : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m))) ∞
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
        (cylinderChartUp β N.carrier ∘ cylinderDiffeomorph N)) (w.1, w.2) :=
    IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph w.1)
      (IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × N.carrier)
        ((cylinderDiffeomorph N).isLocalDiffeomorph w.2)
        (_root_.BordismB.isLocalDiffeomorphAt_cylinderChartUp (𝓡 m) hβ
          (_root_.BordismB.fst_lt_one_of_notMem_image_cylinderOutCollar hw2)))
  have hF : IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) (cylinderDiffeomorph N).symm ∘
        _root_.BordismB.prodLeftComm (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡 m)
          N.carrier) := by
    rw [Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff]
    exact IsLocalDiffeomorph.prodMap
      (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      (cylinderDiffeomorph N).symm.isLocalDiffeomorph
  exact IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
    (EuclideanHalfSpace 1 × (cylinder N).carrier) hG (hF _)

/-- The chart `sideChartUp β N` takes the collar of the side over `N` at the end `{1} × N` to
the level `t = 1`, reversing the collar coordinate. -/
theorem sideChartUp_outCollar (hβ : IsCylinderReparam β) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 1 / 14) (y : (cylinder N).carrier) :
    sideChartUp β N ((TwoBordism.cylinder (cylinder N)).outCollar (halfLineMk s, y)) =
      (halfLineMk (1 - s), y) := by
  have e : cylinderChartUp β N.carrier
      (cylinderOutCollar N.carrier (halfLineMk s, (cylinderDiffeomorph N y).2)) =
      (halfLineMk (1 - s), (cylinderDiffeomorph N y).2) :=
    _root_.BordismB.cylinderChartUp_cylinderOutCollar hβ hs hs' _
  exact Prod.ext (Prod.ext_iff.1 e).1 ((cylinderDiffeomorph N).symm_apply_apply y)

/-- The chart `sideChartUp β N` restores the collar of the side over `N` at the end `{0} × N`
near that side. -/
theorem sideChartUp_inCollar (hβ : IsCylinderReparam β)
    (p : EuclideanHalfSpace 1 × (cylinder N).carrier) (hp : halfLineCoord p.1 ≤ 1 / 14) :
    sideChartUp β N ((TwoBordism.cylinder (cylinder N)).inCollar p) = p := by
  have e : cylinderChartUp β N.carrier
      (cylinderInCollar N.carrier (p.1, (cylinderDiffeomorph N p.2).2)) =
      (p.1, (cylinderDiffeomorph N p.2).2) :=
    _root_.BordismB.cylinderChartUp_cylinderInCollar hβ _ hp
  exact Prod.ext (Prod.ext_iff.1 e).1 ((cylinderDiffeomorph N).symm_apply_apply p.2)

end SideChart

namespace TwoBordism

variable {S T : BordismB M N} (W : TwoBordism S T)

/-- **Left unit law for horizontal gluing.**  For all small `δ > 0`, every shift `Φ` of the
line by `1` and every cylinder reparametrisation `β`, the bordism `W` is a horizontal gluing of
the cylinder over the cylinder over `M` and `W`: the second map squeezes `W` into itself along
the collar of its side over `M`, cut down to the width `δ`, and the first puts the cylinder into
the room so made.  The source and the target are presented by the squeezes of `S` and of `T`
along their incoming collars. -/
theorem exists_isHGluing_cylinder_left :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono Φ →
      (∀ t, t ≤ 1 → Φ t = t + 1) → ∀ R : ℝ, (∀ t, R ≤ t → Φ t = t) → ∀ β : ℝ → ℝ,
      IsCylinderReparam β →
      IsHGluing (TwoBordism.cylinder (BordismB.cylinder M)) W W
        (shrunkCollar S.inCollar δ ∘ (cylinderChartUp β M.carrier ∘ cylinderDiffeomorph M))
        (collarTwist (shrunkCollar S.inCollar δ) Φ)
        (shrunkCollar T.inCollar δ ∘ (cylinderChartUp β M.carrier ∘ cylinderDiffeomorph M))
        (collarTwist (shrunkCollar T.inCollar δ) Φ)
        (shrunkCollar W.inCollar δ ∘ sideChartUp β M)
        (collarTwist (shrunkCollar W.inCollar δ) Φ) := by
  obtain ⟨a₁, ha₁, hcS⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨a₂, ha₂, hcT⟩ := W.exists_targetCollar_inCollar
  obtain ⟨a₃, ha₃, hFS⟩ := W.exists_of_inCollar_eq_sourceCollar
  obtain ⟨a₄, ha₄, hFT⟩ := W.exists_of_inCollar_eq_targetCollar
  refine ⟨min (min a₁ a₂) (min a₃ a₄), lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄),
    fun δ hδ hδ₀ Φ hmono hΦ0 R hΦR β hβ => ?_⟩
  have hδ₁ : δ ≤ a₁ := hδ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₂ : δ ≤ a₂ := hδ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₃ : δ ≤ a₃ := hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₄ : δ ≤ a₄ := hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (shrunkCollar W.inCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_inCollar hδ
  have hinj : Injective (shrunkCollar W.inCollar δ) :=
    injective_shrunkCollar W.injective_inCollar hδ
  have hseam := squeeze_seam_left (c₀ := W.inCollar)
    (k := (TwoBordism.cylinder (BordismB.cylinder M)).outCollar) (g := sideChartUp β M) hc hinj
    (exists_eq_shrunkCollar _ hδ) Φ hmono one_pos hΦ0 hΦR
    (continuous_sideChartUp hβ M) (injective_sideChartUp hβ M) (range_sideChartUp hβ M)
    (fun w hw => isLocalDiffeomorphAt_sideChartUp hβ hw)
    ⟨1 / 14, by norm_num, fun s y hs hs' => sideChartUp_outCollar hβ hs hs'.le y⟩
  refine ⟨⟨isGluing_squeezeIn S hδ Φ hmono hΦ0 hΦR hβ,
      isGluing_squeezeIn T hδ Φ hmono hΦ0 hΦR hβ⟩,
    hseam.1, hseam.2.1, hseam.2.2.1, hseam.2.2.2.1, hseam.2.2.2.2.1, hseam.2.2.2.2.2,
    ⟨δ, hδ, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩,
    ⟨min (1 / 14) (δ / 4), lt_min (by norm_num) (by linarith), fun p hp => ?_⟩,
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range ?_ Φ⟩⟩
  · -- the source, first piece
    exact (hcS p.1 _ _ (lt_of_lt_of_le hp hδ₁)
      (lt_of_lt_of_le (halfLineCoord_halfLineMap_shrink_lt hδ _) hδ₁)).symm
  · -- the source, second piece
    exact collarTwist_shrunkCollar_apply_of_corner W.injective_inCollar S.injective_inCollar hδ
      (fun s t x hs ht =>
        (hcS t s x (lt_of_lt_of_le ht hδ₁) (lt_of_lt_of_le hs hδ₁)).symm)
      (fun s t c q hs ht he => by
        obtain ⟨x, hx, hx'⟩ :=
          hFS t s q c (lt_of_lt_of_le ht hδ₃) (lt_of_lt_of_le hs hδ₃) he.symm
        exact ⟨x, hx', hx⟩)
      Φ hp p.2
  · -- the target, first piece
    exact (hcT p.1 _ _ (lt_of_lt_of_le hp hδ₂)
      (lt_of_lt_of_le (halfLineCoord_halfLineMap_shrink_lt hδ _) hδ₂)).symm
  · -- the target, second piece
    exact collarTwist_shrunkCollar_apply_of_corner W.injective_inCollar T.injective_inCollar hδ
      (fun s t x hs ht =>
        (hcT t s x (lt_of_lt_of_le ht hδ₂) (lt_of_lt_of_le hs hδ₂)).symm)
      (fun s t c q hs ht he => by
        obtain ⟨x, hx, hx'⟩ :=
          hFT t s q c (lt_of_lt_of_le ht hδ₄) (lt_of_lt_of_le hs hδ₄) he.symm
        exact ⟨x, hx', hx⟩)
      Φ hp p.2
  · -- the collar of the side over `M` of the cylinder becomes that of `W`
    change shrunkCollar W.inCollar δ
      (sideChartUp β M ((TwoBordism.cylinder (BordismB.cylinder M)).inCollar p)) = _
    rw [sideChartUp_inCollar hβ p (le_of_lt (lt_of_lt_of_le hp (min_le_left _ _))),
      shrunkCollar_of_lt hδ (lt_of_lt_of_le hp (min_le_right _ _))]
  · -- the collar of the side over `N` is not moved
    rintro ⟨q, hq⟩
    obtain ⟨q', -, hq'⟩ := shrunkCollar_mem_image W.inCollar hδ q
    exact W.inCollar_ne_outCollar q' p (hq'.trans hq)

end TwoBordism

end BordismB

end

end Unoriented

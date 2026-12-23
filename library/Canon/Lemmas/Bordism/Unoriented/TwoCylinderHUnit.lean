/-
Gluing the cylinder over a cylinder to the side over the outgoing end of a bordism between
bordisms gives back the bordism.
-/
import Canon.Bordism.Unoriented.TwoCylinder
import Canon.Lemmas.Bordism.Unoriented.CylinderSqueeze
import Canon.Lemmas.Bordism.Unoriented.TwoFacesNear

/-!
# The right unit law for the horizontal gluing of bordisms between bordisms

Let `W` be a bordism from the bordism `S` to the bordism `T`, both from `M` to `N`.  Then `W`
itself is a horizontal gluing of `W` and the cylinder over the cylinder over `N`.

Cut the collar of the side of `W` over `N` down to a width `δ` so small that this part of the
collar fits together with the collars of the source and of the target, and meets them only along
the collars of the ends of `S` and `T` over `N`.  Squeeze `W` into itself along the shrunk
collar (`Manifold.collarTwist`), and fill the room so made by the cylinder over the cylinder
over `N`, through the chart `sideChartDown β N` followed by the shrunk collar.  On the source
and on the target both maps are the maps which present `S` as a gluing of `S` and the cylinder
over `N`, squeezing `S` along its outgoing collar cut down to the width `δ`
(`Unoriented.BordismB.isGluing_squeezeOut`), and likewise for `T`.  The side over `M` is not
moved, and near the side over `N` the chart restores the collar.

## Main definitions

* `Unoriented.BordismB.sideChartDown β N`: the chart of the cylinder over the cylinder over `N`
  which takes the coordinate `h` along the cylinder over `N` to the half-line coordinate
  `1 - β h`.

## Main results

* `Unoriented.BordismB.isGluing_squeezeOut`: a bordism is a gluing of itself and the cylinder
  over its outgoing end, by the squeeze along a shrunk collar.
* `Unoriented.BordismB.TwoBordism.exists_isHGluing_cylinder_right`: the right unit law.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold
open _root_.BordismB (cylinderInCollar cylinderOutCollar cylinderChartDown IsCylinderReparam
  prodLeftComm)

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- A bordism `W` from `M` to `N` is a gluing of itself and the cylinder over `N`: squeeze `W`
into itself along the collar of its outgoing end, cut down to the width `δ`, by a shift `Φ`, and
fill the room by the cylinder through the chart `(u, y) ↦ (1 - β u, y)`. -/
theorem isGluing_squeezeOut (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ) (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + 1) {R : ℝ}
    (hΦR : ∀ t, R ≤ t → Φ t = t) {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    IsGluing W (cylinder N) W (collarTwist (shrunkCollar W.outCollar δ) Φ)
      (shrunkCollar W.outCollar δ ∘ (cylinderChartDown β N.carrier ∘ cylinderDiffeomorph N)) := by
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (shrunkCollar W.outCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_outCollar hδ
  have hinj : Injective (shrunkCollar W.outCollar δ) :=
    injective_shrunkCollar W.injective_outCollar hδ
  have hseam := squeeze_seam_right (c₀ := W.outCollar) (k := (cylinder N).inCollar)
    (g := cylinderChartDown β N.carrier ∘ cylinderDiffeomorph N) hc hinj
    (exists_eq_shrunkCollar _ hδ) Φ hmono one_pos hΦ0 hΦR
    ((_root_.BordismB.continuous_cylinderChartDown hβ).comp (cylinderDiffeomorph N).continuous)
    ((_root_.BordismB.injective_cylinderChartDown hβ).comp (cylinderDiffeomorph N).injective)
    (((cylinderDiffeomorph N).surjective.range_comp (cylinderChartDown β N.carrier)).trans
      (_root_.BordismB.range_cylinderChartDown hβ))
    (fun w hw => IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × N.carrier)
      ((cylinderDiffeomorph N).isLocalDiffeomorph w)
      (_root_.BordismB.isLocalDiffeomorphAt_cylinderChartDown (𝓡 m) hβ
        (_root_.BordismB.fst_pos_of_notMem_image_cylinderInCollar hw)))
    ⟨1 / 14, by norm_num, fun s y hs hs' =>
      _root_.BordismB.cylinderChartDown_cylinderInCollar hβ hs hs'.le y⟩
  refine ⟨hseam.1, hseam.2.1, hseam.2.2.1, hseam.2.2.2.1, hseam.2.2.2.2.1, hseam.2.2.2.2.2,
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range ?_ Φ⟩,
    ⟨min (1 / 14) (δ / 4), lt_min (by norm_num) (by linarith), fun p hp => ?_⟩⟩
  · -- the collar of the incoming end is not moved
    rintro ⟨q, hq⟩
    obtain ⟨q', -, hq'⟩ := shrunkCollar_mem_image W.outCollar hδ q
    exact Set.disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ ⟨q', hq'.trans hq⟩
  · -- the collar of the outgoing end of the cylinder becomes that of `W`
    change shrunkCollar W.outCollar δ
      (cylinderChartDown β N.carrier (cylinderOutCollar N.carrier p)) = _
    rw [_root_.BordismB.cylinderChartDown_cylinderOutCollar hβ p
      (le_of_lt (lt_of_lt_of_le hp (min_le_left _ _))),
      shrunkCollar_of_lt hδ (lt_of_lt_of_le hp (min_le_right _ _))]

/-- The chart of the cylinder `[0, 1] × ([0, 1] × N)` over the cylinder over `N` which takes the
coordinate `h` along the cylinder over `N` to the half-line coordinate `1 - β h`: the point
`(v, (h, y))` goes to `(1 - β h, (v, y))`. -/
def sideChartDown (β : ℝ → ℝ) (N : ClosedManifold m)
    (w : Icc (0 : ℝ) 1 × (cylinder N).carrier) : EuclideanHalfSpace 1 × (cylinder N).carrier :=
  ((cylinderChartDown β N.carrier (cylinderDiffeomorph N w.2)).1,
    (cylinderDiffeomorph N).symm (w.1, (cylinderDiffeomorph N w.2).2))

variable {β : ℝ → ℝ}

/-- The chart `sideChartDown β N` is the chart `(h, y) ↦ (1 - β h, y)` of the cylinder over `N`
on the second factor, followed by the rearrangement `(v, (t, y)) ↦ (t, (v, y))`. -/
theorem sideChartDown_eq_comp (β : ℝ → ℝ) (N : ClosedManifold m) :
    sideChartDown β N = Prod.map id (cylinderDiffeomorph N).symm ∘
      (prodLeftComm (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡 m) N.carrier ∘
        Prod.map id (cylinderChartDown β N.carrier ∘ cylinderDiffeomorph N)) :=
  rfl

/-- The chart `sideChartDown β N` is continuous. -/
theorem continuous_sideChartDown (hβ : IsCylinderReparam β) (N : ClosedManifold m) :
    Continuous (sideChartDown β N) := by
  rw [sideChartDown_eq_comp]
  exact (continuous_id.prodMap (cylinderDiffeomorph N).symm.continuous).comp
    ((prodLeftComm (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡 m)
      N.carrier).continuous.comp (continuous_id.prodMap
        ((_root_.BordismB.continuous_cylinderChartDown hβ).comp
          (cylinderDiffeomorph N).continuous)))

/-- The chart `sideChartDown β N` is injective. -/
theorem injective_sideChartDown (hβ : IsCylinderReparam β) (N : ClosedManifold m) :
    Injective (sideChartDown β N) := by
  rw [sideChartDown_eq_comp]
  exact (injective_id.prodMap (cylinderDiffeomorph N).symm.injective).comp
    ((prodLeftComm (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡 m)
      N.carrier).injective.comp (injective_id.prodMap
        ((_root_.BordismB.injective_cylinderChartDown hβ).comp
          (cylinderDiffeomorph N).injective)))

/-- The image of the chart `sideChartDown β N` is the part `{t ≤ 1}` of the collar domain. -/
theorem range_sideChartDown (hβ : IsCylinderReparam β) (N : ClosedManifold m) :
    range (sideChartDown β N) = {q | halfLineCoord q.1 ≤ 1} := by
  have hr := _root_.BordismB.range_cylinderChartDown (X := N.carrier) hβ
  ext q
  constructor
  · rintro ⟨w, rfl⟩
    have h : cylinderChartDown β N.carrier (cylinderDiffeomorph N w.2) ∈
        range (cylinderChartDown β N.carrier) := mem_range_self _
    rw [hr] at h
    exact h
  · intro hq
    have h : (q.1, (cylinderDiffeomorph N q.2).2) ∈ range (cylinderChartDown β N.carrier) := by
      rw [hr]
      exact hq
    obtain ⟨w₀, hw₀⟩ := h
    refine ⟨((cylinderDiffeomorph N q.2).1, (cylinderDiffeomorph N).symm w₀), ?_⟩
    have h2 : (cylinderChartDown β N.carrier w₀).2 = (cylinderDiffeomorph N q.2).2 :=
      congrArg Prod.snd hw₀
    change w₀.2 = _ at h2
    unfold sideChartDown
    rw [Diffeomorph.apply_symm_apply, hw₀, h2, Prod.mk.eta, Diffeomorph.symm_apply_apply]

/-- The chart `sideChartDown β N` is a local diffeomorphism at the points `(v, (h, y))` with
`0 < h`. -/
theorem isLocalDiffeomorphAt_sideChartDown (hβ : IsCylinderReparam β)
    {w : Icc (0 : ℝ) 1 × (cylinder N).carrier} (hw : 0 < ((cylinderDiffeomorph N w.2).1 : ℝ)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (sideChartDown β N) w := by
  have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m))) ∞
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
        (cylinderChartDown β N.carrier ∘ cylinderDiffeomorph N)) w :=
    IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph w.1)
      (IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × N.carrier)
        ((cylinderDiffeomorph N).isLocalDiffeomorph w.2)
        (_root_.BordismB.isLocalDiffeomorphAt_cylinderChartDown (𝓡 m) hβ hw))
  have h2 : IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m)))
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
        (cylinderDiffeomorph N).symm) :=
    IsLocalDiffeomorph.prodMap
      (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      (cylinderDiffeomorph N).symm.isLocalDiffeomorph
  rw [sideChartDown_eq_comp]
  exact IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
    (EuclideanHalfSpace 1 × (cylinder N).carrier)
    (IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m)))
      (EuclideanHalfSpace 1 × (Icc (0 : ℝ) 1 × N.carrier)) h1
      ((prodLeftComm (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡 m)
        N.carrier).isLocalDiffeomorph _)) (h2 _)

/-- The chart `sideChartDown β N` turns the collar of the side of the cylinder over the cylinder
over `N` which lies over the end `{0} × N` upside down: it sends the collar point with
coordinates `(s, c)`, `s` small, to `(1 - s, c)`. -/
theorem sideChartDown_inCollar (hβ : IsCylinderReparam β) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 1 / 14) (c : (cylinder N).carrier) :
    sideChartDown β N ((TwoBordism.cylinder (cylinder N)).inCollar (halfLineMk s, c)) =
      (halfLineMk (1 - s), c) := by
  change ((cylinderChartDown β N.carrier (cylinderInCollar N.carrier
      (halfLineMk s, (cylinderDiffeomorph N c).2))).1,
    (cylinderDiffeomorph N).symm ((cylinderDiffeomorph N c).1, (cylinderDiffeomorph N c).2)) = _
  rw [_root_.BordismB.cylinderChartDown_cylinderInCollar hβ hs hs', Prod.mk.eta,
    Diffeomorph.symm_apply_apply]

/-- The chart `sideChartDown β N` restores the collar of the side of the cylinder over the
cylinder over `N` which lies over the end `{1} × N`, near that side. -/
theorem sideChartDown_outCollar (hβ : IsCylinderReparam β)
    (p : EuclideanHalfSpace 1 × (cylinder N).carrier) (hp : halfLineCoord p.1 ≤ 1 / 14) :
    sideChartDown β N ((TwoBordism.cylinder (cylinder N)).outCollar p) = p := by
  change ((cylinderChartDown β N.carrier (cylinderOutCollar N.carrier
      (p.1, (cylinderDiffeomorph N p.2).2))).1,
    (cylinderDiffeomorph N).symm ((cylinderDiffeomorph N p.2).1, (cylinderDiffeomorph N p.2).2)) = _
  rw [_root_.BordismB.cylinderChartDown_cylinderOutCollar hβ
    (p.1, (cylinderDiffeomorph N p.2).2) hp, Prod.mk.eta, Diffeomorph.symm_apply_apply]

namespace TwoBordism

variable {S T : BordismB M N} (W : TwoBordism S T)

/-- **Right unit law for horizontal gluing.**  For all small `δ > 0`, every shift `Φ` of the
line by `1` and every cylinder reparametrisation `β`, the bordism `W` is a horizontal gluing of
`W` and the cylinder over the cylinder over `N`: the first map squeezes `W` into itself along
the collar of its side over `N`, cut down to the width `δ`, and the second puts the cylinder
into the room so made.  The source and the target are presented by the squeezes of `S` and of
`T` along their outgoing collars. -/
theorem exists_isHGluing_cylinder_right :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono Φ →
      (∀ t, t ≤ 1 → Φ t = t + 1) → ∀ R : ℝ, (∀ t, R ≤ t → Φ t = t) → ∀ β : ℝ → ℝ,
      IsCylinderReparam β →
      IsHGluing W (TwoBordism.cylinder (BordismB.cylinder N)) W
        (collarTwist (shrunkCollar S.outCollar δ) Φ)
        (shrunkCollar S.outCollar δ ∘ (cylinderChartDown β N.carrier ∘ cylinderDiffeomorph N))
        (collarTwist (shrunkCollar T.outCollar δ) Φ)
        (shrunkCollar T.outCollar δ ∘ (cylinderChartDown β N.carrier ∘ cylinderDiffeomorph N))
        (collarTwist (shrunkCollar W.outCollar δ) Φ)
        (shrunkCollar W.outCollar δ ∘ sideChartDown β N) := by
  obtain ⟨a₁, ha₁, hcS⟩ := W.exists_sourceCollar_outCollar
  obtain ⟨a₂, ha₂, hcT⟩ := W.exists_targetCollar_outCollar
  obtain ⟨a₃, ha₃, hFS⟩ := W.exists_of_outCollar_eq_sourceCollar
  obtain ⟨a₄, ha₄, hFT⟩ := W.exists_of_outCollar_eq_targetCollar
  refine ⟨min (min a₁ a₂) (min a₃ a₄), lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄),
    fun δ hδ hδ₀ Φ hmono hΦ0 R hΦR β hβ => ?_⟩
  have hδ₁ : δ ≤ a₁ := hδ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₂ : δ ≤ a₂ := hδ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₃ : δ ≤ a₃ := hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₄ : δ ≤ a₄ := hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (shrunkCollar W.outCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_outCollar hδ
  have hinj : Injective (shrunkCollar W.outCollar δ) :=
    injective_shrunkCollar W.injective_outCollar hδ
  have hseam := squeeze_seam_right (c₀ := W.outCollar)
    (k := (TwoBordism.cylinder (BordismB.cylinder N)).inCollar) (g := sideChartDown β N) hc hinj
    (exists_eq_shrunkCollar _ hδ) Φ hmono one_pos hΦ0 hΦR
    (continuous_sideChartDown hβ N) (injective_sideChartDown hβ N) (range_sideChartDown hβ N)
    (fun w hw => isLocalDiffeomorphAt_sideChartDown hβ
      (_root_.BordismB.fst_pos_of_notMem_image_cylinderInCollar fun hw' => hw
        ((Set.ext_iff.1 (_root_.BordismB.image_sideCollar_comp (cylinderDiffeomorph N)
          (BordismB.cylinder N).inCollar) w).2 ⟨mem_univ _, hw'⟩)))
    ⟨1 / 14, by norm_num, fun s c hs hs' => sideChartDown_inCollar hβ hs hs'.le c⟩
  refine ⟨⟨isGluing_squeezeOut S hδ Φ hmono hΦ0 hΦR hβ,
      isGluing_squeezeOut T hδ Φ hmono hΦ0 hΦR hβ⟩,
    hseam.1, hseam.2.1, hseam.2.2.1, hseam.2.2.2.1, hseam.2.2.2.2.1, hseam.2.2.2.2.2,
    ⟨δ, hδ, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩,
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range ?_ Φ⟩,
    ⟨min (1 / 14) (δ / 4), lt_min (by norm_num) (by linarith), fun p hp => ?_⟩⟩
  · -- the source, first piece
    exact collarTwist_shrunkCollar_apply_of_corner W.injective_outCollar S.injective_outCollar hδ
      (fun s t y hs ht => (hcS t s y (lt_of_lt_of_le ht hδ₁) (lt_of_lt_of_le hs hδ₁)).symm)
      (fun s t c q hs ht he => by
        obtain ⟨y, h1, h2⟩ := hFS t s q c (lt_of_lt_of_le ht hδ₃) (lt_of_lt_of_le hs hδ₃) he.symm
        exact ⟨y, h2, h1⟩)
      Φ hp p.2
  · -- the source, second piece
    exact (hcS p.1 _ _ (lt_of_lt_of_le hp hδ₁)
      (lt_of_lt_of_le (halfLineCoord_halfLineMap_shrink_lt hδ _) hδ₁)).symm
  · -- the target, first piece
    exact collarTwist_shrunkCollar_apply_of_corner W.injective_outCollar T.injective_outCollar hδ
      (fun s t y hs ht => (hcT t s y (lt_of_lt_of_le ht hδ₂) (lt_of_lt_of_le hs hδ₂)).symm)
      (fun s t c q hs ht he => by
        obtain ⟨y, h1, h2⟩ := hFT t s q c (lt_of_lt_of_le ht hδ₄) (lt_of_lt_of_le hs hδ₄) he.symm
        exact ⟨y, h2, h1⟩)
      Φ hp p.2
  · -- the target, second piece
    exact (hcT p.1 _ _ (lt_of_lt_of_le hp hδ₂)
      (lt_of_lt_of_le (halfLineCoord_halfLineMap_shrink_lt hδ _) hδ₂)).symm
  · -- the collar of the side over `M` is not moved
    rintro ⟨q, hq⟩
    obtain ⟨q', -, hq'⟩ := shrunkCollar_mem_image W.outCollar hδ q
    exact W.inCollar_ne_outCollar p q' (hq.symm.trans hq'.symm)
  · -- the collar of the side of the cylinder over `N` becomes that of `W`
    change shrunkCollar W.outCollar δ
      (sideChartDown β N ((TwoBordism.cylinder (BordismB.cylinder N)).outCollar p)) = _
    rw [sideChartDown_outCollar hβ p (le_of_lt (lt_of_lt_of_le hp (min_le_left _ _))),
      shrunkCollar_of_lt hδ (lt_of_lt_of_le hp (min_le_right _ _))]

end TwoBordism

end BordismB

end

end Unoriented

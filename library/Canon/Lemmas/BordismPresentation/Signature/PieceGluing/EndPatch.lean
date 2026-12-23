/-
The rim patch over one end of the middle cylinder of a horizontal gluing.
-/
import Canon.Lemmas.Bordism.SideCollar
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Collared
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.EdgeSides
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# The rim patch at an end of the middle cylinder

At an end of the cylinder over the bounding surface of the middle object of a horizontal gluing,
the rim is patched by a strip around the corner and by the inside of that surface, the surface
being that of the end of the cylinder.  The free parts agree there with the seams of a collared
gluing of the 1-morphisms.

## Main definitions

* `BordismB.CSig.endStrip`, `stripCoord`: the strip around a corner and its coordinates.
* `BordismB.CSig.innerPart`: the bounding surface off its boundary.
* `BordismB.CSig.endSide`, `endRim`, `endFree`: the maps of the patch.

## Main results

* `BordismB.CSig.exists_endPatch`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Manifold (halfLineMk halfLineCoord halfLineCoord_mk_of_nonneg)
open BordismPresentation.Signature

noncomputable section

namespace BordismB.CSig

/-- The strip of width `δ` around the middle of the cylinder over `M`, the coordinates of a
neighbourhood of a corner. -/
def endStrip (M : ClosedOrientedManifold 1) (δ : ℝ) :
    TopologicalSpace.Opens (BordismB.cylinder M).carrier :=
  ⟨{c | |((cylinderDiffeomorph M c).1 : ℝ) - 1 / 2| < δ}, isOpen_lt
    ((continuous_subtype_val.comp (cylinderDiffeomorph M).continuous.fst).sub
      continuous_const).abs continuous_const⟩

/-- The coordinates of the strip: the height from the middle and the point. -/
def stripCoord (M : ClosedOrientedManifold 1) (δ : ℝ) (c : endStrip M δ) : ℝ × M.carrier :=
  (((cylinderDiffeomorph M c.1).1 : ℝ) - 1 / 2, (cylinderDiffeomorph M c.1).2)

/-- The coordinates of a narrow strip are a local diffeomorphism. -/
theorem isLocalDiffeomorph_stripCoord (M : ClosedOrientedManifold 1) {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    IsLocalDiffeomorph (𝓡∂ (1 + 1)) (𝓘(ℝ).prod (𝓡 1)) ∞ (stripCoord M δ) := fun c => by
  obtain ⟨h1, h2⟩ := abs_lt.1 (lt_of_lt_of_le c.2 hδ)
  refine ((FactorizationHomology.isLocalDiffeomorph_opens_val (endStrip M δ) c).comp _ _
    ((cylinderDiffeomorph M).isLocalDiffeomorph _)).comp _ _
    (g := fun p : Icc (0 : ℝ) 1 × M.carrier => ((p.1 : ℝ) - 1 / 2, p.2))
    (Manifold.isRealCoord_Icc.isLocalDiffeomorphAt_prod Manifold.isRealCoord_real
      (U := Ioo (0 : ℝ) 1) (V := Ioo (-(1 / 2) : ℝ) (1 / 2)) isOpen_Ioo isOpen_Ioo
      (φ := fun t => t - 1 / 2) (ψ := fun t => t + 1 / 2)
      (contDiff_id.sub contDiff_const).contDiffOn (contDiff_id.add contDiff_const).contDiffOn
      (fun t ht _ => ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩)
      (fun s hs _ => ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
        ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)
      (fun t _ _ => sub_add_cancel t _) (fun s _ _ => add_sub_cancel_right s _)
      (show (((cylinderDiffeomorph M c.1).1 : ℝ)) ∈ Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩))

variable {B : Obj}

/-- The bounding surface of `B` off its boundary. -/
def innerPart (B : Obj) : TopologicalSpace.Opens B.bounding.carrier :=
  ⟨(range B.bounding.outEnd)ᶜ, by
    rw [← boundary_eq_range_outEnd, ModelWithCorners.compl_boundary]
    exact ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩

/-- The inside of the bounding surface consists of interior points. -/
theorem isInteriorPoint_innerPart (z : innerPart B) :
    (𝓡∂ (1 + 1)).IsInteriorPoint z := by
  refine ((FactorizationHomology.isLocalDiffeomorph_opens_val (innerPart B) z).isInteriorPoint_iff
    (by simp)).2 (((𝓡∂ (1 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => z.2 ?_)
  rw [← boundary_eq_range_outEnd]
  exact hb

variable {S PA : Type} (δ : ℝ)

/-- A side of the patch at an end: the turned side on the strip, the product inside. -/
def endSide (σ : ℝ × S → PA) (b : ℝ × B.manifold.carrier → S) (κ : B.bounding.carrier → S) :
    EuclideanHalfSpace 1 × (ℝ × (endStrip B.manifold δ ⊕ innerPart B)) →
      EuclideanHalfSpace 1 × PA :=
  sumSide (cornerSide (stripCoord B.manifold δ) fun r => σ (r.1, b r.2))
    (fun p => (p.1, σ (p.2.1, κ (p.2.2 : B.bounding.carrier))))

/-- The points of the cylinder in the patch at an end, for a collar `ce` of that end. -/
def endRim {F : Type} (ce : EuclideanHalfSpace 1 × B.bounding.carrier → F) :
    ℝ × (endStrip B.manifold δ ⊕ innerPart B) → F :=
  Manifold.elimCollar (fun r => cornerPart ce B.bounding.outCollar
      (turnPair (Prod.map id (stripCoord B.manifold δ) r))) (endPart ce Subtype.val)

variable {A C : Obj}

/-- The free parts in the patch at an end: the chart across the closed-up surface of the gluing on
the strip, the seam of the bounding 3-manifolds inside. -/
def endFree {P : Type} {h : Hom A C} (σ : ℝ × h.closed.carrier → P) (iS : h.bounding.carrier → P)
    {f : Hom A B} {g : Hom B C} (a₁ : f.bordism.carrier → h.bordism.carrier)
    (a₂ : g.bordism.carrier → h.bordism.carrier) (k₁ : f.bounding.carrier → h.bounding.carrier)
    (k₂ : g.bounding.carrier → h.bounding.carrier) :
    ℝ × (endStrip B.manifold δ ⊕ innerPart B) → P :=
  Manifold.elimCollar
    (fun r => σ ((stripCoord B.manifold δ r.2).1, h.inclBordism
      (bicollar f.bordism g.bordism a₁ a₂ (r.1, (stripCoord B.manifold δ r.2).2))))
    (fun r => iS (seamBicollar f.collarOut g.collarIn k₁ k₂ (r.1, (r.2 : B.bounding.carrier))))

/-- The surface of a 1-morphism goes into its closed-up surface by local diffeomorphisms off its
boundary. -/
theorem Hom.isLocalDiffeomorphAt_inclBordism (h : Hom A C) {w : h.bordism.carrier}
    (hw : (𝓡∂ (1 + 1)).IsInteriorPoint w) :
    IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ h.inclBordism w := by
  obtain ⟨G, a, b, c, hG, hC, -, hS⟩ := h.isClosedUp
  have hne := fun hb => ((𝓡∂ (1 + 1)).isInteriorPoint_iff_not_isBoundaryPoint w).1 hw hb
  have hb₁ : IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ b w :=
    hG.isLocalDiffeomorphAt_right w fun hm => hne
      (h.bordism.boundary_eq ▸ Or.inl hm : w ∈ (𝓡∂ (1 + 1)).boundary h.bordism.carrier)
  rw [hS]
  refine hb₁.comp _ _ (hC.isLocalDiffeomorphAt_left _ fun hm => ?_)
  exact ((𝓡∂ (1 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
    ((hb₁.isInteriorPoint_iff (by simp)).1 hw)
    (G.boundary_eq ▸ Or.inr hm : b w ∈ (𝓡∂ (1 + 1)).boundary G.carrier)

variable {f : Hom A B} {g : Hom B C} {h : Hom A C}
  {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
  {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
  {P PA PB : Type}
  [TopologicalSpace P] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanHalfSpace (1 + 1))) P]
  [TopologicalSpace PA] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanHalfSpace (1 + 1))) PA]
  [TopologicalSpace PB] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanHalfSpace (1 + 1))) PB]
  {δ : ℝ} {ce : EuclideanHalfSpace 1 × B.bounding.carrier → Icc (0 : ℝ) 1 × B.bounding.carrier}
  {ιA : Icc (0 : ℝ) 1 × B.bounding.carrier → PA} {ιB : Icc (0 : ℝ) 1 × B.bounding.carrier → PB}
  {β : PA → P} {γ : PB → P} {σ : ℝ × h.closed.carrier → P} {iS : h.bounding.carrier → P}
  {bord : EuclideanHalfSpace 1 × h.bordism.carrier → P}
  {σA : ℝ × f.closed.carrier → PA} {fillA : EuclideanHalfSpace 1 × f.closed.carrier → PA}
  {bordA : EuclideanHalfSpace 1 × f.bordism.carrier → PA}
  {σB : ℝ × g.closed.carrier → PB} {fillB : EuclideanHalfSpace 1 × g.closed.carrier → PB}
  {bordB : EuclideanHalfSpace 1 × g.bordism.carrier → PB}

/-- **The rim patch at an end.**  End charts of the two sides and a chart of the free part across
the closed-up surface of a collared gluing give the two sides of a patch over that end. -/
theorem exists_endPatch (hh : f.IsCollaredGluing g h a₁ a₂ k₁ k₂)
    (hA : IsEndChart ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) δ σA ιA ce f.inclOut fillA
      f.inclBordism bordA)
    (hbA : IsEdgeBicollar (T := B.bounding.carrier) (𝓡∂ (1 + 1)) (𝓡 1) δ
      (bicollar f.bordism B.bounding.reverse f.inclBordism f.inclOut) f.inclOut
      B.bounding.outCollar f.inclBordism f.bordism.outCollar)
    (hB : IsEndChart ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) δ σB ιB ce g.inclIn fillB
      g.inclBordism bordB)
    (hbB : IsEdgeBicollar (T := B.bounding.carrier) (𝓡∂ (1 + 1)) (𝓡 1) δ
      (fun p => bicollar B.bounding g.bordism g.inclIn g.inclBordism (-p.1, p.2)) g.inclIn
      B.bounding.outCollar g.inclBordism g.bordism.inCollar)
    (hσ : ∀ p : ℝ × h.closed.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ σ p)
    (hσfill : ∀ s z, s ≤ 0 → σ (s, z) = iS (h.bounding.targetCollar (halfLineMk (-s), z)))
    (hσbord : ∀ s p, 0 ≤ s → s < δ → σ (s, h.inclBordism p) = bord (halfLineMk s, p))
    (hiS : ∀ p, ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint p → IsLocalDiffeomorphAt
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ iS p)
    (hβfill : ∀ t z, β (fillA (t, z)) = iS (k₁ (f.bounding.targetCollar (t, z))))
    (hγfill : ∀ t z, γ (fillB (t, z)) = iS (k₂ (g.bounding.targetCollar (t, z))))
    (hβbord : ∀ t p, halfLineCoord t < δ → β (bordA (t, p)) = bord (t, a₁ p))
    (hγbord : ∀ t p, halfLineCoord t < δ → γ (bordB (t, p)) = bord (t, a₂ p))
    (hce : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ ce)
    (hce₀ : ∀ a, ce (halfLineMk 0, a) ∈
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (Icc (0 : ℝ) 1 × B.bounding.carrier))
    (hce₁ : ∀ t y,
      ce (t, B.bounding.outEnd y) ∈
        ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (Icc (0 : ℝ) 1 × B.bounding.carrier)) :
    ∃ η, 0 < η ∧ η ≤ δ ∧ η ≤ 1 / 2 ∧
      (∀ z, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
        (endFree η σ iS a₁ a₂ k₁ k₂) (0, z)) ∧
      (∃ D, IsRimSide (J := ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) (𝓡∂ (1 + 1)) D ιA β
        (endFree η σ iS a₁ a₂ k₁ k₂)
        (endSide η σA (bicollar f.bordism B.bounding.reverse f.inclBordism f.inclOut) f.inclOut)
        (endRim η ce)) ∧
      ∃ D, IsRimSide (J := ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) (𝓡∂ (1 + 1)) D ιB γ
        (fun p => endFree η σ iS a₁ a₂ k₁ k₂ (-p.1, p.2))
        (endSide η σB (fun p => bicollar B.bounding g.bordism g.inclIn g.inclBordism (-p.1, p.2))
          g.inclIn) (endRim η ce) := by
  obtain ⟨hS, hK, -⟩ := id hh.isGluing
  obtain ⟨ε, hε, hcr⟩ := hh.exists_crease
  set η := min (min δ ε) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (lt_min hA.pos hε) (by norm_num)
  have hηδ : η ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hηε : η ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have he := isLocalDiffeomorph_stripCoord B.manifold hη2
  have hu : ∀ c, |(stripCoord B.manifold η c).1| < η := fun c => c.2
  have hv := FactorizationHomology.isLocalDiffeomorph_opens_val (I := 𝓡∂ (1 + 1)) (innerPart B)
  have hbd : ∀ r : ℝ × (ℝ × B.manifold.carrier), r.1 = 0 ∨ r.2.1 = 0 →
      cornerPart ce B.bounding.outCollar r ∈
        ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (Icc (0 : ℝ) 1 × B.bounding.carrier) := by
    rintro ⟨s, v, y⟩ h0
    rcases h0 with h0 | h0
    · obtain rfl : s = 0 := h0
      exact hce₀ _
    · obtain rfl : v = 0 := h0
      exact hce₁ _ y
  have hseam : ∀ z, k₁ (f.collarOut (halfLineMk 0, z)) = k₂ (g.collarIn (halfLineMk 0, z)) :=
    fun z => (hK.2.2.1.2 _ _).2 ⟨z, rfl, rfl⟩
  have hmk : ∀ {s : ℝ}, s ≤ 0 → -η < s → halfLineCoord (halfLineMk (-s)) < η := fun hs hs' => by
    rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs)]
    exact neg_lt.1 hs'
  have hmk' : ∀ {u : ℝ}, 0 ≤ u → |u| < η → halfLineCoord (halfLineMk u) < η := fun hu hu' => by
    rw [halfLineCoord_mk_of_nonneg hu]
    exact (le_abs_self _).trans_lt hu'
  refine ⟨η, hη0, hηδ, hη2, ?_, ⟨_, IsRimSide.sum
    ((hA.mono hη0 hηδ).isRimSide_corner (hbA.mono hη0 hηδ) hce
      B.bounding.isLocalDiffeomorph_outCollar he hu ?_ ?_ hbd)
    ((hA.mono hη0 hηδ).isRimSide_edge hce hv isInteriorPoint_innerPart
      (fun z => f.inclOut_props.2.2 z.1 z.2) ?_ hce₀)⟩,
    ?_⟩
  · rintro (c | z)
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (j := Prod.map id Sum.inl) (w := ((0 : ℝ), c)) (IsLocalDiffeomorphAt.prodMap
          ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0)
          (_root_.isLocalDiffeomorphAt_inl c)) ?_ (Eventually.of_forall fun _ => rfl)
      have hb := hS.isLocalDiffeomorphAt_bicollar (stripCoord B.manifold η c).2
      have hbi : (𝓡∂ (1 + 1)).IsInteriorPoint
          (bicollar f.bordism g.bordism a₁ a₂ (0, (stripCoord B.manifold η c).2)) :=
        (hb.isInteriorPoint_iff (by simp)).1
          (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ).prod (𝓡 1)))
      exact ((IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0)
        (he c)).comp _ _
          ((prodLeftComm 𝓘(ℝ) ℝ 𝓘(ℝ) ℝ (𝓡 1) B.manifold.carrier).isLocalDiffeomorph _)).comp _ _
        ((IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph _)
          (hb.comp _ _ (h.isLocalDiffeomorphAt_inclBordism hbi))).comp _ _
          (hσ _ ((hu c).trans_le hηδ)))
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (j := Prod.map id Sum.inr) (w := ((0 : ℝ), z)) (IsLocalDiffeomorphAt.prodMap
          ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0)
          (_root_.isLocalDiffeomorphAt_inr z)) ?_ (Eventually.of_forall fun _ => rfl)
      have hb := hK.2.2.2.2.2.1 z.1 fun hm => z.2 (boundary_eq_range_outEnd B.bounding ▸ hm)
      refine ((IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0)
        (hv z)).comp _ _ hb).comp _ _ (g := iS) (hiS _ ((hb.isInteriorPoint_iff (by simp)).1 ?_))
      show ((0 : ℝ), (z : B.bounding.carrier)) ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))).interior _
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint,
        ((hv z).isInteriorPoint_iff (by simp)).1 (isInteriorPoint_innerPart z)⟩
  · intro w c hw hwη hc
    rw [hβbord _ _ ((hmk' hc (hu c)).trans_le hηδ)]
    show _ = σ (_, _)
    rw [hσbord _ _ hc (((le_abs_self _).trans_lt (hu c)).trans_le hηδ),
      BordismB.IsGluing.bicollar_of_nonpos hw]
  · intro w c hw hwη hc
    rw [hβfill]
    show _ = σ (_, _)
    rw [hσfill _ _ hc]
    refine (congrArg iS ?_).symm
    have hc' := (hcr (halfLineMk (-(stripCoord B.manifold η c).1)) w
      (stripCoord B.manifold η c).2 ((hmk hc (abs_lt.1 (hu c)).1).trans_le hηε)
      (by rw [abs_of_nonpos hw]; exact (neg_lt.1 hwη).trans_le hηε)).1 hw
    rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 hc)] at hc'
    exact hc'
  · intro w z hw _
    rw [hβfill]
    exact congrArg iS (if_pos hw).symm
  · rw [show (fun p => endFree η σ iS a₁ a₂ k₁ k₂ (-p.1, p.2)) =
      Manifold.elimCollar (fun p => endFree η σ iS a₁ a₂ k₁ k₂ (-p.1, Sum.inl p.2))
        (fun p => endFree η σ iS a₁ a₂ k₁ k₂ (-p.1, Sum.inr p.2)) from
      funext fun ⟨w, z⟩ => by rcases z with c | z <;> rfl]
    refine ⟨_, IsRimSide.sum
      ((hB.mono hη0 hηδ).isRimSide_corner (χ := fun p => endFree η σ iS a₁ a₂ k₁ k₂
          (-p.1, Sum.inl p.2)) (hbB.mono hη0 hηδ) hce
        B.bounding.isLocalDiffeomorph_outCollar he hu ?_ ?_ hbd)
      ((hB.mono hη0 hηδ).isRimSide_edge (χ := fun p => endFree η σ iS a₁ a₂ k₁ k₂
          (-p.1, Sum.inr p.2)) hce hv isInteriorPoint_innerPart
        (fun z => g.inclIn_props.2.2 z.1 z.2) ?_ hce₀)⟩
    · intro w c hw hwη hc
      rw [hγbord _ _ ((hmk' hc (hu c)).trans_le hηδ)]
      show _ = σ ((stripCoord B.manifold η c).1, h.inclBordism
        (bicollar f.bordism g.bordism a₁ a₂ (-w, (stripCoord B.manifold η c).2)))
      rw [hσbord _ _ hc (((le_abs_self _).trans_lt (hu c)).trans_le hηδ),
        hS.bicollar_of_nonneg (neg_nonneg.2 hw)]
    · intro w c hw hwη hc
      rw [hγfill]
      show _ = σ ((stripCoord B.manifold η c).1, h.inclBordism
        (bicollar f.bordism g.bordism a₁ a₂ (-w, (stripCoord B.manifold η c).2)))
      rw [hσfill _ _ hc]
      refine (congrArg iS ?_).symm
      have hc' := (hcr (halfLineMk (-(stripCoord B.manifold η c).1)) (-w)
        (stripCoord B.manifold η c).2 ((hmk hc (abs_lt.1 (hu c)).1).trans_le hηε)
        (by rw [abs_of_nonneg (neg_nonneg.2 hw)]; exact (neg_lt.1 hwη).trans_le hηε)).2
        (neg_nonneg.2 hw)
      rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 hc)] at hc'
      show h.bounding.targetCollar _ = k₂ (g.bounding.targetCollar
        (_, bicollar B.bounding g.bordism g.inclIn g.inclBordism (- -_, _)))
      rw [neg_neg]
      exact hc'
    · intro w z hw _
      rw [hγfill]
      show _ = iS (seamBicollar f.collarOut g.collarIn k₁ k₂ (-w, (z : B.bounding.carrier)))
      refine congrArg iS ?_
      rcases hw.eq_or_lt with rfl | hw
      · rw [neg_zero]
        show k₂ (g.collarIn (halfLineMk 0, _)) = _
        refine (hseam _).symm.trans ?_
        rw [seamBicollar, if_pos le_rfl, neg_zero]
      · exact (if_neg (not_le.2 (neg_pos.2 hw))).symm

end BordismB.CSig

end

/-
Reparametrisations of the segments of the sides of a shape.
-/
import Canon.Lemmas.BordismPresentation.Model.Shape
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.Unoriented.TwoCollar
import Canon.Lemmas.Bordism.Unoriented.TwoFaces

/-!
# Reparametrising the sides of a shape

A shape of a bordism between bordisms stays a shape when the segment of its sides is read through
an increasing homeomorphism `φ` which fixes both ends: a homeomorphism of the bordism supported in
the collars of the two sides moves the point `(u, x)` of a side to `(φ u, x)` and fixes the source
and the target.

## Main results

* `BordismPresentation.Model.exists_homeomorph_collarPush`: the push inside one collar.
* `BordismPresentation.Model.IsShapeOf.of_reparam`: the change of the segment.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold BordismB BordismB.TwoBordism

noncomputable section

namespace BordismPresentation.Model

/-- A continuous increasing map of the segment which fixes both ends, moved towards the identity:
at parameter `l` the convex combination of the map and the identity. -/
theorem exists_segment_blend {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hφ : Continuous φ)
    (hmono : StrictMono φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    ∃ ψ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1, Continuous ψ ∧
      (∀ l, Bijective fun u => ψ (l, u)) ∧ (∀ l, ψ (l, 0) = 0) ∧ (∀ l, ψ (l, 1) = 1) ∧
      (∀ u, ψ (0, u) = φ u) ∧ ∀ u, ψ (1, u) = u := by
  have hmem : ∀ p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      (1 - (p.1 : ℝ)) * (φ p.2 : ℝ) + (p.1 : ℝ) * (p.2 : ℝ) ∈ Icc (0 : ℝ) 1 := fun p =>
    (convex_Icc (0 : ℝ) 1) (φ p.2).2 p.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)
  let ψ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun p => ⟨_, hmem p⟩
  have hc : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have e0 : ∀ l, ψ (l, 0) = 0 := fun l => Subtype.ext (by simp [ψ, h0])
  have e1 : ∀ l, ψ (l, 1) = 1 := fun l => Subtype.ext (by simp [ψ, h1])
  refine ⟨ψ, hc, fun l => ⟨StrictMono.injective (fun u v huv => ?_), fun w => ?_⟩, e0, e1,
    fun u => Subtype.ext (by simp [ψ]), fun u => Subtype.ext (by simp [ψ])⟩
  · show (1 - (l : ℝ)) * (φ u : ℝ) + (l : ℝ) * (u : ℝ) <
      (1 - (l : ℝ)) * (φ v : ℝ) + (l : ℝ) * (v : ℝ)
    have hφuv : (φ u : ℝ) < φ v := hmono huv
    have huv' : (u : ℝ) < v := huv
    rcases l.2.1.eq_or_lt with hl | hl
    · rw [← hl]; linarith
    · have := mul_lt_mul_of_pos_left huv' hl
      have := mul_le_mul_of_nonneg_left hφuv.le (sub_nonneg.2 l.2.2)
      linarith
  · have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    refine intermediate_value_univ (0 : Icc (0 : ℝ) 1) 1 (hc.comp (Continuous.prodMk_right l)) ?_
    show w ∈ Icc (ψ (l, 0)) (ψ (l, 1))
    rw [e0, e1]
    exact ⟨w.2.1, w.2.2⟩

/-- An increasing continuous map of the segment which fixes the ends is a bijection. -/
theorem bijective_of_strictMono {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hφ : Continuous φ)
    (hmono : StrictMono φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) : Bijective φ := by
  obtain ⟨ψ, -, hb, -, -, hl, -⟩ := exists_segment_blend hφ hmono h0 h1
  simpa only [hl] using hb 0

/-- **The push inside a collar.**  Let `c` be a collar `[0, ∞) × C → W` of a compact space, let `C`
be the product of the segment with some space, and let `φ` be an increasing map of the segment
fixing both ends.  A homeomorphism of `W` carries `c (0, (u, x))` to `c (0, (φ u, x))`, fixes the
points outside the collar, and fixes `c (t, (u, x))` when `u` is an end of the segment or when
`t ≥ δ`. -/
theorem exists_homeomorph_collarPush {W C X : Type*} [TopologicalSpace W] [CompactSpace W]
    [T2Space W] [TopologicalSpace C] [CompactSpace C] [TopologicalSpace X]
    {c : EuclideanHalfSpace 1 × C → W} (hc : Topology.IsOpenEmbedding c)
    (D : C ≃ₜ Icc (0 : ℝ) 1 × X) {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hφ : Continuous φ)
    (hmono : StrictMono φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : W ≃ₜ W, (∀ w, w ∉ range c → g w = w) ∧
      (∀ t z, (D z).1 = 0 ∨ (D z).1 = 1 ∨ δ ≤ halfLineCoord t → g (c (t, z)) = c (t, z)) ∧
      ∀ u x, g (c (halfLineMk 0, D.symm (u, x))) = c (halfLineMk 0, D.symm (φ u, x)) := by
  obtain ⟨ψ, hψc, hψb, hψ0, hψ1, hψl, hψr⟩ := exists_segment_blend hφ hmono h0 h1
  let lam : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1 := fun t =>
    ⟨min (halfLineCoord t / δ) 1,
      le_min (div_nonneg (halfLineCoord_nonneg t) hδ.le) zero_le_one, min_le_right _ _⟩
  have hlam : Continuous lam :=
    ((continuous_halfLineCoord.div_const δ).min continuous_const).subtype_mk _
  let P : EuclideanHalfSpace 1 × C → EuclideanHalfSpace 1 × C := fun p =>
    (p.1, D.symm (ψ (lam p.1, (D p.2).1), (D p.2).2))
  have hP : Continuous P := continuous_fst.prodMk
    (D.symm.continuous.comp ((hψc.comp ((hlam.comp continuous_fst).prodMk
      (D.continuous.comp continuous_snd).fst)).prodMk (D.continuous.comp continuous_snd).snd))
  have hPδ : ∀ p : EuclideanHalfSpace 1 × C, δ ≤ halfLineCoord p.1 → P p = p := by
    intro p hp
    have hl : lam p.1 = 1 :=
      Subtype.ext (min_eq_right ((one_le_div hδ).2 hp))
    show (p.1, D.symm (ψ (lam p.1, (D p.2).1), (D p.2).2)) = p
    rw [hl, hψr, Prod.mk.eta, D.symm_apply_apply]
  let g : W → W := Function.extend c (c ∘ P) id
  have hgc : ∀ p, g (c p) = c (P p) := fun p => hc.injective.extend_apply _ _ p
  have hgo : ∀ w, w ∉ range c → g w = w := fun w hw => Function.extend_apply' _ _ _ hw
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w ∈ range c
    · obtain ⟨p, rfl⟩ := hw
      refine hc.continuousAt_iff.1 ?_
      exact ((hc.continuous.comp hP).congr fun q => (hgc q).symm).continuousAt
    · have hK : IsCompact (c '' ((halfLineMk '' Icc 0 δ) ×ˢ univ)) :=
        ((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image hc.continuous
      refine ContinuousAt.congr continuousAt_id (Filter.eventuallyEq_of_mem
        (hK.isClosed.isOpen_compl.mem_nhds fun h => hw (image_subset_range _ _ h)) fun v hv => ?_)
      by_cases hv' : v ∈ range c
      · obtain ⟨p, rfl⟩ := hv'
        rcases le_or_gt δ (halfLineCoord p.1) with hp | hp
        · rw [id, hgc, hPδ p hp]
        · exact absurd ⟨p, ⟨⟨_, ⟨halfLineCoord_nonneg _, hp.le⟩, halfLineMk_coord _⟩, mem_univ _⟩,
            rfl⟩ hv
      · exact (hgo v hv').symm
  have hPb : Bijective P := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have h₁ := congrArg Prod.fst h
      simp only [P] at h₁
      have h₂ := congrArg D (congrArg Prod.snd h)
      simp only [P, D.apply_symm_apply, Prod.mk.injEq] at h₂
      rw [← h₁] at h₂
      exact Prod.ext h₁ (D.injective (Prod.ext ((hψb _).1 h₂.1) h₂.2))
    · obtain ⟨u, hu⟩ := (hψb (lam q.1)).2 (D q.2).1
      refine ⟨(q.1, D.symm (u, (D q.2).2)), ?_⟩
      show (q.1, D.symm (ψ (lam q.1, (D (D.symm (u, (D q.2).2))).1),
        (D (D.symm (u, (D q.2).2))).2)) = q
      rw [D.apply_symm_apply, show ψ (lam q.1, u) = (D q.2).1 from hu, Prod.mk.eta,
        D.symm_apply_apply]
  have hb : Bijective g := by
    refine ⟨fun v w h => ?_, fun w => ?_⟩
    · by_cases hv : v ∈ range c <;> by_cases hw : w ∈ range c
      · obtain ⟨p, rfl⟩ := hv
        obtain ⟨q, rfl⟩ := hw
        rw [hgc, hgc] at h
        exact congrArg c (hPb.1 (hc.injective h))
      · obtain ⟨p, rfl⟩ := hv
        rw [hgc, hgo w hw] at h
        exact absurd ⟨_, h⟩ hw
      · obtain ⟨q, rfl⟩ := hw
        rw [hgo v hv, hgc] at h
        exact absurd ⟨_, h.symm⟩ hv
      · rwa [hgo v hv, hgo w hw] at h
    · by_cases hw : w ∈ range c
      · obtain ⟨q, rfl⟩ := hw
        obtain ⟨p, rfl⟩ := hPb.2 q
        exact ⟨c p, hgc p⟩
      · exact ⟨w, hgo w hw⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hb) hg, hgo,
    fun t z hz => ?_, fun u x => ?_⟩
  · show g (c (t, z)) = c (t, z)
    rw [hgc]
    refine congrArg c ?_
    rcases hz with hz | hz | hz
    · show (t, D.symm (ψ (lam t, (D z).1), (D z).2)) = (t, z)
      rw [hz, hψ0, ← hz, Prod.mk.eta, D.symm_apply_apply]
    · show (t, D.symm (ψ (lam t, (D z).1), (D z).2)) = (t, z)
      rw [hz, hψ1, ← hz, Prod.mk.eta, D.symm_apply_apply]
    · exact hPδ (t, z) hz
  · show g (c _) = _
    rw [hgc]
    refine congrArg c ?_
    have hl : lam (halfLineMk 0) = 0 := Subtype.ext (by simp [lam])
    show (halfLineMk 0, D.symm (ψ (lam (halfLineMk 0), (D (D.symm (u, x))).1),
      (D (D.symm (u, x))).2)) = (halfLineMk 0, D.symm (φ u, x))
    rw [D.apply_symm_apply, hl, hψl]

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- **Change of the segment of the sides.**  If `W` has a shape whose sides are those of `Q` read
through an increasing map `φ` of the segment which fixes the ends, then `W` has the shape `Q`. -/
theorem IsShapeOf.of_reparam {W : TwoBordism S T} {Q Q' : CellShape S T}
    {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hφ : Continuous φ) (hmono : StrictMono φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (g : Q'.carrier ≃ₜ Q.carrier)
    (hs : ∀ p, g (Q'.src p) = Q.src p) (ht : ∀ q, g (Q'.tgt q) = Q.tgt q)
    (hi : ∀ u x, g (Q'.inSide (u, x)) = Q.inSide (φ u, x))
    (ho : ∀ u y, g (Q'.outSide (u, y)) = Q.outSide (φ u, y)) (hW : IsShapeOf W Q') :
    IsShapeOf W Q := by
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := hW
  obtain ⟨εs, hεs, hsm⟩ := W.forget.exists_of_inCollar_eq_sourceCollar_zero
  obtain ⟨εt, hεt, htm⟩ := W.forget.exists_of_inCollar_eq_targetCollar_zero
  obtain ⟨εs', hεs', hsn⟩ := W.forget.exists_of_outCollar_eq_sourceCollar_zero
  obtain ⟨εt', hεt', htn⟩ := W.forget.exists_of_outCollar_eq_targetCollar_zero
  have hcin : Topology.IsOpenEmbedding W.inCollar := W.forget.isOpenEmbedding_inCollar
  have hcout : Topology.IsOpenEmbedding W.outCollar := W.forget.isOpenEmbedding_outCollar
  obtain ⟨P, hPo, hPfix, hP⟩ := exists_homeomorph_collarPush hcin
    (cylinderDiffeomorph M).toHomeomorph
    hφ hmono h0 h1 (lt_min hεs hεt)
  obtain ⟨R, hRo, hRfix, hR⟩ := exists_homeomorph_collarPush hcout
    (cylinderDiffeomorph N).toHomeomorph
    hφ hmono h0 h1 (lt_min hεs' hεt')
  have hfixS : ∀ p, (P.trans R) (W.sourceCollar (halfLineMk 0, p)) =
      W.sourceCollar (halfLineMk 0, p) := by
    intro p
    have e₁ : P (W.sourceCollar (halfLineMk 0, p)) = W.sourceCollar (halfLineMk 0, p) := by
      by_cases hp : W.sourceCollar (halfLineMk 0, p) ∈ range W.inCollar
      · obtain ⟨⟨t, z⟩, hz⟩ := hp
        rw [← hz]
        refine hPfix t z ((lt_or_ge (halfLineCoord t) (min εs εt)).elim (fun hlt => ?_)
          fun hge => .inr (.inr hge))
        obtain ⟨x, rfl, -⟩ := hsm t z p (lt_of_lt_of_le hlt (min_le_left _ _)) hz
        exact .inl (congrArg Prod.fst (BordismB.cylinderDiffeomorph_inCollar_zero x))
      · exact hPo _ hp
    rw [Homeomorph.trans_apply, e₁]
    by_cases hp : W.sourceCollar (halfLineMk 0, p) ∈ range W.outCollar
    · obtain ⟨⟨t, z⟩, hz⟩ := hp
      rw [← hz]
      refine hRfix t z ((lt_or_ge (halfLineCoord t) (min εs' εt')).elim (fun hlt => ?_)
        fun hge => .inr (.inr hge))
      obtain ⟨y, rfl, -⟩ := hsn t z p (lt_of_lt_of_le hlt (min_le_left _ _)) hz
      exact .inl (congrArg Prod.fst (BordismB.cylinderDiffeomorph_inCollar_zero y))
    · exact hRo _ hp
  have hfixT : ∀ q, (P.trans R) (W.targetCollar (halfLineMk 0, q)) =
      W.targetCollar (halfLineMk 0, q) := by
    intro q
    have e₁ : P (W.targetCollar (halfLineMk 0, q)) = W.targetCollar (halfLineMk 0, q) := by
      by_cases hp : W.targetCollar (halfLineMk 0, q) ∈ range W.inCollar
      · obtain ⟨⟨t, z⟩, hz⟩ := hp
        rw [← hz]
        refine hPfix t z ((lt_or_ge (halfLineCoord t) (min εs εt)).elim (fun hlt => ?_)
          fun hge => .inr (.inr hge))
        obtain ⟨x, rfl, -⟩ := htm t z q (lt_of_lt_of_le hlt (min_le_right _ _)) hz
        exact .inr (.inl (congrArg Prod.fst (BordismB.cylinderDiffeomorph_outCollar_zero x)))
      · exact hPo _ hp
    rw [Homeomorph.trans_apply, e₁]
    by_cases hp : W.targetCollar (halfLineMk 0, q) ∈ range W.outCollar
    · obtain ⟨⟨t, z⟩, hz⟩ := hp
      rw [← hz]
      refine hRfix t z ((lt_or_ge (halfLineCoord t) (min εs' εt')).elim (fun hlt => ?_)
        fun hge => .inr (.inr hge))
      obtain ⟨y, rfl, -⟩ := htn t z q (lt_of_lt_of_le hlt (min_le_right _ _)) hz
      exact .inr (.inl (congrArg Prod.fst (BordismB.cylinderDiffeomorph_outCollar_zero y)))
    · exact hRo _ hp
  refine ⟨((P.trans R).symm.trans h).trans g, fun p => ?_, fun q => ?_, fun c => ?_, fun c => ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply]
    rw [show (P.trans R).symm (W.sourceCollar (halfLineMk 0, p)) = _ from
      (Homeomorph.symm_apply_eq _).2 (hfixS p).symm, h₁, hs]
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply]
    rw [show (P.trans R).symm (W.targetCollar (halfLineMk 0, q)) = _ from
      (Homeomorph.symm_apply_eq _).2 (hfixT q).symm, h₂, ht]
  · obtain ⟨u, x⟩ := c
    obtain ⟨v, rfl⟩ := (bijective_of_strictMono hφ hmono h0 h1).2 u
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply]
    rw [show (P.trans R).symm (W.inCollar (halfLineMk 0, (cylinderDiffeomorph M).symm (φ v, x))) =
        W.inCollar (halfLineMk 0, (cylinderDiffeomorph M).symm (v, x)) from
      (Homeomorph.symm_apply_eq _).2 ?_, h₃, hi]
    rw [Homeomorph.trans_apply, show P (W.inCollar (halfLineMk 0,
      (cylinderDiffeomorph M).symm (v, x))) = _ from hP v x]
    exact (hRo _ fun ⟨q, hq⟩ => W.forget.inCollar_ne_outCollar _ q hq.symm).symm
  · obtain ⟨u, y⟩ := c
    obtain ⟨v, rfl⟩ := (bijective_of_strictMono hφ hmono h0 h1).2 u
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply]
    rw [show (P.trans R).symm (W.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (φ v, y))) =
        W.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (v, y)) from
      (Homeomorph.symm_apply_eq _).2 ?_, h₄, ho]
    rw [Homeomorph.trans_apply, hPo _ fun ⟨q, hq⟩ => W.forget.inCollar_ne_outCollar q _ hq]
    exact (hR v y).symm

end BordismPresentation.Model

/-
Lemmas only: the boundary of a curve in the tube together with a simple curve.
-/
import Canon.Lemmas.BareCurves.LinkSum
import Canon.Lemmas.BareCurves.Tube.ModelEdge
import Canon.Lemmas.Homfly.Annulus.LoopTangle

/-!
# The boundary of a curve in the tube together with a simple curve

## Main results

* `BareCurves.exists_isBoundaryLink_model`: it consists of three links in the thickened rings.
-/

open Homfly hiding thickening
open Braid Manifold Set SkeinCount TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The tube does not meet the boundary of a simple curve. -/
private theorem modelTube_ne_edgeCurve {t x : ℝ} (ht : t = 0 ∨ t = 1) (hx : x ∈ modelPoints t)
    {k : Fin 3} (i : Fin (edgeLink x k).1.2.1) (s : ℝ) (z : tube) :
    (modelTube (modelSlope t 2) z).1 ≠ edgeCurve x k s := by
  intro h
  have h1 := Complex.ext_iff.1 (congrFun h 1)
  have h2 := Complex.ext_iff.1 (congrFun h 2)
  have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 {w : ℂ} (hw : ‖w‖ < 1) : w.re ^ 2 + w.im ^ 2 < 1 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]
    exact (sq_lt_one_iff₀ (norm_nonneg w)).2 hw
  have h5 := h4 z.2.2.1
  have h6 := h4 z.2.2.2
  rcases edgeLink_cases x k with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
  · simp [modelTube, edgeCurve, -Complex.ofReal_cos, -Complex.ofReal_sin] at h1 h2
    have h8 : (z.1 1).re ^ 2 + (z.1 2).re ^ 2 = 3 := by
      rw [h1.1, h2.1]
      linear_combination 3 * h3 +
        (Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2) * hs
    linarith [sq_nonneg (z.1 1).im, sq_nonneg (z.1 2).im]
  · have h7 : modelSlope t 2 = 1 / 4 := by
      rcases modelPoints_cases ht hx with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, h, -⟩
      exacts [by norm_num at h, h, absurd rfl h]
    rw [h7] at h1 h2
    simp [modelTube, edgeCurve, -Complex.ofReal_cos, -Complex.ofReal_sin] at h1 h2
    have h8 : (4⁻¹ * (z.1 1).im) ^ 2 + (4⁻¹ * (z.1 2).im) ^ 2 = 3 / 4 := by
      rw [h1.2, h2.2]
      linear_combination 3 / 4 * h3 +
        (Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2) / 4 * hs
    linarith [sq_nonneg (z.1 1).re, sq_nonneg (z.1 2).re]
  · simp [modelTube, edgeCurve, -Complex.ofReal_cos, -Complex.ofReal_sin] at h1 h2
    have h8 : (z.1 1).re ^ 2 + (z.1 2).re ^ 2 = 4 := by
      rw [h1.1, h2.1]
      linear_combination 4 * h3
    linarith [sq_nonneg (z.1 1).im, sq_nonneg (z.1 2).im]
  · rw [h] at i
    exact i.elim0

/-- The link `D` in a ring, squeezed by the factor `l`, together with the boundary of a simple
curve. -/
private theorem exists_ring {t x : ℝ} (ht : t = 0 ∨ t = 1) (hx : x ∈ modelPoints t) (k : Fin 3)
    {l : ℝ} (hl : 0 < l) (D : ClosedLink Annulus.region)
    (h : ∀ q ∈ D.1.points, ∃ (z : tube) (m : thickening modelRegion),
      modelBrane m = modelTube (modelSlope t 2) z ∧ modelPart k (squeeze l q.1) = m) :
    ∃ L : ClosedLink Annulus.region,
      L.1.points = pushPoints (squeeze l) '' D.1.points ∪ (edgeLink x k).1.points := by
  let P := (isEmbeddingFamily_squeeze hl).push fun _ => D
  have hP : P.1.points = pushPoints (squeeze l) '' D.1.points :=
    ((isEmbeddingFamily_squeeze hl).points_pushUnion fun _ => D.2).trans (iUnion_const _)
  have hd (j j' s s') : (P.1.2.2.2 j).1 s ≠ ((edgeLink x k).1.2.2.2 j').1 s' := fun h1 => by
    obtain ⟨q, hq, h2⟩ := hP.subset (P.2.mem_points_iff.2 ⟨j, s, 1, 1, 0, one_pos, one_pos, rfl⟩)
    obtain ⟨z, m, h3, h4⟩ := h q hq
    obtain ⟨m', h5, h6, -⟩ := exists_edgeCurve_eq ht hx k j' s'
    have h7 : squeeze l q.1 = (P.1.2.2.2 j).1 s := congrArg Prod.fst h2
    obtain rfl : m = m' := Subtype.ext (by rw [← h4, h7, h1, h6])
    exact modelTube_ne_edgeCurve ht hx j' s' z (by rw [← h3, h5])
  exact ⟨⟨_, isSurfaceTangle_append P.2 (edgeLink x k).2 hd⟩,
    (points_append P.2 (edgeLink x k).2 hd).trans (by rw [hP])⟩

/-- **The boundary of a curve in the tube together with a simple curve.** -/
theorem exists_isBoundaryLink_model {t : ℝ} (ht : t = 0 ∨ t = 1) {x : ℝ} (hx : x ∈ modelPoints t)
    {v : BareMap (range modelBrane)} (hv : v.IsHolomorphic fun _ => modelStructure t)
    (hv' : IsClean (Fin 3 → ℂ) v) (hvx : range v.toFun = modelPiece x (modelSlope t x))
    {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) modelSpace} {σ' : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
    {closes : C(Circle, OrientedFrameBundle (thickeningOrientation modelRegion)) → Prop}
    {closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
    {ψ : thickening tubeRegion → thickening modelRegion}
    (h : IsOpenPart closes' σ' (productStructure 1 1) tubeBrane closes σ (modelStructure t)
      modelBrane (modelTube (modelSlope t 2)) ψ) {k : ℕ} {β β' : BraidGroup k}
    {u : BareMap (range tubeBrane)} (hu : HasBraids u β β') :
    ∃ (D₀ D₁ : ClosedLink Annulus.region) (D : Fin 3 → ClosedLink Annulus.region)
      (L : ClosedLink modelRegion), L.1.points = (pushUnion modelPart fun j => (D j).1).points ∧
        IsBoundaryLink modelBrane (modelField t) ((h.push u).sum v).toFun L ∧
        Quot.mk _ D₀ = Annulus.closureClass β ∧ Quot.mk _ D₁ = Annulus.closureClass β' ∧
        (if x = 1 then IsRinged 1 √3 D₀ (D 0) else Quot.mk _ (D 0) = Annulus.closureClass β) ∧
        (if x = 2 then IsRinged (1 / 4) (√3 / 2) D₁ (D 1) else
          Quot.mk _ (D 1) = Annulus.closureClass β') ∧
        Quot.mk _ (isEmbeddingFamily_turnOver.push fun _ => D 2) =
          Annulus.closureClass (1 : BraidGroup 1) := by
  obtain ⟨-, -, D', L', hβ, hβ', hL', hb⟩ := hu
  obtain ⟨L₁, hL₁, hb₁⟩ := exists_isBoundaryLink_push h hb
  rw [hL', image_pushPoints_tubeModel (modelSlope_pos t 2)] at hL₁
  have hb₂ := isBoundaryLink_edgeLink ht hx hv hv' hvx
  have key (j s) : ∃ (z : tube) (m : thickening modelRegion),
      modelBrane m = modelTube (modelSlope t 2) z ∧ (L₁.1.2.2.2 j).1 s = m := by
    obtain ⟨γ, -, -, -, h1⟩ := hb₁
    obtain ⟨m, h2, h3, -⟩ := h1 j s
    exact ⟨u.toFun (γ j s), m, h2, h3⟩
  have key' (q) (hq : q ∈ L₁.1.points) : ∃ (z : tube) (m : thickening modelRegion),
      modelBrane m = modelTube (modelSlope t 2) z ∧ q.1 = m := by
    obtain ⟨j, s, a, e, b, -, -, rfl⟩ := L₁.2.mem_points_iff.1 hq
    exact key j s
  obtain ⟨M₀, hM₀⟩ := exists_ring ht hx 0 one_pos (D' 0) fun q hq =>
    key' _ (hL₁.superset (.inl ⟨_, ⟨q, hq, rfl⟩, rfl⟩))
  obtain ⟨M₁, hM₁⟩ := exists_ring ht hx 1 (modelSlope_pos t 2) (D' 1) fun q hq =>
    key' _ (hL₁.superset (.inr ⟨_, ⟨q, hq, rfl⟩, rfl⟩))
  obtain ⟨L, hL, hLb⟩ := exists_isBoundaryLink_sum hb₁ hb₂ fun j j' s s' h1 => by
    obtain ⟨z, m, h2, h3⟩ := key j s
    obtain ⟨m', h4, h5, -⟩ := exists_edgeCurve_eq ht hx _ (finSigmaFinEquiv.symm j').2 s'
    obtain rfl : m = m' := Subtype.ext (by rw [← h3, h1, ← h5]; rfl)
    exact modelTube_ne_edgeCurve ht hx (finSigmaFinEquiv.symm j').2 s' z (by rw [← h2, h4])
  have hU (X : Fin 3 → Set (R3 × R3 × R3)) : ⋃ k, X k = X 0 ∪ X 1 ∪ X 2 := by
    ext q
    simp [Fin.exists_fin_succ, or_assoc]
  have h0 : (ClosedLink.empty Annulus.region).1.points = ∅ := by
    simp [FramedCurves.points, ClosedLink.empty]
  refine ⟨D' 0, D' 1, ![M₀, M₁, edgeLink x 2], L, ?_, hLb, hβ, hβ', ?_, ?_, mk_push_turnOver rfl⟩
  · rw [hL, hL₁,
      isEmbeddingFamily_modelPart.points_pushUnion fun k => (![M₀, M₁, edgeLink x 2] k).2,
      show (isEmbeddingFamily_modelPart.push (edgeLink x)).1.points = _ from
        isEmbeddingFamily_modelPart.points_pushUnion fun k => (edgeLink x k).2, hU, hU]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [hM₀, hM₁, image_union, image_union]
    ext q
    simp only [mem_union]
    tauto
  · split_ifs with h1
    · subst h1
      refine ⟨4, 1, by norm_num, hM₀.trans (congrArg _ ?_)⟩
      rw [show edgeLink 1 0 = _ from if_pos rfl, points_single]
      exact AnnulusLoop.framedPointsOn_comp_mul (ringCurve √3) (fun _ => _) Real.two_pi_pos
    · rw [← hβ]
      refine mk_eq_of_points_eq_squeeze one_pos (hM₀.trans ?_)
      rw [show edgeLink x 0 = _ from if_neg h1, h0, union_empty]
  · split_ifs with h1
    · subst h1
      rcases modelPoints_cases ht hx with ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨-, -, h1, -⟩
      · norm_num at h1
      · refine ⟨1, 1, one_pos, ?_⟩
        rw [← h1]
        refine hM₁.trans (congrArg _ ?_)
        rw [show edgeLink 2 1 = _ from if_pos rfl, points_single]
        exact AnnulusLoop.framedPointsOn_comp_mul (ringCurve _) (fun _ => _) Real.two_pi_pos
      · exact absurd rfl h1
    · rw [← hβ']
      refine mk_eq_of_points_eq_squeeze (modelSlope_pos t 2) (hM₁.trans ?_)
      rw [show edgeLink x 1 = _ from if_neg h1, h0, union_empty]

end BareCurves

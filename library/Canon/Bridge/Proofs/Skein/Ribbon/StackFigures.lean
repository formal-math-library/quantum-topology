import Canon.Bridge.Proofs.Skein.Ribbon.SlabFigure
import Canon.Bridge.Proofs.Skein.Ribbon.SlabPersist

/-!
# Shown figures one above the other

A graph that shows a straight slice below and is moved, in the column above it, to one that shows
the figure of a diagram is moved at the slice to one that shows the two figures there, with the
straight row below unchanged.

## Main results

* `RibbonSkein.OtherBridge.exists_showsFigure_cons`
-/

universe u v w

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation SlicedTangle TangleEnd)
open Canon.Skein (IsPositiveEmbedding RibbonPicture SpacePicture columnBox columnBox_subset)
open RibbonDiagramB.OtherBridge (nest)
open RibbonGraphB (Diagram)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- A graph moved above and then at a slice keeps the straight line below and shows the slice and
what was shown above. -/
theorem exists_showsFigure_cons (hφ : IsPositiveEmbedding o φ) {a m q b : ℝ}
    (ham : a < m) (hmq : m < q) (hqb : q < b) {x : SlicedTangle.Slice V (CouponColour V)}
    {t : List (TangleEnd V)}
    {F : Diagram (RibbonDiagramB.boundary (nest x.src)) (RibbonDiagramB.boundary (nest x.tgt))}
    {D : Diagram (RibbonDiagramB.boundary (nest x.tgt)) (RibbonDiagramB.boundary (nest t))}
    {T T₁ : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    (hslice : ∀ T' : ClosedEmbeddedRibbonGraph V (CouponColour V) I M,
      IsMovedIn φ (columnBox q b) T T' →
      (spacePicture φ T').restrict (columnBox m q) =
        (spacePicture φ T).restrict (columnBox m q) →
      ∃ T₂, IsMovedIn φ (columnBox m q) T' T₂ ∧ ShowsFigure φ m q T₂ F.figure)
    (hrow : IsNestRow φ T x.src a m) (hx : IsStraightSlice φ T x m q)
    (h₁ : IsMovedIn φ (columnBox q b) T T₁) (hD : ShowsFigure φ q b T₁ D.figure) :
    ∃ T₂, IsMovedIn φ (columnBox a b) T T₂ ∧ IsNestRow φ T₂ x.src a m ∧
      ShowsFigure φ m q T₂ F.figure ∧ ShowsFigure φ q b T₂ D.figure := by
  have hlevel : ∀ {a' b' c' : ℝ} {z : EuclideanSpace ℝ (Fin 3)},
      z ∈ columnBox a' b' → z ∈ columnBox b' c' →
      z 1 = b' := fun hz hz' => hz.2.2.2.antisymm hz'.2.2.1
  have hnot : ∀ {a' b' : ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))}
      {z : EuclideanSpace ℝ (Fin 3)}, z 1 ∉ Icc a' b' →
      z ∈ U → z ∈ U \ columnBox a' b' := fun hz hzU => ⟨hzU, fun h => hz h.2.2⟩
  obtain ⟨η, hη, hη', -, htop⟩ := hx.straight
  -- above the straight row nothing has changed
  have e₀ : (spacePicture φ T₁).restrict (columnBox a m) =
      (spacePicture φ T).restrict (columnBox a m) :=
    restrict_spacePicture_eq_of_limits hφ h₁
      (fun z hz hzC _ => absurd hzC.2.2.1 (by linarith [hz.2.2.2]))
      (fun c ⟨_, p, hp⟩ => ⟨p, fun h => by linarith [h.2.2.1, hp.2.2.2]⟩)
      (fun c ⟨_, p, hp⟩ => ⟨p, fun h => by linarith [h.2.2.1, hp.2.2.2]⟩)
  -- the slice has not changed
  have hout : ∀ c ∈ ((spacePicture φ T).restrict (columnBox m q)).coupons,
      ∃ p, c.1 p ∉ columnBox q b := by
    rintro c ⟨hc, p, hp⟩
    refine ⟨p, fun h => htop.coupon_notMem hc p ⟨hp.1, hp.2.1, ?_, hp.2.2.2⟩⟩
    linarith [h.2.2.1]
  have e₁ : (spacePicture φ T₁).restrict (columnBox m q) =
      (spacePicture φ T).restrict (columnBox m q) := by
    refine restrict_spacePicture_eq_of_limits hφ h₁ (fun z hz hzC hzT => ?_) hout ?_
    · have hy : z 1 = q := hlevel hz hzC
      obtain ⟨k, hk⟩ : ∃ k : Fin x.tgt.length, z = !₂[nestPlace k, q, 0] := by
        rcases hzT with hzT | hzT
        · have hz' : z ∈ columnBox (q - η) q := ⟨hz.1, hz.2.1, by linarith, hy.le⟩
          exact hy ▸ htop.exists_place ((ribbonSet_slabPicture_eq hφ).symm.subset ⟨hzT, hz'⟩) hz'
        · exact hy ▸ hD.exists_place hφ hqb false hzT hzC hy
      rw [hk]
      refine closure_mono (fun w hw => hnot (fun h => ?_) hw.1)
        (htop.mem_closure hφ (by linarith) k (right_mem_Icc.2 (by linarith)))
      linarith [hw.2.2, h.1]
    · rintro c ⟨hc, p, hp⟩
      exact ⟨p, fun h => by
        linarith [(hD.coupon_inner hqb ⟨hc, p, h⟩ p).1, hp.2.2.2]⟩
  obtain ⟨T₂, h₂, hS⟩ := hslice T₁ h₁ e₁
  have hrow₁ := hrow.congr e₀
  have htop₁ : IsNestRow φ T₁ x.tgt (q - η) q :=
    htop.congr (restrict_columnBox_eq e₁ (by linarith) le_rfl)
  refine ⟨T₂, (h₁.mono (columnBox_subset (by linarith) le_rfl)).trans
    (h₂.mono (columnBox_subset ham.le hqb.le)), hrow₁.congr ?_, hS, hD.congr ?_⟩
  · refine restrict_spacePicture_eq_of_limits hφ h₂ (fun z hz hzC hzT => ?_) ?_ ?_
    · have hy : z 1 = m := hlevel hz hzC
      obtain ⟨k, hk⟩ : ∃ k : Fin x.src.length, z = !₂[nestPlace k, m, 0] := by
        rcases hzT with hzT | hzT
        · exact hy ▸ hrow₁.exists_place ((ribbonSet_slabPicture_eq hφ).symm.subset ⟨hzT, hz⟩) hz
        · exact hy ▸ hS.exists_place hφ hmq false hzT hzC hy
      rw [hk]
      refine closure_mono (fun w hw => hnot (fun h => ?_) hw.1)
        (hrow₁.mem_closure hφ ham k (right_mem_Icc.2 ham.le))
      linarith [hw.2.2, h.1]
    · rintro c ⟨hc, p, hp⟩
      exact absurd hp (hrow₁.coupon_notMem hc p)
    · rintro c ⟨hc, p, hp⟩
      exact ⟨p, fun h => by linarith [(hS.coupon_inner hmq ⟨hc, p, h⟩ p).1, hp.2.2.2]⟩
  · refine restrict_spacePicture_eq_of_limits hφ h₂ (fun z hz hzC hzT => ?_) ?_ ?_
    · have hy : z 1 = q := hlevel hzC hz
      have hzT₁ : z ∈ strandSet φ T₁ := by
        rcases hzT with hzT | hzT
        · exact hzT
        · obtain ⟨k, hk⟩ := hS.exists_place hφ hmq true hzT hzC hy
          rw [hk]
          exact htop₁.mem_strandSet hφ k ⟨by linarith, hy.le⟩
      refine closure_mono (fun w hw => hnot (fun h => ?_) hw.1) (hD.mem_closure hφ hqb hzT₁ hz)
      linarith [hw.2.1, h.2]
    · rintro c ⟨hc, p, hp⟩
      exact ⟨p, fun h => by linarith [(hD.coupon_inner hqb ⟨hc, p, hp⟩ p).1, h.2.2.2]⟩
    · rintro c ⟨hc, p, hp⟩
      exact ⟨p, fun h => by linarith [(hS.coupon_inner hmq ⟨hc, p, h⟩ p).2, hp.2.2.1]⟩

end RibbonSkein.OtherBridge

end

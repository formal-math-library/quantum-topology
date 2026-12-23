import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.Coupon
import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.Crossing
import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.Turning
import Canon.Bridge.Proofs.Skein.Ribbon.SliceTarget

/-!
# Moving a straight slice

A graph that shows a slice straight, with all coupons there shown, is moved to every picture of the
same slice with the same straight ends: there is such a move for each kind of elementary tangle.

## Main results

* `RibbonSkein.OtherBridge.exists_isMovedIn_slice`.
* `RibbonSkein.OtherBridge.exists_isMovedIn_sliceTarget`: the same for targets given by arcs.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation SlicedTangle)
open Canon.Skein (SpacePicture IsPositiveEmbedding columnBox coord IsSlice IsStraightRow)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : (EuclideanSpace ℝ (Fin 3)) → M} {T : ClosedEmbeddedRibbonGraph
      κ Coupon I M}
  {x : SlicedTangle.Slice κ Coupon} {a b η : ℝ} {Q : SpacePicture κ Coupon}

/-- **Moving a straight slice.** A graph that shows a slice straight, with the coupons there shown,
is moved onto every picture of the slice with the same straight ends whose directions at the places
of coupons are vertical. -/
theorem exists_isMovedIn_slice [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (h : IsStraightSlice φ T x a b) (hc : CouponsShown φ T (columnBox a b)) (hQ : IsSlice Q x a b)
    (hin : ∀ z ∈ Q.points, |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Icc a b) (harcs : HasArcs Q univ)
    (hη : 0 < η) (hlow : IsStraightRow Q x.src (fun j => nestPlace j) a (a + η))
    (hhigh : IsStraightRow Q x.tgt (fun j => nestPlace j) (b - η) b)
    (hup : ∀ c ∈ Q.coupons, ∀ p : c.2.Port, ∀ d ∈ Q.ribbons, ∀ h',
      d.framed.proj = c.1 ⟨c.2.portPoint p, h'⟩ →
        coord 0 d.direction = 0 ∧ coord 2 d.direction = 0) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ (slabPicture φ T' a b).ribbonSet = Q.ribbonSet ∧
      (slabPicture φ T' a b).coupons = Q.coupons ∧ IsStraightSlice φ T' x a b := by
  obtain ⟨η', hη', hsmall, hlow', hhigh'⟩ := h.straight
  obtain ⟨η₀, hη₀, hle, hle', hlt⟩ : ∃ η₀ > 0, η₀ ≤ η ∧ η₀ ≤ η' ∧ 2 * η₀ < b - a :=
    ⟨min η η', lt_min hη hη', min_le_left _ _, min_le_right _ _,
      by linarith [min_le_right η η']⟩
  have S : SliceTarget φ T x a b η₀ Q :=
    { embedded := ⟨o, hφ⟩
      shown := h
      coupons_shown := hc
      slice := hQ
      inside := hin
      arcs := harcs
      eta_pos := hη₀
      eta_lt := hlt
      low := hlow.mono le_rfl (by linarith)
      high := hhigh.mono (by linarith) le_rfl
      low' := (isNestRow_iff_slab le_rfl (show a + η₀ ≤ b by linarith)).2
        (IsStraightRow.mono ((isNestRow_iff_slab le_rfl (show a + η' ≤ b by linarith)).1 hlow')
          le_rfl (by linarith))
      high' := (isNestRow_iff_slab (show a ≤ b - η₀ by linarith) le_rfl).2
        (IsStraightRow.mono ((isNestRow_iff_slab (show a ≤ b - η' by linarith) le_rfl).1 hhigh')
          (by linarith) le_rfl)
      upright := hup }
  cases hg : x.gen with
  | crossing e₀ e₁ c => exact S.exists_isMovedIn_crossing hφ hg
  | cup e => exact exists_isMovedIn_slice_turning hφ S (Or.inl hg)
  | cap e => exact exists_isMovedIn_slice_turning hφ S (Or.inr hg)
  | coupon box => exact S.exists_isMovedIn_coupon hφ hg

/-- A graph that shows a slice straight is moved onto given arcs and coupons that show the slice
with straight rows, the arcs being vertical at the places of the coupons. -/
theorem exists_isMovedIn_sliceTarget [T2Space M] {ι : Type*} [Finite ι] {γ : ι → ℝ →
    (EuclideanSpace ℝ (Fin 3))}
    {J : ι → Set ℝ} {σ : ι → ℝ} {k : ι → κ}
    {K : Set ((Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) × Canon.CouponLabel κ Coupon)}
    (hφ : IsPositiveEmbedding o φ) (h : IsStraightSlice φ T x a b)
    (hc : CouponsShown φ T (columnBox a b)) (hK : IsSliceTarget γ J σ k K x a b η)
    (hup : ∀ c ∈ K, ∀ p : c.2.Port, ∀ i, ∀ t ∈ J i, ∀ h', γ i t = c.1 ⟨c.2.portPoint p, h'⟩ →
      deriv (γ i) t 0 = 0 ∧ deriv (γ i) t 2 = 0) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧
      (slabPicture φ T' a b).ribbonSet = (arcPicture γ J σ k K).ribbonSet ∧
      (slabPicture φ T' a b).coupons = K ∧ IsStraightSlice φ T' x a b := by
  refine exists_isMovedIn_slice hφ h hc hK.slice hK.inside hK.arcs.hasArcs hK.pos hK.bottom hK.top
    fun c hc' p d hd h' he => ?_
  obtain ⟨i, t, ht, r, -, rfl⟩ := hd
  obtain ⟨h0, h2⟩ := hup c hc' p i t ht h' he
  simp [leftPoint, coord, h0, h2]

end RibbonSkein.OtherBridge

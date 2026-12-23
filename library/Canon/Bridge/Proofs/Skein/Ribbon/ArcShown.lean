import Canon.Bridge.Proofs.Skein.Ribbon.ArcPicture
import Canon.Bridge.Proofs.Skein.Ribbon.FigureCores
import Canon.Bridge.Proofs.Skein.Ribbon.SlabSpace

/-!
# From shown arcs to shown figures

A graph that shows in a slab the arcs of the cores of a figure with their signs and colours, and
the coupons of the figure, shows the figure, provided the normals of the figure complete directions
and framings to positive frames. In the plane of the drawing the normals along the first coordinate
of the cube do so.

## Main results

* `RibbonSkein.OtherBridge.det_pos_of_planeDet`.
* `RibbonSkein.OtherBridge.showsFigure_of_showsArcs`.
* `RibbonSkein.OtherBridge.planeDet_pos_of_isSlice`.
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph CouponColour SlicedTangle)
open Canon.Skein (RibbonPoint SpacePicture columnBox coord IsSlice IsFramedLeft)
open RibbonGraphB (Figure)

universe u v w


/-- The velocity of a curve seen in the slab. -/
theorem deriv_slabChart_comp (a b : ℝ) {c : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hc : DifferentiableAt ℝ c t) :
    deriv (slabChart a b ∘ c) t = slabLinear a b (deriv c t) :=
  ((hasFDerivAt_slabChart _).comp_hasDerivAt t hc.hasDerivAt).deriv

section Frames

variable {κ : Type u}

/-- A normal along the first coordinate of the cube completes a framing to the left and the
direction to a positive frame. -/
theorem det_pos_of_planeDet {d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hd : 0 < planeDet d) {a b c w r : ℝ}
    (hc : 0 < c) {n v : ℝ × ℝ × ℝ} (hn : n = c • (1, 0, 0) + w • v)
    (hv : slabLinear a b v = r • (d.direction.2 : EuclideanSpace ℝ (Fin 3))) :
    0 < Matrix.det (Matrix.of ![(d.direction.2 : EuclideanSpace ℝ (Fin 3)).ofLp,
        (d.framed.2 : EuclideanSpace ℝ (Fin 3)).ofLp,
      (slabLinear a b n).ofLp]) := by
  have key : ∀ D f : (EuclideanSpace ℝ (Fin 3)), 0 < D 0 * f 1 - D 1 * f 0 → 0 < Matrix.det
      (Matrix.of ![D.ofLp, f.ofLp,
      (c • (!₂[2 * 0, (b - a) * 0, 2 * 1] : EuclideanSpace ℝ (Fin 3)) + w • r • D).ofLp]) := by
    intro D f h
    rw [Matrix.det_fin_three]
    simp [Matrix.vecHead, Matrix.vecTail]
    nlinarith [mul_pos hc h]
  rw [hn, map_add, map_smul, map_smul, hv, slabLinear_apply]
  exact key _ _ hd

end Frames

section Slices

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The ribbons of a picture of a slice are framed to the left. -/
theorem isFramedLeft_of_isSlice {P : SpacePicture κ Coupon} {x : SlicedTangle.Slice κ Coupon}
    {a b : ℝ} (h : IsSlice P x a b) {d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
        (hd : d ∈ P.ribbons)
    (hy : d.framed.proj 1 ∈ Icc a b) : IsFramedLeft d := by
  obtain ⟨p, q, -, -, -, hz, ⟨-, γl, hl, -⟩, hm, ⟨-, γr, hr, -⟩⟩ := h
  obtain ⟨hp, hq⟩ := hz _ (Or.inl ⟨d, hd, rfl⟩) hy
  rcases hp.lt_or_gt with h1 | h1
  · exact (hl.2.2.2 d ⟨hd, hy, h1⟩).1
  rcases hq.lt_or_gt with h2 | h2
  · have key : ∀ {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ} {γ : Fin n → ℝ →
      EuclideanSpace ℝ (Fin 3)},
        Canon.Skein.IsStrands (P.restrict {z | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)})
          e lo hi γ → IsFramedLeft d := fun hs => (hs.2.2.2 d ⟨hd, hy, h1, h2⟩).1
    generalize x.gen = g at hm
    cases g with
    | crossing =>
      obtain ⟨-, γ, m, -, hγ, -⟩ := hm
      exact key hγ
    | cup =>
      obtain ⟨-, γ, m, -, hγ, -⟩ := hm
      exact key hγ
    | cap =>
      obtain ⟨-, γ, m, -, hγ, -⟩ := hm
      exact key hγ
    | coupon =>
      obtain ⟨c, r, h', γ, -, -, -, -, -, hγ, -⟩ := hm
      exact key hγ
  · exact (hr.2.2.2 d ⟨hd, hy, h2⟩).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A graph that shows a straight slice shows framings to the left in the slab. -/
theorem planeDet_pos_of_isSlice {φ : EuclideanSpace ℝ (Fin 3) → M}
    {T : ClosedEmbeddedRibbonGraph κ Coupon I M}
    {x : SlicedTangle.Slice κ Coupon} {a b : ℝ} (h : IsSlice (slabPicture φ T a b) x a b)
    {d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hd : d ∈ ((spacePicture φ T).restrict (columnBox a b)).ribbons) : 0 < planeDet d :=
  isFramedLeft_flattenPoint.1 (isFramedLeft_of_isSlice h (d := flattenPoint d)
    (mem_image_of_mem flattenPoint hd) hd.2.2.2)

end Slices

variable {ι : Type*} {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {φ : EuclideanSpace ℝ (Fin 3) → M} {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
      {a b : ℝ} {F : Figure V}
  {c : ι → ℝ → ℝ × ℝ × ℝ} {J : ι → Set ℝ} {σ : ι → ℝ} {k : ι → V}

/-- **Shown arcs show the figure.** -/
theorem showsFigure_of_showsArcs (hc : ∀ i, Differentiable ℝ (c i))
    (hcores : figureCores F = ⋃ i, arcCores (c i) (J i) (σ i) (k i))
    (hset : ((spacePicture φ T).restrict (columnBox a b)).ribbonSet =
      ⋃ i, (slabChart a b ∘ c i) '' J i)
    (hshow : ShowsArcs φ T (fun i => slabChart a b ∘ c i) J σ k)
    (hdet : ∀ d ∈ ((spacePicture φ T).restrict (columnBox a b)).ribbons, ∀ z ∈ F.1,
      d.framed.proj = slabChart a b z.1 →
      (∃ r : ℝ, 0 < r ∧ slabLinear a b z.2.1 = r • (d.direction.2 : EuclideanSpace ℝ (Fin 3))) →
        0 < Matrix.det (Matrix.of ![(d.direction.2 : EuclideanSpace ℝ (Fin 3)).ofLp,
            (d.framed.2 : EuclideanSpace ℝ (Fin 3)).ofLp,
          (slabLinear a b z.2.2.1).ofLp]))
    (hsub : ∀ e ∈ ((spacePicture φ T).restrict (columnBox a b)).coupons,
      ∃ w ∈ F.2, w.2 = labelArrow e.2 ∧ RibbonGraphB.IsSameCoupon
        (fun q : RibbonGraphB.unitSquare => slabChart a b (w.1 q)) (e.1 ∘ squarePoint))
    (hcov : ∀ w ∈ F.2, ∃ e ∈ ((spacePicture φ T).restrict (columnBox a b)).coupons,
      w.2 = labelArrow e.2 ∧ RibbonGraphB.IsSameCoupon
        (fun q : RibbonGraphB.unitSquare => slabChart a b (w.1 q)) (e.1 ∘ squarePoint)) :
    ShowsFigure φ a b T F where
  coupon_subset := hsub
  coupon_covered := hcov
  ribbonSet_eq := by
    rw [hset]
    ext q
    simp only [mem_iUnion, mem_image, comp_apply]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      obtain ⟨z, hz, he⟩ := hcores.symm.subset
        (mem_iUnion.2 ⟨i, t, ht, 1, one_pos, rfl⟩)
      exact ⟨z, hz, congrArg (slabChart a b) (congrArg Prod.fst he)⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, t, ht, r, -, he⟩ := mem_iUnion.1 (hcores.subset (mem_image_of_mem _ hz))
      exact ⟨i, t, ht, congrArg (slabChart a b) (congrArg Prod.fst he).symm⟩
  agree d hd z hz hdz := by
    obtain ⟨i, t, ht, r, hr, he⟩ := mem_iUnion.1 (hcores.subset (mem_image_of_mem _ hz))
    have h1 : z.1 = c i t := congrArg Prod.fst he
    have h2 : z.2.1 = (r * σ i) • deriv (c i) t := congrArg (fun w => w.2.1) he
    have h3 : z.2.2.2 = k i := congrArg (fun w => w.2.2) he
    obtain ⟨hk, r', hr', hdir⟩ := hshow d hd i t ht (hdz.trans (congrArg (slabChart a b) h1))
    rw [deriv_slabChart_comp a b (hc i t)] at hdir
    have hv : slabLinear a b z.2.1 = (r / r') • (d.direction.2 : EuclideanSpace ℝ (Fin 3)) := by
      rw [h2, map_smul]
      refine Eq.trans ?_ (congrArg ((r / r') • ·) hdir.symm)
      exact (show (r * σ i) • slabLinear a b (deriv (c i) t) =
        (r / r') • (r' * σ i) • slabLinear a b (deriv (c i) t) by
          rw [smul_smul]; congr 1; field_simp)
    have hbox : d ∈ ((spacePicture φ T).restrict (columnBox a b)).ribbons := by
      refine ⟨hd, ?_⟩
      obtain ⟨d', hd', e'⟩ := hset.symm.subset (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)
      rw [hdz, h1]
      exact (congrArg (· ∈ columnBox a b) e').mp hd'.2
    refine ⟨hk.trans h3.symm, ⟨r / r', div_pos hr hr', by rw [fderiv_slabChart]; exact hv⟩, ?_⟩
    rw [fderiv_slabChart]
    exact hdet d hbox z hz hdz ⟨r / r', div_pos hr hr', hv⟩

end RibbonSkein.OtherBridge

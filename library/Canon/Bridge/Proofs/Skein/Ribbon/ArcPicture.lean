import Canon.Bridge.Proofs.Skein.Ribbon.Arcs
import Canon.Bridge.Proofs.Skein.Ribbon.StraightWord
import Mathlib.Topology.Connected.Clopen

/-!
# Pictures of given arcs

Finitely many disjoint embedded smooth arcs, each with a sign and a colour, give a picture framed
to the left in the plane of the drawing. A graph that shows the points of these arcs in a straight
slice shows them with these signs and colours as soon as it does so at one point of each, which it
does on the faces of the slice.

## Main definitions

* `RibbonSkein.OtherBridge.leftPoint`, `RibbonSkein.OtherBridge.arcPicture`.
* `RibbonSkein.OtherBridge.IsArcFamily`.
* `RibbonSkein.OtherBridge.ShowsArcs`: directions and colours of a graph along given arcs.

## Main results

* `RibbonSkein.OtherBridge.IsArcFamily.hasArcs`.
* `RibbonSkein.OtherBridge.showsArcs_of_isStraightSlice`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation SlicedTangle)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding IsFramedLeft
  IsStraightRow columnBox coord)

universe u v w


variable {ι : Type*} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The decorated point at `q` with direction `v`, framed to the left in the plane. -/
def leftPoint (q v : EuclideanSpace ℝ (Fin 3)) (k : κ) :
    RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (⟨q, (!₂[-v 1, v 0, 0] : EuclideanSpace ℝ (Fin 3))⟩, ⟨q, v⟩, k)

/-- The picture of the arcs `γ i` over the parameters `J i`, directed by the signs `σ i`, with the
colours `k i` and the coupons `K`. -/
def arcPicture (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (J : ι → Set ℝ) (σ : ι → ℝ) (k : ι → κ)
    (K : Set ((Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) × Canon.CouponLabel κ Coupon)) :
    SpacePicture κ Coupon :=
  ({d | ∃ i, ∃ t ∈ J i, ∃ r : ℝ, 0 < r ∧
      d = leftPoint (γ i t) ((r * σ i) • deriv (γ i) t) (k i)}, K)

/-- Disjoint embedded smooth arcs with signs, none of them pointing to the viewer. -/
structure IsArcFamily (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (J : ι → Set ℝ) (σ : ι → ℝ) :
    Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (γ i)
  interval : ∀ i, ∃ lo hi : ℝ, lo < hi ∧ J i = Icc lo hi
  sign_ne_zero : ∀ i, σ i ≠ 0
  regular : ∀ i, ∀ t ∈ J i, deriv (γ i) t 0 ≠ 0 ∨ deriv (γ i) t 1 ≠ 0
  injective : ∀ i j, ∀ s ∈ J i, ∀ t ∈ J j, γ i s = γ j t → i = j ∧ s = t

variable {γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {J : ι → Set ℝ} {σ : ι → ℝ} {k : ι → κ}
  {K : Set ((Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) × Canon.CouponLabel κ Coupon)}

/-- The points of the arcs are the points of their picture. -/
theorem ribbonSet_arcPicture : (arcPicture γ J σ k K).ribbonSet = ⋃ i, γ i '' J i := by
  ext q
  simp only [mem_iUnion, mem_image]
  exact ⟨fun ⟨_, ⟨i, t, ht, _, _, e⟩, h⟩ => ⟨i, t, ht, by rw [← h, e]; rfl⟩,
    fun ⟨i, t, ht, e⟩ => ⟨_, ⟨i, t, ht, 1, one_pos, rfl⟩, e⟩⟩

/-- The picture of a family of arcs is framed to the left. -/
theorem IsArcFamily.isFramedLeft (h : IsArcFamily γ J σ)
    {d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hd : d ∈ (arcPicture γ J σ k K).ribbons) : IsFramedLeft d := by
  obtain ⟨i, t, ht, r, hr, rfl⟩ := hd
  refine ⟨by simp [leftPoint, coord], ?_⟩
  have hc : r * σ i ≠ 0 := mul_ne_zero hr.ne' (h.sign_ne_zero i)
  show 0 < coord 0 _ * coord 1 _ - coord 1 _ * coord 0 _
  simp only [leftPoint, coord, PiLp.proj_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases h.regular i t ht with h0 | h1
  · nlinarith [mul_self_pos.2 (mul_ne_zero hc h0), mul_self_nonneg (r * σ i * deriv (γ i) t 1)]
  · nlinarith [mul_self_pos.2 (mul_ne_zero hc h1), mul_self_nonneg (r * σ i * deriv (γ i) t 0)]

/-- The picture of finitely many disjoint embedded arcs has arcs. -/
theorem IsArcFamily.hasArcs [Finite ι] (h : IsArcFamily γ J σ) :
    HasArcs (arcPicture γ J σ k K) univ := by
  intro q hq _
  rw [ribbonSet_arcPicture, mem_iUnion] at hq
  obtain ⟨i, t₀, ht₀, rfl⟩ := hq
  obtain ⟨lo, hi, hlh, hJ⟩ := h.interval i
  set N : Set (EuclideanSpace ℝ (Fin 3)) := (⋃ j : {j // j ≠ i}, γ j '' J j)ᶜ
  have hN : IsOpen N := by
    refine IsClosed.isOpen_compl (self := isClosed_iUnion_of_finite fun j => ?_)
    obtain ⟨l, u, -, hj⟩ := h.interval j
    exact (hj ▸ isCompact_Icc.image (h.contDiff j).continuous).isClosed
  have hd : ∀ s, deriv (fun x => γ i (t₀ + x)) s = deriv (γ i) (t₀ + s) := fun s =>
    deriv_comp_const_add ..
  have hI : ∀ s ∈ Icc (lo - t₀) (hi - t₀), t₀ + s ∈ J i := fun s hs =>
    hJ ▸ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [hJ] at ht₀
  refine ⟨fun s => γ i (t₀ + s), Icc (lo - t₀) (hi - t₀), N,
    (h.contDiff i).comp (contDiff_const.add contDiff_id), by simp, ?_, convex_Icc _ _,
    isCompact_Icc, ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩, ?_, hN, ?_, ?_, ?_, ?_⟩
  · rw [hd, add_zero]
    intro h0
    rcases h.regular i t₀ (hJ ▸ ht₀) with h' | h' <;> exact h' (by simp [h0])
  · exact ⟨lo - t₀, left_mem_Icc.2 (by linarith), hi - t₀, right_mem_Icc.2 (by linarith),
      by linarith⟩
  · intro hm
    obtain ⟨⟨j, hj⟩, s, hs, e⟩ := mem_iUnion.1 hm
    exact hj (h.injective j i s hs t₀ (hJ ▸ ht₀) e).1
  · intro s hs s' hs' e
    simpa using (h.injective i i _ (hI s hs) _ (hI s' hs') e).2
  · rw [ribbonSet_arcPicture]
    ext z
    constructor
    · rintro ⟨hz, hzN⟩
      obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hz
      obtain rfl : j = i := by_contra fun hj => hzN (mem_iUnion.2 ⟨⟨j, hj⟩, s, hs, rfl⟩)
      rw [hJ] at hs
      exact ⟨⟨s - t₀, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by simp⟩, hzN⟩
    · rintro ⟨⟨s, hs, rfl⟩, hzN⟩
      exact ⟨mem_iUnion.2 ⟨i, mem_image_of_mem _ (hI s hs)⟩, hzN⟩
  · rintro d ⟨j, t, ht, r, hr, rfl⟩ s hs e
    obtain ⟨rfl, rfl⟩ := h.injective j i t ht _ (hI s hs) e
    exact ⟨r * σ j, mul_ne_zero hr.ne' (h.sign_ne_zero j), by rw [hd]; rfl⟩

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
      {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- Along the arcs the graph has the given colours and points in the given directions. -/
def ShowsArcs (φ : EuclideanSpace ℝ (Fin 3) → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (J : ι → Set ℝ) (σ : ι → ℝ) (k : ι → κ) : Prop :=
  ∀ d ∈ (spacePicture φ T).ribbons, ∀ i, ∀ t ∈ J i, d.framed.proj = γ i t →
    d.colour = k i ∧ ∃ r : ℝ, 0 < r ∧ (d.direction.2 : EuclideanSpace ℝ (Fin 3)) = (r * σ i) • deriv
        (γ i) t

/-- Where an arc runs in the strands of a graph the direction of the strand is, near each
parameter, a multiple of the velocity of the arc by a factor of constant sign, and the colour is
constant. -/
theorem eventually_direction [T2Space M] (hφ : IsPositiveEmbedding o φ)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ c) {lo hi : ℝ} (hlh : lo < hi)
    (hmem : ∀ t ∈ Icc lo hi, c t ∈ (spacePicture φ T).ribbonSet)
    (hne : ∀ t ∈ Icc lo hi, deriv c t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc lo hi) :
    ∃ (δ : ℝ) (k₀ : κ), δ ≠ 0 ∧ ∀ᶠ t in 𝓝[Icc lo hi] t₀, ∀ d ∈ (spacePicture φ T).ribbons,
      d.framed.proj = c t → d.colour = k₀ ∧
        ∃ r : ℝ, 0 < r * δ ∧ (d.direction.2 : EuclideanSpace ℝ (Fin 3)) = r • deriv c t := by
  obtain ⟨d₀, hd₀, hd₀c⟩ := hmem t₀ ht₀
  obtain ⟨e, u₀, hu₀, -, -, hcurve, -⟩ := exists_param_of_mem_ribbons hd₀
  obtain ⟨L, N, hN, hmemN, hL, -, honly⟩ := T.1.exists_localParameter e hu₀
  rw [hcurve, show d₀.framed.proj = c t₀ from hd₀c] at hmemN
  set W : Set ℝ := (φ ∘ c) ⁻¹' N
  have hW : IsOpen W := hN.preimage (hφ.2.1.continuous.comp hc.continuous)
  have ht₀W : t₀ ∈ W := hmemN
  have hstr : ∀ t ∈ Icc lo hi ∩ W, L (φ (c t)) ∈ T.1.domain e ∧
      T.1.curve e (L (φ (c t))) = φ (c t) ∧
      ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj = c t → d.colour = T.1.strandColour e ∧
        ∃ r : ℝ, 0 < r ∧ (mfderiv (𝓡 3) I φ (c t) d.direction.2 : E) =
          r • T.1.velocity e (L (φ (c t))) := by
    intro t ht
    obtain ⟨d, hd, hdc⟩ := hmem t ht.1
    have key : ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj = c t →
        L (φ (c t)) ∈ T.1.domain e ∧ T.1.curve e (L (φ (c t))) = φ (c t) ∧
          d.colour = T.1.strandColour e ∧
          ∃ r : ℝ, 0 < r ∧ (mfderiv (𝓡 3) I φ (c t) d.direction.2 : E) =
            r • T.1.velocity e (L (φ (c t))) := by
      intro d hd hdc
      obtain ⟨e', t', ht', r, hr, hc', hcol, -, hvel⟩ := exists_param_of_mem_ribbons hd
      rw [hdc] at hc'
      obtain ⟨rfl, hdom, hband⟩ := honly e' t' ht' (hc' ▸ ht.2)
      rw [hc'] at hdom hband
      have hcu : T.1.curve e' (L (φ (c t))) = T.1.curve e' t' :=
        congrArg Bundle.TotalSpace.proj hband
      refine ⟨hdom, hcu.trans hc', hcol, r, hr, ?_⟩
      rw [← hdc, ← direction_proj_of_mem_ribbons hφ.1.injective hd,
        T.1.velocity_eq_of_curve_eq hdom ht' hcu] at *
      exact hvel
    exact ⟨(key d hd hdc).1, (key d hd hdc).2.1, fun d hd hdc => (key d hd hdc).2.2⟩
  set u : ℝ → ℝ := fun t => L (φ (c t))
  have hu : ContDiffOn ℝ ∞ u W :=
    (hL.comp (hφ.2.1.comp hc.contMDiff).contMDiffOn fun t ht => ht).contDiffOn
  have hvel : ∀ t ∈ Icc lo hi ∩ W,
      (mfderiv (𝓡 3) I φ (c t) (deriv c t) : E) = deriv u t • T.1.velocity e (u t) := by
    intro t ht
    have hS : UniqueMDiffWithinAt 𝓘(ℝ) (Icc lo hi ∩ W) t :=
      ((uniqueDiffOn_Icc hlh).inter hW).uniqueMDiffOn t ht
    have hd := ((hc.differentiable (by simp)) t).hasDerivAt
    have h1 : HasMFDerivWithinAt 𝓘(ℝ) I (φ ∘ c) (Icc lo hi ∩ W) t
        ((mfderiv (𝓡 3) I φ (c t)).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv c t))) :=
      (((hφ.2.1 (c t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        (hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt)).hasMFDerivWithinAt
    have hT := ((T.1.contMDiffOn_curve e) _ (hstr t ht).1).mdifferentiableWithinAt
      (n := ∞) (by simp)
    have hud := ((hu.differentiableOn (by simp) t ht.2).differentiableAt
      (hW.mem_nhds ht.2)).hasDerivAt
    have h2 : HasMFDerivWithinAt 𝓘(ℝ) I (T.1.curve e ∘ u) (Icc lo hi ∩ W) t
        ((mfderivWithin 𝓘(ℝ) I (T.1.curve e) (T.1.domain e) (u t)).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv u t))) :=
      hT.hasMFDerivWithinAt.comp t
        (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hud.hasFDerivAt.hasFDerivWithinAt)
        fun x hx => (hstr x hx).1
    have h3 := h2.congr_of_eventuallyEq (f₁ := φ ∘ c)
      (eventually_nhdsWithin_of_forall fun x hx => (hstr x hx).2.1.symm) (hstr t ht).2.1.symm
    have := DFunLike.congr_fun (hS.eq h1 h3) (1 : ℝ)
    refine ((congrArg (mfderiv (𝓡 3) I φ (c t)) (one_smul ℝ (deriv c t)).symm).trans this).trans ?_
    refine (congrArg (mfderivWithin 𝓘(ℝ) I (T.1.curve e) (T.1.domain e) (u t))
      (show ((1 : ℝ) • deriv u t) = (deriv u t • (1 : ℝ)) by simp)).trans ?_
    exact map_smul _ (deriv u t) (1 : ℝ)
  have hu0 : ∀ t ∈ Icc lo hi ∩ W, deriv u t ≠ 0 := fun t ht h0 => hne t ht.1
    ((hφ.bijective_mfderiv (c t)).1 (((hvel t ht).trans ((congrArg (· • T.1.velocity e
        (u t)) h0).trans (zero_smul ℝ (T.1.velocity e (u t))))).trans
      (map_zero _).symm))
  have hsign : ∀ᶠ t in 𝓝 t₀, 0 < deriv u t * deriv u t₀ :=
    (((hu.continuousOn_deriv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds ht₀W)).mul
      continuousAt_const).eventually_const_lt (mul_self_pos.2 (hu0 t₀ ⟨ht₀, ht₀W⟩))
  refine ⟨deriv u t₀, T.1.strandColour e, hu0 t₀ ⟨ht₀, ht₀W⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hW.mem_nhds ht₀W),
    nhdsWithin_le_nhds hsign] with t ht htW htsign d hd hdc
  obtain ⟨hcol, r, hr, hdir⟩ := (hstr t ⟨ht, htW⟩).2.2 d hd hdc
  refine ⟨hcol, r / deriv u t, ?_, (hφ.bijective_mfderiv (c t)).1 ?_⟩
  · rw [show r / deriv u t * deriv u t₀ = r * (deriv u t * deriv u t₀) / (deriv u t * deriv u t) by
      field_simp]
    exact div_pos (mul_pos hr htsign) (mul_self_pos.2 (hu0 t ⟨ht, htW⟩))
  · refine hdir.trans (Eq.trans ?_ (map_smul _ _ _).symm)
    show r • T.1.velocity e (u t) = _ • (mfderiv (𝓡 3) I φ (c t) (deriv c t) : E)
    exact (show r • T.1.velocity e (u t) = (r / deriv u t) • deriv u t • T.1.velocity e (u t) by
      rw [smul_smul, div_mul_cancel₀ _ (hu0 t ⟨ht, htW⟩)]).trans
        (congrArg ((r / deriv u t) • ·) (hvel t ⟨ht, htW⟩).symm)

/-- **Directions and colours along arcs.** A graph that shows the points of a family of arcs in a
straight slice, with straight rows of the same ends at the faces, shows them with the directions
and colours of the family when each arc reaches a face. -/
theorem showsArcs_of_isStraightSlice [T2Space M] (hφ : IsPositiveEmbedding o φ)
    {x : SlicedTangle.Slice κ Coupon} {a b η : ℝ} (hT : IsStraightSlice φ T x a b)
    (hγ : IsArcFamily γ J σ) (hη : 0 < η)
    (hsrc : IsStraightRow (arcPicture γ J σ k K) x.src (fun j => nestPlace j) a (a + η))
    (htgt : IsStraightRow (arcPicture γ J σ k K) x.tgt (fun j => nestPlace j) (b - η) b)
    (hset : (slabPicture φ T a b).ribbonSet = ⋃ i, γ i '' J i)
    (hface : ∀ i, ∃ t ∈ J i, γ i t 1 = a ∨ γ i t 1 = b) : ShowsArcs φ T γ J σ k := by
  intro d hd i t ht hdt
  obtain ⟨lo, hi, hlh, hJ⟩ := hγ.interval i
  have hcol : ∀ s ∈ J i, γ i s ∈ (slabPicture φ T a b).ribbonSet := fun s hs =>
    hset ▸ mem_iUnion.2 ⟨i, mem_image_of_mem _ hs⟩
  have hmem : ∀ s ∈ J i, γ i s ∈ (spacePicture φ T).ribbonSet := fun s hs => by
    obtain ⟨_, ⟨d', hd', rfl⟩, he⟩ := hcol s hs
    exact ⟨d', hd'.1, he⟩
  have hne : ∀ s ∈ J i, deriv (γ i) s ≠ 0 := fun s hs h0 => by
    rcases hγ.regular i s hs with h' | h' <;> exact h' (by simp [h0])
  set P : ℝ → Prop := fun s => ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj = γ i s →
    d.colour = k i ∧ ∃ r : ℝ, 0 < r ∧ (d.direction.2 : EuclideanSpace ℝ (Fin 3)) = (r * σ i) • deriv
        (γ i) s
  have hloc : ∀ s ∈ Icc lo hi, ∀ᶠ s' in 𝓝[Icc lo hi] s, (P s ↔ P s') := by
    intro s hs
    obtain ⟨δ, k₀, hδ, hev⟩ := eventually_direction hφ (hγ.contDiff i) hlh (hJ ▸ hmem) (hJ ▸ hne) hs
    have hiff : ∀ s' ∈ Icc lo hi, (∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj = γ i s' →
        d.colour = k₀ ∧ ∃ r : ℝ, 0 < r * δ ∧ (d.direction.2 : EuclideanSpace ℝ (Fin 3)) = r • deriv
            (γ i) s') →
        (P s' ↔ k₀ = k i ∧ 0 < σ i * δ) := by
      intro s' hs' hall
      constructor
      · intro hP
        obtain ⟨d, hd, he⟩ := hmem s' (hJ ▸ hs')
        obtain ⟨h1, r, hr, h2⟩ := hall d hd he
        obtain ⟨h1', r', hr', h2'⟩ := hP d hd he
        refine ⟨h1.symm.trans h1', ?_⟩
        obtain rfl : r = r' * σ i := smul_left_injective ℝ (hne s' (hJ ▸ hs')) (h2.symm.trans h2')
        exact (mul_pos_iff_of_pos_left hr').1 (mul_assoc r' (σ i) δ ▸ hr)
      · rintro ⟨rfl, hsδ⟩ d hd he
        obtain ⟨h1, r, hr, h2⟩ := hall d hd he
        refine ⟨h1, r / σ i, ?_, by rw [h2, div_mul_cancel₀ _ (hγ.sign_ne_zero i)]⟩
        rw [show r / σ i = r * δ / (σ i * δ) by rw [mul_div_mul_right _ _ hδ]]
        exact div_pos hr hsδ
    have hs0 := hiff s hs (hev.self_of_nhdsWithin hs)
    filter_upwards [hev, self_mem_nhdsWithin] with s' h1 h2
    exact hs0.trans (hiff s' h2 h1).symm
  obtain ⟨t₁, ht₁, hface⟩ := hface i
  have hP₁ : P t₁ := by
    intro d hd hdt
    have hq := hcol t₁ ht₁
    obtain ⟨_, ⟨d', hd', rfl⟩, he⟩ := hq
    have hbox : γ i t₁ ∈ columnBox a b := he ▸ hd'.2
    obtain ⟨η', hη', -, hs', ht'⟩ := hT.straight
    obtain ⟨s, a', b', hQ, hR⟩ : ∃ (s : List (TangleEnd κ)) (a' b' : ℝ),
        IsStraightRow (arcPicture γ J σ k K) s (fun j => nestPlace j) a' b' ∧
        ∃ (a'' b'' : ℝ), IsNestRow φ T s a'' b'' ∧
          γ i t₁ ∈ columnBox a' b' ∧ γ i t₁ ∈ columnBox a'' b'' := by
      rcases hface with h | h
      · exact ⟨x.src, a, a + η, hsrc, a, a + η', hs', ⟨hbox.1, hbox.2.1, by simp [h, hη.le]⟩,
          hbox.1, hbox.2.1, by simp [h, hη'.le]⟩
      · exact ⟨x.tgt, b - η, b, htgt, b - η', b, ht', ⟨hbox.1, hbox.2.1, by simp [h, hη.le]⟩,
          hbox.1, hbox.2.1, by simp [h, hη'.le]⟩
    obtain ⟨a'', b'', hR, hmQ, hmR⟩ := hR
    obtain ⟨j, hj0, -, -, hjend, -, -⟩ :=
      hQ.straight (leftPoint (γ i t₁) ((1 * σ i) • deriv (γ i) t₁) (k i))
        ⟨i, t₁, ht₁, 1, one_pos, rfl⟩ hmQ
    obtain ⟨j', hj0', -, -, hjend', -, -⟩ := hR.straight (flattenPoint d) ⟨d, ⟨hd, hdt ▸ hmR⟩, rfl⟩
      (show d.framed.proj ∈ _ from hdt.symm ▸ hmR)
    obtain rfl : j' = j := hQ.strictMono.injective
      ((hj0'.symm.trans (congrArg (fun q : (EuclideanSpace ℝ (Fin 3)) => q 0) hdt)).trans hj0)
    obtain ⟨hk, hsg⟩ := hjend
    obtain ⟨hk', hsg'⟩ := hjend'
    refine ⟨hk'.trans hk.symm, ?_⟩
    obtain ⟨δ, k₀, -, hev⟩ := eventually_direction hφ (hγ.contDiff i) hlh (hJ ▸ hmem) (hJ ▸ hne)
      (hJ ▸ ht₁)
    obtain ⟨-, r, -, hdir⟩ := hev.self_of_nhdsWithin (hJ ▸ ht₁) d hd hdt
    refine ⟨r / σ i, ?_, by rw [hdir, div_mul_cancel₀ _ (hγ.sign_ne_zero i)]⟩
    have e1 : coord 1 (leftPoint (γ i t₁) ((1 * σ i) • deriv (γ i) t₁) (k i)).direction =
        σ i * deriv (γ i) t₁ 1 := by simp [leftPoint, coord]
    have e2 : coord 1 (flattenPoint d).direction = r * deriv (γ i) t₁ 1 := by
      show coord 1 d.direction = _
      rw [coord, hdir]
      simp
    have hpos : 0 < σ i * deriv (γ i) t₁ 1 * (r * deriv (γ i) t₁ 1) := by
      rw [← e1, ← e2]
      cases hb : (s.get j').2 <;> simp only [hb, cond_true, cond_false] at hsg hsg'
      exacts [mul_pos_of_neg_of_neg hsg hsg', mul_pos hsg hsg']
    have : 0 < σ i * r := by
      by_contra hle
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hle)) (mul_self_nonneg (deriv (γ i) t₁ 1))]
    rw [show r / σ i = σ i * r / (σ i * σ i) by field_simp]
    exact div_pos this (mul_self_pos.2 (hγ.sign_ne_zero i))
  exact (isPreconnected_Icc.induction₂ (fun s s' => P s ↔ P s') hloc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (hJ ▸ ht₁) (hJ ▸ ht)).1 hP₁ d hd hdt

end Graph

end RibbonSkein.OtherBridge

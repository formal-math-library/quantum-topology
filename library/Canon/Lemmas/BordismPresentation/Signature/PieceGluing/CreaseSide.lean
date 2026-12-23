/-
One side of a crease: a collared manifold near the boundary of a piece of its boundary.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.CreaseChart
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Bordism.SignatureGluing.Piece
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Transitions

/-!
# One side of a crease

A manifold `A` has a collar `cA` of its boundary `PA`, and `χA : ℝ × Y → PA` is a two-sided
collar of the boundary of a closed piece `R` of `PA`, on the side `0 ≤ s`.  The free part maps
into the new boundary `P` by `jA`, and `χ : ℝ × Y → P` extends this on the side `s < 0`.  The new
collar is `cA` away from the crease and, at the crease, `cA` after opening the right angle.

## Main definitions

* `BordismPresentation.Signature.creaseTime`: the squeeze of the time of the new collar.
* `BordismPresentation.Signature.bandMap`: the collar over the two-sided collar of the crease.

## Main results

* `bandMap_unfoldChart_ne`: on the free side the new collar avoids the piece.
* `isLocalDiffeomorphAt_bandSide`, `preservesAt_bandSide`, `isLocalDiffeomorphAt_farSide`,
  `preservesAt_farSide`: the new collar on one side.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

open _root_.Manifold
open _root_.BordismB (halfLine)

/-- The squeeze of the time of the new collar: the identity up to `1 / 32`, with values below
`1 / 8`. -/
def creaseTime : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 :=
  halfLineMap (SmoothReparam.shrink (1 / 8))

/-- The coordinate of the squeezed time. -/
theorem halfLineCoord_creaseTime (t : EuclideanHalfSpace 1) :
    halfLineCoord (creaseTime t) = SmoothReparam.shrink (1 / 8) (halfLineCoord t) :=
  halfLineCoord_map (SmoothReparam.shrink_nonneg (by norm_num) (halfLineCoord_nonneg t))

/-- The squeezed time is less than `1 / 8`. -/
theorem halfLineCoord_creaseTime_lt (t : EuclideanHalfSpace 1) :
    halfLineCoord (creaseTime t) < 1 / 8 := by
  rw [halfLineCoord_creaseTime]
  exact SmoothReparam.shrink_lt (by norm_num) _

/-- Small times are not changed. -/
theorem creaseTime_of_le {t : EuclideanHalfSpace 1} (ht : halfLineCoord t ≤ 1 / 32) :
    creaseTime t = t :=
  halfLineMap_eq_self (SmoothReparam.shrink_of_le (by norm_num) (by linarith))

/-- The time zero is not changed. -/
theorem creaseTime_zero : creaseTime (halfLineMk 0) = halfLineMk 0 :=
  creaseTime_of_le (by simp)

/-- The squeeze is injective. -/
theorem injective_creaseTime : Injective creaseTime :=
  injective_halfLineMap (SmoothReparam.strictMono_shrink (by norm_num))
    (SmoothReparam.shrink_zero (by norm_num))

/-- The squeeze is continuous. -/
theorem continuous_creaseTime : Continuous creaseTime :=
  (contMDiff_halfLineMap (SmoothReparam.contDiff_shrink _)
    fun _ ht => SmoothReparam.shrink_nonneg (by norm_num) ht).continuous

section Squeeze

variable {EN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type} [TopologicalSpace HN]
  {JN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {JM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]

/-- The squeeze times a local diffeomorphism is one. -/
theorem isLocalDiffeomorphAt_prodMap_creaseTime {f : N → M} {x : N}
    (hf : IsLocalDiffeomorphAt JN JM ∞ f x) (t : EuclideanHalfSpace 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod JN) ((𝓡∂ 1).prod JM) ∞ (Prod.map creaseTime f) (t, x) := by
  have h : IsLocalDiffeomorph ((𝓡∂ 1).prod JM) ((𝓡∂ 1).prod JM) ∞
      (Prod.map creaseTime (id : M → M)) :=
    isLocalDiffeomorph_prodMap_halfLineMap (SmoothReparam.contDiff_shrink _)
      (SmoothReparam.deriv_shrink_pos (by norm_num)) (SmoothReparam.shrink_zero (by norm_num))
  exact IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod JM) (EuclideanHalfSpace 1 × M)
    (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl _ _ _).isLocalDiffeomorph t) hf)
    (h (t, f x))

end Squeeze

/-- A local diffeomorphism of `[0, ∞) × P` along a segment `[0, ∞) × {p}` which preserves
orientation at time zero preserves it at every time. -/
theorem preservesAt_of_zero {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] {HM : Type} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    {P : Type} [TopologicalSpace P] [ChartedSpace HM P] [IsManifold I 1 P]
    {EN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type} [TopologicalSpace HN]
    {I' : ModelWithCorners ℝ EN HN} {A : Type} [TopologicalSpace A] [ChartedSpace HN A]
    [IsManifold I' 1 A] {o : Manifold.Orientation ((𝓡∂ 1).prod I) (EuclideanHalfSpace 1 × P)}
    {o' : Manifold.Orientation I' A} {g : EuclideanHalfSpace 1 × P → A} {p : P}
    (hg : ∀ t, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) I' ∞ g (t, p))
    (h0 : o.PreservesAt o' g (halfLineMk 0, p)) (t : EuclideanHalfSpace 1) :
    o.PreservesAt o' g (t, p) := by
  set S : Set ℝ := {r | o.PreservesAt o' g (halfLineMk r, p)}
  have hc : Continuous fun r : ℝ => ((halfLineMk r, p) : EuclideanHalfSpace 1 × P) :=
    continuous_halfLineMk.prodMk continuous_const
  have hgood : ∀ x, ContMDiffAt ((𝓡∂ 1).prod I) I' 1 g (x, p) := fun x =>
    (hg x).contMDiffAt.of_le (by simp)
  have hdich : ∀ x, o.PreservesAt o' g (x, p) ∨ o.PreservesAt (-o') g (x, p) := fun x =>
    Orientation.preservesAt_or_neg o o'
      ((hg x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hclopen : IsClopen S := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun r hr => ?_⟩, isOpen_iff_mem_nhds.2 fun r hr => ?_⟩
    · have h := ((hdich _).resolve_left hr).eventually (hgood (halfLineMk r))
      filter_upwards [hc.continuousAt.eventually h] with r' hr' using fun h' => h'.not_neg hr'
    · exact hc.continuousAt.eventually (Orientation.PreservesAt.eventually hr (hgood _))
  have h := eq_univ_iff_forall.1 (hclopen.eq_univ ⟨0, h0⟩) (halfLineCoord t)
  simpa [S] using h

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H' PA] [IsManifold J ∞ PA]
  {P : Type} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type} [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  {A : Type} [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A]
  [IsManifold ((𝓡∂ 1).prod J) ∞ A]

/-- The collar over the two-sided collar of the crease. -/
def bandMap (cA : EuclideanHalfSpace 1 × PA → A) (χA : ℝ × Y → PA)
    (z : EuclideanHalfSpace 1 × (ℝ × Y)) : A :=
  cA (z.1, χA z.2)

variable {oA : Manifold.Orientation ((𝓡∂ 1).prod J) A} {oPA : Manifold.Orientation J PA}
  {oP : Manifold.Orientation J P} {cA : EuclideanHalfSpace 1 × PA → A} {χA : ℝ × Y → PA}
  {R : Set PA}

omit [TopologicalSpace PA] [TopologicalSpace Y] [TopologicalSpace A] in
/-- The collar over the crease is injective. -/
theorem injective_bandMap (hi : Injective cA) (hiχ : Injective χA) :
    Injective (bandMap cA χA) := fun z z' h => by
  have h' := hi h
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext h'.1 (hiχ h'.2)

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ PA] [IsManifold ((𝓡∂ 1).prod J) ∞ A] in
/-- The collar over the crease is a local diffeomorphism. -/
theorem isLocalDiffeomorph_bandMap
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cA)
    (hχA : IsLocalDiffeomorph (𝓘(ℝ).prod K) J ∞ χA) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓘(ℝ).prod K)) ((𝓡∂ 1).prod J) ∞ (bandMap cA χA) :=
  fun z => IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod J) A
    (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph z.1)
      (hχA z.2)) (hc (z.1, χA z.2))

omit [TopologicalSpace Y] [TopologicalSpace PA] [TopologicalSpace A] in
/-- On the free side of the crease the new collar avoids the piece. -/
theorem bandMap_unfoldChart_ne (hi : Injective cA) (hR : ∀ s y, χA (s, y) ∈ R → 0 ≤ s)
    {q : EuclideanHalfSpace 1 × (ℝ × Y)} (hq : q.2.1 < 0) {r : PA} (hr : r ∈ R) :
    bandMap cA χA (unfoldChart q) ≠ cA (halfLineMk 0, r) := by
  intro h
  have h' := hi h
  simp only [Prod.mk.injEq] at h'
  rcases unfoldChart_eq_zero hq.le (by rw [h'.1]; simp) with ⟨-, hs⟩ | ⟨hs, -⟩
  · have h2 := hR (unfoldChart q).2.1 (unfoldChart q).2.2 (h'.2 ▸ hr)
    linarith
  · linarith

variable (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cA)

section Band

variable (hχA : IsLocalDiffeomorph (𝓘(ℝ).prod K) J ∞ χA) {r : P → ℝ × Y} {p : P}
  (hr : IsLocalDiffeomorphAt J (𝓘(ℝ).prod K) ∞ r p) (hs : (r p).1 < 0)
include hc hχA hr hs

omit [IsManifold J ∞ P] [FiniteDimensional ℝ E'] [IsManifold J ∞ PA]
  [IsManifold ((𝓡∂ 1).prod J) ∞ A] in
/-- The new collar on the free side of the crease is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_bandSide (t : EuclideanHalfSpace 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (bandMap cA χA ∘ unfoldChart ∘ Prod.map creaseTime r) (t, p) :=
  IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod J) A
    (IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓘(ℝ).prod K)) (EuclideanHalfSpace 1 × (ℝ × Y))
      (isLocalDiffeomorphAt_prodMap_creaseTime hr t)
      (isLocalDiffeomorphAt_unfoldChart (q := (creaseTime t, r p)) hs))
    (isLocalDiffeomorph_bandMap hc hχA _)

/-- The new collar on the free side of the crease reverses orientation. -/
theorem preservesAt_bandSide (hoA : (halfLine.prod oPA).Reverses oA cA) {jA : PA → P}
    (hjd : IsLocalDiffeomorphAt J J ∞ jA (χA (r p)))
    (hjo : oPA.PreservesAt oP jA (χA (r p))) (hp : jA (χA (r p)) = p)
    (hrj : ∀ᶠ u in 𝓝 (r p), r (jA (χA u)) = u) (t : EuclideanHalfSpace 1) :
    (-(halfLine.prod oP)).PreservesAt oA
      (bandMap cA χA ∘ unfoldChart ∘ Prod.map creaseTime r) (t, p) := by
  refine preservesAt_of_zero (isLocalDiffeomorphAt_bandSide hc hχA hr hs) ?_ t
  have hd : IsLocalDiffeomorphAt J J ∞ (χA ∘ r) p :=
    IsLocalDiffeomorphAt.comp J PA hr (hχA (r p))
  have hev : (fun x => x) =ᶠ[𝓝 (χA (r p))] (χA ∘ r) ∘ jA := by
    rw [EventuallyEq, ← hχA.isLocalHomeomorph.map_nhds_eq (r p), eventually_map]
    filter_upwards [hrj] with u hu
    simp [hu]
  have hh : oP.PreservesAt oPA (χA ∘ r) p := by
    have h := Orientation.PreservesAt.of_comp_right hjo
      ((Orientation.preservesAt_id oPA _).congr_of_eventuallyEq hev)
      (by rw [hp]; exact hd.mdifferentiableAt (by simp)) (hjd.mdifferentiableAt (by simp))
    rwa [hp] at h
  have hid : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → _) (halfLineMk 0) :=
    mdifferentiableAt_id
  have h1 : (halfLine.prod oP).PreservesAt (halfLine.prod oPA) (Prod.map id (χA ∘ r))
      (halfLineMk 0, p) :=
    Orientation.PreservesAt.prodMap (Orientation.preservesAt_id halfLine _) hh hid
      (hd.mdifferentiableAt (by simp))
  have h2 : (halfLine.prod oP).PreservesAt (-oA) (cA ∘ Prod.map id (χA ∘ r)) (halfLineMk 0, p) :=
    Orientation.PreservesAt.comp (hoA _) h1 ((hc _).mdifferentiableAt (by simp))
      (hid.prodMap' (hd.mdifferentiableAt (by simp)))
  have h3 : (-(halfLine.prod oP)).PreservesAt oA (cA ∘ Prod.map id (χA ∘ r)) (halfLineMk 0, p) := by
    have h := h2.neg_neg
    rwa [Orientation.neg_neg] at h
  refine h3.congr_of_eventuallyEq ?_
  have hp0 : Tendsto (fun w : EuclideanHalfSpace 1 × P => halfLineCoord w.1)
      (𝓝 (halfLineMk 0, p)) (𝓝 0) := by
    have h : Continuous fun w : EuclideanHalfSpace 1 × P => halfLineCoord w.1 :=
      continuous_halfLineCoord.comp continuous_fst
    simpa using h.tendsto (halfLineMk 0, p)
  have hs' : Tendsto (fun w : EuclideanHalfSpace 1 × P => (r w.2).1)
      (𝓝 (halfLineMk 0, p)) (𝓝 (r p).1) :=
    (continuous_fst.tendsto _).comp (hr.contMDiffAt.continuousAt.tendsto.comp
      (continuous_snd.tendsto _))
  have hcone : ∀ᶠ w : EuclideanHalfSpace 1 × P in 𝓝 (halfLineMk 0, p),
      4 * halfLineCoord w.1 < -(r w.2).1 :=
    (hp0.const_mul 4).eventually_lt hs'.neg (by simpa using hs)
  filter_upwards [hcone, hp0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num))]
    with w hw hw'
  simp only [comp_apply, Prod.map, creaseTime_of_le hw']
  rw [unfoldChart_of_le (q := (w.1, r w.2)) hw.le]
  rfl

end Band

section Far

variable {jA : PA → P} {q : PA} (hjd : IsLocalDiffeomorphAt J J ∞ jA q)
include hc

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ PA] [IsManifold J ∞ P]
  [IsManifold ((𝓡∂ 1).prod J) ∞ A] in
/-- The new collar away from the crease is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_farSide (t : EuclideanHalfSpace 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (cA ∘ Prod.map creaseTime hjd.localInverse) (t, jA q) :=
  IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod J) A
    (isLocalDiffeomorphAt_prodMap_creaseTime hjd.localInverse_isLocalDiffeomorphAt t) (hc _)

/-- The new collar away from the crease reverses orientation. -/
theorem preservesAt_farSide (hoA : (halfLine.prod oPA).Reverses oA cA)
    (hjo : oPA.PreservesAt oP jA q) (t : EuclideanHalfSpace 1) :
    (-(halfLine.prod oP)).PreservesAt oA
      (cA ∘ Prod.map creaseTime hjd.localInverse) (t, jA q) := by
  refine preservesAt_of_zero (isLocalDiffeomorphAt_farSide hc hjd) ?_ t
  have hd : MDifferentiableAt J J hjd.localInverse (jA q) :=
    hjd.localInverse_isLocalDiffeomorphAt.mdifferentiableAt (by simp)
  have hid : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → _) (halfLineMk 0) :=
    mdifferentiableAt_id
  have h1 : (halfLine.prod oP).PreservesAt (halfLine.prod oPA) (Prod.map id hjd.localInverse)
      (halfLineMk 0, jA q) :=
    Orientation.PreservesAt.prodMap (Orientation.preservesAt_id halfLine _)
      (preservesAt_localInverse hjd hjo) hid hd
  have h2 := (Orientation.PreservesAt.comp (hoA _) h1 ((hc _).mdifferentiableAt (by simp))
    (hid.prodMap' hd)).neg_neg
  rw [Orientation.neg_neg] at h2
  refine h2.congr_of_eventuallyEq ?_
  have hp0 : Tendsto (fun w : EuclideanHalfSpace 1 × P => halfLineCoord w.1)
      (𝓝 (halfLineMk 0, jA q)) (𝓝 0) := by
    have h : Continuous fun w : EuclideanHalfSpace 1 × P => halfLineCoord w.1 :=
      continuous_halfLineCoord.comp continuous_fst
    simpa using h.tendsto (halfLineMk 0, jA q)
  filter_upwards [hp0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num))] with w hw
  simp [Prod.map, creaseTime_of_le hw]

end Far

end BordismPresentation.Signature

end

/-
Cutting a bordism along a bicollared level set.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.Boundary
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Manifold.Orientation.Sum
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.ModelChangeEuclidean
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Cutting a bordism along a bicollared level set

Let `W` be a bordism from `M` to `N`, let `g` be a continuous function on `W` and let
`β : ℝ × L → W` be a bicollar of the level set `g = 0`: an injective local diffeomorphism on
`(-δ, δ) × L` with `g (β (s, y)) = s`, which covers `|g| < δ`.  If `g ≤ -δ` near the incoming end
and `δ ≤ g` near the outgoing end, the level set cuts `W` into a lower and an upper part.  This
file makes the upper part `0 ≤ g` into a bordism from `L` to `N` and shows that every lower part
glues with it to `W`.

The upper part is the union of the open subset `0 < g` of `W` and of the collar
`(t, y) ↦ β (κ t, y)` of the new end, where the profile `κ` is the identity near `0` and squeezes
`[0, ∞)` into `[0, δ)`.  Its charts are pushed forward along the map from the disjoint union of
these two pieces (`BordismB.BicollarCut.pieceMap`), its orientation descends from the pieces, and
its out-collar is the out-collar of `W`, reparametrised by the same profile.

## Main definitions

* `BordismB.BicollarCut W L`: the data `g`, `β`, `δ` and the profile `κ`.
* `BordismB.BicollarCut.Carrier`, `BordismB.BicollarCut.bordism`: the upper part of the cut, as a
  manifold with boundary and as a bordism from `L` to `N`.

## Main results

* `BordismB.BicollarCut.contMDiff_incl`, `BordismB.BicollarCut.isLocalDiffeomorphAt_incl`,
  `BordismB.BicollarCut.preservesAt_incl`: the inclusion of the upper part into `W` is smooth, and
  an orientation-preserving local diffeomorphism off the new end.
* `BordismB.BicollarCut.isGluing`: the upper part and any lower part glue back to `W`.
* `BordismB.exists_isGluing_of_bicollar`: the statement without the auxiliary profile.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology

noncomputable section

namespace Manifold

/-- A map which has, at every point, a section which is continuous at the image point and a
right inverse near it, is an open map. -/
theorem isOpenMap_of_local_sections {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B}
    (h : ∀ a, ∃ ρ : B → A, ContinuousAt ρ (f a) ∧ ρ (f a) = a ∧ ∀ᶠ b in 𝓝 (f a), f (ρ b) = b) :
    IsOpenMap f := by
  rw [isOpenMap_iff_nhds_le]
  intro a s hs
  obtain ⟨ρ, hρ, hρa, hfρ⟩ := h a
  have h1 : ρ ⁻¹' (f ⁻¹' s) ∈ 𝓝 (f a) := hρ.preimage_mem_nhds (by rw [hρa]; exact hs)
  filter_upwards [h1, hfρ] with b hb hb'
  rw [← hb']
  exact hb

/-- For `c > 0` there is a smooth function on the line with positive derivative which is the
identity on `(-∞, c / 4]` and takes values less than `c`. -/
theorem exists_contDiff_squeeze {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t, 0 < deriv κ t) ∧ (∀ t, t ≤ c / 4 → κ t = t) ∧
      ∀ t, κ t < c := by
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c - c / 2 * Real.exp (-t))
      (c / 2 * Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h2 := (h1.const_mul (c / 2)).const_sub c
    have h3 : c / 2 * Real.exp (-t) = -(c / 2 * (Real.exp (-t) * -1)) := by ring
    rw [h3]
    exact h2
  obtain ⟨κ, hκ, hd, h0, h1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := c / 4) (b := c / 2) (by linarith) (f₀ := id)
    (f₁ := fun t : ℝ => c - c / 2 * Real.exp (-t)) (U₀ := univ) (U₁ := univ) isOpen_univ
    isOpen_univ (subset_univ _) (subset_univ _) contDiff_id.contDiffOn
    (contDiff_const.sub (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))).contDiffOn
    (fun t _ => by simp) (fun t _ => by rw [(hder t).deriv]; positivity)
    (fun t ht => by
      have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
      have h3 : c / 2 * Real.exp (-t) ≤ c / 2 * 1 :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      simp only [id]
      linarith [ht.2])
  have hmono : StrictMono κ := strictMono_of_deriv_pos hd
  have hlt : ∀ t : ℝ, c - c / 2 * Real.exp (-t) < c := fun t => by
    have : 0 < c / 2 * Real.exp (-t) := by positivity
    linarith
  refine ⟨κ, hκ, hd, fun t ht => h0 t ht, fun t => ?_⟩
  rcases le_or_gt (c / 2) t with ht | ht
  · rw [h1 t ht]
    exact hlt t
  · exact (hmono ht).trans (by rw [h1 _ le_rfl]; exact hlt _)

/-- Where `κ t = t`, the map `(t, x) ↦ (κ t, x)` of `[0, ∞) × X` fixes the point `(t, x)`. -/
theorem prodMap_halfLineMap_of_eq {X : Type*} {κ : ℝ → ℝ} {p : EuclideanHalfSpace 1 × X}
    (h : κ (halfLineCoord p.1) = halfLineCoord p.1) :
    Prod.map (halfLineMap κ) (id : X → X) p = p :=
  Prod.ext (by change halfLineMk (κ (halfLineCoord p.1)) = p.1; rw [h, halfLineMk_coord]) rfl

section Squeeze

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {X : Type} [TopologicalSpace X] [ChartedSpace G X]
  {κ : ℝ → ℝ}

/-- For a smooth function `κ` with positive derivative and `κ 0 = 0`, the map
`(t, x) ↦ (κ t, x)` of `[0, ∞) × X` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos (hκ : ContDiff ℝ ∞ κ)
    (hd : ∀ t, 0 < deriv κ t) (h0 : κ 0 = 0) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (Prod.map (halfLineMap κ) (id : X → X)) := by
  intro q
  have hmono : StrictMono κ := strictMono_of_deriv_pos hd
  exact isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := J) (N := X) isRealCoord_halfLine
    (U := univ) (V := range κ) isOpen_univ
    (MonotoneInterpolation.isOpen_range_of_deriv_pos hκ hd) (φ := κ) (ψ := Function.invFun κ)
    hκ.contDiffOn (MonotoneInterpolation.contDiffOn_invFun hκ hd)
    (fun t _ ht => ⟨mem_range_self t, by
      change 0 ≤ κ t
      rw [← h0]
      exact hmono.monotone ht⟩)
    (fun s hs hs0 => ⟨mem_univ _, by
      by_contra hcon
      have h1 : κ (Function.invFun κ s) < κ 0 := hmono (not_le.1 hcon)
      rw [MonotoneInterpolation.apply_invFun hs, h0] at h1
      exact absurd hs0 (not_le.2 h1)⟩)
    (fun t _ _ => MonotoneInterpolation.invFun_apply hd t)
    (fun s hs _ => MonotoneInterpolation.apply_invFun hs) (p := q) (mem_univ _)

/-- For a smooth function `κ` with positive derivative, the map `(t, x) ↦ (κ t, x)` from
`[0, ∞) × X` to `ℝ × X` is a local diffeomorphism at the points with `t > 0`. -/
theorem isLocalDiffeomorphAt_prod_comp_halfLineCoord (hκ : ContDiff ℝ ∞ κ)
    (hd : ∀ t, 0 < deriv κ t) {q : EuclideanHalfSpace 1 × X} (hq : 0 < halfLineCoord q.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) (𝓘(ℝ).prod J) ∞
      (fun p : EuclideanHalfSpace 1 × X => (κ (halfLineCoord p.1), p.2)) q := by
  exact isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := J) (N := X) isRealCoord_real
    (U := Ioi 0) (V := κ '' Ioi 0) isOpen_Ioi
    (MonotoneInterpolation.isOpenMap_of_deriv_pos hκ hd _ isOpen_Ioi) (φ := κ)
    (ψ := Function.invFun κ) hκ.contDiffOn
    ((MonotoneInterpolation.contDiffOn_invFun hκ hd).mono (image_subset_range _ _))
    (fun t ht _ => ⟨mem_image_of_mem κ ht, mem_univ _⟩)
    (fun s hs _ => by
      obtain ⟨t, ht, rfl⟩ := hs
      rw [MonotoneInterpolation.invFun_apply hd t]
      exact ⟨ht, le_of_lt (show (0 : ℝ) < t from ht)⟩)
    (fun t _ _ => MonotoneInterpolation.invFun_apply hd t)
    (fun s hs _ => MonotoneInterpolation.apply_invFun (image_subset_range _ _ hs)) (p := q) hq

variable [FiniteDimensional ℝ F] [IsManifold J 1 X]

/-- For a smooth function `κ` with positive derivative which is the identity near `0`, the map
`(t, x) ↦ (κ t, x)` of `[0, ∞) × X` preserves the product orientations. -/
theorem Orientation.preserves_prodMap_halfLineMap (o : Orientation J X) (hκ : ContDiff ℝ ∞ κ)
    (hd : ∀ t, 0 < deriv κ t) {a : ℝ} (ha : 0 < a) (hκa : ∀ t, t ≤ a → κ t = t) :
    (BordismB.halfLine.prod o).Preserves (BordismB.halfLine.prod o)
      (Prod.map (halfLineMap κ) (id : X → X)) := by
  intro w
  have h₀ : (BordismB.halfLine.prod o).PreservesAt (BordismB.halfLine.prod o)
      (Prod.map (halfLineMap κ) (id : X → X)) (halfLineMk 0, w.2) := by
    refine (Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : EuclideanHalfSpace 1 × X | halfLineCoord p.1 < a} :=
      isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
    have hmem : ((halfLineMk 0, w.2) : EuclideanHalfSpace 1 × X) ∈
        {p : EuclideanHalfSpace 1 × X | halfLineCoord p.1 < a} := by
      change halfLineCoord (halfLineMk 0) < a
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact ha
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact (prodMap_halfLineMap_of_eq (hκa _ (le_of_lt hp))).symm
  have hg : Continuous fun t : ℝ => ((halfLineMk t, w.2) : EuclideanHalfSpace 1 × X) :=
    Continuous.prodMk continuous_halfLineMk continuous_const
  have hU : IsPreconnected ((fun t : ℝ => ((halfLineMk t, w.2) : EuclideanHalfSpace 1 × X)) ''
      Ici 0) := isPreconnected_Ici.image _ hg.continuousOn
  refine h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU
    (fun y _ => isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos hκ hd
      (hκa 0 ha.le) y) ?_ ?_
  · exact ⟨0, mem_Ici.2 le_rfl, rfl⟩
  · exact ⟨halfLineCoord w.1, halfLineCoord_nonneg w.1, Prod.ext (halfLineMk_coord w.1) rfl⟩

end Squeeze

section Transition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {K : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold K 1 Z]

/-- Transition maps from a common coordinate, with orientations: if `q = ι ∘ G` for a map `G`
into a manifold which is an orientation-preserving local diffeomorphism at `x` and at `y` and
takes the same value at both, then some map defined near `x`, smooth at `x` and preserving
orientation there, sends `x` to `y` and commutes with `q`. -/
theorem exists_preservesAt_transition {X : Type*} {q : M → X} {ι : Z → X} {G : M → Z} {x y : M}
    {n : WithTop ℕ∞} (hn : n ≠ 0) (hx : IsLocalDiffeomorphAt I K n G x)
    (hy : IsLocalDiffeomorphAt I K n G y) (hxy : G x = G y) (hq : ∀ z, q z = ι (G z))
    {o : Orientation I M} {oZ : Orientation K Z} (hox : o.PreservesAt oZ G x)
    (hoy : o.PreservesAt oZ G y) :
    ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ (∀ᶠ z in 𝓝 x, q (φ z) = q z) ∧
      o.PreservesAt o φ x := by
  have h1 : (hy.localInverse ∘ G) x = y := by
    rw [comp_apply, hxy]
    exact hy.localInverse_left_inv hy.localInverse_mem_target
  have hφ : ContMDiffAt I I n (hy.localInverse ∘ G) x :=
    ContMDiffAt.comp x (by rw [hxy]; exact hy.localInverse_contMDiffAt) hx.contMDiffAt
  have h2 : ∀ᶠ z in 𝓝 x, G (hy.localInverse (G z)) = G z := by
    have h3 : ∀ᶠ w in 𝓝 (G x), G (hy.localInverse w) = w := by
      rw [hxy]
      exact hy.localInverse_eventuallyEq_right
    exact hx.contMDiffAt.continuousAt.eventually h3
  refine ⟨hy.localInverse ∘ G, hφ, h1, ?_, ?_⟩
  · filter_upwards [h2] with z hz
    rw [hq, hq, comp_apply, hz]
  · refine Orientation.PreservesAt.of_comp_left (g := G) (o' := o) (o'' := oZ) ?_ ?_ ?_
      (hφ.mdifferentiableAt hn)
    · rw [h1]
      exact hoy
    · exact hox.congr_of_eventuallyEq (h2.mono fun z hz => hz.symm)
    · rw [h1]
      exact hy.contMDiffAt.mdifferentiableAt hn

end Transition

section Cancel

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H₁ : Type*} [TopologicalSpace H₁] {H₂ : Type*} [TopologicalSpace H₂]
  {H₃ : Type*} [TopologicalSpace H₃]
  {I : ModelWithCorners 𝕜 E H₁} {J : ModelWithCorners 𝕜 F H₂} {K : ModelWithCorners 𝕜 F' H₃}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₃ P] {n : WithTop ℕ∞}

/-- Left cancellation: if `g` is a local diffeomorphism at `f x`, the composite `g ∘ f` is a
local diffeomorphism at `x` and `f` is continuous at `x`, then `f` is a local diffeomorphism
at `x`. -/
theorem isLocalDiffeomorphAt_of_comp_of_continuousAt {f : M → N} {g : N → P} {x : M}
    (hg : IsLocalDiffeomorphAt J K n g (f x)) (hgf : IsLocalDiffeomorphAt I K n (g ∘ f) x)
    (hf : ContinuousAt f x) : IsLocalDiffeomorphAt I J n f x := by
  have h1 : IsLocalDiffeomorphAt I J n (hg.localInverse ∘ (g ∘ f)) x :=
    IsLocalDiffeomorphAt.comp _ _ hgf hg.localInverse_isLocalDiffeomorphAt
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
  filter_upwards [hf.eventually hg.localInverse_eventuallyEq_left] with z hz
  exact hz

end Cancel

/-- A point of `[0, ∞) × X` whose first coordinate is `0` is a boundary point. -/
theorem isBoundaryPoint_halfLine_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {X : Type*}
    [TopologicalSpace X] [ChartedSpace G X] {p : EuclideanHalfSpace 1 × X} (hp : p.1.1 0 = 0) :
    ((𝓡∂ 1).prod J).IsBoundaryPoint p := by
  have h1 : (𝓡∂ 1).IsBoundaryPoint p.1 := by
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    simpa [chartAt_self_eq] using hp.symm
  have h2 : p ∈ ((𝓡∂ 1).prod J).boundary (EuclideanHalfSpace 1 × X) := by
    rw [ModelWithCorners.boundary_prod]
    exact Or.inr ⟨h1, mem_univ _⟩
  exact h2

/-- For a strictly increasing function `κ` with `κ 0 = 0`, the map `(t, x) ↦ (κ t, x)` of
`[0, ∞) × X` is injective. -/
theorem injective_prodMap_halfLineMap {X : Type*} {κ : ℝ → ℝ} (hκ : StrictMono κ)
    (h0 : κ 0 = 0) : Injective (Prod.map (halfLineMap κ) (id : X → X)) := by
  intro p q h
  have hnn : ∀ t, 0 ≤ t → 0 ≤ κ t := fun t ht => h0 ▸ hκ.monotone ht
  have h1 : halfLineCoord (halfLineMk (κ (halfLineCoord p.1))) =
      halfLineCoord (halfLineMk (κ (halfLineCoord q.1))) :=
    congrArg (fun r : EuclideanHalfSpace 1 × X => halfLineCoord r.1) h
  rw [halfLineCoord_mk_of_nonneg (hnn _ (halfLineCoord_nonneg p.1)),
    halfLineCoord_mk_of_nonneg (hnn _ (halfLineCoord_nonneg q.1))] at h1
  have h2 := congrArg (fun r : EuclideanHalfSpace 1 × X => r.2) h
  exact Prod.ext (halfLine_ext (hκ.injective h1)) h2

end Manifold

namespace BordismB

variable {m : ℕ} {M N L : ClosedOrientedManifold m}

/-- Data for cutting a bordism `W` from `M` to `N` along a level set with a bicollar: a height
function `g` on `W`, a bicollar `β : ℝ × L → W` of the level set `g = 0`, defined and injective
for `|s| < δ`, on which `g` is the first coordinate, and a profile `κ`, the identity near `0`
and with values less than `δ`, which reparametrises the collars of the upper part. -/
structure BicollarCut (W : BordismB M N) (L : ClosedOrientedManifold m) where
  /-- The bicollar of the level set. -/
  β : ℝ × L.carrier → W.carrier
  /-- The height function. -/
  g : W.carrier → ℝ
  /-- The half width of the bicollar. -/
  δ : ℝ
  /-- The profile of the collars of the upper part. -/
  κ : ℝ → ℝ
  /-- The profile is the identity up to this time. -/
  a : ℝ
  δ_pos : 0 < δ
  continuous_g : Continuous g
  isLocalDiffeomorphAt_β : ∀ p : ℝ × L.carrier, |p.1| < δ →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p
  injOn_β : Set.InjOn β {p | |p.1| < δ}
  preservesAt_β : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ →
    (halfLine.prod L.orientation).PreservesAt W.orientation
      (fun q : EuclideanHalfSpace 1 × L.carrier => β (q.1.1 0, q.2)) p
  g_β : ∀ p : ℝ × L.carrier, |p.1| < δ → g (β p) = p.1
  cover : ∀ x, |g x| < δ → x ∈ β '' {p | |p.1| < δ}
  g_inCollar : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 = 0 → g (W.inCollar p) < 0
  g_outCollar : ∀ p : EuclideanHalfSpace 1 × N.carrier,
    δ ≤ g (W.outCollar (Prod.map (Manifold.halfLineMap κ) id p))
  contDiff_κ : ContDiff ℝ ∞ κ
  deriv_κ_pos : ∀ t, 0 < deriv κ t
  a_pos : 0 < a
  κ_of_le : ∀ t, t ≤ a → κ t = t
  κ_lt : ∀ t, κ t < δ

namespace BicollarCut

open Manifold

variable {W : BordismB M N} (D : BicollarCut W L)

/-- The profile is strictly increasing. -/
theorem strictMono_κ : StrictMono D.κ := strictMono_of_deriv_pos D.deriv_κ_pos

/-- The profile vanishes at `0`. -/
theorem κ_zero : D.κ 0 = 0 := D.κ_of_le 0 D.a_pos.le

/-- The profile is nonnegative on `[0, ∞)`. -/
theorem κ_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ D.κ t := by
  rw [← D.κ_zero]
  exact D.strictMono_κ.monotone ht

/-- The profile is positive exactly at positive times. -/
theorem κ_pos_iff {t : ℝ} : 0 < D.κ t ↔ 0 < t := by
  have h := D.strictMono_κ.lt_iff_lt (a := 0) (b := t)
  rw [D.κ_zero] at h
  exact h

/-- On `[0, ∞)` the profile takes values in the domain of the bicollar. -/
theorem abs_κ_lt {t : ℝ} (ht : 0 ≤ t) : |D.κ t| < D.δ := by
  rw [abs_of_nonneg (D.κ_nonneg ht)]
  exact D.κ_lt t

/-- The underlying space of the upper part of a cut: the points of `W` with `0 ≤ g`. -/
def Carrier : Type := {x : W.carrier // 0 ≤ D.g x}

instance : TopologicalSpace D.Carrier := instTopologicalSpaceSubtype

instance : T2Space D.Carrier := inferInstanceAs (T2Space {x : W.carrier // 0 ≤ D.g x})

instance : CompactSpace D.Carrier :=
  isCompact_iff_compactSpace.1 (isClosed_le continuous_const D.continuous_g).isCompact

/-- The inclusion of the upper part of a cut into the bordism. -/
def incl (x : D.Carrier) : W.carrier := Subtype.val x

/-- The point of the upper part of a cut given by a point of the bordism with `0 ≤ g`. -/
def point (w : W.carrier) (h : 0 ≤ D.g w) : D.Carrier := ⟨w, h⟩

/-- The inclusion of the upper part sends a point to itself. -/
theorem incl_point (w : W.carrier) (h : 0 ≤ D.g w) : D.incl (D.point w h) = w := rfl

/-- The height function is nonnegative on the upper part. -/
theorem g_incl_nonneg (x : D.Carrier) : 0 ≤ D.g (D.incl x) := Subtype.property x

/-- The inclusion of the upper part is injective. -/
theorem injective_incl : Injective D.incl := Subtype.val_injective

/-- The inclusion of the upper part is continuous. -/
theorem continuous_incl : Continuous D.incl := continuous_subtype_val

/-- The inclusion of the upper part is a topological embedding. -/
theorem isEmbedding_incl : IsEmbedding D.incl := IsEmbedding.subtypeVal

/-- The image of the upper part is the set where the height function is nonnegative. -/
theorem range_incl : range D.incl = {x | 0 ≤ D.g x} := Subtype.range_coe

/-- A map into the upper part is continuous when its composite with the inclusion is. -/
theorem continuous_of_incl {A : Type*} [TopologicalSpace A] {f : A → D.Carrier}
    (h : Continuous fun a => D.incl (f a)) : Continuous f :=
  D.isEmbedding_incl.continuous_iff.2 h

/-- The bicollar, restricted to `[0, ∞) × L` and reparametrised by the profile:
`(t, y) ↦ β (κ t, y)`. -/
def halfCollar (p : EuclideanHalfSpace 1 × L.carrier) : W.carrier :=
  D.β (D.κ (halfLineCoord p.1), p.2)

/-- The height of a point of the reparametrised collar. -/
theorem g_halfCollar (p : EuclideanHalfSpace 1 × L.carrier) :
    D.g (D.halfCollar p) = D.κ (halfLineCoord p.1) :=
  D.g_β _ (D.abs_κ_lt (halfLineCoord_nonneg p.1))

/-- The reparametrised collar is injective. -/
theorem injective_halfCollar : Injective D.halfCollar := by
  intro p q h
  have h1 := D.injOn_β (D.abs_κ_lt (halfLineCoord_nonneg p.1))
    (D.abs_κ_lt (halfLineCoord_nonneg q.1)) h
  exact Prod.ext (halfLine_ext (D.strictMono_κ.injective (Prod.mk.inj h1).1)) (Prod.mk.inj h1).2

/-- Near the boundary the reparametrised collar is the bicollar. -/
theorem halfCollar_of_le {p : EuclideanHalfSpace 1 × L.carrier} (h : halfLineCoord p.1 ≤ D.a) :
    D.halfCollar p = D.β (p.1.1 0, p.2) := by
  rw [halfCollar, D.κ_of_le _ h]
  rfl

/-- The reparametrised collar is the bicollar after the squeeze of `[0, ∞) × L`. -/
theorem halfCollar_eq_comp : D.halfCollar =
    (fun q : EuclideanHalfSpace 1 × L.carrier => D.β (q.1.1 0, q.2)) ∘
      Prod.map (halfLineMap D.κ) id := by
  funext p
  change _ = D.β (halfLineCoord (halfLineMk (D.κ (halfLineCoord p.1))), p.2)
  rw [halfLineCoord_mk_of_nonneg (D.κ_nonneg (halfLineCoord_nonneg p.1))]
  rfl

/-- The bicollar is smooth on `[0, δ) × L`. -/
theorem contMDiffAt_β_halfLine {p : EuclideanHalfSpace 1 × L.carrier}
    (hp : halfLineCoord p.1 < D.δ) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (fun q : EuclideanHalfSpace 1 × L.carrier => D.β (q.1.1 0, q.2)) p := by
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (fun q : EuclideanHalfSpace 1 × L.carrier => (halfLineCoord q.1, q.2)) :=
    (contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 : |halfLineCoord p.1| < D.δ := by
    rw [abs_of_nonneg (halfLineCoord_nonneg p.1)]
    exact hp
  exact (D.isLocalDiffeomorphAt_β (halfLineCoord p.1, p.2) h2).contMDiffAt.comp p (h1 p)

/-- The reparametrised collar is smooth. -/
theorem contMDiff_halfCollar :
    ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ D.halfCollar := by
  intro p
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (fun q : EuclideanHalfSpace 1 × L.carrier => (D.κ (halfLineCoord q.1), q.2)) :=
    (D.contDiff_κ.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)).prodMk
      contMDiff_snd
  exact (D.isLocalDiffeomorphAt_β (D.κ (halfLineCoord p.1), p.2)
    (D.abs_κ_lt (halfLineCoord_nonneg p.1))).contMDiffAt.comp p (h1 p)

/-- Away from the boundary the reparametrised collar is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_halfCollar {p : EuclideanHalfSpace 1 × L.carrier}
    (hp : 0 < halfLineCoord p.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ D.halfCollar p :=
  IsLocalDiffeomorphAt.comp _ _
    (isLocalDiffeomorphAt_prod_comp_halfLineCoord D.contDiff_κ D.deriv_κ_pos hp)
    (D.isLocalDiffeomorphAt_β (D.κ (halfLineCoord p.1), p.2)
      (D.abs_κ_lt (halfLineCoord_nonneg p.1)))

/-- The reparametrised collar preserves orientation. -/
theorem preserves_halfCollar :
    (halfLine.prod L.orientation).Preserves W.orientation D.halfCollar := by
  intro p
  rw [D.halfCollar_eq_comp]
  have hσ : halfLineCoord (Prod.map (halfLineMap D.κ) (id : L.carrier → L.carrier) p).1 < D.δ := by
    change halfLineCoord (halfLineMk (D.κ (halfLineCoord p.1))) < D.δ
    rw [halfLineCoord_mk_of_nonneg (D.κ_nonneg (halfLineCoord_nonneg p.1))]
    exact D.κ_lt _
  exact Orientation.PreservesAt.comp (D.preservesAt_β _ hσ)
    (Orientation.preserves_prodMap_halfLineMap L.orientation D.contDiff_κ D.deriv_κ_pos
      D.a_pos D.κ_of_le p)
    ((D.contMDiffAt_β_halfLine hσ).mdifferentiableAt (by simp))
    (((isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos D.contDiff_κ D.deriv_κ_pos
      D.κ_zero).contMDiff p).mdifferentiableAt (by simp))

/-- The open part of the bordism where the height function is positive. -/
def upper : TopologicalSpace.Opens W.carrier :=
  ⟨{x | 0 < D.g x}, isOpen_lt continuous_const D.continuous_g⟩

/-- The product `[0, ∞) × L`, charted over the half space of dimension `m + 1`. -/
abbrev Collar (L : ClosedOrientedManifold m) : Type :=
  ProdOverHalfSpace m (EuclideanHalfSpace 1 × L.carrier)

/-- The identity of `[0, ∞) × L`, as a diffeomorphism onto the same space charted over the half
space. -/
def collarDiffeo (L : ClosedOrientedManifold m) :
    (EuclideanHalfSpace 1 × L.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ Collar L :=
  ProdOverHalfSpace.diffeomorph m (EuclideanHalfSpace 1 × L.carrier) ∞

/-- The inclusion of the open part `0 < g` into the upper part of a cut. -/
def upperMap (u : D.upper) : D.Carrier := D.point u.1 (le_of_lt u.2)

/-- The inclusion of the open part `0 < g`, followed by the inclusion into the bordism. -/
theorem incl_upperMap (u : D.upper) : D.incl (D.upperMap u) = u.1 := rfl

/-- The collar of the new end of the upper part of a cut, on the space charted over the half
space. -/
def collarMap (c : Collar L) : D.Carrier :=
  D.point (D.halfCollar ((collarDiffeo L).symm c)) (by
    rw [D.g_halfCollar]
    exact D.κ_nonneg (halfLineCoord_nonneg _))

/-- The collar of the new end, followed by the inclusion into the bordism. -/
theorem incl_collarMap (c : Collar L) :
    D.incl (D.collarMap c) = D.halfCollar ((collarDiffeo L).symm c) := rfl

/-- The inclusion of the open part `0 < g` is injective. -/
theorem injective_upperMap : Injective D.upperMap := fun _ _ h =>
  Subtype.ext (congrArg D.incl h)

/-- The collar of the new end is injective. -/
theorem injective_collarMap : Injective D.collarMap := fun _ _ h =>
  (collarDiffeo L).symm.injective (D.injective_halfCollar (congrArg D.incl h))

/-- The inclusion of the open part `0 < g` is continuous. -/
theorem continuous_upperMap : Continuous D.upperMap :=
  D.continuous_of_incl continuous_subtype_val

/-- The collar of the new end is continuous. -/
theorem continuous_collarMap : Continuous D.collarMap :=
  D.continuous_of_incl
    (D.contMDiff_halfCollar.continuous.comp (collarDiffeo L).symm.continuous)

/-- The inclusion of the open part `0 < g` into the upper part is an open embedding. -/
theorem isOpenEmbedding_upperMap : IsOpenEmbedding D.upperMap := by
  have h1 : IsOpenEmbedding (D.incl ∘ D.upperMap) := D.upper.isOpen.isOpenEmbedding_subtypeVal
  refine (isOpenEmbedding_iff _).2
    ⟨IsEmbedding.of_comp D.continuous_upperMap D.continuous_incl h1.isEmbedding, ?_⟩
  have hr : range D.upperMap = {x | 0 < D.g (D.incl x)} := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact u.2
    · intro hx
      exact ⟨⟨D.incl x, hx⟩, D.injective_incl rfl⟩
  rw [hr]
  exact isOpen_lt continuous_const (D.continuous_g.comp D.continuous_incl)

/-- The collar of the new end is an open map. -/
theorem isOpenMap_collarMap : IsOpenMap D.collarMap := by
  refine isOpenMap_of_local_sections fun c₀ => ?_
  set p₀ : EuclideanHalfSpace 1 × L.carrier := (collarDiffeo L).symm c₀ with hp₀
  have hq₀ : |D.κ (halfLineCoord p₀.1)| < D.δ := D.abs_κ_lt (halfLineCoord_nonneg p₀.1)
  have hβ := D.isLocalDiffeomorphAt_β (D.κ (halfLineCoord p₀.1), p₀.2) hq₀
  have hΛ₀ : hβ.localInverse (D.incl (D.collarMap c₀)) = (D.κ (halfLineCoord p₀.1), p₀.2) :=
    hβ.localInverse_left_inv hβ.localInverse_mem_target
  have hg₀ : D.g (D.incl (D.collarMap c₀)) = D.κ (halfLineCoord p₀.1) := D.g_halfCollar p₀
  have hΛc : ContinuousAt (fun x : D.Carrier => hβ.localInverse (D.incl x)) (D.collarMap c₀) :=
    ContinuousAt.comp (g := hβ.localInverse) hβ.localInverse_contMDiffAt.continuousAt
      D.continuous_incl.continuousAt
  have hgc : Continuous fun x : D.Carrier => D.g (D.incl x) :=
    D.continuous_g.comp D.continuous_incl
  refine ⟨fun x => collarDiffeo L (halfLineMk (Function.invFun D.κ (D.g (D.incl x))),
    (hβ.localInverse (D.incl x)).2), ?_, ?_, ?_⟩
  · have h1 : ContinuousAt (fun x : D.Carrier => Function.invFun D.κ (D.g (D.incl x)))
        (D.collarMap c₀) := by
      refine ContinuousAt.comp (g := Function.invFun D.κ) ?_ hgc.continuousAt
      rw [hg₀]
      exact (MonotoneInterpolation.contDiffAt_invFun D.contDiff_κ D.deriv_κ_pos
        (mem_range_self _)).continuousAt
    exact (collarDiffeo L).continuous.continuousAt.comp
      ((continuous_halfLineMk.continuousAt.comp h1).prodMk
        (continuous_snd.continuousAt.comp hΛc))
  · change collarDiffeo L (halfLineMk (Function.invFun D.κ (D.g (D.incl (D.collarMap c₀)))),
      (hβ.localInverse (D.incl (D.collarMap c₀))).2) = c₀
    rw [hg₀, hΛ₀, MonotoneInterpolation.invFun_apply D.deriv_κ_pos, halfLineMk_coord]
    exact (collarDiffeo L).apply_symm_apply c₀
  · have e0 : ∀ᶠ y in 𝓝 (D.incl (D.collarMap c₀)), D.β (hβ.localInverse y) = y :=
      hβ.localInverse_eventuallyEq_right
    have e1 : ∀ᶠ x in 𝓝 (D.collarMap c₀), D.β (hβ.localInverse (D.incl x)) = D.incl x :=
      D.continuous_incl.continuousAt.eventually e0
    have e2 : ∀ᶠ x in 𝓝 (D.collarMap c₀), |(hβ.localInverse (D.incl x)).1| < D.δ := by
      have hopen : IsOpen {q : ℝ × L.carrier | |q.1| < D.δ} :=
        isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
      have hmem : hβ.localInverse (D.incl (D.collarMap c₀)) ∈
          {q : ℝ × L.carrier | |q.1| < D.δ} := by
        rw [hΛ₀]
        exact hq₀
      exact hΛc.eventually (hopen.mem_nhds hmem)
    have e3 : ∀ᶠ x in 𝓝 (D.collarMap c₀), D.g (D.incl x) ∈ range D.κ := by
      have hmem : D.g (D.incl (D.collarMap c₀)) ∈ range D.κ := by
        rw [hg₀]
        exact mem_range_self _
      exact hgc.continuousAt.eventually
        ((MonotoneInterpolation.isOpen_range_of_deriv_pos D.contDiff_κ
          D.deriv_κ_pos).mem_nhds hmem)
    filter_upwards [e1, e2, e3] with x hx1 hx2 hx3
    have hs : D.g (D.incl x) = (hβ.localInverse (D.incl x)).1 := by
      rw [← D.g_β _ hx2, hx1]
    have hκ : D.κ (Function.invFun D.κ (D.g (D.incl x))) = D.g (D.incl x) :=
      MonotoneInterpolation.apply_invFun hx3
    have ht : 0 ≤ Function.invFun D.κ (D.g (D.incl x)) := by
      by_contra hcon
      have h1 := D.strictMono_κ (not_le.1 hcon)
      rw [hκ, D.κ_zero] at h1
      exact absurd (D.g_incl_nonneg x) (not_le.2 h1)
    apply D.injective_incl
    rw [incl_collarMap, Diffeomorph.symm_apply_apply]
    change D.β (D.κ (halfLineCoord (halfLineMk (Function.invFun D.κ (D.g (D.incl x))))),
      (hβ.localInverse (D.incl x)).2) = D.incl x
    rw [halfLineCoord_mk_of_nonneg ht, hκ, hs]
    exact hx1

/-- The collar of the new end is an open embedding into the upper part. -/
theorem isOpenEmbedding_collarMap : IsOpenEmbedding D.collarMap :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap D.continuous_collarMap
    D.injective_collarMap D.isOpenMap_collarMap

/-- The map from the disjoint union of the open part `0 < g` and of the collar of the new end
onto the upper part of a cut. -/
def pieceMap : D.upper ⊕ Collar L → D.Carrier :=
  Sum.elim D.upperMap D.collarMap

/-- A point of the upper part at height `0` is a boundary point of the collar of the new end. -/
theorem exists_collarMap_eq {x : D.Carrier} (hx : D.g (D.incl x) = 0) :
    ∃ y : L.carrier, D.collarMap (collarDiffeo L (halfLineMk 0, y)) = x := by
  have h1 : |D.g (D.incl x)| < D.δ := by
    rw [hx, abs_zero]
    exact D.δ_pos
  obtain ⟨q, hq, hqx⟩ := D.cover _ h1
  have h2 : q.1 = 0 := by
    rw [← D.g_β q hq, hqx, hx]
  refine ⟨q.2, D.injective_incl ?_⟩
  rw [incl_collarMap, Diffeomorph.symm_apply_apply, ← hqx]
  change D.β (D.κ (halfLineCoord (halfLineMk 0)), q.2) = D.β q
  rw [halfLineCoord_mk_of_nonneg le_rfl, D.κ_zero, ← h2]

/-- The pieces cover the upper part of a cut. -/
theorem surjective_pieceMap : Surjective D.pieceMap := by
  intro x
  rcases (D.g_incl_nonneg x).lt_or_eq with hx | hx
  · exact ⟨Sum.inl ⟨D.incl x, hx⟩, D.injective_incl rfl⟩
  · obtain ⟨y, hy⟩ := D.exists_collarMap_eq hx.symm
    exact ⟨Sum.inr _, hy⟩

/-- The map from the pieces onto the upper part of a cut is a local homeomorphism. -/
theorem isLocalHomeomorph_pieceMap : IsLocalHomeomorph D.pieceMap :=
  isLocalHomeomorph_sumElim D.isOpenEmbedding_upperMap.isLocalHomeomorph
    D.isOpenEmbedding_collarMap.isLocalHomeomorph

/-- The map from the pieces onto the upper part, followed by the inclusion into the bordism,
is smooth. -/
theorem contMDiff_incl_pieceMap :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (D.incl ∘ D.pieceMap) := by
  have h : D.incl ∘ D.pieceMap = Sum.elim (Subtype.val : D.upper → W.carrier)
      (D.halfCollar ∘ (collarDiffeo L).symm) := by
    funext z
    cases z <;> rfl
  rw [h]
  exact ContMDiff.sumElim contMDiff_subtype_val
    (D.contMDiff_halfCollar.comp (collarDiffeo L).symm.contMDiff)

/-- On the open part `0 < g`, the map from the pieces into the bordism is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_incl_pieceMap_inl (u : D.upper) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (D.incl ∘ D.pieceMap) (Sum.inl u) :=
  (isLocalDiffeomorphAt_comp_inl_iff (f := D.incl ∘ D.pieceMap) (x := u)).1
    (isLocalDiffeomorph_subtype_val D.upper u)

/-- Off the boundary of the collar of the new end, the map from the pieces into the bordism is
a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_incl_pieceMap_inr {c : Collar L}
    (hc : 0 < halfLineCoord ((collarDiffeo L).symm c).1) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (D.incl ∘ D.pieceMap) (Sum.inr c) :=
  (isLocalDiffeomorphAt_comp_inr_iff (f := D.incl ∘ D.pieceMap) (x := c)).1
    (IsLocalDiffeomorphAt.comp _ _ ((collarDiffeo L).symm.isLocalDiffeomorph c)
      (D.isLocalDiffeomorphAt_halfCollar hc))

/-- At two distinct points of the pieces with the same image, the map from the pieces into the
bordism is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_incl_pieceMap_of_ne {x y : D.upper ⊕ Collar L}
    (h : D.pieceMap x = D.pieceMap y) (hne : x ≠ y) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (D.incl ∘ D.pieceMap) x := by
  rcases x with u | c
  · exact D.isLocalDiffeomorphAt_incl_pieceMap_inl u
  · rcases y with u | c'
    · refine D.isLocalDiffeomorphAt_incl_pieceMap_inr ?_
      have h1 : D.g (D.incl (D.pieceMap (Sum.inr c))) =
          D.κ (halfLineCoord ((collarDiffeo L).symm c).1) := D.g_halfCollar _
      rw [h] at h1
      have h2 : 0 < D.g (D.incl (D.pieceMap (Sum.inl u))) := u.2
      rw [h1] at h2
      exact D.κ_pos_iff.1 h2
    · exact absurd (congrArg Sum.inr (D.injective_collarMap h)) hne

/-- The orientation of the pieces: the orientation of the bordism on the open part `0 < g`, and
the product orientation on the collar of the new end. -/
def pieceOrientation : Orientation (𝓡∂ (m + 1)) (D.upper ⊕ Collar L) :=
  (W.orientation.restrictOpens D.upper).sum
    (ProdOverHalfSpace.orientation m (halfLine.prod L.orientation))

/-- The map from the pieces into the bordism preserves orientation. -/
theorem preserves_incl_pieceMap :
    D.pieceOrientation.Preserves W.orientation (D.incl ∘ D.pieceMap) := by
  refine (Orientation.preserves_sum_iff _ _ _ _).2 ⟨?_, ?_⟩
  · exact W.orientation.restrictOpens_preserves D.upper
  · intro c
    have h1 : (ProdOverHalfSpace.orientation m (halfLine.prod L.orientation)).PreservesAt
        (halfLine.prod L.orientation) (collarDiffeo L).symm c :=
      ModelChange.preserves_equiv_symm _ _ _ c
    exact Orientation.PreservesAt.comp (g := D.halfCollar) (f := (collarDiffeo L).symm)
      (D.preserves_halfCollar _) h1 ((D.contMDiff_halfCollar _).mdifferentiableAt (by simp))
      (((collarDiffeo L).symm.contMDiff c).mdifferentiableAt (by simp))

/-- The identifications made by the map from the pieces onto the upper part are smooth and
preserve orientation. -/
theorem exists_transition_pieceMap {x y : D.upper ⊕ Collar L} (h : D.pieceMap x = D.pieceMap y) :
    ∃ φ : D.upper ⊕ Collar L → D.upper ⊕ Collar L,
      ContMDiffAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ φ x ∧ φ x = y ∧
        (∀ᶠ z in 𝓝 x, D.pieceMap (φ z) = D.pieceMap z) ∧
          D.pieceOrientation.PreservesAt D.pieceOrientation φ x := by
  classical
  by_cases hne : x = y
  · subst hne
    exact ⟨id, contMDiffAt_id, rfl, Eventually.of_forall fun _ => rfl,
      Orientation.preservesAt_id _ _⟩
  · let ι : W.carrier → D.Carrier := fun w =>
      if hw : 0 ≤ D.g w then D.point w hw else D.pieceMap x
    have hι : ∀ z, D.pieceMap z = ι ((D.incl ∘ D.pieceMap) z) := fun z => by
      simp only [ι, comp_apply, dif_pos (D.g_incl_nonneg _)]
      rfl
    exact exists_preservesAt_transition (by simp)
      (D.isLocalDiffeomorphAt_incl_pieceMap_of_ne h hne)
      (D.isLocalDiffeomorphAt_incl_pieceMap_of_ne h.symm (Ne.symm hne))
      (congrArg D.incl h) hι (D.preserves_incl_pieceMap x) (D.preserves_incl_pieceMap y)

/-- The identifications made by the map from the pieces onto the upper part are smooth. -/
theorem hasContMDiffTransitions_pieceMap :
    HasContMDiffTransitions (𝓡∂ (m + 1)) ∞ D.pieceMap := fun _ _ h => by
  obtain ⟨φ, h1, h2, h3, -⟩ := D.exists_transition_pieceMap h
  exact ⟨φ, h1, h2, h3⟩

/-- The charts of the upper part of a cut: those of the open part `0 < g` of the bordism and
those of the collar of the new end. -/
instance : ChartedSpace (EuclideanHalfSpace (m + 1)) D.Carrier :=
  D.isLocalHomeomorph_pieceMap.chartedSpace D.surjective_pieceMap

instance : IsManifold (𝓡∂ (m + 1)) ∞ D.Carrier :=
  isManifold_chartedSpace _ _ D.hasContMDiffTransitions_pieceMap

/-- The map from the pieces onto the upper part of a cut is a local diffeomorphism. -/
theorem isLocalDiffeomorph_pieceMap :
    IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ D.pieceMap :=
  isLocalDiffeomorph_chartedSpace _ _ D.hasContMDiffTransitions_pieceMap

/-- The orientation of the upper part of a cut: the one which restricts to the orientation of
the bordism on the open part `0 < g` and to the product orientation on the collar of the new
end. -/
def orientation : Orientation (𝓡∂ (m + 1)) D.Carrier :=
  (Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
    D.pieceOrientation D.isLocalDiffeomorph_pieceMap D.surjective_pieceMap fun x y h => by
      obtain ⟨φ, h1, h2, h3, h4⟩ := D.exists_transition_pieceMap h
      exact ⟨φ, h2, h3, h1.mdifferentiableAt (by simp), h4⟩).exists.choose

/-- The map from the pieces onto the upper part of a cut preserves orientation. -/
theorem preserves_pieceMap : D.pieceOrientation.Preserves D.orientation D.pieceMap :=
  (Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
    D.pieceOrientation D.isLocalDiffeomorph_pieceMap D.surjective_pieceMap fun x y h => by
      obtain ⟨φ, h1, h2, h3, h4⟩ := D.exists_transition_pieceMap h
      exact ⟨φ, h2, h3, h1.mdifferentiableAt (by simp), h4⟩).exists.choose_spec

/-- The inclusion of the upper part of a cut into the bordism is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ D.incl :=
  (D.isLocalDiffeomorph_pieceMap.contMDiff_comp_iff D.surjective_pieceMap).1
    D.contMDiff_incl_pieceMap

/-- Where the height function is positive, the inclusion of the upper part of a cut into the
bordism is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_incl {x : D.Carrier} (hx : 0 < D.g (D.incl x)) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ D.incl x :=
  isLocalDiffeomorphAt_of_comp_right (j := D.pieceMap) (ψ := D.incl)
    (w := Sum.inl ⟨D.incl x, hx⟩) (D.isLocalDiffeomorph_pieceMap _)
    (D.isLocalDiffeomorphAt_incl_pieceMap_inl _)

/-- Where the height function is positive, the inclusion of the upper part of a cut into the
bordism preserves orientation. -/
theorem preservesAt_incl {x : D.Carrier} (hx : 0 < D.g (D.incl x)) :
    D.orientation.PreservesAt W.orientation D.incl x :=
  Orientation.PreservesAt.of_comp_right (j := D.pieceMap) (ψ := D.incl)
    (w := Sum.inl ⟨D.incl x, hx⟩) (D.preserves_pieceMap _) (D.preserves_incl_pieceMap _)
    ((D.contMDiff_incl _).mdifferentiableAt (by simp))
    ((D.isLocalDiffeomorph_pieceMap.contMDiff _).mdifferentiableAt (by simp))

/-- The collar of the new end of the upper part of a cut: `(t, y) ↦ β (κ t, y)`. -/
def inCollar (p : EuclideanHalfSpace 1 × L.carrier) : D.Carrier :=
  D.collarMap (collarDiffeo L p)

/-- The collar of the new end, seen in the bordism. -/
theorem incl_inCollar (p : EuclideanHalfSpace 1 × L.carrier) :
    D.incl (D.inCollar p) = D.halfCollar p := by
  rw [inCollar, incl_collarMap, Diffeomorph.symm_apply_apply]

/-- The collar of the new end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ D.inCollar := fun p =>
  IsLocalDiffeomorphAt.comp _ _ ((collarDiffeo L).isLocalDiffeomorph p)
    ((isLocalDiffeomorphAt_comp_inr_iff (f := D.pieceMap) (x := collarDiffeo L p)).2
      (D.isLocalDiffeomorph_pieceMap _))

/-- The collar of the new end is injective. -/
theorem injective_inCollar : Injective D.inCollar :=
  D.injective_collarMap.comp (collarDiffeo L).injective

/-- The collar of the new end preserves orientation. -/
theorem preserves_inCollar : (halfLine.prod L.orientation).Preserves D.orientation D.inCollar := by
  intro p
  have h1 : (halfLine.prod L.orientation).PreservesAt
      (ProdOverHalfSpace.orientation m (halfLine.prod L.orientation)) (collarDiffeo L) p :=
    ModelChange.preserves_equiv _ _ _ p
  have h2 : (ProdOverHalfSpace.orientation m (halfLine.prod L.orientation)).PreservesAt
      D.orientation D.collarMap (collarDiffeo L p) :=
    ((Orientation.preserves_sum_iff _ _ _ _).1 D.preserves_pieceMap).2 (collarDiffeo L p)
  have h3 : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ D.collarMap (collarDiffeo L p) :=
    (isLocalDiffeomorphAt_comp_inr_iff (f := D.pieceMap) (x := collarDiffeo L p)).2
      (D.isLocalDiffeomorph_pieceMap _)
  exact Orientation.PreservesAt.comp (g := D.collarMap) (f := collarDiffeo L) h2 h1
    (h3.mdifferentiableAt (by simp))
    (((collarDiffeo L).contMDiff p).mdifferentiableAt (by simp))

/-- The collar of the old outgoing end of the upper part of a cut: the out-collar of the
bordism, reparametrised by the profile. -/
def outCollar (p : EuclideanHalfSpace 1 × N.carrier) : D.Carrier :=
  D.point (W.outCollar (Prod.map (halfLineMap D.κ) id p)) (D.δ_pos.le.trans (D.g_outCollar p))

/-- The collar of the old outgoing end, seen in the bordism. -/
theorem incl_outCollar (p : EuclideanHalfSpace 1 × N.carrier) :
    D.incl (D.outCollar p) = W.outCollar (Prod.map (halfLineMap D.κ) id p) := rfl

/-- Near the boundary, the collar of the old outgoing end is the out-collar of the bordism. -/
theorem incl_outCollar_of_le {p : EuclideanHalfSpace 1 × N.carrier}
    (h : halfLineCoord p.1 ≤ D.a) : D.incl (D.outCollar p) = W.outCollar p := by
  rw [incl_outCollar, prodMap_halfLineMap_of_eq (D.κ_of_le _ h)]

/-- The height function is positive on the collar of the old outgoing end. -/
theorem g_outCollar_pos (p : EuclideanHalfSpace 1 × N.carrier) :
    0 < D.g (D.incl (D.outCollar p)) := D.δ_pos.trans_le (D.g_outCollar p)

/-- The squeeze of `[0, ∞) × N` by the profile is a local diffeomorphism. -/
theorem isLocalDiffeomorph_squeeze :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (Prod.map (halfLineMap D.κ) (id : N.carrier → N.carrier)) :=
  isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos D.contDiff_κ D.deriv_κ_pos D.κ_zero

/-- The collar of the old outgoing end is continuous. -/
theorem continuous_outCollar : Continuous D.outCollar :=
  D.continuous_of_incl
    (W.continuous_outCollar.comp D.isLocalDiffeomorph_squeeze.contMDiff.continuous)

/-- The collar of the old outgoing end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_outCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ D.outCollar := fun p =>
  isLocalDiffeomorphAt_of_comp_of_continuousAt (g := D.incl)
    (D.isLocalDiffeomorphAt_incl (D.g_outCollar_pos p))
    (IsLocalDiffeomorphAt.comp _ _ (D.isLocalDiffeomorph_squeeze p)
      (W.isLocalDiffeomorph_outCollar _)) D.continuous_outCollar.continuousAt

/-- The collar of the old outgoing end is injective. -/
theorem injective_outCollar : Injective D.outCollar := fun _ _ h =>
  injective_prodMap_halfLineMap D.strictMono_κ D.κ_zero
    (W.injective_outCollar (congrArg D.incl h))

/-- The collar of the old outgoing end reverses orientation. -/
theorem reverses_outCollar :
    (halfLine.prod N.orientation).Reverses D.orientation D.outCollar := by
  intro p
  have h1 : (halfLine.prod N.orientation).PreservesAt (-W.orientation)
      (W.outCollar ∘ Prod.map (halfLineMap D.κ) (id : N.carrier → N.carrier)) p :=
    Orientation.PreservesAt.comp (W.reverses_outCollar _)
      (Orientation.preserves_prodMap_halfLineMap N.orientation D.contDiff_κ D.deriv_κ_pos
        D.a_pos D.κ_of_le p)
      ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
      ((D.isLocalDiffeomorph_squeeze p).mdifferentiableAt (by simp))
  exact Orientation.PreservesAt.of_comp_left (g := D.incl) (o' := -D.orientation)
    (o'' := -W.orientation) (D.preservesAt_incl (D.g_outCollar_pos p)).neg h1
    ((D.contMDiff_incl _).mdifferentiableAt (by simp))
    ((D.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp))

/-- The two collars of the upper part of a cut have disjoint images. -/
theorem disjoint_range : Disjoint (range D.inCollar) (range D.outCollar) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 : D.g (D.incl (D.inCollar p)) < D.δ := by
    rw [incl_inCollar, g_halfCollar]
    exact D.κ_lt _
  rw [← hq] at h1
  exact absurd (D.g_outCollar q) (not_le.2 h1)

/-- A point of the upper part at height `0` is a boundary point of the collar of the new
end. -/
theorem exists_inCollar_eq {x : D.Carrier} (hx : D.g (D.incl x) = 0) :
    ∃ y : L.carrier, D.inCollar (halfLineMk 0, y) = x :=
  D.exists_collarMap_eq hx

/-- The height of a boundary point of the collar of the new end is `0`. -/
theorem g_inCollar_zero {p : EuclideanHalfSpace 1 × L.carrier} (hp : p.1.1 0 = 0) :
    D.g (D.incl (D.inCollar p)) = 0 := by
  rw [incl_inCollar, g_halfCollar]
  change D.κ (p.1.1 0) = 0
  rw [hp, D.κ_zero]

/-- The boundary of the upper part of a cut consists of the new end and of the old outgoing
end. -/
theorem boundary_eq : (𝓡∂ (m + 1)).boundary D.Carrier =
    D.inCollar '' {p | p.1.1 0 = 0} ∪ D.outCollar '' {p | p.1.1 0 = 0} := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  ext x
  rcases (D.g_incl_nonneg x).lt_or_eq with hx | hx
  · have hiff := (D.isLocalDiffeomorphAt_incl hx).isBoundaryPoint_iff hn
    change (𝓡∂ (m + 1)).IsBoundaryPoint x ↔ _
    rw [hiff]
    change D.incl x ∈ (𝓡∂ (m + 1)).boundary W.carrier ↔ _
    rw [W.boundary_eq]
    constructor
    · rintro (⟨p, hp, hpx⟩ | ⟨p, hp, hpx⟩)
      · have h1 := D.g_inCollar p hp
        rw [hpx] at h1
        exact absurd hx (not_lt.2 h1.le)
      · refine Or.inr ⟨p, hp, D.injective_incl ?_⟩
        rw [D.incl_outCollar_of_le (by change p.1.1 0 ≤ D.a; rw [hp]; exact D.a_pos.le), hpx]
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · rw [D.g_inCollar_zero hp] at hx
        exact absurd hx (lt_irrefl _)
      · refine Or.inr ⟨p, hp, ?_⟩
        rw [D.incl_outCollar_of_le (by change p.1.1 0 ≤ D.a; rw [hp]; exact D.a_pos.le)]
  · obtain ⟨y, rfl⟩ := D.exists_inCollar_eq hx.symm
    have h0 : ((halfLineMk 0, y) : EuclideanHalfSpace 1 × L.carrier).1.1 0 = 0 :=
      halfLineCoord_mk_of_nonneg le_rfl
    have hiff := (D.isLocalDiffeomorph_inCollar (halfLineMk 0, y)).isBoundaryPoint_iff hn
    constructor
    · intro _
      exact Or.inl ⟨_, h0, rfl⟩
    · intro _
      exact hiff.1 (isBoundaryPoint_halfLine_prod h0)

/-- The upper part of a cut, as a bordism from the new end `L` to the old outgoing end `N`. -/
def bordism : BordismB L N where
  carrier := D.Carrier
  orientation := D.orientation
  inCollar := D.inCollar
  outCollar := D.outCollar
  isLocalDiffeomorph_inCollar := D.isLocalDiffeomorph_inCollar
  injective_inCollar := D.injective_inCollar
  preserves_inCollar := D.preserves_inCollar
  isLocalDiffeomorph_outCollar := D.isLocalDiffeomorph_outCollar
  injective_outCollar := D.injective_outCollar
  reverses_outCollar := D.reverses_outCollar
  disjoint_range := D.disjoint_range
  boundary_eq := D.boundary_eq

/-- Near the boundary, the collar of the new end is the bicollar. -/
theorem incl_inCollar_of_le {p : EuclideanHalfSpace 1 × L.carrier}
    (h : halfLineCoord p.1 ≤ D.a) : D.incl (D.inCollar p) = D.β (p.1.1 0, p.2) := by
  rw [incl_inCollar, D.halfCollar_of_le h]

/-- A point of the upper part off the new end has positive height. -/
theorem g_pos_of_notMem {w : D.Carrier} (hw : w ∉ D.inCollar '' {p | p.1.1 0 = 0}) :
    0 < D.g (D.incl w) := by
  refine lt_of_le_of_ne (D.g_incl_nonneg w) fun h => hw ?_
  obtain ⟨y, rfl⟩ := D.exists_inCollar_eq h.symm
  exact ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

/-- The upper part of a cut and any lower part glue back to the bordism. -/
theorem isGluing (E : BordismB M L) (j₁ : E.carrier → W.carrier) (hc : Continuous j₁)
    (hi : Injective j₁) (hr : range j₁ = {x | D.g x ≤ 0})
    (hl : ∀ w, w ∉ E.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ w ∧
        E.orientation.PreservesAt W.orientation j₁ w)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
      j₁ (E.outCollar p) = D.β (-(p.1.1 0), p.2))
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      j₁ (E.inCollar p) = W.inCollar p) :
    IsGluing E D.bordism W j₁ D.incl := by
  obtain ⟨ε, hε, hout⟩ := hout
  have h0 : ∀ y : L.carrier,
      ((halfLineMk 0, y) : EuclideanHalfSpace 1 × L.carrier).1.1 0 = 0 := fun y =>
    halfLineCoord_mk_of_nonneg le_rfl
  have hseam : ∀ y : L.carrier, j₁ (E.outCollar (halfLineMk 0, y)) = D.β (0, y) := by
    intro y
    rw [hout (halfLineMk 0, y) (by rw [h0]; exact hε), h0, neg_zero]
  have hseam' : ∀ y : L.carrier, D.incl (D.inCollar (halfLineMk 0, y)) = D.β (0, y) := by
    intro y
    rw [D.incl_inCollar_of_le ((h0 y).le.trans D.a_pos.le), h0]
  refine IsGluing.mk hc D.continuous_incl hi D.injective_incl ?_ ?_ (fun w hw => (hl w hw).1)
    (fun w hw => (hl w hw).2) (fun w hw => D.isLocalDiffeomorphAt_incl (D.g_pos_of_notMem hw))
    (fun w hw => D.preservesAt_incl (D.g_pos_of_notMem hw)) ?_ hin
    ⟨D.a, D.a_pos, fun p hp => D.incl_outCollar_of_le (le_of_lt hp)⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases le_total (D.g x) 0 with h | h
    · exact Or.inl (hr ▸ h)
    · exact Or.inr ⟨D.point x h, rfl⟩
  · intro w₁ w₂
    constructor
    · intro h
      have h1 : D.g (j₁ w₁) ≤ 0 := by
        have h2 : j₁ w₁ ∈ range j₁ := mem_range_self w₁
        rw [hr] at h2
        exact h2
      rw [h] at h1
      obtain ⟨y, rfl⟩ := D.exists_inCollar_eq (le_antisymm h1 (D.g_incl_nonneg w₂))
      exact ⟨y, hi (h.trans ((hseam' y).trans (hseam y).symm)), rfl⟩
    · rintro ⟨y, rfl, rfl⟩
      exact (hseam y).trans (hseam' y).symm
  · intro y
    have hβ := D.isLocalDiffeomorphAt_β (0, y) (by rw [abs_zero]; exact D.δ_pos)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq hβ ?_
    have hopen : IsOpen {p : ℝ × L.carrier | |p.1| < min ε D.a} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    have hmem : ((0, y) : ℝ × L.carrier) ∈ {p : ℝ × L.carrier | |p.1| < min ε D.a} := by
      change |(0 : ℝ)| < min ε D.a
      rw [abs_zero]
      exact lt_min hε D.a_pos
    filter_upwards [hopen.mem_nhds hmem] with p hp
    have hp' : |p.1| < min ε D.a := hp
    rw [abs_lt, lt_min_iff] at hp'
    by_cases hs : p.1 ≤ 0
    · have h1 : ((halfLineMk (-p.1), p.2) : EuclideanHalfSpace 1 × L.carrier).1.1 0 = -p.1 :=
        halfLineCoord_mk_of_nonneg (by linarith)
      change D.β p = if p.1 ≤ 0 then j₁ (E.outCollar (halfLineMk (-p.1), p.2))
        else D.incl (D.inCollar (halfLineMk p.1, p.2))
      rw [if_pos hs, hout _ (by rw [h1]; linarith [hp'.1, min_le_left ε D.a]), h1, neg_neg]
    · have h1 : ((halfLineMk p.1, p.2) : EuclideanHalfSpace 1 × L.carrier).1.1 0 = p.1 :=
        halfLineCoord_mk_of_nonneg (by linarith)
      change D.β p = if p.1 ≤ 0 then j₁ (E.outCollar (halfLineMk (-p.1), p.2))
        else D.incl (D.inCollar (halfLineMk p.1, p.2))
      rw [if_neg hs, D.incl_inCollar_of_le (h1.le.trans (le_of_lt hp'.2.2)), h1]

end BicollarCut

/-- **Cutting a bordism along a bicollared level set.**  Let `W` be a bordism from `M` to `N`,
`g` a continuous function on `W` and `β : ℝ × L → W` a bicollar of the level set `g = 0`: for
`|s| < δ` it is an injective local diffeomorphism with `g (β (s, y)) = s`, which covers the set
`|g| < δ` and whose restriction to `[0, δ) × L` preserves orientation.  If `g ≤ -δ` near the
incoming end and `δ ≤ g` near the outgoing end of `W`, then the part `0 ≤ g` of `W` is a bordism
`W'` from `L` to `N`, with the collar `(t, y) ↦ β (t, y)` near its new end, and any bordism `E`
from `M` to `L` which is embedded onto the part `g ≤ 0` with the collar `(t, y) ↦ β (-t, y)` near
its new end glues with `W'` to `W`. -/
theorem exists_isGluing_of_bicollar (W : BordismB M N) (β : ℝ × L.carrier → W.carrier)
    (g : W.carrier → ℝ) {δ : ℝ} (hδ : 0 < δ) (hg : Continuous g)
    (hβ : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p)
    (hβinj : Set.InjOn β {p | |p.1| < δ})
    (hβo : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ →
      (BordismB.halfLine.prod L.orientation).PreservesAt W.orientation
        (fun q : EuclideanHalfSpace 1 × L.carrier => β (q.1.1 0, q.2)) p)
    (hgβ : ∀ p : ℝ × L.carrier, |p.1| < δ → g (β p) = p.1)
    (hcover : ∀ x, |g x| < δ → x ∈ β '' {p | |p.1| < δ})
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      g (W.inCollar p) ≤ -δ)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      δ ≤ g (W.outCollar p)) :
    ∃ (W' : BordismB L N) (j₂ : W'.carrier → W.carrier),
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ ∧ Function.Injective j₂ ∧
      Set.range j₂ = {x | 0 ≤ g x} ∧
      (∀ w, w ∉ W'.inCollar '' {p | p.1.1 0 = 0} →
        IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ w ∧
          W'.orientation.PreservesAt W.orientation j₂ w) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        j₂ (W'.inCollar p) = β (p.1.1 0, p.2)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
        j₂ (W'.outCollar p) = W.outCollar p) ∧
      ∀ (E : BordismB M L) (j₁ : E.carrier → W.carrier), Continuous j₁ → Function.Injective j₁ →
        Set.range j₁ = {x | g x ≤ 0} →
        (∀ w, w ∉ E.outCollar '' {p | p.1.1 0 = 0} →
          IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ w ∧
            E.orientation.PreservesAt W.orientation j₁ w) →
        (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
          j₁ (E.outCollar p) = β (-(p.1.1 0), p.2)) →
        (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
          j₁ (E.inCollar p) = W.inCollar p) →
        IsGluing E W' W j₁ j₂ := by
  obtain ⟨ε₁, hε₁, hin⟩ := hin
  obtain ⟨ε₂, hε₂, hout⟩ := hout
  have hc : 0 < min δ ε₂ := lt_min hδ hε₂
  obtain ⟨κ, hκ, hd, hκ0, hκlt⟩ := Manifold.exists_contDiff_squeeze hc
  have hmono : StrictMono κ := strictMono_of_deriv_pos hd
  have ha : 0 < min δ ε₂ / 4 := by positivity
  have hκz : κ 0 = 0 := hκ0 0 ha.le
  let D : BicollarCut W L :=
    { β := β
      g := g
      δ := δ
      κ := κ
      a := min δ ε₂ / 4
      δ_pos := hδ
      continuous_g := hg
      isLocalDiffeomorphAt_β := hβ
      injOn_β := hβinj
      preservesAt_β := hβo
      g_β := hgβ
      cover := hcover
      g_inCollar := fun p hp => by
        have h1 := hin p (by rw [hp]; exact hε₁)
        linarith
      g_outCollar := fun p => by
        refine hout _ ?_
        change Manifold.halfLineCoord (Manifold.halfLineMk (κ (Manifold.halfLineCoord p.1))) < ε₂
        rw [Manifold.halfLineCoord_mk_of_nonneg
          (hκz ▸ hmono.monotone (Manifold.halfLineCoord_nonneg p.1))]
        exact (hκlt _).trans_le (min_le_right _ _)
      contDiff_κ := hκ
      deriv_κ_pos := hd
      a_pos := ha
      κ_of_le := hκ0
      κ_lt := fun t => (hκlt t).trans_le (min_le_left _ _) }
  refine ⟨D.bordism, D.incl, D.contMDiff_incl, D.injective_incl, D.range_incl, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact ⟨D.isLocalDiffeomorphAt_incl (D.g_pos_of_notMem hw),
      D.preservesAt_incl (D.g_pos_of_notMem hw)⟩
  · exact ⟨D.a, D.a_pos, fun p hp => D.incl_inCollar_of_le (le_of_lt hp)⟩
  · exact ⟨D.a, D.a_pos, fun p hp => D.incl_outCollar_of_le (le_of_lt hp)⟩
  · intro E j₁ h1 h2 h3 h4 h5 h6
    exact D.isGluing E j₁ h1 h2 h3 h4 h5 h6

end BordismB

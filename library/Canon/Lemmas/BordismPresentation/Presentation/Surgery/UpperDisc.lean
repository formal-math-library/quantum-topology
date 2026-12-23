/-
Discs on which a function grows away from a critical point, and their small circles.
-/
import Canon.Lemmas.BordismPresentation.Generation.Morse.NormalForm
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Pieces

/-!
# Discs above a critical point

An up disc of a function `f` at a point `p` is a germ of a disc at `p`, differentiable there,
along which `f` exceeds `f p` by a multiple of the square of the radius.  The condition contains
no chart and no second derivative, so it is carried by differentiable maps and survives every
change of `f` off `p`.  At a critical point of index one the small circles of an up disc of
dimension two give the belt circle; only their class in the part `f p < f` is used.

## Main definitions

* `BordismPresentation.Surgery.IsUpDisc I f p δ`: an up disc, of any dimension.
* `BordismPresentation.Surgery.SameCircleOn S σ τ`: the same circle inside the set `S`.
* `BordismPresentation.Surgery.IsUpperCircle I f p σ`: the circle `σ` is, above the level of `p`,
  the small circle of an up disc of dimension two.
* `BordismPresentation.Surgery.HasIndexAt I f p k l`: up discs of dimension `l` of `f` and of
  dimension `k` of `-f`.

## Main results

* `BordismPresentation.Surgery.IsUpDisc.comp`: up discs along differentiable maps.
* `BordismPresentation.Surgery.IsUpDisc.eventually_exists_circle`: the small circles.
* `BordismPresentation.Surgery.isUpDisc_symm_comp`,
  `BordismPresentation.Surgery.hasIndexAt_of_hasQuadraticChart`: up discs and index in a chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace BordismPresentation.Surgery

section SameCircleOn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S T : Set X}
  {σ τ υ : C(Circle, X)}

/-- Two circles are the same inside a set when they are the circles of two circles of the
subspace which are the same. -/
def SameCircleOn (S : Set X) (σ τ : C(Circle, X)) : Prop :=
  ∃ a b : C(Circle, S), (∀ u, (a u : X) = σ u) ∧ (∀ u, (b u : X) = τ u) ∧ SameCircle a b

namespace SameCircleOn

/-- A circle in the set is the same as itself inside it. -/
theorem refl (h : ∀ u, σ u ∈ S) : SameCircleOn S σ σ :=
  let a : C(Circle, S) := ⟨fun u => ⟨σ u, h u⟩, σ.continuous.subtype_mk _⟩
  ⟨a, a, fun _ => rfl, fun _ => rfl, .refl a⟩

/-- The relation is symmetric. -/
theorem symm (h : SameCircleOn S σ τ) : SameCircleOn S τ σ :=
  let ⟨a, b, ha, hb, hab⟩ := h
  ⟨b, a, hb, ha, hab.symm⟩

/-- The relation is transitive. -/
theorem trans (h : SameCircleOn S σ τ) (h' : SameCircleOn S τ υ) : SameCircleOn S σ υ := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨b', c, hb', hc, hbc⟩ := h'
  obtain rfl : b = b' := ContinuousMap.ext fun u => Subtype.ext ((hb u).trans (hb' u).symm)
  exact ⟨a, c, ha, hc, hab.trans hbc⟩

/-- The circles lie in the set. -/
theorem mem_left (h : SameCircleOn S σ τ) (u : Circle) : σ u ∈ S :=
  let ⟨a, _, ha, _, _⟩ := h
  ha u ▸ (a u).2

/-- The circles lie in the set. -/
theorem mem_right (h : SameCircleOn S σ τ) (u : Circle) : τ u ∈ S :=
  h.symm.mem_left u

/-- A continuous map of one set into another carries the same circles to the same circles. -/
theorem map {T : Set Y} (h : SameCircleOn S σ τ) (g : C(X, Y)) (hg : MapsTo g S T) :
    SameCircleOn T (g.comp σ) (g.comp τ) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  let G : C(S, T) := ⟨hg.restrict, g.continuous.restrict hg⟩
  exact ⟨G.comp a, G.comp b, fun u => congrArg g (ha u), fun u => congrArg g (hb u), hab.map G⟩

/-- The same inside a set is the same inside a larger one. -/
theorem mono (h : SameCircleOn S σ τ) (hST : S ⊆ T) : SameCircleOn T σ τ := by
  simpa using h.map (ContinuousMap.id X) hST

/-- The same inside a set is the same. -/
theorem sameCircle (h : SameCircleOn S σ τ) : SameCircle σ τ := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have h' := hab.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))
  rwa [show (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)).comp a = σ from ContinuousMap.ext ha,
    show (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)).comp b = τ from ContinuousMap.ext hb]
    at h'

end SameCircleOn

end SameCircleOn

/-- The points of the boundary circle have length one. -/
theorem norm_discBoundary (u : Circle) :
    ‖(discBoundary u : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
  (LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe u)

/-- The boundary of the disc is parametrised continuously. -/
theorem continuous_discBoundary : Continuous discBoundary :=
  (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- An up disc of `f` at `p`: a disc through `p`, continuous near its centre and differentiable
there, along which `f` exceeds `f p` by at least a multiple of the squared radius. -/
structure IsUpDisc {n : ℕ} (f : W → ℝ) (p : W) (δ : EuclideanSpace ℝ (Fin n) → W) : Prop where
  /-- The centre. -/
  apply_zero : δ 0 = p
  /-- Continuity near the centre. -/
  eventually_continuousAt : ∀ᶠ v in 𝓝 0, ContinuousAt δ v
  /-- Differentiability at the centre. -/
  mdifferentiableAt : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I δ 0
  /-- The growth. -/
  exists_growth : ∃ c : ℝ, 0 < c ∧ ∀ᶠ v in 𝓝 0, f p + c * ‖v‖ ^ 2 ≤ f (δ v)

/-- A circle is an upper circle of `f` at `p` when, in the part of `W` above the level of `p`, it
is the same as the small circles of some up disc of dimension two. -/
def IsUpperCircle (f : W → ℝ) (p : W) (σ : C(Circle, W)) : Prop :=
  ∃ δ : EuclideanSpace ℝ (Fin 2) → W, IsUpDisc I f p δ ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a : C(Circle, W),
      (∀ u, a u = δ (r • (discBoundary u : EuclideanSpace ℝ (Fin 2)))) ∧
      SameCircleOn {x | f p < f x} a σ

/-- The function has at `p` an up disc of dimension `l`, and its opposite one of dimension `k`.
At a nondegenerate critical point, with `k + l` the dimension, this says that the index is `k`. -/
def HasIndexAt (f : W → ℝ) (p : W) (k l : ℕ) : Prop :=
  (∃ δ : EuclideanSpace ℝ (Fin l) → W, IsUpDisc I f p δ) ∧
    ∃ δ : EuclideanSpace ℝ (Fin k) → W, IsUpDisc I (fun x => -f x) p δ

variable {I} {f g : W → ℝ} {p : W} {n : ℕ} {δ : EuclideanSpace ℝ (Fin n) → W}

namespace IsUpDisc

/-- The disc is continuous at its centre. -/
theorem continuousAt (h : IsUpDisc I f p δ) : ContinuousAt δ 0 :=
  h.eventually_continuousAt.self_of_nhds

/-- The disc tends to its centre. -/
theorem tendsto (h : IsUpDisc I f p δ) : Tendsto δ (𝓝 0) (𝓝 p) := by
  simpa [h.apply_zero] using h.continuousAt.tendsto

/-- Off its centre the disc is above the level of the centre. -/
theorem eventually_lt (h : IsUpDisc I f p δ) :
    ∀ᶠ v in 𝓝 0, v ≠ 0 → f p < f (δ v) := by
  obtain ⟨c, hc, hev⟩ := h.exists_growth
  filter_upwards [hev] with v hv hne
  have : 0 < c * ‖v‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.2 hne) 2)
  linarith

/-- An up disc depends only on the germ of the function. -/
theorem congr (h : IsUpDisc I f p δ) (hg : g =ᶠ[𝓝 p] f) : IsUpDisc I g p δ := by
  obtain ⟨c, hc, hev⟩ := h.exists_growth
  refine ⟨h.apply_zero, h.eventually_continuousAt, h.mdifferentiableAt, c, hc, ?_⟩
  filter_upwards [hev, h.tendsto.eventually hg] with v hv hv'
  rwa [hg.self_of_nhds, hv']

/-- Adding a constant keeps up discs. -/
theorem add_const (h : IsUpDisc I f p δ) (s : ℝ) : IsUpDisc I (fun x => f x + s) p δ := by
  obtain ⟨c, hc, hev⟩ := h.exists_growth
  exact ⟨h.apply_zero, h.eventually_continuousAt, h.mdifferentiableAt, c, hc,
    hev.mono fun v hv => by linarith⟩

/-- A map which is continuous near the centre and differentiable there carries up discs of the
function pulled back to up discs. -/
theorem comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {V : Type*} [TopologicalSpace V]
    [ChartedSpace H' V] {F : V → ℝ} {j : W → V} (h : IsUpDisc I (F ∘ j) p δ)
    (hj : MDifferentiableAt I I' j p) (hjc : ∀ᶠ x in 𝓝 p, ContinuousAt j x) :
    IsUpDisc I' F (j p) (j ∘ δ) := by
  obtain ⟨c, hc, hev⟩ := h.exists_growth
  refine ⟨congrArg j h.apply_zero, ?_, ?_, c, hc, hev⟩
  · filter_upwards [h.eventually_continuousAt, h.tendsto.eventually hjc] with v hv hv'
    exact hv'.comp hv
  · exact MDifferentiableAt.comp 0 (h.apply_zero.symm ▸ hj) h.mdifferentiableAt

/-- The small circles of an up disc of dimension two are circles above the level of the centre,
in any neighbourhood of it. -/
theorem eventually_exists_circle {δ : EuclideanSpace ℝ (Fin 2) → W} (h : IsUpDisc I f p δ)
    {U : Set W} (hU : U ∈ 𝓝 p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a : C(Circle, W),
      (∀ u, a u = δ (r • (discBoundary u : EuclideanSpace ℝ (Fin 2)))) ∧
      ∀ u, a u ∈ U ∩ {x | f p < f x} := by
  obtain ⟨R, hR, hball⟩ := eventually_nhds_iff_ball.1
    (h.eventually_continuousAt.and (h.eventually_lt.and (h.tendsto.eventually hU)))
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hn : ∀ u, ‖r • (discBoundary u : EuclideanSpace ℝ (Fin 2))‖ = r := fun u => by
    rw [norm_smul, norm_discBoundary, mul_one, Real.norm_of_nonneg hr.1.le]
  have hm : ∀ u, r • (discBoundary u : EuclideanSpace ℝ (Fin 2)) ∈ ball 0 R := fun u =>
    mem_ball_zero_iff.2 ((hn u).trans_lt hr.2)
  have hc : Continuous fun u => r • (discBoundary u : EuclideanSpace ℝ (Fin 2)) :=
    (continuous_subtype_val.comp continuous_discBoundary).const_smul r
  refine ⟨⟨fun u => δ (r • (discBoundary u : EuclideanSpace ℝ (Fin 2))),
    continuous_iff_continuousAt.2 fun u =>
      ContinuousAt.comp (f := fun u => r • (discBoundary u : EuclideanSpace ℝ (Fin 2)))
        (hball _ (hm u)).1 hc.continuousAt⟩, fun u => rfl, fun u => ?_⟩
  obtain ⟨-, h1, h2⟩ := hball _ (hm u)
  exact ⟨h2, h1 (norm_pos_iff.1 ((hn u).symm ▸ hr.1))⟩

end IsUpDisc

/-- An upper circle lies above the level of the point. -/
theorem IsUpperCircle.lt_apply {σ : C(Circle, W)} (h : IsUpperCircle I f p σ) (u : Circle) :
    f p < f (σ u) := by
  obtain ⟨δ, -, hev⟩ := h
  obtain ⟨r, a, -, ha⟩ := hev.exists
  exact ha.mem_right u

/-- A circle which above the level of the point is the same as an upper circle is one. -/
theorem IsUpperCircle.of_sameCircleOn {σ τ : C(Circle, W)} (h : IsUpperCircle I f p σ)
    (h' : SameCircleOn {x | f p < f x} σ τ) : IsUpperCircle I f p τ := by
  obtain ⟨δ, hδ, hev⟩ := h
  exact ⟨δ, hδ, hev.mono fun r ⟨a, ha, ha'⟩ => ⟨a, ha, ha'.trans h'⟩⟩

/-- The index depends only on the germ of the function. -/
theorem HasIndexAt.congr {k l : ℕ} (h : HasIndexAt I f p k l) (hg : g =ᶠ[𝓝 p] f) :
    HasIndexAt I g p k l :=
  ⟨h.1.imp fun _ hδ => hδ.congr hg, h.2.imp fun _ hδ => hδ.congr hg.neg⟩

/-- A linear disc in a chart centred at the point, along which the function is `f p` plus the
squared radius, is an up disc. -/
theorem isUpDisc_symm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {χ : OpenPartialHomeomorph W G} (hp : p ∈ χ.source) (hp0 : χ p = 0)
    (hsm : ContMDiffOn 𝓘(ℝ, G) I ∞ χ.symm χ.target) (i : EuclideanSpace ℝ (Fin n) →L[ℝ] G)
    (hf : ∀ v, i v ∈ χ.target → f (χ.symm (i v)) = f p + ‖v‖ ^ 2) :
    IsUpDisc I f p (χ.symm ∘ i) := by
  have h0 : (0 : G) ∈ χ.target := hp0 ▸ χ.map_source hp
  have hs0 : χ.symm 0 = p := by rw [← hp0, χ.left_inv hp]
  have hev := (i.continuous.tendsto' 0 0 (map_zero i)).eventually (χ.open_target.mem_nhds h0)
  refine ⟨by simp [hs0], hev.mono fun v hv =>
    (χ.continuousAt_symm hv).comp i.continuous.continuousAt, ?_, 1, one_pos,
    hev.mono fun v hv => by simp [hf v hv]⟩
  refine MDifferentiableAt.comp 0 ?_ i.differentiableAt.mdifferentiableAt
  rw [map_zero i]
  exact ((hsm _ h0).contMDiffAt (χ.open_target.mem_nhds h0)).mdifferentiableAt (by simp)

/-- The two axes of a quadratic chart give the index. -/
theorem hasIndexAt_of_hasQuadraticChart {k l : ℕ} (h : HasQuadraticChart I f p k l) :
    HasIndexAt I f p k l := by
  obtain ⟨χ, ρ, hp, hp0, -, -, -, hsm, hf⟩ := h
  exact ⟨⟨_, isUpDisc_symm_comp hp hp0 hsm (ContinuousLinearMap.inr ℝ _ _) fun v hv => by
      rw [hf _ hv]
      simp [Handle.quad]⟩,
    ⟨_, isUpDisc_symm_comp hp hp0 hsm (ContinuousLinearMap.inl ℝ _ _) fun v hv => by
      rw [hf _ hv]
      simp [Handle.quad]
      ring⟩⟩

end BordismPresentation.Surgery

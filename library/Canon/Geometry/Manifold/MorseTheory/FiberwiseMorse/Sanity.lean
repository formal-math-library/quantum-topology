/-
Tests of fiberwise Morse functions.
-/
import Canon.Geometry.Manifold.MorseTheory.FiberwiseMorse
import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Canon.Lemmas.Manifold.FiberwiseCritical
import Canon.Lemmas.Manifold.SmoothFiberBundle
import Canon.Lemmas.Analysis.FiberCriticalGraph
import Canon.Lemmas.Analysis.SecondDerivative
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests of fiberwise Morse functions

* Smooth fibre bundles: product projections are smooth fibre bundles, and so is the projection
  of a Mathlib fibre bundle whose total space is a smooth manifold; a smooth fibre bundle is a
  smooth surjection; a constant map of the line is not one, and nothing is fiberwise Morse for
  it; the map `(x, y) ↦ exp x` of the plane to the line, which has a fibred chart defined on the
  whole plane, is not one either, and nothing is fiberwise Morse for it.
* The condition does not depend on the fibred charts: it may be tested in any family of fibred
  charts whose sources cover the total space.  For a product bundle `B × F → B` it says that the
  function is smooth and that each function `w ↦ f (b, w)` on the fibre has only non-degenerate
  critical points, in the sense of multivariable calculus.
* Examples: on a product bundle with fibre a real inner product space, such as the bundle with
  fibre `ℝ⁴` over the circle, the function `(b, x) ↦ (h b + ‖x‖²) / 2` is fiberwise Morse for
  every smooth function `h` on the base; its fibre critical points form the zero section, a
  copy of the base.  With fibre the plane, the product of the two fibre coordinates is fiberwise
  Morse, with a saddle point on each fibre.
* The critical locus: for a fiberwise Morse function on a product bundle over a complete normed
  space with fibre of finite dimension, the critical points of the restrictions to the fibres
  form, near each of them, the graph of a smooth map from an open subset of the base to the
  fibre: a submanifold of the dimension of the base.
* Non-examples: a function that is constant on the fibres, such as the base coordinate, which
  has no critical point on the total space; the cube of the fibre coordinate; with fibre the
  Euclidean plane, the square of one fibre coordinate, whose second derivative along the fibres
  is non-zero and degenerate; a function that is not smooth although all its restrictions to
  the fibres are Morse functions.
* The notion depends on the projection: `(b, x) ↦ x²` on the plane is fiberwise Morse for the
  first projection and not for the second.  It is not the notion of a Morse function on the
  total space: `(b, x) ↦ x²` is fiberwise Morse and has a degenerate critical point on the plane,
  and `(b, x) ↦ b x` has a non-degenerate critical point on the plane and is not fiberwise Morse.
* Adding a function of the base keeps a function fiberwise Morse, and the notion is carried by
  fibre-preserving diffeomorphisms of total spaces.
* Fibre bundles: for a Mathlib fibre bundle whose total space is a smooth manifold, the
  condition may be read through the local trivialisations of the atlas of the bundle, or through
  the preferred local trivialisation at each point of the base alone; for a finite-dimensional
  fibre it is the earlier declaration `Bundle.HasFibrewiseBijectiveHessian` of the library.
-/

namespace Manifold.FiberwiseMorseSanity

open scoped Manifold ContDiff Topology
open Set Filter

section General

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  {HE : Type*} [TopologicalSpace HE] {IE : ModelWithCorners ℝ EE HE}
  {E : Type*} [TopologicalSpace E] [ChartedSpace HE E] [IsManifold IE ∞ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [IsManifold IB ∞ B] [IsManifold IE ∞ E] in
/-- A smooth fibre bundle is surjective: the fibres, copies of the normed space `F`, are not
empty. -/
theorem IsSmoothFiberBundle.surjective {π : E → B} (hπ : IsSmoothFiberBundle IB IE F π) :
    Function.Surjective π := by
  intro b
  obtain ⟨U, hU, Φ, hΦ, -, htgt⟩ := hπ b
  have ht : (b, (0 : F)) ∈ Φ.target := by
    rw [htgt]
    exact ⟨mem_of_mem_nhds hU, mem_univ _⟩
  exact ⟨Φ.symm (b, 0), by rw [← hΦ.2.2 _ (Φ.map_target ht), Φ.right_inv ht]⟩

omit [IsManifold IB ∞ B] [IsManifold IE ∞ E] in
/-- A smooth fibre bundle is a smooth map. -/
theorem IsSmoothFiberBundle.contMDiff {π : E → B} (hπ : IsSmoothFiberBundle IB IE F π) :
    ContMDiff IE IB ∞ π := by
  intro x
  obtain ⟨U, hU, Φ, hΦ, hsrc, -⟩ := hπ (π x)
  have hx : x ∈ Φ.source := by
    rw [hsrc]
    exact mem_preimage.2 (mem_of_mem_nhds hU)
  have h1 : ContMDiffOn IE IB ∞ (fun y => (Φ y).1) Φ.source :=
    contMDiff_fst.comp_contMDiffOn hΦ.1
  refine ((h1.contMDiffAt (Φ.open_source.mem_nhds hx)).congr_of_eventuallyEq ?_)
  filter_upwards [Φ.open_source.mem_nhds hx] with y hy
  exact (hΦ.2.2 y hy).symm

/-- The projection of the bundle on which a function is fiberwise Morse is onto: every fibre is
a copy of the normed space `F`. -/
theorem IsFiberwiseMorseFunction.surjective {π : E → B} {f : E → ℝ}
    (h : IsFiberwiseMorseFunction IB IE F π f) : Function.Surjective π :=
  IsSmoothFiberBundle.surjective h.1

/-- The projection of the bundle on which a function is fiberwise Morse is a smooth map. -/
theorem IsFiberwiseMorseFunction.contMDiff_proj {π : E → B} {f : E → ℝ}
    (h : IsFiberwiseMorseFunction IB IE F π f) : ContMDiff IE IB ∞ π :=
  IsSmoothFiberBundle.contMDiff h.1

omit [IsManifold IB ∞ B] in
/-- **Product bundles are smooth fibre bundles.**  The first projection of `B × F` is a smooth
fibre bundle with fibre `F`, trivialised by the identity chart. -/
theorem isSmoothFiberBundle_fst :
    IsSmoothFiberBundle IB (IB.prod 𝓘(ℝ, F)) F (Prod.fst : B × F → B) := fun _ =>
  ⟨univ, univ_mem, OpenPartialHomeomorph.refl (B × F),
    ⟨contMDiffOn_id, contMDiffOn_id, fun _ _ => rfl⟩, rfl, by simp⟩

omit [IsManifold IB ∞ B] [IsManifold IE ∞ E] in
/-- A map with a fibred chart defined on the whole total space, with image all of `B × F`, is a
smooth fibre bundle with fibre `F`. -/
theorem isSmoothFiberBundle_of_source_eq_univ {π : E → B} (Φ : OpenPartialHomeomorph E (B × F))
    (hΦ : IsFibredChart IB IE F π Φ) (hsrc : Φ.source = univ) (htgt : Φ.target = univ) :
    IsSmoothFiberBundle IB IE F π := fun _ =>
  ⟨univ, univ_mem, Φ, hΦ, by rw [hsrc, preimage_univ], by rw [htgt, univ_prod_univ]⟩

/-- **The fibred charts may be chosen.**  Let `π` be a smooth fibre bundle and `𝒜` a family of
fibred charts of `π` whose sources cover the total space.  Then `f` is fiberwise Morse if and
only if it is smooth and, in the charts of `𝒜`, the functions of the fibre variable obtained from
`f` have only non-degenerate critical points. -/
theorem isFiberwiseMorseFunction_iff_of_forall_exists_mem {π : E → B} {f : E → ℝ}
    (hπ : IsSmoothFiberBundle IB IE F π) (𝒜 : Set (OpenPartialHomeomorph E (B × F)))
    (h𝒜 : ∀ Φ ∈ 𝒜, IsFibredChart IB IE F π Φ) (hcover : ∀ x, ∃ Φ ∈ 𝒜, x ∈ Φ.source) :
    IsFiberwiseMorseFunction IB IE F π f ↔
      ContMDiff IE 𝓘(ℝ) ∞ f ∧ ∀ Φ ∈ 𝒜, ∀ p ∈ Φ.target,
        IsCriticalPoint 𝓘(ℝ, F) (fun w => f (Φ.symm (p.1, w))) p.2 →
          IsNondegenerateCriticalPointB 𝓘(ℝ, F) (fun w => f (Φ.symm (p.1, w))) p.2 := by
  constructor
  · rintro ⟨-, hf, h⟩
    exact ⟨hf, fun Φ hΦ => h Φ (h𝒜 Φ hΦ)⟩
  · rintro ⟨hf, h⟩
    refine ⟨hπ, hf, fun Ψ ⟨hΨ, hΨ', hΨπ⟩ p hp hcrit => ?_⟩
    obtain ⟨Φ, hΦ𝒜, hxΦ⟩ := hcover (Ψ.symm p)
    obtain ⟨hΦ, hΦ', hΦπ⟩ := h𝒜 Φ hΦ𝒜
    have hxΨ : Ψ.symm p ∈ Ψ.source := Ψ.map_target hp
    have hΨx : Ψ (Ψ.symm p) = p := Ψ.right_inv hp
    have hπ : π (Ψ.symm p) = p.1 := by rw [← hΨπ _ hxΨ, hΨx]
    have key := isCriticalPoint_fiber_iff_and hΦ hΦ' hΦπ hΨ hΨ' hΨπ hf hxΦ hxΨ
    rw [hΨx, hπ] at key
    have hΦ1 : (Φ (Ψ.symm p)).1 = p.1 := by rw [hΦπ _ hxΦ, hπ]
    have h' := h Φ hΦ𝒜 (Φ (Ψ.symm p)) (Φ.map_source hxΦ)
    rw [hΦ1] at h'
    exact key.2.1 (h' (key.1.2 hcrit))

/-- **A trivialised bundle.**  If `π` has a fibred chart `Φ` defined on the whole total space,
with image all of `B × F`, then `f` is fiberwise Morse if and only if it is smooth and the
functions of the fibre variable obtained from `f` in this one chart have only non-degenerate
critical points. -/
theorem isFiberwiseMorseFunction_iff_of_source_eq_univ {π : E → B} {f : E → ℝ}
    (Φ : OpenPartialHomeomorph E (B × F)) (hΦ : IsFibredChart IB IE F π Φ)
    (hsrc : Φ.source = univ) (htgt : Φ.target = univ) :
    IsFiberwiseMorseFunction IB IE F π f ↔
      ContMDiff IE 𝓘(ℝ) ∞ f ∧ ∀ p : B × F,
        IsCriticalPoint 𝓘(ℝ, F) (fun w => f (Φ.symm (p.1, w))) p.2 →
          IsNondegenerateCriticalPointB 𝓘(ℝ, F) (fun w => f (Φ.symm (p.1, w))) p.2 := by
  rw [isFiberwiseMorseFunction_iff_of_forall_exists_mem
    (isSmoothFiberBundle_of_source_eq_univ Φ hΦ hsrc htgt) {Φ}
    (by rintro Ψ rfl; exact hΦ) (fun x => ⟨Φ, rfl, by rw [hsrc]; trivial⟩)]
  simp [htgt]

/-- **Product bundles.**  A function on the product `B × F`, the total space of the product
bundle over `B` with fibre `F`, is fiberwise Morse if and only if it is smooth and for every
point `b` of the base all critical points of the function `w ↦ f (b, w)` on the fibre are
non-degenerate. -/
theorem isFiberwiseMorseFunction_fst_iff {f : B × F → ℝ} :
    IsFiberwiseMorseFunction IB (IB.prod 𝓘(ℝ, F)) F Prod.fst f ↔
      ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞ f ∧ ∀ b w,
        IsCriticalPoint 𝓘(ℝ, F) (fun w' => f (b, w')) w →
          IsNondegenerateCriticalPointB 𝓘(ℝ, F) (fun w' => f (b, w')) w := by
  rw [isFiberwiseMorseFunction_iff_of_source_eq_univ (IB := IB) (π := Prod.fst)
    (OpenPartialHomeomorph.refl (B × F)) ⟨contMDiffOn_id, contMDiffOn_id, fun _ _ => rfl⟩ rfl rfl]
  exact and_congr_right fun _ => ⟨fun h b w => h (b, w), fun h p => h p.1 p.2⟩

/-- Product bundles, in the terms of calculus: a function on `B × F` is fiberwise Morse for the
first projection if and only if it is smooth and, for every `b`, the second derivative of
`w ↦ f (b, w)` is a non-degenerate bilinear form at every point where its first derivative
vanishes.  These are the Morse functions on the normed space `F`. -/
theorem isFiberwiseMorseFunction_fst_iff_fderiv {f : B × F → ℝ} :
    IsFiberwiseMorseFunction IB (IB.prod 𝓘(ℝ, F)) F Prod.fst f ↔
      ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞ f ∧ ∀ b w,
        fderiv ℝ (fun w' => f (b, w')) w = 0 →
          ∀ u : F, u ≠ 0 → ∃ v : F, fderiv ℝ (fderiv ℝ fun w' => f (b, w')) w u v ≠ 0 := by
  rw [isFiberwiseMorseFunction_fst_iff]
  refine and_congr_right fun hf => ?_
  have hd : ∀ b w, DifferentiableAt ℝ (fun w' => f (b, w')) w := by
    intro b w
    have h1 : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ fun w' : F => f (b, w') :=
      hf.comp (contMDiff_const.prodMk contMDiff_id)
    exact (contMDiff_iff_contDiff.1 h1).differentiable (by simp) w
  refine forall₂_congr fun b w => ?_
  rw [isCriticalPoint_iff_fderiv, isNondegenerateCriticalPoint_iff_fderiv]
  exact ⟨fun h h0 => (h ⟨hd b w, h0⟩).2, fun h h0 => ⟨h0, h h0.2⟩⟩

/-- Product bundles with fibre the real line: a function on `B × ℝ` is fiberwise Morse for the
first projection if and only if it is smooth and, for every `b`, the second derivative of
`t ↦ f (b, t)` does not vanish where the first derivative vanishes. -/
theorem isFiberwiseMorseFunction_fst_iff_deriv {f : B × ℝ → ℝ} :
    IsFiberwiseMorseFunction IB (IB.prod 𝓘(ℝ, ℝ)) ℝ Prod.fst f ↔
      ContMDiff (IB.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ f ∧ ∀ b t,
        deriv (fun s => f (b, s)) t = 0 → deriv (deriv fun s => f (b, s)) t ≠ 0 := by
  rw [isFiberwiseMorseFunction_fst_iff_fderiv]
  refine and_congr_right fun _ => forall₂_congr fun b t => ?_
  have h1 : fderiv ℝ (fun s => f (b, s)) t = 0 ↔ deriv (fun s => f (b, s)) t = 0 := by
    constructor
    · intro h; simp [← fderiv_apply_one_eq_deriv, h]
    · intro h; ext; simp [fderiv_eq_smul_deriv, h]
  rw [h1]
  refine imp_congr_right fun _ => ⟨fun h h0 => ?_, fun h u hu => ⟨1, ?_⟩⟩
  · obtain ⟨v, hv⟩ := h 1 one_ne_zero
    rw [SecondDerivative.fderiv_fderiv_real, h0, mul_zero] at hv
    exact hv rfl
  · rw [SecondDerivative.fderiv_fderiv_real]
    simp [hu, h]

/-- **Adding a function of the base.**  If `f` is fiberwise Morse and `h` is a function on the
base whose composite with the projection is smooth, then `f + h ∘ π` is fiberwise Morse: on each
fibre the two functions differ by a constant. -/
theorem isFiberwiseMorseFunction_add_comp {π : E → B} {f : E → ℝ}
    (hf : IsFiberwiseMorseFunction IB IE F π f) {h : B → ℝ}
    (hh : ContMDiff IE 𝓘(ℝ) ∞ (h ∘ π)) :
    IsFiberwiseMorseFunction IB IE F π (fun x => f x + h (π x)) := by
  refine ⟨hf.1, hf.2.1.add hh, fun Φ hΦc p hp hcrit => ?_⟩
  have hΦπ := hΦc.2.2
  have hcont : Continuous fun w : F => (p.1, w) := by fun_prop
  have hopen : IsOpen {w : F | (p.1, w) ∈ Φ.target} := Φ.open_target.preimage hcont
  have hev : (fun w => f (Φ.symm (p.1, w)) + h (π (Φ.symm (p.1, w)))) =ᶠ[𝓝 p.2]
      fun w => f (Φ.symm (p.1, w)) + h p.1 := by
    filter_upwards [hopen.mem_nhds (show (p.1, p.2) ∈ Φ.target from hp)] with w hw
    have hw' : (p.1, w) ∈ Φ.target := hw
    rw [← hΦπ _ (Φ.map_target hw'), Φ.right_inv hw']
  rw [isNondegenerateCriticalPoint_congr_of_eventuallyEq hev,
    isNondegenerateCriticalPoint_add_const_iff]
  rw [isCriticalPoint_congr_of_eventuallyEq hev, isCriticalPoint_add_const_iff] at hcrit
  exact hf.2.2 Φ hΦc p hp hcrit

section Diffeomorph

variable {EE' : Type*} [NormedAddCommGroup EE'] [NormedSpace ℝ EE']
  {HE' : Type*} [TopologicalSpace HE'] {IE' : ModelWithCorners ℝ EE' HE'}
  {E' : Type*} [TopologicalSpace E'] [ChartedSpace HE' E'] [IsManifold IE' ∞ E']

/-- A fiberwise Morse function pulls back along a diffeomorphism of total spaces to a fiberwise
Morse function for the composite projection. -/
theorem isFiberwiseMorseFunction_comp_diffeomorph {π : E → B} {f : E → ℝ}
    (hf : IsFiberwiseMorseFunction IB IE F π f) (G : E' ≃ₘ^∞⟮IE', IE⟯ E) :
    IsFiberwiseMorseFunction IB IE' F (π ∘ G) (f ∘ G) := by
  refine ⟨fun b => ?_, hf.2.1.comp G.contMDiff, fun Ψ ⟨hΨ, hΨ', hΨπ⟩ p hp hcrit => ?_⟩
  · -- a trivialisation of `π` near `b` gives one of `π ∘ G`
    obtain ⟨U, hU, Φ, ⟨hΦ, hΦ', hΦπ⟩, hsrc, htgt⟩ := hf.1 b
    refine ⟨U, hU, G.toHomeomorph.toOpenPartialHomeomorph.trans Φ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · have h : ContMDiffOn IE' (IB.prod 𝓘(ℝ, F)) ∞ (Φ ∘ G)
          (G.toHomeomorph.toOpenPartialHomeomorph.trans Φ).source :=
        hΦ.comp G.contMDiff.contMDiffOn fun x hx => by
          rw [OpenPartialHomeomorph.trans_source] at hx
          exact hx.2
      exact h
    · have h : ContMDiffOn (IB.prod 𝓘(ℝ, F)) IE' ∞ (G.symm ∘ Φ.symm)
          (G.toHomeomorph.toOpenPartialHomeomorph.trans Φ).target := by
        refine G.symm.contMDiff.comp_contMDiffOn (hΦ'.mono fun q hq => ?_)
        rw [OpenPartialHomeomorph.trans_target] at hq
        exact hq.1
      exact h
    · intro x hx
      rw [OpenPartialHomeomorph.trans_source] at hx
      exact hΦπ (G x) hx.2
    · rw [OpenPartialHomeomorph.trans_source, hsrc]
      ext x
      simp
    · rw [OpenPartialHomeomorph.trans_target, htgt]
      ext q
      simp
  -- the chart of `π` that corresponds to the chart `Ψ` of `π ∘ G`
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : OpenPartialHomeomorph E (B × F),
      Φ = G.symm.toHomeomorph.toOpenPartialHomeomorph.trans Ψ := ⟨_, rfl⟩
  have hΦapp : ∀ x, Φ x = Ψ (G.symm x) := fun x => by rw [hΦdef]; rfl
  have hΦsymm : ∀ q, Φ.symm q = G (Ψ.symm q) := fun q => by rw [hΦdef]; rfl
  have hsrc : Φ.source = G.symm ⁻¹' Ψ.source := by
    rw [hΦdef, OpenPartialHomeomorph.trans_source]
    ext x
    simp
  have htgt : Φ.target = Ψ.target := by
    rw [hΦdef, OpenPartialHomeomorph.trans_target]
    ext q
    simp
  have hΦ : ContMDiffOn IE (IB.prod 𝓘(ℝ, F)) ∞ Φ Φ.source := by
    have h : ContMDiffOn IE (IB.prod 𝓘(ℝ, F)) ∞ (Ψ ∘ G.symm) Φ.source := by
      rw [hsrc]
      exact hΨ.comp G.symm.contMDiff.contMDiffOn fun _ hx => hx
    exact h.congr fun x _ => hΦapp x
  have hΦ' : ContMDiffOn (IB.prod 𝓘(ℝ, F)) IE ∞ Φ.symm Φ.target := by
    have h : ContMDiffOn (IB.prod 𝓘(ℝ, F)) IE ∞ (G ∘ Ψ.symm) Φ.target := by
      rw [htgt]
      exact G.contMDiff.comp_contMDiffOn hΨ'
    exact h.congr fun q _ => hΦsymm q
  have hΦπ : ∀ x ∈ Φ.source, (Φ x).1 = π x := by
    intro x hx
    rw [hsrc] at hx
    rw [hΦapp, hΨπ _ hx]
    simp
  have key := hf.2.2 Φ ⟨hΦ, hΦ', hΦπ⟩ p (by rw [htgt]; exact hp)
  have hfun : (fun w => f (Φ.symm (p.1, w))) = fun w => (f ∘ G) (Ψ.symm (p.1, w)) := by
    funext w
    rw [hΦsymm]
    rfl
  rw [hfun] at key
  exact key hcrit

/-- **Fibre-preserving diffeomorphisms.**  Let `G` be a diffeomorphism of total spaces.  A
function `f` is fiberwise Morse for the projection `π` if and only if `f ∘ G` is fiberwise Morse
for the projection `π ∘ G`.  In particular the notion is carried by isomorphisms of bundles
over the base. -/
theorem isFiberwiseMorseFunction_comp_diffeomorph_iff {π : E → B} {f : E → ℝ}
    (G : E' ≃ₘ^∞⟮IE', IE⟯ E) :
    IsFiberwiseMorseFunction IB IE' F (π ∘ G) (f ∘ G) ↔ IsFiberwiseMorseFunction IB IE F π f := by
  refine ⟨fun h => ?_, fun h => isFiberwiseMorseFunction_comp_diffeomorph h G⟩
  have h' := isFiberwiseMorseFunction_comp_diffeomorph h G.symm
  have h1 : (π ∘ G) ∘ G.symm = π := by funext x; simp
  have h2 : (f ∘ G) ∘ G.symm = f := by funext x; simp
  rwa [h1, h2] at h'

end Diffeomorph

end General

section Examples

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Example.  On the product bundle `B × G → B` with fibre a real inner product space `G`, the
function `(b, x) ↦ (h b + ‖x‖²) / 2` is fiberwise Morse, for every smooth function `h` on the
base. -/
theorem isFiberwiseMorseFunction_half_norm_sq {h : B → ℝ} (hh : ContMDiff IB 𝓘(ℝ) ∞ h) :
    IsFiberwiseMorseFunction IB (IB.prod 𝓘(ℝ, G)) G Prod.fst
      (fun p : B × G => (h p.1 + ‖p.2‖ ^ 2) / 2) := by
  rw [isFiberwiseMorseFunction_fst_iff_fderiv]
  refine ⟨?_, fun b w _ u hu => ⟨u, ?_⟩⟩
  · have h1 : ContMDiff (IB.prod 𝓘(ℝ, G)) 𝓘(ℝ) ∞ fun p : B × G => h p.1 :=
      hh.comp contMDiff_fst
    have h2 : ContMDiff (IB.prod 𝓘(ℝ, G)) 𝓘(ℝ) ∞ fun p : B × G => ‖p.2‖ ^ 2 :=
      (contMDiff_iff_contDiff.2 (contDiff_norm_sq ℝ)).comp contMDiff_snd
    exact (h1.add h2).div_const 2
  · change fderiv ℝ (fderiv ℝ fun z : G => (h b + ‖z‖ ^ 2) / 2) w u u ≠ 0
    rw [SecondDerivative.fderiv_fderiv_half_norm_sq, innerSL_apply_apply]
    exact fun h0 => hu (inner_self_eq_zero.1 h0)

/-- In the example the fibre critical points are the points of the zero section: for every `b`
the function `x ↦ (h b + ‖x‖²) / 2` on the fibre has the origin as its only critical point. -/
theorem isCriticalPoint_half_norm_sq_iff {X : Type*} (h : X → ℝ) (b : X) (w : G) :
    IsCriticalPoint 𝓘(ℝ, G) (fun x => (fun p : X × G => (h p.1 + ‖p.2‖ ^ 2) / 2) (b, x)) w ↔
      w = 0 := by
  rw [isCriticalPoint_iff_fderiv]
  have hd : DifferentiableAt ℝ (fun x : G => (h b + ‖x‖ ^ 2) / 2) w :=
    (SecondDerivative.contDiff_half_norm_sq (h b) (n := 1)).differentiable (by simp) w
  have h0 : fderiv ℝ (fun x : G => (h b + ‖x‖ ^ 2) / 2) w = innerSL ℝ w :=
    congrFun (SecondDerivative.fderiv_half_norm_sq (h b)) w
  constructor
  · rintro ⟨-, h1⟩
    have h2 : innerSL ℝ w w = 0 := by
      rw [← h0]
      exact congrArg (fun L : G →L[ℝ] ℝ => L w) h1
    simpa using h2
  · rintro rfl
    exact ⟨hd, by rw [h0, map_zero]⟩

/-- **The critical locus of the example.**  The function `(b, x) ↦ (h b + ‖x‖²) / 2` is fiberwise
Morse on the product bundle `B × G → B`, and the critical points of its restrictions to the
fibres, collected over the base, form the zero section `b ↦ (b, 0)`: a copy of the base in the
total space. -/
theorem isFiberwiseMorseFunction_half_norm_sq_and_setOf_isCriticalPoint {h : B → ℝ}
    (hh : ContMDiff IB 𝓘(ℝ) ∞ h) :
    IsFiberwiseMorseFunction IB (IB.prod 𝓘(ℝ, G)) G Prod.fst
        (fun p : B × G => (h p.1 + ‖p.2‖ ^ 2) / 2) ∧
      {p : B × G | IsCriticalPoint 𝓘(ℝ, G) (fun x => (h p.1 + ‖x‖ ^ 2) / 2) p.2} =
        Set.range fun b : B => (b, (0 : G)) := by
  refine ⟨isFiberwiseMorseFunction_half_norm_sq hh, ?_⟩
  ext p
  rw [Set.mem_ofPred_eq, mem_range]
  have hiff := isCriticalPoint_half_norm_sq_iff h p.1 p.2
  exact ⟨fun hp => ⟨p.1, Prod.ext rfl (hiff.1 hp).symm⟩, fun ⟨b, hb⟩ => hiff.2 (by rw [← hb])⟩

/-- Example of the kind of the source: on the product bundle with fibre `ℝ⁴` over the circle,
the function `(b, x) ↦ ‖x‖² / 2` is fiberwise Morse. -/
theorem isFiberwiseMorseFunction_circle_half_norm_sq :
    IsFiberwiseMorseFunction (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (EuclideanSpace ℝ (Fin 4)) (Prod.fst : Circle × EuclideanSpace ℝ (Fin 4) → Circle)
      (fun p => ‖p.2‖ ^ 2 / 2) := by
  simpa using isFiberwiseMorseFunction_half_norm_sq (IB := 𝓡 1) (B := Circle)
    (G := EuclideanSpace ℝ (Fin 4)) (h := fun _ => 0) contMDiff_const

/-- Non-example.  A function that is constant on the fibres of a product bundle with fibre of
positive dimension, such as a constant function or the pull-back of a function on the base, is
not fiberwise Morse: every point is a degenerate critical point of its restriction to the
fibre. -/
theorem not_isFiberwiseMorseFunction_comp_fst [Nonempty B] [Nontrivial F] (h : B → ℝ) :
    ¬ IsFiberwiseMorseFunction IB (IB.prod 𝓘(ℝ, F)) F Prod.fst (fun p : B × F => h p.1) := by
  rw [isFiberwiseMorseFunction_fst_iff_fderiv]
  rintro ⟨-, H⟩
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨u, hu⟩ := exists_ne (0 : F)
  obtain ⟨v, hv⟩ := H b 0 (by simp) u hu
  simp at hv

/-- Non-example.  The cube of the fibre coordinate on `B × ℝ` is not fiberwise Morse: on each
fibre the origin is a degenerate critical point. -/
theorem not_isFiberwiseMorseFunction_cube [Nonempty B] :
    ¬ IsFiberwiseMorseFunction IB (IB.prod 𝓘(ℝ, ℝ)) ℝ Prod.fst (fun p : B × ℝ => p.2 ^ 3) := by
  rw [isFiberwiseMorseFunction_fst_iff_deriv]
  rintro ⟨-, H⟩
  obtain ⟨b⟩ := ‹Nonempty B›
  have h1 : deriv (fun t : ℝ => t ^ 3) = fun t => 3 * t ^ 2 := by
    funext t; simp
  have h2 : deriv (fun t : ℝ => 3 * t ^ 2) = fun t => 6 * t := by
    funext t
    have : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (3 * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (3 : ℝ))
    rw [this.deriv]; ring
  have := H b 0
  simp only [h1, h2] at this
  norm_num at this

end Examples

section Plane

/-- The square of the second coordinate is fiberwise Morse on the plane, for the projection to
the first coordinate. -/
theorem isFiberwiseMorseFunction_fst_sq :
    IsFiberwiseMorseFunction 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℝ Prod.fst
      (fun p : ℝ × ℝ => p.2 ^ 2) := by
  rw [isFiberwiseMorseFunction_fst_iff_deriv]
  refine ⟨(contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ))).pow 2, fun b t _ => ?_⟩
  have h1 : deriv (fun s : ℝ => s ^ 2) = fun s => 2 * s := by
    funext s; simp
  have h2 : deriv (fun s : ℝ => 2 * s) = fun _ => 2 := by
    funext s
    have : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) s := (hasDerivAt_id s).const_mul 2
    rw [this.deriv]; ring
  simp only [h1, h2]
  norm_num

/-- The notion depends on the projection: the square of the second coordinate is not fiberwise
Morse for the projection of the plane to the second coordinate, whose fibres are the lines on
which this function is constant. -/
theorem not_isFiberwiseMorseFunction_snd_sq :
    ¬ IsFiberwiseMorseFunction 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℝ Prod.snd
      (fun p : ℝ × ℝ => p.2 ^ 2) := by
  rintro ⟨-, -, H⟩
  have h := H (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph
    ⟨(contMDiff_snd.prodMk contMDiff_fst).contMDiffOn,
      (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn, fun _ _ => rfl⟩ (0, 0) trivial
  have h' : IsCriticalPoint 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ) ^ 2) 0 →
      IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ) ^ 2) 0 := h
  rw [isCriticalPoint_iff_fderiv, isNondegenerateCriticalPoint_iff_fderiv] at h'
  obtain ⟨-, h2⟩ := h' ⟨differentiableAt_const _, by simp⟩
  obtain ⟨v, hv⟩ := h2 1 one_ne_zero
  simp at hv

/-- A fiberwise Morse function need not be a Morse function on the total space: on the plane,
with its structure of a manifold as a normed space, the origin is a critical point of the square
of the second coordinate and it is degenerate. -/
theorem not_isNondegenerateCriticalPoint_snd_sq :
    IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.2 ^ 2) 0 ∧
      ¬ IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.2 ^ 2) 0 := by
  have hB : (fun p : ℝ × ℝ => p.2 ^ 2) = fun v =>
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) v v := by
    funext p; simp [sq]
  rw [hB, isCriticalPoint_iff_fderiv, isNondegenerateCriticalPoint_iff_fderiv,
    SecondDerivative.fderiv_fderiv_bilin_self, SecondDerivative.fderiv_bilin_self]
  have hd : DifferentiableAt ℝ (fun v : ℝ × ℝ =>
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) v v) 0 :=
    (SecondDerivative.hasFDerivAt_bilin_self _ 0).differentiableAt
  refine ⟨⟨hd, by simp⟩, ?_⟩
  rintro ⟨-, h⟩
  obtain ⟨v, hv⟩ := h (1, 0) (by simp)
  simp at hv

/-- A Morse function on the total space need not be fiberwise Morse: the product of the two
coordinates has a non-degenerate critical point at the origin of the plane, its only critical
point, and is not fiberwise Morse for the first projection, being zero on the fibre over `0`. -/
theorem not_isFiberwiseMorseFunction_mul :
    IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 * p.2) 0 ∧
      ¬ IsFiberwiseMorseFunction 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℝ Prod.fst
        (fun p : ℝ × ℝ => p.1 * p.2) := by
  constructor
  · have hB : (fun p : ℝ × ℝ => p.1 * p.2) = fun v =>
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) v v := by
      funext p; simp
    rw [hB, isNondegenerateCriticalPoint_iff_fderiv,
      SecondDerivative.fderiv_fderiv_bilin_self, SecondDerivative.fderiv_bilin_self]
    have hd : DifferentiableAt ℝ (fun v : ℝ × ℝ =>
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) v v) 0 :=
      (SecondDerivative.hasFDerivAt_bilin_self _ 0).differentiableAt
    refine ⟨⟨hd, by simp⟩, fun u hu => ⟨(u.2, u.1), ?_⟩⟩
    have h1 : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
      intro h0
      apply hu
      have ha : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      have hb : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      exact Prod.ext ha hb
    simpa [sq, add_comm] using h1
  · rw [isFiberwiseMorseFunction_fst_iff_deriv]
    rintro ⟨-, H⟩
    have := H 0 0
    simp at this

/-- Non-example.  The function `(b, x) ↦ |b| + x²` on the plane is not fiberwise Morse for the
first projection, because it is not smooth; all its restrictions `x ↦ |b| + x²` to the fibres
have the origin as their only critical point, a non-degenerate one. -/
theorem not_isFiberwiseMorseFunction_abs_add_sq :
    (∀ b t : ℝ, deriv (fun s : ℝ => |b| + s ^ 2) t = 0 →
        deriv (deriv fun s : ℝ => |b| + s ^ 2) t ≠ 0) ∧
      ¬ IsFiberwiseMorseFunction 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℝ Prod.fst
        (fun p : ℝ × ℝ => |p.1| + p.2 ^ 2) := by
  constructor
  · intro b t _
    have h1 : deriv (fun s : ℝ => |b| + s ^ 2) = fun s => 2 * s := by
      funext s; simp
    have h2 : deriv (fun s : ℝ => 2 * s) = fun _ => 2 := by
      funext s
      have : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) s := (hasDerivAt_id s).const_mul 2
      rw [this.deriv]; ring
    simp only [h1, h2]
    norm_num
  · rintro ⟨-, hf, -⟩
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ fun t : ℝ => (fun p : ℝ × ℝ => |p.1| + p.2 ^ 2) (t, 0) :=
      hf.comp (contMDiff_id.prodMk contMDiff_const)
    have h2 : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
      have h3 := (contMDiff_iff_contDiff.1 h1).differentiable (by simp) 0
      simpa using h3
    exact not_differentiableAt_abs_zero h2

/-- Non-example.  The base coordinate `(b, x) ↦ b` has no critical point on the plane, and it is
not fiberwise Morse for the first projection: it is constant on the fibres, so every point is a
degenerate critical point of its restriction to the fibre. -/
theorem not_isFiberwiseMorseFunction_fst :
    (∀ x : ℝ × ℝ, ¬ IsCriticalPoint (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun p : ℝ × ℝ => p.1) x) ∧
      ¬ IsFiberwiseMorseFunction 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℝ Prod.fst
        (fun p : ℝ × ℝ => p.1) := by
  refine ⟨fun x hx => ?_, not_isFiberwiseMorseFunction_comp_fst fun b => b⟩
  have h0 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) x = 0 := hx.2
  rw [mfderiv_fst] at h0
  have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) h0
  exact (one_ne_zero : (1 : ℝ) ≠ 0) h1

/-- Example with a fibre of dimension two: the critical points of the restrictions to the
fibres need not be extrema.  On the product of the line with the plane, the product of the two
fibre coordinates is fiberwise Morse for the first projection; the origin of each fibre is a
saddle point of its restriction. -/
theorem isFiberwiseMorseFunction_fibre_mul :
    IsFiberwiseMorseFunction 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (ℝ × ℝ) Prod.fst
      (fun p : ℝ × ℝ × ℝ => p.2.1 * p.2.2) := by
  rw [isFiberwiseMorseFunction_fst_iff_fderiv]
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ × ℝ => p.2 :=
    contMDiff_snd
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ fun w : ℝ × ℝ => w.1 * w.2 :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  refine ⟨h2.comp h1, fun b w _ u hu => ⟨(u.2, u.1), ?_⟩⟩
  have hB : (fun w' : ℝ × ℝ => w'.1 * w'.2) = fun v =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) v v := by
    funext p; simp
  change fderiv ℝ (fderiv ℝ fun w' : ℝ × ℝ => w'.1 * w'.2) w u (u.2, u.1) ≠ 0
  rw [hB, SecondDerivative.fderiv_fderiv_bilin_self]
  have h1 : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
    intro h0
    apply hu
    have ha : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have hb : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    exact Prod.ext ha hb
  simpa [sq, add_comm] using h1

/-- Non-example with a fibre of dimension two.  On the product of the line with the plane, the
square of the first fibre coordinate is not fiberwise Morse for the first projection: the origin
of each fibre is a critical point of the restriction at which the second derivative is not zero
but degenerate, as it vanishes on the second coordinate direction. -/
theorem not_isFiberwiseMorseFunction_fibre_fst_sq :
    ¬ IsFiberwiseMorseFunction 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (ℝ × ℝ) Prod.fst
      (fun p : ℝ × ℝ × ℝ => p.2.1 ^ 2) := by
  rw [isFiberwiseMorseFunction_fst_iff_fderiv]
  rintro ⟨-, H⟩
  have hB : (fun w : ℝ × ℝ => w.1 ^ 2) = fun v =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) v v := by
    funext p; simp [sq]
  have H0 : fderiv ℝ (fun w : ℝ × ℝ => w.1 ^ 2) 0 = 0 →
      ∀ u : ℝ × ℝ, u ≠ 0 → ∃ v : ℝ × ℝ,
        fderiv ℝ (fderiv ℝ fun w : ℝ × ℝ => w.1 ^ 2) 0 u v ≠ 0 := H 0 0
  rw [hB, SecondDerivative.fderiv_fderiv_bilin_self, SecondDerivative.fderiv_bilin_self] at H0
  obtain ⟨v, hv⟩ := H0 (by simp) (0, 1) (by simp)
  simp at hv

/-- Non-example.  A constant map of the line is not a smooth fibre bundle with fibre the line,
as it is not surjective. -/
theorem not_isSmoothFiberBundle_const :
    ¬ IsSmoothFiberBundle 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ (fun _ : ℝ => (0 : ℝ)) := fun h => by
  obtain ⟨_, hx⟩ := IsSmoothFiberBundle.surjective h 1
  exact zero_ne_one hx

/-- Non-example.  No function is fiberwise Morse for a constant map of the line with fibre the
line: the map is not a fibre bundle.  It has no fibred chart with non-empty source, so the
condition on the critical points along the fibres is empty for it. -/
theorem not_isFiberwiseMorseFunction_const (f : ℝ → ℝ) :
    ¬ IsFiberwiseMorseFunction 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ (fun _ : ℝ => (0 : ℝ)) f := fun h =>
  not_isSmoothFiberBundle_const h.1

/-- The map `(x, y) ↦ (exp x, y)` is a fibred chart of the map `(x, y) ↦ exp x` of the plane to
the line, defined on the whole plane, with image the open right half plane. -/
theorem exists_isFibredChart_exp_fst :
    ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      IsFibredChart 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℝ (fun p : ℝ × ℝ => Real.exp p.1) Φ ∧
        Φ.source = univ ∧ Φ.target = Ioi 0 ×ˢ univ := by
  refine ⟨Real.expPartialHomeomorph.prod (OpenPartialHomeomorph.refl ℝ), ⟨?_, ?_, fun x _ => rfl⟩,
    by simp, by simp⟩
  · refine ContMDiff.contMDiffOn ?_
    exact (Real.contDiff_exp.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  · intro p hp
    have hp1 : (0 : ℝ) < p.1 := by simpa using hp
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × ℝ => Real.log q.1) p :=
      ((Real.contDiffAt_log.2 hp1.ne').contMDiffAt).comp p contMDiffAt_fst
    exact (h1.prodMk contMDiffAt_snd).contMDiffWithinAt

/-- Non-example.  The map `(x, y) ↦ exp x` of the plane to the line is not a smooth fibre bundle
with fibre the line, although it has a fibred chart defined on the whole plane: it is not onto,
and the image of that chart is not of the form `U × ℝ` with `U` a neighbourhood of `0`.  So no
function is fiberwise Morse for it. -/
theorem not_isFiberwiseMorseFunction_exp_fst :
    ¬ IsSmoothFiberBundle 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℝ (fun p : ℝ × ℝ => Real.exp p.1) ∧
      ∀ f : ℝ × ℝ → ℝ, ¬ IsFiberwiseMorseFunction 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℝ
        (fun p : ℝ × ℝ => Real.exp p.1) f := by
  have h0 : ¬ IsSmoothFiberBundle 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℝ
      (fun p : ℝ × ℝ => Real.exp p.1) := fun h => by
    obtain ⟨p, hp⟩ := IsSmoothFiberBundle.surjective h 0
    exact (Real.exp_pos p.1).ne' hp
  exact ⟨h0, fun f hf => h0 hf.1⟩

end Plane

section CriticalLocus

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The critical locus is locally a graph over the base.**  Let `f` be a fiberwise Morse
function on the product bundle `EB × F → EB` over a complete normed space, with fibre of finite
dimension.  Near every critical point `(b₀, w₀)` of a restriction of `f` to a fibre, the critical
points of the restrictions to the fibres are the points of the graph of a smooth map from an open
subset of the base to the fibre.  So these critical points, collected over the base, form a
submanifold of the total space of the dimension of the base, which the projection maps locally
diffeomorphically to the base. -/
theorem IsFiberwiseMorseFunction.exists_contDiffOn_isCriticalPoint_iff {f : EB × F → ℝ}
    (hf : IsFiberwiseMorseFunction 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) F Prod.fst f)
    {b₀ : EB} {w₀ : F} (h₀ : IsCriticalPoint 𝓘(ℝ, F) (fun w => f (b₀, w)) w₀) :
    ∃ (U : Set EB) (V : Set F) (s : EB → F), IsOpen U ∧ IsOpen V ∧ b₀ ∈ U ∧ w₀ ∈ V ∧
      ContDiffOn ℝ ∞ s U ∧ (∀ b ∈ U, s b ∈ V) ∧
        ∀ b ∈ U, ∀ w ∈ V, IsCriticalPoint 𝓘(ℝ, F) (fun w' => f (b, w')) w ↔ w = s b := by
  obtain ⟨hsm, hnd⟩ := isFiberwiseMorseFunction_fst_iff_fderiv.1 hf
  have hc : ContDiff ℝ ∞ f := by
    rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hsm
  have hd : ∀ b w, DifferentiableAt ℝ (fun w' => f (b, w')) w := fun b w =>
    ((hc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) w
  have hiff : ∀ b w, IsCriticalPoint 𝓘(ℝ, F) (fun w' => f (b, w')) w ↔
      fderiv ℝ (fun w' => f (b, w')) w = 0 := fun b w => by
    rw [isCriticalPoint_iff_fderiv]
    exact ⟨fun h => h.2, fun h => ⟨hd b w, h⟩⟩
  obtain ⟨U, V, s, hU, hV, hb, hw, hs, hsV, hgraph⟩ :=
    FiberCritical.exists_contDiffOn_eq_iff hc hnd ((hiff b₀ w₀).1 h₀)
  exact ⟨U, V, s, hU, hV, hb, hw, hs, hsV, fun b hbU w hwV => (hiff b w).trans (hgraph b hbU w hwV)⟩

end CriticalLocus

section FiberBundle

open Bundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [IsManifold (IB.prod 𝓘(ℝ, F)) ∞ (TotalSpace F E)]

/-- In a Mathlib fibre bundle whose total space is a smooth manifold, the local trivialisations
of the atlas are fibred charts of the projection. -/
theorem isFibredChart_trivialization {e : Trivialization F (π F E)}
    (he : e ∈ trivializationAtlas F E) :
    IsFibredChart IB (IB.prod 𝓘(ℝ, F)) F (π F E) e.toOpenPartialHomeomorph :=
  ⟨FiberBundle.contMDiffOn_trivialization he, FiberBundle.contMDiffOn_trivialization_symm he,
    fun _ hx => e.coe_fst hx⟩

/-- **Mathlib fibre bundles.**  Let `E → B` be a Mathlib fibre bundle with fibre `F` whose total
space, with the charts given by the local trivialisations of the atlas of the bundle and the
charts of the base, is a smooth manifold.  Then its projection is a smooth fibre bundle with
fibre `F`. -/
theorem isSmoothFiberBundle_proj :
    IsSmoothFiberBundle IB (IB.prod 𝓘(ℝ, F)) F (π F E) := fun b =>
  ⟨(trivializationAt F E b).baseSet,
    (trivializationAt F E b).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E b),
    (trivializationAt F E b).toOpenPartialHomeomorph,
    isFibredChart_trivialization (trivialization_mem_atlas F E b),
    (trivializationAt F E b).source_eq, (trivializationAt F E b).target_eq⟩

/-- **Fibre bundles.**  Let `E → B` be a fibre bundle with fibre `F` whose total space, with
the charts given by the local trivialisations of the atlas of the bundle and the charts of the
base, is a smooth manifold.  A function `f` on the total space is fiberwise Morse for the
projection of the bundle if and only if it is smooth and, for every local trivialisation `e` of
the atlas and every point `b` of its base set, the function `v ↦ f (e⁻¹ (b, v))` on the fibre
has only non-degenerate critical points. -/
theorem isFiberwiseMorseFunction_proj_iff {f : TotalSpace F E → ℝ} :
    IsFiberwiseMorseFunction IB (IB.prod 𝓘(ℝ, F)) F (π F E) f ↔
      ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞ f ∧
        ∀ e ∈ trivializationAtlas F E, ∀ b ∈ e.baseSet, ∀ w : F,
          IsCriticalPoint 𝓘(ℝ, F) (fun v => f (e.toOpenPartialHomeomorph.symm (b, v))) w →
            IsNondegenerateCriticalPointB 𝓘(ℝ, F)
              (fun v => f (e.toOpenPartialHomeomorph.symm (b, v))) w := by
  have h𝒜 : ∀ Φ ∈ (fun e : Trivialization F (π F E) => e.toOpenPartialHomeomorph) ''
        trivializationAtlas F E,
      IsFibredChart IB (IB.prod 𝓘(ℝ, F)) F (π F E) Φ := by
    rintro _ ⟨e, he, rfl⟩
    exact isFibredChart_trivialization he
  have hcover : ∀ x : TotalSpace F E,
      ∃ Φ ∈ (fun e : Trivialization F (π F E) => e.toOpenPartialHomeomorph) ''
        trivializationAtlas F E, x ∈ Φ.source := fun x =>
    ⟨_, ⟨_, trivialization_mem_atlas F E x.proj, rfl⟩,
      (trivializationAt F E x.proj).mem_source.2 (mem_baseSet_trivializationAt F E x.proj)⟩
  rw [isFiberwiseMorseFunction_iff_of_forall_exists_mem isSmoothFiberBundle_proj _ h𝒜 hcover,
    Set.forall_mem_image]
  refine and_congr_right fun _ => forall₂_congr fun e _ => ?_
  exact ⟨fun h b hb w => h (b, w) (e.mem_target.2 hb), fun h p hp => h p.1 (e.mem_target.1 hp) p.2⟩

/-- **One local trivialisation for each fibre.**  In the setting of
`isFiberwiseMorseFunction_proj_iff` it is enough to read the fibre over each point `b` through
the preferred local trivialisation at `b`. -/
theorem isFiberwiseMorseFunction_proj_iff_trivializationAt {f : TotalSpace F E → ℝ} :
    IsFiberwiseMorseFunction IB (IB.prod 𝓘(ℝ, F)) F (π F E) f ↔
      ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞ f ∧ ∀ (b : B) (w : F),
        IsCriticalPoint 𝓘(ℝ, F)
            (fun v => f ((trivializationAt F E b).toOpenPartialHomeomorph.symm (b, v))) w →
          IsNondegenerateCriticalPointB 𝓘(ℝ, F)
            (fun v => f ((trivializationAt F E b).toOpenPartialHomeomorph.symm (b, v))) w := by
  rw [isFiberwiseMorseFunction_proj_iff]
  refine and_congr_right fun hf => ⟨fun h b w => h _ (trivialization_mem_atlas F E b) b
    (mem_baseSet_trivializationAt F E b) w, fun h e he b hb w hw => ?_⟩
  have he' := trivialization_mem_atlas F E b
  have ht : (b, w) ∈ e.target := e.mem_target.2 hb
  have hx : e.toOpenPartialHomeomorph.symm (b, w) ∈ e.source :=
    e.toOpenPartialHomeomorph.map_target ht
  have hxb : π F E (e.toOpenPartialHomeomorph.symm (b, w)) = b := e.proj_symm_apply' hb
  have hex : e.toOpenPartialHomeomorph (e.toOpenPartialHomeomorph.symm (b, w)) = (b, w) :=
    e.toOpenPartialHomeomorph.right_inv ht
  have hx' : e.toOpenPartialHomeomorph.symm (b, w) ∈ (trivializationAt F E b).source := by
    rw [Trivialization.mem_source, hxb]
    exact mem_baseSet_trivializationAt F E b
  have key := isCriticalPoint_fiber_iff_and
    (FiberBundle.contMDiffOn_trivialization he) (FiberBundle.contMDiffOn_trivialization_symm he)
    (fun y hy => e.coe_fst hy) (FiberBundle.contMDiffOn_trivialization he')
    (FiberBundle.contMDiffOn_trivialization_symm he')
    (fun y hy => (trivializationAt F E b).coe_fst hy) hf hx hx'
  rw [hxb, hex] at key
  exact key.2.2 (h b _ (key.1.1 hw))

/-- **The earlier declaration of the library.**  On a fibre bundle with finite-dimensional
fibre whose total space is a smooth manifold, the fiberwise Morse functions for the projection
of the bundle are the functions satisfying `Bundle.HasFibrewiseBijectiveHessian`, which reads the fibre over
each point through the preferred local trivialisation there and asks the second derivative at a
critical point to be bijective onto the dual space. -/
theorem isFiberwiseMorseFunction_proj_iff_isFiberwiseMorse [FiniteDimensional ℝ F]
    {f : TotalSpace F E → ℝ} :
    IsFiberwiseMorseFunction IB (IB.prod 𝓘(ℝ, F)) F (π F E) f ↔ Bundle.HasFibrewiseBijectiveHessian IB f := by
  rw [isFiberwiseMorseFunction_proj_iff_trivializationAt, Bundle.HasFibrewiseBijectiveHessian]
  refine and_congr_right fun hf => forall_congr' fun b => ?_
  have hmk : ContMDiff 𝓘(ℝ, F) (IB.prod 𝓘(ℝ, F)) ∞ fun v : F => (b, v) :=
    contMDiff_const.prodMk contMDiff_id
  have hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞
      fun v => f ((trivializationAt F E b).toOpenPartialHomeomorph.symm (b, v)) :=
    hf.comp (contMDiffOn_univ.1
      ((FiberBundle.contMDiffOn_trivialization_symm (trivialization_mem_atlas F E b)).comp
        hmk.contMDiffOn fun v _ =>
          (trivializationAt F E b).mem_target.2 (mem_baseSet_trivializationAt F E b)))
  have hrep : Bundle.fiberRep f b =
      fun v => f ((trivializationAt F E b).toOpenPartialHomeomorph.symm (b, v)) := rfl
  have hH : ∀ w : F,
      Manifold.secondDerivInChart 𝓘(ℝ, F)
          (fun v => f ((trivializationAt F E b).toOpenPartialHomeomorph.symm (b, v))) w =
        fderiv ℝ (fderiv ℝ
          fun v => f ((trivializationAt F E b).toOpenPartialHomeomorph.symm (b, v))) w :=
    fun w => by simp [Manifold.secondDerivInChart, chartAt_self_eq]
  rw [hrep, Manifold.HasBijectiveCriticalHessian]
  constructor
  · intro h
    refine ⟨hg, fun w hw => ?_⟩
    rw [hH]
    exact (ContinuousLinearMap.bijective_iff_forall_exists_ne _).2
      (isNondegenerateCriticalPoint_iff_fderiv.1 (h w ⟨hg.mdifferentiableAt (by simp), hw⟩)).2
  · rintro ⟨-, h⟩ w hw
    have hb := h w hw.2
    rw [hH] at hb
    exact isNondegenerateCriticalPoint_iff_fderiv.2
      ⟨isCriticalPoint_iff_fderiv.1 hw, (ContinuousLinearMap.bijective_iff_forall_exists_ne _).1 hb⟩

end FiberBundle

end Manifold.FiberwiseMorseSanity

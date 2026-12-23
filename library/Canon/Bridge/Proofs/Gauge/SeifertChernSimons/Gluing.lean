import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Pullback
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# One-forms glued from parametrised pieces

Matrix one-forms given in parametrisations by local diffeomorphisms which cover a manifold, and
which agree on vectors with one image, come from one form on the manifold; it is flat when the
pieces are.

## Main results

* `Gauge.curvature_comp`: the curvature of a form pulled back along a map of vector spaces.
* `Gauge.exists_flat_of_parametrisations`: the gluing.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Gauge

variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The entries of a form with linear values and smooth coefficients are continuous linear forms
depending smoothly on the point. -/
theorem exists_entries [FiniteDimensional ℝ V] {b : V → V → Matrix (Fin n) (Fin n) ℂ}
    (hlin : ∀ y, IsLinearMap ℝ (b y)) {U : Set V}
    (hb : ∀ v i j, ContDiffOn ℝ ∞ (fun y => b y v i j) U) (i j : Fin n) :
    ∃ l : V → V →L[ℝ] ℂ, ContDiffOn ℝ ∞ l U ∧ ∀ y w, l y w = b y w i j :=
  ⟨fun y => LinearMap.toContinuousLinearMap
      ((Matrix.entryLinearMap ℝ ℂ i j).comp ((hlin y).mk' (b y))),
    contDiffOn_clm_apply.2 fun w => (hb w i j).congr fun _ _ => rfl, fun _ _ => rfl⟩

/-- The curvature of a pulled back form is the pulled back curvature. -/
theorem curvature_comp [FiniteDimensional ℝ V] {b : V → V → Matrix (Fin n) (Fin n) ℂ}
    (hlin : ∀ y, IsLinearMap ℝ (b y)) {U : Set V} (hU : IsOpen U)
    (hb : ∀ v i j, ContDiffOn ℝ ∞ (fun y => b y v i j) U) {f : W → V} {z : W}
    (hf : ContDiffAt ℝ ∞ f z) (hz : f z ∈ U) (u v : W) :
    Canon.curvature (fun y w => b (f y) (fderiv ℝ f y w)) z u v =
      Canon.curvature b (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) := by
  have hd : ∀ u v, Canon.directionalDerivative (fun y w => b (f y) (fderiv ℝ f y w)) z u v =
      Canon.directionalDerivative b (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) +
        b (f z) (fderiv ℝ (fderiv ℝ f) z u v) := by
    intro u v
    ext i j
    obtain ⟨l, hl, hlv⟩ := exists_entries hlin hb i j
    have hl0 := (hl.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have h1 := hl0.hasFDerivAt.comp z (hf.differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hf.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero).hasFDerivAt
    have h3 : HasFDerivAt (fun y => l (f y) (fderiv ℝ f y v)) _ z :=
      h1.clm_apply (h2.clm_apply (hasFDerivAt_const v z))
    simp only [Canon.directionalDerivative, Matrix.add_apply, Matrix.of_apply, ← hlv, h3.fderiv,
      fderiv_clm_apply hl0 (differentiableAt_const _)]
    simp [add_comm]
  rw [Canon.curvature, Canon.curvature, hd, hd,
    ((hf.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)).eq u v]
  abel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- A parametrisation with bijective derivative has, near a point of the image, a smooth inverse
in any chart. -/
theorem exists_section_extChartAt {g : V → M} {t : V} {x : M} {y : E}
    (hy : y ∈ (extChartAt I x).target) (ht : g t = (extChartAt I x).symm y)
    (hg : ContMDiffAt 𝓘(ℝ, V) I ∞ g t)
    (hbij : Bijective (mfderiv 𝓘(ℝ, V) I g t)) :
    ∃ ψ : E → V, ψ y = t ∧ ContDiffAt ℝ ∞ ψ y ∧
      (extChartAt I x).symm =ᶠ[𝓝 y] g ∘ ψ := by
  set e := extChartAt I x
  have hxs : g t ∈ e.source := ht ▸ e.map_target hy
  set h := e ∘ g
  have hee : ContMDiffAt I 𝓘(ℝ, E) ∞ e (g t) :=
    (contMDiffAt_extChartAt' (by rwa [← extChartAt_source I]))
  have hh : ContDiffAt ℝ ∞ h t := contMDiffAt_iff_contDiffAt.1 (hee.comp t hg)
  have hinv := isInvertible_mfderiv_extChartAt (I := I) hxs
  have hcomp : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) h t = (mfderiv I 𝓘(ℝ, E) e (g t)).comp
      (mfderiv 𝓘(ℝ, V) I g t) :=
    mfderiv_comp t (hee.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have hb : Bijective (fderiv ℝ h t) := by
    rw [← mfderiv_eq_fderiv, hcomp]
    exact hinv.bijective.comp hbij
  let L : V ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ h t : V →ₗ[ℝ] E) hb).toContinuousLinearEquiv
  have hL : HasFDerivAt h (L : V →L[ℝ] E) t := by
    have e1 : (L : V →L[ℝ] E) = fderiv ℝ h t := ContinuousLinearMap.ext fun _ => rfl
    rw [e1]
    exact (hh.differentiableAt (by simp)).hasFDerivAt
  have hht : h t = y := by simp [h, ht, e.right_inv hy]
  set ψ := hh.localInverse hL (by simp)
  have hψy : ψ y = t := hht ▸ hh.localInverse_apply_image hL (by simp)
  have hψ : ContDiffAt ℝ ∞ ψ y := hht ▸ hh.to_localInverse hL (by simp)
  refine ⟨ψ, hψy, hψ, ?_⟩
  have hr : ∀ᶠ w in 𝓝 y, h (ψ w) = w :=
    hht ▸ (hh.hasStrictFDerivAt' hL (by simp)).eventually_right_inverse
  have hs : ∀ᶠ w in 𝓝 y, g (ψ w) ∈ e.source := by
    refine (ContinuousAt.comp (by rw [hψy]; exact hg.continuousAt) hψ.continuousAt).preimage_mem_nhds
      ?_
    simp only [comp_apply, hψy]
    exact (isOpen_extChartAt_source x).mem_nhds hxs
  filter_upwards [hr, hs] with w hw hw'
  rw [comp_apply, ← e.left_inv hw']
  exact congrArg e.symm hw.symm

/-- **Gluing.**  Linear forms in parametrisations which agree where vectors have one image come
from one form, flat if they are. -/
theorem exists_flat_of_parametrisations {ι : Type} {U : ι → Set V} {g : ι → V → M}
    (hU : ∀ a, IsOpen (U a)) (hg : ∀ a, ContMDiffOn 𝓘(ℝ, V) I ∞ (g a) (U a))
    (hbij : ∀ a, ∀ t ∈ U a, Bijective (mfderiv 𝓘(ℝ, V) I (g a) t))
    (hcover : ∀ x, ∃ a, x ∈ g a '' U a) {b : ι → V → V → Matrix (Fin n) (Fin n) ℂ}
    (hlin : ∀ a t, IsLinearMap ℝ (b a t))
    (hb : ∀ a v i j, ContDiffOn ℝ ∞ (fun t => b a t v i j) (U a))
    (hflat : ∀ a, ∀ t ∈ U a, ∀ u v, Canon.curvature (b a) t u v = 0)
    (hsu : ∀ a, ∀ t ∈ U a, ∀ v, (b a t v).conjTranspose = -b a t v ∧ (b a t v).trace = 0)
    (hcompat : ∀ a c, ∀ t ∈ U a, ∀ s ∈ U c, g a t = g c s → ∀ v w,
      (mfderiv 𝓘(ℝ, V) I (g a) t v : E) = mfderiv 𝓘(ℝ, V) I (g c) s w → b a t v = b c s w) :
    ∃ A : Canon.MatrixOneForm I M n, Canon.IsSUConnection A ∧ Canon.IsFlatConnection A ∧
      ∀ a, ∀ t ∈ U a, ∀ v, A.pullback (g a) t v = b a t v := by
  choose a t ht htx using fun x => (hcover x)
  let D : ∀ x, V ≃ₗ[ℝ] E := fun x => LinearEquiv.ofBijective
    (show V →L[ℝ] E from mfderiv 𝓘(ℝ, V) I (g (a x)) (t x)).toLinearMap (hbij _ _ (ht x))
  let A : Canon.MatrixOneForm I M n := fun x =>
    ((hlin (a x) (t x)).mk' _).comp (D x).symm.toLinearMap
  have key : ∀ c, ∀ s ∈ U c, ∀ v, A.pullback (g c) s v = b c s v := by
    intro c s hs v
    show b (a (g c s)) (t (g c s)) ((D (g c s)).symm _) = b c s v
    refine hcompat _ c _ (ht _) s hs (htx _) _ v ?_
    exact (D (g c s)).apply_symm_apply (mfderiv 𝓘(ℝ, V) I (g c) s v)
  have hsec : ∀ (x : M), ∀ y ∈ (extChartAt I x).target, ∃ c, ∃ ψ : E → V, ψ y ∈ U c ∧
      ContDiffAt ℝ ∞ ψ y ∧ ∀ᶠ z in 𝓝 y, ∀ v,
        A.pullback (extChartAt I x).symm z v = b c (ψ z) (fderiv ℝ ψ z v) := by
    intro x y hy
    set p := (extChartAt I x).symm y
    have hg0 := (hg (a p)).contMDiffAt ((hU _).mem_nhds (ht p))
    obtain ⟨ψ, hψy, hψ, he⟩ := exists_section_extChartAt hy (htx p) hg0 (hbij _ _ (ht p))
    refine ⟨a p, ψ, hψy ▸ ht p, hψ, ?_⟩
    have h1 : ∀ᶠ z in 𝓝 y, ψ z ∈ U (a p) :=
      hψ.continuousAt.preimage_mem_nhds (by rw [hψy]; exact (hU _).mem_nhds (ht p))
    have h2 : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 1 ψ z :=
      (hψ.of_le (by simp)).eventually (by simp)
    filter_upwards [h1, h2, he.eventually_nhds] with z hz hz2 hz3 v
    have hd := ((((hg (a p)).contMDiffAt ((hU _).mem_nhds hz)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp z
      (hz2.differentiableAt one_ne_zero).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq hz3
    rw [← key _ _ hz]
    show A _ (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm z v) = _
    rw [hd.mfderiv, hz3.self_of_nhds]
    rfl
  have hsm : A.IsSmooth := by
    intro x v i j y hy
    obtain ⟨c, ψ, hc, hψ, he⟩ := hsec x y hy
    obtain ⟨l, hl, hlv⟩ := exists_entries (hlin c) (hb c) i j
    refine ContDiffAt.contDiffWithinAt ?_
    refine (((hl.contDiffAt ((hU c).mem_nhds hc)).comp y hψ).clm_apply
      ((hψ.fderiv_right (m := ∞) le_rfl).clm_apply (contDiffAt_const (c := v)))).congr_of_eventuallyEq
      (he.mono fun z hz => ?_)
    exact (congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) (hz v)).trans (hlv _ _).symm
  refine ⟨A, ⟨fun x v => (hsu _ _ (ht x) _).1, fun x v => (hsu _ _ (ht x) _).2, hsm⟩, ⟨hsm, ?_⟩,
    key⟩
  intro x y hy u v
  obtain ⟨c, ψ, hc, hψ, he⟩ := hsec x y hy
  have hd : ∀ u v, Canon.directionalDerivative (A.pullback (extChartAt I x).symm) y u v =
      Canon.directionalDerivative (fun z w => b c (ψ z) (fderiv ℝ ψ z w)) y u v := fun u v => by
    ext i j
    have e : (fun z => A.pullback (extChartAt I x).symm z v i j) =ᶠ[𝓝 y]
        fun z => b c (ψ z) (fderiv ℝ ψ z v) i j := he.mono fun z hz =>
        congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) (hz v)
    exact congrArg (fun L : E →L[ℝ] ℂ => L u) e.fderiv_eq
  rw [Canon.curvature, hd, hd, he.self_of_nhds u, he.self_of_nhds v]
  exact (curvature_comp (hlin c) (hU c) (hb c) hψ hc u v).trans (hflat c _ hc _ _)

end Gauge

end

/-
Tests for `Canon.Knot.Basic`: parametrized links, their operations and isotopy.
-/
import Canon.Knot.Basic
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.FigureEightMirror
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.NonSmoothCurve
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.BorromeanEllipses
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.ComplementaryLemmas.LinkedCircles
import Canon.Lemmas.Manifold.CubicLine
import Canon.Lemmas.Manifold.TwoOriginLine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

namespace Knot

namespace Link

namespace Sanity

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-! ### The structure of a link -/

/-- A point lies on a link if and only if some component passes through it. -/
theorem mem_carrier (L : Link I M n) (x : M) : x ∈ L.carrier ↔ ∃ i t, L i t = x := by
  simp [carrier]

/-- Going around a circle any whole number of times comes back to the same point. -/
theorem apply_add_int_mul (L : Link I M n) (i : Fin n) (t : ℝ) (k : ℤ) :
    L i (t + k * (2 * Real.pi)) = L i t :=
  ((L.periodic i).int_mul k) t

/-- Two parameters have the same image exactly when they lie on the same component and differ by
a whole number of periods: the map from the disjoint union of `n` circles is injective. -/
theorem apply_eq_iff (L : Link I M n) (i j : Fin n) (s t : ℝ) :
    L i s = L j t ↔ i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  refine ⟨L.injective, ?_⟩
  rintro ⟨rfl, k, hk⟩
  have hs : s = t + k * (2 * Real.pi) := by linarith
  rw [hs, apply_add_int_mul]

/-- A component is injective on a fundamental domain of the circle. -/
theorem injOn_Ico (L : Link I M n) (i : Fin n) : Set.InjOn (L i) (Set.Ico 0 (2 * Real.pi)) := by
  intro s hs t ht h
  obtain ⟨-, k, hk⟩ := L.injective h
  have hpi := Real.pi_pos
  have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    rw [← hk]; linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by
    rw [← hk]; linarith [hs.1, ht.2]
  have h3 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
  have h4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h2 (by positivity)
  have h5 : k = 0 := by
    have h3' : k < 1 := by exact_mod_cast h3
    have h4' : -1 < k := by exact_mod_cast h4
    omega
  rw [h5] at hk
  simp only [Int.cast_zero, zero_mul] at hk
  linarith

/-- Distinct components of a link are disjoint. -/
theorem disjoint_range (L : Link I M n) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (Set.range (L i)) (Set.range (L j)) := by
  rw [Set.disjoint_left]
  rintro x ⟨s, rfl⟩ ⟨t, ht⟩
  exact hij (L.injective ht.symm).1

/-- Each component is a continuous curve. -/
theorem continuous (L : Link I M n) (i : Fin n) : Continuous (L i) := (L.contMDiff i).continuous

/-- The image of a link is compact: it is a finite union of closed curves. -/
theorem isCompact_carrier (L : Link I M n) : IsCompact L.carrier := by
  have h : L.carrier = ⋃ i, L i '' Set.Icc 0 (2 * Real.pi) := by
    ext x
    simp only [carrier, Set.mem_iUnion, Set.mem_range, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨i, t, rfl⟩
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) t 0
      refine ⟨i, t + k • (2 * Real.pi), ⟨by simpa using hk.1, by linarith [hk.2]⟩, ?_⟩
      rw [zsmul_eq_mul, apply_add_int_mul]
    · rintro ⟨i, t, -, rfl⟩
      exact ⟨i, t, rfl⟩
  rw [h]
  exact isCompact_iUnion fun i => isCompact_Icc.image (continuous L i)

/-- The empty link: there is exactly one link with no components, in any manifold. -/
def empty [IsManifold I ∞ M] [T2Space M] : Link I M 0 where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_ne_zero' i := i.elim0
  injective' i := i.elim0

/-- Any two links without components are equal. -/
theorem eq_empty [IsManifold I ∞ M] [T2Space M] (L : Link I M 0) : L = empty := by
  ext i
  exact i.elim0

/-- The image of the empty link is the empty set. -/
theorem carrier_empty (L : Link I M 0) : L.carrier = ∅ := by
  simp [carrier]

/-! ### Sublinks, components, relabelling -/

/-- The components of a sublink are the chosen components of the link. -/
theorem sublink_apply {m : ℕ} (L : Link I M n) (f : Fin m ↪ Fin n) (j : Fin m) (t : ℝ) :
    L.sublink f j t = L (f j) t := rfl

/-- Numbering a sublink through a permutation of its labels relabels it: sublinks depend on the
subset of components only up to relabelling. -/
theorem sublink_trans_perm {m : ℕ} (L : Link I M n) (f : Fin m ↪ Fin n)
    (σ : Equiv.Perm (Fin m)) : L.sublink (σ.toEmbedding.trans f) = (L.sublink f).reindex σ := rfl

/-- A sublink lies on the link. -/
theorem carrier_sublink_subset {m : ℕ} (L : Link I M n) (f : Fin m ↪ Fin n) :
    (L.sublink f).carrier ⊆ L.carrier := by
  intro x hx
  rw [mem_carrier] at hx ⊢
  obtain ⟨j, t, rfl⟩ := hx
  exact ⟨f j, t, rfl⟩

/-- The sublink along the identity of the index set is the link itself: all components are kept,
with their labels. -/
theorem sublink_refl (L : Link I M n) : L.sublink (Function.Embedding.refl (Fin n)) = L := rfl

/-- A sublink of a sublink is a sublink of the link: the one along the composite injection of
index sets. -/
theorem sublink_sublink {m l : ℕ} (L : Link I M n) (f : Fin m ↪ Fin n) (g : Fin l ↪ Fin m) :
    (L.sublink f).sublink g = L.sublink (g.trans f) := rfl

/-- Sublinks formed by disjoint sets of components do not meet: the components of a link are
pairwise disjoint, so a link is the disjoint union of such sublinks. -/
theorem disjoint_carrier_sublink {m l : ℕ} (L : Link I M n) (f : Fin m ↪ Fin n)
    (g : Fin l ↪ Fin n) (h : Disjoint (Set.range f) (Set.range g)) :
    Disjoint (L.sublink f).carrier (L.sublink g).carrier := by
  rw [Set.disjoint_left]
  intro x hf hg
  rw [mem_carrier] at hf hg
  obtain ⟨j, s, rfl⟩ := hf
  obtain ⟨k, t, hk⟩ := hg
  have hjk : g k = f j := (L.injective hk).1
  exact Set.disjoint_left.1 h (Set.mem_range_self j) ⟨k, hjk⟩

/-- The `i`-th component, as a knot, is the `i`-th curve of the link. -/
theorem component_apply (L : Link I M n) (i : Fin n) (t : ℝ) : L.component i 0 t = L i t := rfl

/-- The image of the `i`-th component is the image of the `i`-th curve. -/
theorem carrier_component (L : Link I M n) (i : Fin n) :
    (L.component i).carrier = Set.range (L i) := by
  ext x
  rw [mem_carrier]
  constructor
  · rintro ⟨j, t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨0, t, rfl⟩

/-- A link is the union of its components. -/
theorem carrier_eq_iUnion_component (L : Link I M n) :
    L.carrier = ⋃ i, (L.component i).carrier := by
  simp only [carrier_component]
  rfl

/-- A knot is its only component. -/
theorem component_zero (K : Link I M 1) : K.component 0 = K := by
  ext i t
  have : i = 0 := Subsingleton.elim _ _
  subst this
  rfl

/-- The `j`-th component of the relabelled link is the `σ j`-th component of the link. -/
theorem reindex_apply (L : Link I M n) (σ : Equiv.Perm (Fin n)) (j : Fin n) (t : ℝ) :
    L.reindex σ j t = L (σ j) t := rfl

/-- Relabelling by the identity changes nothing. -/
theorem reindex_one (L : Link I M n) : L.reindex 1 = L := by
  ext i t
  rfl

/-- Relabelling twice is relabelling by the product. -/
theorem reindex_reindex (L : Link I M n) (σ τ : Equiv.Perm (Fin n)) :
    (L.reindex σ).reindex τ = L.reindex (σ * τ) := by
  ext i t
  rfl

/-- Relabelling the components does not change the image. -/
theorem carrier_reindex (L : Link I M n) (σ : Equiv.Perm (Fin n)) :
    (L.reindex σ).carrier = L.carrier := by
  ext x
  simp only [mem_carrier, reindex_apply]
  constructor
  · rintro ⟨j, t, rfl⟩
    exact ⟨σ j, t, rfl⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨σ.symm i, t, by simp⟩

/-! ### Orientation reversal -/

/-- A reversed component runs through the same curve backwards, the others are unchanged. -/
theorem reorient_apply (L : Link I M n) (ε : Fin n → Bool) (i : Fin n) (t : ℝ) :
    L.reorient ε i t = if ε i then L i (-t) else L i t := by
  cases h : ε i <;> simp [reorient, flip, h]

/-- Every component of the reverse link runs backwards. -/
theorem reverse_apply (L : Link I M n) (i : Fin n) (t : ℝ) : L.reverse i t = L i (-t) := rfl

/-- Reversing no component changes nothing. -/
theorem reorient_false (L : Link I M n) : L.reorient (fun _ => false) = L := by
  ext i t
  rfl

/-- Two reversals compose: a component is reversed in the end if it was reversed exactly once. -/
theorem reorient_reorient (L : Link I M n) (ε ε' : Fin n → Bool) :
    (L.reorient ε).reorient ε' = L.reorient fun i => xor (ε i) (ε' i) := by
  ext i t
  change L i (flip (ε i) (flip (ε' i) t)) = L i (flip (xor (ε i) (ε' i)) t)
  cases ε i <;> cases ε' i <;> simp [flip]

/-- The reverse of the reverse is the link itself. -/
theorem reverse_reverse (L : Link I M n) : L.reverse.reverse = L := by
  ext i t
  change L i (- -t) = L i t
  rw [neg_neg]

/-- A link with at least one component is not its own reverse. -/
theorem reverse_ne (L : Link I M (n + 1)) : L.reverse ≠ L := by
  intro h
  have h1 : L 0 (-1) = L 0 1 := congrArg (fun K : Link I M (n + 1) => K 0 1) h
  obtain ⟨-, k, hk⟩ := L.injective h1
  have hpi := Real.pi_gt_three
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have h2 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
    nlinarith
  · subst hk0
    norm_num at hk
  · have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith

/-- Reversal changes the orientation: no orientation-preserving change of parameter (a continuous
strictly increasing map of the line) turns a component of a link into the same component of the
reverse link. -/
theorem reverse_ne_reparam (L : Link I M n) (i : Fin n) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hmono : StrictMono φ) : ¬ ∀ t, L.reverse i t = L i (φ t) := by
  intro h
  have key : ∀ t, ∃ k : ℤ, -t - φ t = k * (2 * Real.pi) := fun t => (L.injective (h t)).2
  choose k hk using key
  have hpi := Real.pi_pos
  have hjump : ∀ u > 0, 2 * Real.pi - u ≤ φ u - φ 0 := by
    intro u hu
    have h1 := hmono hu
    have h2 := hk 0
    have h3 := hk u
    have h4 : (k u : ℝ) < k 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonneg (sub_nonneg.2 hcon) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have h5 : (k u : ℝ) + 1 ≤ k 0 := by exact_mod_cast h4
    nlinarith
  have hcont : Filter.Tendsto (fun u => φ u - φ 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun u => φ u - φ 0) (nhds 0) (nhds (φ 0 - φ 0)) :=
      (hφ.tendsto 0).sub tendsto_const_nhds
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0), Real.pi ≤ φ u - φ 0 := by
    have h1 : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0), u < Real.pi :=
      nhdsWithin_le_nhds (Iio_mem_nhds hpi)
    filter_upwards [h1, self_mem_nhdsWithin] with u hu1 hu2
    have := hjump u hu2
    linarith
  have := ge_of_tendsto hcont hev
  linarith

/-- Reversal commutes with passing to a sublink. -/
theorem reverse_sublink {m : ℕ} (L : Link I M n) (f : Fin m ↪ Fin n) :
    (L.sublink f).reverse = L.reverse.sublink f := rfl

/-- Reversing components commutes with relabelling, the choice of components being relabelled
too. -/
theorem reorient_reindex (L : Link I M n) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    (L.reindex σ).reorient ε = (L.reorient fun i => ε (σ.symm i)).reindex σ := by
  ext j t
  change L (σ j) (flip (ε j) t) = L (σ j) (flip (ε (σ.symm (σ j))) t)
  rw [Equiv.symm_apply_apply]

/-- Reversing components does not change the image. -/
theorem carrier_reorient (L : Link I M n) (ε : Fin n → Bool) :
    (L.reorient ε).carrier = L.carrier := by
  ext x
  simp only [mem_carrier]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, flip (ε i) t, rfl⟩
  · rintro ⟨i, t, rfl⟩
    refine ⟨i, flip (ε i) t, ?_⟩
    change L i (flip (ε i) (flip (ε i) t)) = L i t
    rw [flip_flip]

/-- The reverse link has the same image. -/
theorem carrier_reverse (L : Link I M n) : L.reverse.carrier = L.carrier := carrier_reorient L _

end General

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-! ### The ambient space of a link is a Hausdorff smooth manifold -/

/-- **Links live in Hausdorff smooth manifolds only**: a charted space carries the empty link, the
one link that asks nothing of any curve, exactly when its charts are smoothly compatible and it
is a Hausdorff space. -/
theorem nonempty_link_zero_iff : Nonempty (Link I M 0) ↔ IsManifold I ∞ M ∧ T2Space M := by
  constructor
  · rintro ⟨L⟩
    exact ⟨L.isManifold, L.t2Space⟩
  · rintro ⟨_, _⟩
    exact ⟨empty⟩

/-- The line with two origins, whose charts are smoothly compatible, carries no link: it is not a
Hausdorff space. -/
theorem isEmpty_link_twoOriginLine (n : ℕ) :
    IsEmpty (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) TwoOriginLine n) :=
  ⟨fun L => TwoOriginLine.not_t2Space L.t2Space⟩

/-- The line charted by `x ↦ x` and by `x ↦ x ^ 3`, a Hausdorff space, carries no link: the change
of charts, the cube root, is not smooth. -/
theorem isEmpty_link_cubicLine (n : ℕ) : IsEmpty (Link 𝓘(ℝ, ℝ) Manifold.CubicLine n) :=
  ⟨fun L => Manifold.not_hasGroupoid_cubicLine (r := ∞) (by simp) L.isManifold.toHasGroupoid⟩

/-- The image of a link is a closed subset of the ambient manifold: it is compact, and the
ambient manifold is a Hausdorff space. -/
theorem isClosed_carrier (L : Link I M n) : IsClosed L.carrier :=
  have := L.t2Space
  (isCompact_carrier L).isClosed

/-- Smoothness of a link does not depend on the charts: read in any chart of the maximal atlas
of the ambient manifold, each component is a smooth curve where the chart is defined. -/
theorem contDiffOn_extend_comp (L : Link I M n) (i : Fin n) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (e.extend I ∘ L i) (L i ⁻¹' e.source) := by
  have h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (e.extend I ∘ L i) (L i ⁻¹' e.source) :=
    (e.contMDiffOn_extend he).comp (L.contMDiff i).contMDiffOn fun _ ht => ht
  exact contMDiffOn_iff_contDiffOn.1 h

/-- The velocity of a link does not depend on the charts either: read in any chart of the maximal
atlas of the ambient manifold, the velocity of each component vanishes nowhere. -/
theorem deriv_extend_comp_ne_zero (L : Link I M n) (i : Fin n) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {t : ℝ} (ht : L i t ∈ e.source) :
    deriv (e.extend I ∘ L i) t ≠ 0 := by
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  have hemd : e.MDifferentiable I I :=
    ⟨fun x hx => (mdifferentiableAt_of_mem_maximalAtlas he1 hx).mdifferentiableWithinAt,
      fun x hx => (mdifferentiableAt_symm_of_mem_maximalAtlas he1 hx).mdifferentiableWithinAt⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (L i) t := (L.contMDiff i).mdifferentiable (by simp) t
  have h2 : MDifferentiableAt I I e (L i t) := hemd.mdifferentiableAt ht
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (e ∘ L i) t =
      (mfderiv I I e (L i t)).comp (mfderiv 𝓘(ℝ, ℝ) I (L i) t) := mfderiv_comp t h2 h1
  have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (I ∘ (e ∘ L i)) t =
      (mfderiv I 𝓘(ℝ, E) I (e (L i t))).comp (mfderiv 𝓘(ℝ, ℝ) I (e ∘ L i) t) :=
    mfderiv_comp t I.mdifferentiableAt (h2.comp t h1)
  intro h0
  have h5 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (I ∘ (e ∘ L i)) t = 0 := by
    have h6 : (I ∘ (e ∘ L i)) = e.extend I ∘ L i := rfl
    rw [h6, mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h0,
      ContinuousLinearMap.toSpanSingleton_zero]
    rfl
  rw [h4, I.hasMFDerivAt.mfderiv, h3] at h5
  apply L.mfderiv_ne_zero i t
  refine ContinuousLinearMap.ext fun v => ?_
  apply hemd.mfderiv_injective ht
  have h7 : (mfderiv I I e (L i t)) ((mfderiv 𝓘(ℝ, ℝ) I (L i) t) v) = 0 :=
    congrArg (fun φ => φ v) h5
  rw [h7]
  exact (map_zero _).symm

end Ambient

section Euclidean

/-! ### Links in a normed space: the source's description, and curves that are not links -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- In a normed space a family of curves is a link exactly when the curves are smooth and
`2π`-periodic, their velocity vanishes nowhere, and they are injective modulo the period with
pairwise disjoint images: the description of a knot by smooth periodic coordinate functions. -/
theorem exists_link_iff (γ : Fin n → ℝ → F) :
    (∃ L : Link 𝓘(ℝ, F) F n, ∀ i t, L i t = γ i t) ↔
      (∀ i, ContDiff ℝ ∞ (γ i)) ∧ (∀ i, Function.Periodic (γ i) (2 * Real.pi)) ∧
        (∀ i t, deriv (γ i) t ≠ 0) ∧
          ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  constructor
  · rintro ⟨L, hL⟩
    have h : (fun i => L i) = γ := by
      funext i t
      exact hL i t
    subst h
    exact ⟨L.contDiff, L.periodic, L.deriv_ne_zero, fun i j s t => L.injective⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨ofContDiff γ h1 h2 h3 h4, fun i t => rfl⟩

/-- **In `ℝ³` a parametrized knot is the source's**: a curve in `ℝ³` is a parametrized knot exactly
when it is smooth and `2π`-periodic, that is, a smooth map of the circle `ℝ / 2πℤ`, its tangent
vector vanishes nowhere, and it is injective on the circle. -/
theorem exists_knot_iff (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, ∀ t, K 0 t = γ t) ↔
      ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧ (∀ t, deriv γ t ≠ 0) ∧
        ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  rw [show (∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, K 0 t = γ t) ↔ ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        ∀ (i : Fin 1) t, K i t = γ t from
    exists_congr fun K => ⟨fun h i t => by rw [Subsingleton.elim i 0]; exact h t, fun h => h 0⟩,
    exists_link_iff fun _ : Fin 1 => γ]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1 0, h2 0, h3 0, fun s t h => (h4 0 0 s t h).2⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨fun _ => h1, fun _ => h2, fun _ => h3,
      fun i j s t h => ⟨Subsingleton.elim i j, h4 s t h⟩⟩⟩

/-- A circle run through twice is not a knot: the map from the circle is not injective. -/
theorem not_link_double_circle :
    ¬ ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, K 0 t = !₂[Real.cos (2 * t), Real.sin (2 * t), 0] := by
  rintro ⟨K, hK⟩
  have h : K 0 0 = K 0 Real.pi := by
    rw [hK, hK]
    simp
  obtain ⟨-, k, hk⟩ := K.injective h
  have hpi := Real.pi_pos
  have h1 : (2 * (k : ℝ) + 1) * Real.pi = 0 := by linarith
  have h2 : (2 * (k : ℝ) + 1) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hpi.ne'
  have h3 : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

/-- The curve of the source's isotopy example at the parameter value `u = 1`, where it stops
being a knot: `t ↦ ((1 + cos 3t) cos 2t, (1 + cos 3t) sin 2t, sin 3t)` passes three times
through the origin. -/
theorem not_link_singular_trefoil :
    ¬ ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, K 0 t = !₂[(1 + Real.cos (3 * t)) * Real.cos (2 * t),
        (1 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)] := by
  rintro ⟨K, hK⟩
  have h : K 0 (Real.pi / 3) = K 0 Real.pi := by
    rw [hK, hK]
    have h1 : 3 * (Real.pi / 3) = Real.pi := by ring
    have h2 : Real.cos (3 * Real.pi) = -1 := by
      have : 3 * Real.pi = Real.pi + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi, Real.cos_pi]
    have h3 : Real.sin (3 * Real.pi) = 0 := by
      have : 3 * Real.pi = Real.pi + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi, Real.sin_pi]
    rw [h1, h2, h3, Real.cos_pi, Real.sin_pi]
    simp
  obtain ⟨-, k, hk⟩ := K.injective h
  have hpi := Real.pi_pos
  have h1 : (3 * (k : ℝ) + 1) * Real.pi = 0 := by linarith
  have h2 : (3 * (k : ℝ) + 1) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hpi.ne'
  have h3 : (3 * k + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

/-- A helix is not a knot: it does not close up. -/
theorem not_link_helix :
    ¬ ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, K 0 t = !₂[Real.cos t, Real.sin t, t] := by
  rintro ⟨K, hK⟩
  have h := K.periodic 0 0
  rw [hK, hK] at h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp at h2

/-- Two circles that touch in a point do not form a link. -/
theorem not_link_touching_circles :
    ¬ ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t, L 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
        ∀ t, L 1 t = !₂[2 + Real.cos t, Real.sin t, 0] := by
  rintro ⟨L, h0, h1⟩
  have h : L 0 0 = L 1 Real.pi := by
    rw [h0, h1]
    simp
    norm_num
  exact absurd (L.injective h).1 (by decide)

/-- The astroid `t ↦ (cos³ t, sin³ t, 0)` is a smooth closed curve without double points, but not
a knot: its velocity vanishes at the cusps. -/
theorem not_link_astroid :
    ¬ ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, K 0 t = !₂[Real.cos t ^ 3, Real.sin t ^ 3, 0] := by
  rintro ⟨K, hK⟩
  apply K.deriv_ne_zero 0 0
  have hd : DifferentiableAt ℝ (K 0) 0 := (K.contDiff 0).differentiable (by simp) 0
  ext i
  rw [deriv_euclidean_apply hd i]
  have hfun : (fun x => K 0 x i) = fun x => (!₂[Real.cos x ^ 3, Real.sin x ^ 3, 0] :
      EuclideanSpace ℝ (Fin 3)) i := by
    funext x
    rw [hK]
  rw [hfun]
  fin_cases i
  · simp
  · simp
  · simp

/-- A closed curve without double points and with nowhere vanishing velocity that is only once
continuously differentiable is not a knot: smooth means infinitely differentiable. -/
theorem not_link_roughCircle :
    ¬ ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, K 0 t = !₂[Real.cos t, Real.sin t, Real.sin t * |Real.sin t|] := by
  rintro ⟨K, hK⟩
  have h : K 0 = roughCircle := funext hK
  exact not_contDiff_roughCircle (h ▸ K.contDiff 0)

end Euclidean

section Standard

/-! ### The examples of the source -/

/-- The plane circle of the source is a knot: the unknot runs through `(cos t, sin t, 0)`. -/
theorem unknot_apply (t : ℝ) : unknot 0 t = !₂[Real.cos t, Real.sin t, 0] := rfl

/-- The image of the unknot is the unit circle of the plane `z = 0`. -/
theorem carrier_unknot :
    unknot.carrier = {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} := by
  ext p
  simp only [carrier, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, t, rfl⟩
    change (unknotCurve t) 0 ^ 2 + (unknotCurve t) 1 ^ 2 = 1 ∧ (unknotCurve t) 2 = 0
    simp [unknotCurve]
  · rintro ⟨h1, h2⟩
    have h1' : p 0 ^ 2 + p 1 ^ 2 = 1 := h1
    refine ⟨0, Complex.arg ⟨p 0, p 1⟩, ?_⟩
    change unknotCurve _ = p
    have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h1', Real.sqrt_one]
    have hc := Complex.cos_arg (x := ⟨p 0, p 1⟩) (by
      intro h0; rw [h0] at hn; simp at hn)
    have hs := Complex.sin_arg (⟨p 0, p 1⟩ : ℂ)
    rw [hn] at hc hs
    ext i
    fin_cases i
    · simp [unknotCurve, hc]
    · simp [unknotCurve, hs]
    · simp [unknotCurve, h2]

/-- The trefoil of the source is a knot: the left trefoil runs through
`((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`. -/
theorem leftTrefoil_apply (t : ℝ) :
    leftTrefoil 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
      (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)] := rfl

/-- The two components of the Hopf link. -/
theorem hopfLink_apply (t : ℝ) :
    hopfLink 0 t = !₂[Real.cos t, Real.sin t, 0] ∧
      hopfLink 1 t = !₂[1 + Real.cos t, 0, Real.sin t] :=
  ⟨rfl, rfl⟩

/-- The trivial link: its `i`-th component is the unit circle of the plane `z = 0` with centre
`(3 i, 0, 0)`, run counterclockwise. -/
theorem unlink_apply (n : ℕ) (i : Fin n) (t : ℝ) :
    unlink n i t = !₂[3 * (i : ℝ) + Real.cos t, Real.sin t, 0] := rfl

/-- The figure-eight knot runs through `((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)`. -/
theorem figureEight_apply (t : ℝ) :
    figureEight 0 t = !₂[(2 + Real.cos (2 * t)) * Real.cos (3 * t),
      (2 + Real.cos (2 * t)) * Real.sin (3 * t), Real.sin (4 * t)] := rfl

/-- The mirror image of a link changes the sign of the third coordinate of every point. -/
theorem mirror_apply {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    L.mirror i t = !₂[L i t 0, L i t 1, -(L i t 2)] := rfl

/-- Reversal and mirror image commute: the two symmetries of links generate at most a group
`ℤ/2 × ℤ/2`. -/
theorem reverse_mirror {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.reverse.mirror = L.mirror.reverse := rfl

/-- The second component of the Hopf link, as a knot, is the circle `(1 + cos t, 0, sin t)`. -/
theorem component_hopfLink (t : ℝ) :
    hopfLink.component 1 0 t = !₂[1 + Real.cos t, 0, Real.sin t] := rfl

/-- The first component of the Hopf link is the unknot. -/
theorem component_hopfLink_zero : hopfLink.component 0 = unknot := by
  ext i t
  rfl

/-- The sublink of the three-component unlink formed by its third and first circles, in this
order: its first component is the circle with centre `(6, 0, 0)`, its second the circle with
centre `(0, 0, 0)`. -/
theorem sublink_unlink (t : ℝ) :
    (unlink 3).sublink ⟨![2, 0], by decide⟩ 0 t = !₂[6 + Real.cos t, Real.sin t, 0] ∧
      (unlink 3).sublink ⟨![2, 0], by decide⟩ 1 t = !₂[Real.cos t, Real.sin t, 0] := by
  constructor
  · change unlinkCurve 2 t = _
    simp [unlinkCurve]
    norm_num
  · change unlinkCurve 0 t = _
    simp [unlinkCurve]

/-- A sublink of a trivial link is trivial: the first `n` components of the trivial link with
`n + 1` components form the trivial link with `n` components. -/
theorem sublink_unlink_castSucc (n : ℕ) :
    (unlink (n + 1)).sublink Fin.castSuccEmb = unlink n := by
  ext i t
  rfl

/-- A sublink can be a proper part of the link: the first circle of the Hopf link, as a sublink,
does not pass through the point `(2, 0, 0)` of the second circle. -/
theorem sublink_hopfLink_carrier_ne :
    (hopfLink.sublink ⟨![0], Function.injective_of_subsingleton _⟩).carrier ≠
      hopfLink.carrier := by
  intro h
  have hmem : (!₂[2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ hopfLink.carrier := by
    rw [mem_carrier]
    refine ⟨1, 0, ?_⟩
    rw [(hopfLink_apply 0).2, Real.cos_zero, Real.sin_zero]
    norm_num
  rw [← h, mem_carrier] at hmem
  obtain ⟨j, t, ht⟩ := hmem
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h0 : hopfLink 0 t = !₂[2, 0, 0] := ht
  rw [(hopfLink_apply t).1] at h0
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h0
  simp only [Matrix.cons_val_zero] at h1
  linarith [Real.cos_le_one t]

/-- Relabelling the three-component unlink by the rotation `0 ↦ 1 ↦ 2 ↦ 0`: the component with
label `0` of the result is the circle with centre `(3, 0, 0)`, the old component `1`. -/
theorem reindex_unlink (t : ℝ) :
    (unlink 3).reindex (finRotate 3) 0 t = !₂[3 + Real.cos t, Real.sin t, 0] := by
  change unlinkCurve 1 t = _
  simp [unlinkCurve]

/-- Reversing the first component of the Hopf link and keeping the second. -/
theorem reorient_hopfLink (t : ℝ) :
    hopfLink.reorient ![true, false] 0 t = !₂[Real.cos t, -Real.sin t, 0] ∧
      hopfLink.reorient ![true, false] 1 t = !₂[1 + Real.cos t, 0, Real.sin t] := by
  constructor
  · change hopfCurve 0 (-t) = _
    simp [hopfCurve]
  · rfl

/-- The reverse of the unknot runs through the circle clockwise. -/
theorem reverse_unknot (t : ℝ) : unknot.reverse 0 t = !₂[Real.cos t, -Real.sin t, 0] := by
  change unknotCurve (-t) = _
  simp [unknotCurve]

end Standard

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-! ### Isotopy and equivalence -/

/-- Isotopy of parametrized links is an equivalence relation. -/
theorem isotopic_equivalence :
    Equivalence (IsotopicB : Link I M n → Link I M n → Prop) := Link.isotopic_equivalence

/-- Any two members of a smooth family of links are isotopic: the parameter interval of an
isotopy and the position of the two links on it do not matter. -/
theorem isotopic_of_family (F : ℝ → Link I M n)
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => F p.1 i p.2) (a b : ℝ) :
    (F a).IsotopicB (F b) := isotopic_of_isSmoothFamily hF a b

/-- A smooth family of links over any interval is an isotopy between any two of its members: the
family `F u` only has to depend smoothly on `(u, t)` for `u` in an interval `J` of the real line
(open, closed or half-open, bounded or not). -/
theorem isotopic_of_family_on (J : Set ℝ) (hJ : J.OrdConnected) (F : ℝ → Link I M n)
    (hF : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ => F p.1 i p.2)
      (J ×ˢ Set.univ)) (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) : (F a).IsotopicB (F b) :=
  isotopic_of_contMDiffOn_family hJ hF ha hb

/-- A change of parameter by orientation-preserving diffeomorphisms of the circles (smooth maps
`φ i` of the line with positive derivative that commute with the translation by `2π`) gives an
isotopic link: isotopy classes of parametrized links are oriented links. -/
theorem isotopic_of_reparam (L L' : Link I M n) (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (h : ∀ i t, L' i t = L i (φ i t)) : L.IsotopicB L' :=
  Link.isotopic_of_reparam φ hφ hpos hper h

/-- Moving the base point of each circle gives an isotopic link. -/
theorem isotopic_shift (L L' : Link I M n) (c : Fin n → ℝ) (h : ∀ i t, L' i t = L i (t + c i)) :
    L.IsotopicB L' := Link.isotopic_shift c h

/-- Isotopic links have isotopic sublinks, in particular isotopic components. -/
theorem isotopic_sublink {m : ℕ} (L L' : Link I M n) (h : L.IsotopicB L') (f : Fin m ↪ Fin n) :
    (L.sublink f).IsotopicB (L'.sublink f) := h.sublink f

/-- The reverses of isotopic links are isotopic. -/
theorem isotopic_reverse (L L' : Link I M n) (h : L.IsotopicB L') :
    L.reverse.IsotopicB L'.reverse := h.reverse

/-- Equivalence of oriented links is an equivalence relation. -/
theorem equivalent_equivalence :
    Equivalence (Equivalent : Link I M n → Link I M n → Prop) := Link.equivalent_equivalence

/-- Equivalence of unoriented links is an equivalence relation. -/
theorem unorientedEquivalent_equivalence :
    Equivalence (UnorientedEquivalent : Link I M n → Link I M n → Prop) :=
  Link.unorientedEquivalent_equivalence

/-- Isotopic parametrized links are equivalent as oriented links, and links equivalent as
oriented links are equivalent as unoriented links. -/
theorem isotopic_imp_equivalent_imp_unorientedEquivalent (L L' : Link I M n) :
    (L.IsotopicB L' → L.Equivalent L') ∧ (L.Equivalent L' → L.UnorientedEquivalent L') :=
  ⟨IsotopicB.equivalent, Equivalent.unorientedEquivalent⟩

/-- Relabelling the components gives an equivalent oriented link. -/
theorem equivalent_reindex (L : Link I M n) (σ : Equiv.Perm (Fin n)) :
    (L.reindex σ).Equivalent L := (Link.equivalent_reindex L σ).symm

/-- Reversing some components gives an equivalent unoriented link. -/
theorem unorientedEquivalent_reorient (L : Link I M n) (ε : Fin n → Bool) :
    (L.reorient ε).UnorientedEquivalent L := (Link.unorientedEquivalent_reorient L ε).symm

/-- For knots, equivalence as oriented links is isotopy of parametrized knots. -/
theorem equivalent_iff_isotopic (K K' : Link I M 1) : K.Equivalent K' ↔ K.IsotopicB K' :=
  Link.equivalent_iff_isotopic

/-- Two knots are equivalent as unoriented knots exactly when one is isotopic to the other or
to its reverse. -/
theorem unorientedEquivalent_iff (K K' : Link I M 1) :
    K.UnorientedEquivalent K' ↔ K.IsotopicB K' ∨ K.reverse.IsotopicB K' :=
  Link.unorientedEquivalent_iff

end Isotopy

section Examples

/-! ### Isotopy and equivalence of the source's examples -/

/-- The isotopy example of the source: for every `u > 1` the curve
`t ↦ ((u + cos 3t) cos 2t, (u + cos 3t) sin 2t, sin 3t)` is a knot isotopic to the trefoil, which
is the member `u = 2` of this family. -/
theorem isotopic_trefoilFamily (u : ℝ) (hu : 1 < u) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, K 0 t = !₂[(u + Real.cos (3 * t)) * Real.cos (2 * t),
        (u + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)]) ∧
        leftTrefoil.IsotopicB K := by
  refine ⟨ofContDiff (fun _ => trefoilFamily u) (fun _ => contDiff_trefoilFamily u)
    (fun _ => periodic_trefoilFamily u) (fun _ => deriv_trefoilFamily_ne_zero hu)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, trefoilFamily_injective hu h⟩), fun t => rfl, ?_⟩
  have hpos : ∀ a ∈ Set.Icc (0 : ℝ) 1, 1 < 2 + a * (u - 2) := by
    intro a ha
    have h1 : 0 ≤ a * (u - 1) := mul_nonneg ha.1 (by linarith)
    rcases le_total a (1 / 2) with h | h
    · linarith [ha.2]
    · have h2 : 0 ≤ (a - 1 / 2) * (u - 1) := mul_nonneg (by linarith) (by linarith)
      linarith [ha.2]
  refine isotopic_of_curveFamily _ _ (fun a _ t => trefoilFamily (2 + a * (u - 2)) t) ?_ ?_ ?_ ?_
    ?_ ?_
  · intro i
    exact contDiff_trefoilFamily_uncurry.comp
      ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
  · intro a _ i
    exact periodic_trefoilFamily _
  · intro a ha i t
    exact deriv_trefoilFamily_ne_zero (hpos a ha) t
  · intro a ha i j x y h
    exact ⟨Subsingleton.elim i j, trefoilFamily_injective (hpos a ha) h⟩
  · intro i t
    have h : (2 : ℝ) + 0 * (u - 2) = 2 := by ring
    change trefoilFamily (2 + 0 * (u - 2)) t = trefoilFamily 2 t
    rw [h]
  · intro i t
    have h : (2 : ℝ) + 1 * (u - 2) = u := by ring
    change trefoilFamily (2 + 1 * (u - 2)) t = trefoilFamily u t
    rw [h]

/-- The trefoil is knotted: it is not isotopic to the plane circle. -/
theorem not_isotopic_leftTrefoil_unknot : ¬ leftTrefoil.IsotopicB unknot :=
  Knot.not_isotopic_leftTrefoil_unknot

/-- The second isotopy example of the source: the figure-eight knot is isotopic to its mirror
image. -/
theorem isotopic_figureEight_mirror : figureEight.IsotopicB figureEight.mirror :=
  Knot.figureEight_isotopic_mirror

/-- The Hopf link is not isotopic to the trivial link with two components. -/
theorem not_isotopic_hopfLink_unlink : ¬ hopfLink.IsotopicB (unlink 2) :=
  Knot.not_isotopic_hopfLink_unlink

/-- Isotopy is ambient isotopy: two links in a finite-dimensional space are isotopic exactly when
a smooth family of diffeomorphisms of the space, starting at the identity, carries at time `1`
each component of the first to the corresponding component of the second. -/
theorem isotopic_iff_smoothAmbientIsotopic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (L L' : Link 𝓘(ℝ, E) E n) :
    L.IsotopicB L' ↔
      SmoothAmbientIsotopic 𝓘(ℝ, E) (fun p : Fin n × ℝ => L p.1 p.2) fun p => L' p.1 p.2 :=
  Link.isotopic_iff_smoothAmbientIsotopic

/-- Isotopy is ambient equivalence: two links in a finite-dimensional space are isotopic exactly
when an orientation-preserving diffeomorphism `ψ` of the space (its Jacobian determinant is
positive) and orientation-preserving diffeomorphisms `φ i` of the circles (smooth maps of the
line with positive derivative that commute with the translation by `2π`) make the squares
`ψ ∘ L i = L' i ∘ φ i` commute. -/
theorem isotopic_iff_ambientEquivalent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (L L' : Link 𝓘(ℝ, E) E n) :
    L.IsotopicB L' ↔ ∃ (φ : Fin n → ℝ → ℝ) (ψ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E),
      (∀ i, ContDiff ℝ ∞ (φ i)) ∧ (∀ i t, 0 < deriv (φ i) t) ∧
      (∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) ∧
      (∀ x, 0 < (fderiv ℝ ψ x).det) ∧ ∀ i t, ψ (L i t) = L' i (φ i t) :=
  Link.isotopic_iff_exists_diffeomorph

/-- An unoriented link is its image: two links in a normed space with the same image are
equivalent as unoriented links. -/
theorem unorientedEquivalent_of_carrier_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (L L' : Link 𝓘(ℝ, E) E n) (h : L.carrier = L'.carrier) : L.UnorientedEquivalent L' :=
  Link.unorientedEquivalent_of_carrier_eq L L' h

/-- An oriented link is its image with a direction on each component: two links in a normed space
with the same image, the second running through each of its components in the direction of the
first at one point, are equivalent as oriented links. -/
theorem equivalent_of_carrier_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (L L' : Link 𝓘(ℝ, E) E n) (h : L.carrier = L'.carrier)
    (horient : ∀ i, ∃ j s t, L' i s = L j t ∧ ∃ c : ℝ, 0 < c ∧ deriv (L' i) s = c • deriv (L j) t) :
    L.Equivalent L' :=
  Link.equivalent_of_carrier_eq L L' h horient

/-- The trefoil is invertible: it is isotopic to its reverse. -/
theorem isotopic_leftTrefoil_reverse : leftTrefoil.IsotopicB leftTrefoil.reverse :=
  Knot.leftTrefoil_isotopic_reverse

/-- The figure-eight knot is invertible: it is isotopic to its reverse. -/
theorem isotopic_figureEight_reverse : figureEight.IsotopicB figureEight.reverse :=
  Knot.figureEight_isotopic_reverse

/-- The figure-eight knot is fully symmetric: it is isotopic to its mirror image
(`isotopic_figureEight_mirror`), to its reverse and to the reverse of its mirror image. -/
theorem isotopic_figureEight_mirror_reverse : figureEight.IsotopicB figureEight.mirror.reverse :=
  Knot.figureEight_isotopic_mirror_reverse

/-- Each component of the Hopf link, taken alone, is an unknot: the first is the plane circle
(`component_hopfLink_zero`), and the second is isotopic to it, by a quarter turn about the first
coordinate axis followed by a translation. -/
theorem isotopic_component_hopfLink_one : (hopfLink.component 1).IsotopicB unknot := by
  have h : hopfLink.component 1
      = (unknot.mapEquiv (rotX (Real.pi / 2))).translate !₂[1, 0, 0] := by
    ext i t j
    show hopfCurve 1 t j
      = rotX (Real.pi / 2) (unknotCurve t) j + (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) j
    fin_cases j <;> simp [hopfCurve, unknotCurve, rotX_apply, add_comm]
  rw [h]
  exact (translate_isotopic _ _).trans (isotopic_mapEquiv_rotX unknot _).symm

/-- The Hopf link is isotopic to its reverse, in which both components run backwards; reversing
only one of them gives another oriented link (`unorientedEquivalent_not_equivalent`). -/
theorem isotopic_hopfLink_reverse : hopfLink.IsotopicB hopfLink.reverse :=
  Knot.hopfLink_isotopic_reverse

/-- Equivalence of oriented links is coarser than isotopy of parametrized links: the link formed
by the trefoil and a distant round circle is equivalent to itself with the two labels exchanged,
but no isotopy exchanges the labels, because the trefoil is knotted. -/
theorem equivalent_not_isotopic :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t, L 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)]) ∧
        (∀ t, L 1 t = !₂[10 + Real.cos t, Real.sin t, 0]) ∧
          L.Equivalent (L.reindex (Equiv.swap 0 1)) ∧
            ¬ L.IsotopicB (L.reindex (Equiv.swap 0 1)) := by
  have hne : ∀ s t, trefoilCurve s ≠ xyCircle 10 t := by
    intro s t h
    have h0 : (2 + Real.cos (3 * s)) * Real.cos (2 * s) = 10 + Real.cos t :=
      congrFun (congrArg WithLp.ofLp h) 0
    nlinarith [Real.cos_le_one (3 * s), Real.neg_one_le_cos (3 * s), Real.cos_le_one (2 * s),
      Real.neg_one_le_cos (2 * s), Real.neg_one_le_cos t]
  let L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
    ofContDiff ![trefoilCurve, xyCircle 10]
      (fun i => by
        fin_cases i
        · exact contDiff_trefoilCurve
        · exact contDiff_xyCircle 10)
      (fun i => by
        fin_cases i
        · exact periodic_trefoilCurve
        · exact periodic_xyCircle 10)
      (fun i t => by
        fin_cases i
        · exact deriv_trefoilCurve_ne_zero t
        · exact deriv_xyCircle_ne_zero 10 t)
      (fun i j s t h => by
        fin_cases i <;> fin_cases j
        · exact ⟨rfl, trefoilCurve_injective h⟩
        · exact absurd h (hne s t)
        · exact absurd h.symm (hne t s)
        · exact ⟨rfl, xyCircle_injective h⟩)
  refine ⟨L, fun t => rfl, fun t => rfl, Link.equivalent_reindex L _, fun h => ?_⟩
  have h0 : (L.component 0).IsotopicB ((L.reindex (Equiv.swap 0 1)).component 0) := h.component 0
  have e0 : L.component 0 = leftTrefoil := by
    ext i t
    rfl
  have e1 : (L.reindex (Equiv.swap 0 1)).component 0 = unknot.translate !₂[10, 0, 0] := by
    refine Link.ext fun i t => ?_
    change xyCircle 10 t = unknotCurve t + !₂[10, 0, 0]
    ext j
    fin_cases j <;> simp [xyCircle, unknotCurve, add_comm]
  rw [e0, e1] at h0
  exact Knot.not_isotopic_leftTrefoil_unknot (h0.trans (translate_isotopic unknot _))

/-- Equivalence of unoriented links is coarser than equivalence of oriented links: the Hopf link
with its first component reversed is equivalent to the Hopf link as an unoriented link, but not as
an oriented link, because the reversal changes the sign of the linking number. -/
theorem unorientedEquivalent_not_equivalent :
    (hopfLink.reorient ![true, false]).UnorientedEquivalent hopfLink ∧
      ¬ (hopfLink.reorient ![true, false]).Equivalent hopfLink :=
  ⟨unorientedEquivalent_reorient hopfLink _, Knot.not_equivalent_reorient_hopfLink⟩

/-- The trefoil is knotted as an unoriented knot too: no reversal and no isotopy carries it to the
plane circle. -/
theorem not_unorientedEquivalent_leftTrefoil_unknot :
    ¬ leftTrefoil.UnorientedEquivalent unknot := by
  rw [unorientedEquivalent_iff]
  rintro (h | h)
  · exact not_isotopic_leftTrefoil_unknot h
  · exact not_isotopic_leftTrefoil_unknot (isotopic_leftTrefoil_reverse.trans h)

/-- The Hopf link is not the trivial link with two components, even as an unoriented link with
unnumbered components: relabelling and reversals change the linking number at most by a sign. -/
theorem not_unorientedEquivalent_hopfLink_unlink : ¬ hopfLink.UnorientedEquivalent (unlink 2) :=
  Knot.not_unorientedEquivalent_hopfLink_unlink

/-- The Hopf link is not the trivial link with two components as an oriented link with unnumbered
components. -/
theorem not_equivalent_hopfLink_unlink : ¬ hopfLink.Equivalent (unlink 2) :=
  Knot.not_equivalent_hopfLink_unlink

/-! ### The linking number: crossing signs, reversal and the three equivalences -/

/-- The Gauss integral of two closed curves of period `2π` in `ℝ³`: the integral over
`[0, 2π] × [0, 2π]` of `det (c₁'(s), c₂'(t), c₁(s) - c₂(t)) / |c₁(s) - c₂(t)|³`.  For two disjoint
smooth closed curves it is `4π` times their linking number, the sum of the signs of the crossings
of the first curve over the second. -/
noncomputable def gaussIntegral (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi),
    (Matrix.of fun i j => (![deriv c₁ s, deriv c₂ t, c₁ s - c₂ t] i) j).det / ‖c₁ s - c₂ t‖ ^ 3

theorem gaussIntegral_eq_linkingIntegral {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : Differentiable ℝ c₁) (h₂ : Differentiable ℝ c₂) :
    gaussIntegral c₁ c₂ = linkingIntegral c₁ c₂ := by
  have hd : ∀ {c : ℝ → EuclideanSpace ℝ (Fin 3)}, Differentiable ℝ c → ∀ s,
      deriv (fun s => coords3 (c s)) s = coords3 (deriv c s) := fun hc s =>
    (coords3.hasFDerivAt.comp_hasDerivAt s (hc s).hasDerivAt).deriv
  have hn : ∀ d : EuclideanSpace ℝ (Fin 3),
      Real.sqrt (GaussLinking.dot3 (coords3 d) (coords3 d)) = ‖d‖ := by
    intro d
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    congr 1
    simp only [coords3_apply, GaussLinking.dot3, Real.norm_eq_abs, sq_abs]
    ring
  have hdet : ∀ a b d : EuclideanSpace ℝ (Fin 3),
      GaussLinking.det3 (coords3 a) (coords3 b) (coords3 d) =
        (Matrix.of fun i j => (![a, b, d] i) j).det := by
    intro a b d
    rw [Matrix.det_fin_three]
    simp only [coords3_apply, GaussLinking.det3, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  unfold gaussIntegral linkingIntegral GaussLinking.gaussLinking GaussLinking.gaussIntegrand
  refine intervalIntegral.integral_congr fun s _ => ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [hd h₁, hd h₂, ← map_sub, hn, hdet]


theorem differentiable_apply {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    Differentiable ℝ (L i) :=
  (L.contDiff i).differentiable (by simp)

theorem gaussIntegral_apply {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) :
    gaussIntegral (L i) (L j) = linkingIntegral (L i) (L j) :=
  gaussIntegral_eq_linkingIntegral (differentiable_apply L i) (differentiable_apply L j)

/-- The Gauss integral of the two components of the Hopf link is `-4π`: their linking number is
`-1`. -/
theorem gaussIntegral_hopfLink : gaussIntegral (hopfLink 0) (hopfLink 1) = -(4 * Real.pi) := by
  rw [gaussIntegral_apply]
  exact linkingIntegral_hopfLink (by decide)

/-- The Gauss integral of two distinct components is an isotopy invariant of links in `ℝ³`. -/
theorem gaussIntegral_eq_of_isotopic {n : ℕ}
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') {i j : Fin n} (hij : i ≠ j) :
    gaussIntegral (L i) (L j) = gaussIntegral (L' i) (L' j) := by
  rw [gaussIntegral_apply, gaussIntegral_apply]
  exact h.linkingIntegral_eq hij

/-- The signs of the crossings do not change when the orientation of the whole link is reversed:
the reverse of a link has the same Gauss integrals. -/
theorem gaussIntegral_reverse {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) :
    gaussIntegral (L.reverse i) (L.reverse j) = gaussIntegral (L i) (L j) := by
  rw [gaussIntegral_apply, gaussIntegral_apply]
  exact L.linkingIntegral_reverse i j

/-- For links with several components the choice of the orientations is essential: reversing
exactly one of two components changes the sign of their Gauss integral. -/
theorem gaussIntegral_reorient_of_ne {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {ε : Fin n → Bool}
    {i j : Fin n} (h : ε i ≠ ε j) :
    gaussIntegral (L.reorient ε i) (L.reorient ε j) = -gaussIntegral (L i) (L j) := by
  rw [gaussIntegral_apply, gaussIntegral_apply]
  exact L.linkingIntegral_reorient_of_ne h

/-- Links with two components that are equivalent as oriented links have the same Gauss
integral. -/
theorem gaussIntegral_eq_of_equivalent
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : L.Equivalent L') : gaussIntegral (L 0) (L 1) = gaussIntegral (L' 0) (L' 1) := by
  rw [gaussIntegral_apply, gaussIntegral_apply]
  exact h.linkingIntegral_zero_one_eq

/-- Links with two components that are equivalent as unoriented links have the same Gauss
integral up to sign, and the sign cannot be removed
(`unorientedEquivalent_not_equivalent`). -/
theorem abs_gaussIntegral_eq_of_unorientedEquivalent
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : L.UnorientedEquivalent L') :
    |gaussIntegral (L 0) (L 1)| = |gaussIntegral (L' 0) (L' 1)| := by
  rw [gaussIntegral_apply, gaussIntegral_apply]
  exact h.abs_linkingIntegral_zero_one_eq

/-- Links with three components that are equivalent as unoriented links have the same product of
the Gauss integrals of their three pairs of components: the reversal of a component changes the
sign of two of the factors, and a relabelling permutes them. -/
theorem gaussIntegral_mul_eq_of_unorientedEquivalent
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3}
    (h : L.UnorientedEquivalent L') :
    gaussIntegral (L 0) (L 1) * gaussIntegral (L 1) (L 2) * gaussIntegral (L 2) (L 0) =
      gaussIntegral (L' 0) (L' 1) * gaussIntegral (L' 1) (L' 2) * gaussIntegral (L' 2) (L' 0) := by
  simp only [gaussIntegral_apply]
  exact ComplementaryLemmas.LinkedCircles.linkingIntegral_mul_eq h

/-- **Unoriented links are not taken up to mirror images**: three circles in the coordinate planes,
any two of them linked, and their mirror image in the plane `z = 0` are different unoriented
links. -/
theorem exists_not_unorientedEquivalent_mirror :
    ∃ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3,
      (∀ t, L 0 t = !₂[Real.cos t - 1 / 2, Real.sin t, 0] ∧
        L 1 t = !₂[0, Real.cos t - 1 / 2, Real.sin t] ∧
          L 2 t = !₂[Real.sin t, 0, Real.cos t - 1 / 2]) ∧
        (∀ i t, L' i t = !₂[L i t 0, L i t 1, -(L i t 2)]) ∧ ¬ L.UnorientedEquivalent L' :=
  ⟨ComplementaryLemmas.LinkedCircles.triple, ComplementaryLemmas.LinkedCircles.triple.mirror,
    fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl,
    ComplementaryLemmas.LinkedCircles.not_unorientedEquivalent_mirror_triple⟩

end Examples

section Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {n : ℕ}

/-! ### Links are smooth embeddings of circles -/

/-- In a finite-dimensional Hausdorff manifold without boundary, a family of curves is a link
exactly when the curves are `t ↦ e i (exp (i t))` for smooth embeddings `e i` of the unit circle,
in the sense of Mathlib, with pairwise disjoint images: a link is a smooth embedding of a
disjoint union of circles. -/
theorem exists_link_iff_circle_embeddings (γ : Fin n → ℝ → M) :
    (∃ L : Link 𝓘(ℝ, E) M n, ∀ i t, L i t = γ i t) ↔
      ∃ e : Fin n → Circle → M, (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (e i)) ∧
        (Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j))) ∧
          ∀ i t, γ i t = e i (Circle.exp t) := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L.toCircle, L.isSmoothEmbedding_toCircle, L.pairwise_disjoint_range_toCircle,
      fun i t => by rw [← hL, toCircle_exp]⟩
  · rintro ⟨e, he, hdisj, h⟩
    exact ⟨ofCircle e he hdisj, fun i t => by rw [h, ofCircle_apply]⟩

end Circle

section Relabelling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-! ### Components and equivalence: further values, properties and non-examples -/

/-- The component with label `j` of the relabelled link, as a knot, is the component of the link
with label `σ j` (not `σ⁻¹ j`). -/
theorem component_reindex (L : Link I M n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (L.reindex σ).component j = L.component (σ j) := by
  ext i t
  rfl

/-- A link is a family of disjoint knots: two components with different labels do not meet. -/
theorem disjoint_carrier_component (L : Link I M n) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (L.component i).carrier (L.component j).carrier := by
  rw [carrier_component, carrier_component]
  exact disjoint_range L hij

/-- Components with different labels are different knots: a component determines its label. -/
theorem component_injective (L : Link I M n) : Function.Injective L.component := by
  intro i j h
  have h0 : L i 0 = L j 0 := by
    rw [← component_apply L i 0, ← component_apply L j 0, h]
  exact (L.injective h0).1

/-- A relabelling that leaves every component in its place is the identity: the relabelling by
any other permutation moves a component to another label. -/
theorem component_reindex_eq_iff (L : Link I M n) (σ : Equiv.Perm (Fin n)) :
    (∀ j, (L.reindex σ).component j = L.component j) ↔ σ = 1 := by
  constructor
  · intro h
    ext j
    have hj : L.component (σ j) = L.component j := by rw [← component_reindex, h]
    rw [component_injective L hj]
    rfl
  · rintro rfl j
    rw [reindex_one]

/-- Equivalent oriented links have the same components up to their order: a relabelling matches
each component of the second link with an isotopic component of the first. -/
theorem exists_perm_isotopic_component_of_equivalent (L L' : Link I M n) (h : L.Equivalent L') :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, (L.component (σ j)).IsotopicB (L'.component j) := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, fun j => component_reindex L σ j ▸ hσ.component j⟩

end Relabelling

section Values

/-- The trefoil and the plane circle are different oriented knots. -/
theorem not_equivalent_leftTrefoil_unknot : ¬ leftTrefoil.Equivalent unknot := fun h =>
  not_isotopic_leftTrefoil_unknot ((equivalent_iff_isotopic _ _).1 h)

/-- The figure-eight knot and its mirror image are the same oriented knot. -/
theorem equivalent_figureEight_mirror : figureEight.Equivalent figureEight.mirror :=
  (equivalent_iff_isotopic _ _).2 isotopic_figureEight_mirror

/-- The components of an oriented link are not numbered: the link whose component with label `0`
is the circle `(1 + cos t, 0, sin t)` and whose component with label `1` is the plane circle, the
two circles of the Hopf link listed in the other order, is equivalent to the Hopf link. -/
theorem equivalent_hopfLink_of_exchanged
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
    (h0 : ∀ t, L 0 t = !₂[1 + Real.cos t, 0, Real.sin t])
    (h1 : ∀ t, L 1 t = !₂[Real.cos t, Real.sin t, 0]) : L.Equivalent hopfLink := by
  have e : L = hopfLink.reindex (Equiv.swap 0 1) := by
    refine Link.ext fun i t => ?_
    fin_cases i
    · exact (h0 t).trans (hopfLink_apply t).2.symm
    · exact (h1 t).trans (hopfLink_apply t).1.symm
  rw [e]
  exact equivalent_reindex hopfLink _

/-- An oriented link with a knotted component is not trivial: a link with two components one of
which is the trefoil is not equivalent to the trivial link, whose components are plane circles. -/
theorem not_equivalent_unlink_of_component_eq_leftTrefoil
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2) (i : Fin 2)
    (hi : L.component i = leftTrefoil) : ¬ L.Equivalent (unlink 2) := by
  intro h
  obtain ⟨σ, hσ⟩ := exists_perm_isotopic_component_of_equivalent L (unlink 2) h
  have h1 := hσ (σ.symm i)
  rw [Equiv.apply_symm_apply, hi] at h1
  have e : (unlink 2).component (σ.symm i)
      = unknot.translate !₂[3 * ((σ.symm i : ℕ) : ℝ), 0, 0] := by
    refine Link.ext fun k t => ?_
    change unlinkCurve (σ.symm i) t = unknotCurve t + !₂[3 * ((σ.symm i : ℕ) : ℝ), 0, 0]
    ext j
    fin_cases j <;> simp [unlinkCurve, unknotCurve, add_comm]
  rw [e] at h1
  exact not_isotopic_leftTrefoil_unknot (h1.trans (translate_isotopic unknot _))

/-- Every sublink of a trivial link is trivial: the `m` circles picked out by `f`, in the order in
which `f` lists them, form a link isotopic to the trivial link with `m` components. -/
theorem isotopic_sublink_unlink {m n : ℕ} (f : Fin m ↪ Fin n) :
    ((unlink n).sublink f).IsotopicB (unlink m) :=
  Link.isotopic_of_xyCircle _ _ (fun i => 3 * ((f i : ℕ) : ℝ)) (fun i => 3 * ((i : ℕ) : ℝ))
    (fun _ _ => rfl) fun _ _ => rfl

/-- The Borromean rings, here the three ellipses with semi-axes `2` and `1` in the coordinate
planes, with one ring deleted: the sublink of the two others is equivalent to the trivial link
with two components, whichever ring is deleted. -/
theorem exists_borromean_equivalent_sublink_unlink :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3,
      (∀ t, L 0 t = !₂[2 * Real.cos t, Real.sin t, 0] ∧
        L 1 t = !₂[0, 2 * Real.cos t, Real.sin t] ∧ L 2 t = !₂[Real.sin t, 0, 2 * Real.cos t]) ∧
        ∀ k : Fin 3, (L.sublink (Fin.succAboveEmb k)).Equivalent (unlink 2) :=
  ⟨borromeanEllipses, fun _ => ⟨rfl, rfl, rfl⟩, equivalent_sublink_borromeanEllipses_unlink⟩

end Values

section Connected

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-! ### A knot is a connected closed curve; the knots of a link are the pieces of its image -/

/-- The image of each component of a link is in one piece: it is connected. -/
theorem isConnected_carrier_component (L : Link I M n) (i : Fin n) :
    IsConnected (L.component i).carrier := by
  rw [carrier_component]
  exact isConnected_range (continuous L i)

/-- **A knot is connected**: the image of a link with one component is connected. -/
theorem isConnected_carrier (K : Link I M 1) : IsConnected K.carrier := by
  have h := isConnected_carrier_component K 0
  rwa [component_zero] at h

/-- **The knots of a link are the connected components of its image**: the ambient space being a
Hausdorff space, the connected component of a point of the `i`-th curve in the image of the link
is the image of the `i`-th component. So the image of a link knows its knots, and a link with `n`
components has an image with exactly `n` pieces. -/
theorem connectedComponentIn_carrier (L : Link I M n) (i : Fin n) (t : ℝ) :
    connectedComponentIn L.carrier (L i t) = (L.component i).carrier := by
  have := L.t2Space
  have hclosed : ∀ j, IsClosed (L.component j).carrier := fun j => (isCompact_carrier _).isClosed
  have hmem : L i t ∈ (L.component i).carrier := by
    rw [carrier_component]
    exact ⟨t, rfl⟩
  have hsub : (L.component i).carrier ⊆ L.carrier := by
    rw [carrier_eq_iUnion_component L]
    exact Set.subset_iUnion (fun j => (L.component j).carrier) i
  apply Set.Subset.antisymm
  · -- the component of the point cannot meet another knot of the link
    have hpre : IsPreconnected (connectedComponentIn L.carrier (L i t)) :=
      isPreconnected_connectedComponentIn
    have hcov : connectedComponentIn L.carrier (L i t) ⊆
        (L.component i).carrier ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin n)), (L.component j).carrier := by
      intro x hx
      have hx' : x ∈ L.carrier := connectedComponentIn_subset _ _ hx
      rw [carrier_eq_iUnion_component L, Set.mem_iUnion] at hx'
      obtain ⟨j, hj⟩ := hx'
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (Set.mem_biUnion (show j ∈ ({i}ᶜ : Set (Fin n)) from hji) hj)
    have hclosed' : IsClosed (⋃ j ∈ ({i}ᶜ : Set (Fin n)), (L.component j).carrier) :=
      (Set.toFinite _).isClosed_biUnion fun j _ => hclosed j
    intro x hx
    by_contra hxi
    have hx2 : x ∈ ⋃ j ∈ ({i}ᶜ : Set (Fin n)), (L.component j).carrier :=
      (hcov hx).resolve_left hxi
    obtain ⟨y, -, hy1, hy2⟩ := (isPreconnected_closed_iff.1 hpre) _ _ (hclosed i) hclosed' hcov
      ⟨L i t, mem_connectedComponentIn (hsub hmem), hmem⟩ ⟨x, hx, hx2⟩
    obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.1 hy2
    rw [carrier_component] at hy1 hyj
    exact (Set.disjoint_left.1 (disjoint_range L (Ne.symm hj)) hy1) hyj
  · exact (isConnected_carrier_component L i).isPreconnected.subset_connectedComponentIn hmem hsub

/-- The knots of a link are the connected components of its image, stated over an ambient space
that is given as a Hausdorff space. -/
theorem connectedComponentIn_carrier_of_t2Space [T2Space M] (L : Link I M n) (i : Fin n)
    (t : ℝ) : connectedComponentIn L.carrier (L i t) = (L.component i).carrier :=
  connectedComponentIn_carrier L i t

end Connected

section CircleHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **A knot is a topological circle**: the image of a knot in a manifold without boundary is
homeomorphic to the unit circle. -/
theorem nonempty_homeomorph_circle_carrier (K : Link 𝓘(ℝ, E) M 1) :
    Nonempty (Circle ≃ₜ K.carrier) := by
  have := K.t2Space
  have hcont : Continuous (K.toCircle 0) := (K.contMDiff_toCircle 0).continuous
  have hemb : Topology.IsEmbedding (K.toCircle 0) :=
    (hcont.isClosedEmbedding (K.injective_toCircle 0)).isEmbedding
  have hrange : Set.range (K.toCircle 0) = K.carrier := by
    rw [K.range_toCircle 0, ← carrier_component, component_zero]
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩

end CircleHomeomorph

end Sanity

end Link

end Knot

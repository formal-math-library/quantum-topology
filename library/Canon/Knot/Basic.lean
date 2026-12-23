/-
Parametrized links in a Hausdorff smooth manifold, their isotopy and equivalence.
-/
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Links in a smooth manifold

A parametrized link is a smooth embedding of a disjoint union of `n` circles into a Hausdorff
smooth manifold `M`, such as `ℝ³`.  Each circle is the quotient of the real line by `2π`, so that
a component is a smooth `2π`-periodic curve `ℝ → M`; this is the description of a knot by smooth
periodic functions used in the source, and it makes the examples of the source (plane circle,
trefoil) literal.

## Main definitions

* `Knot.Link I M n`: parametrized links with `n ≥ 0` components in the Hausdorff smooth manifold
  `M` modelled on `I`; a parametrized knot is the case `n = 1`.
* `Knot.Link.carrier`: the image of a link, a subset of `M`.
* `Knot.Link.sublink`, `Knot.Link.component`, `Knot.Link.reindex`: sublinks, components and
  relabellings of the components.
* `Knot.Link.reorient`, `Knot.Link.reverse`: reversal of the orientation of some, or all,
  components.
* `Knot.Link.IsotopicB`: smooth isotopy of parametrized links.
* `Knot.Link.Equivalent`, `Knot.Link.UnorientedEquivalent`: isotopy of oriented and of unoriented
  links.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- A parametrized link with `n` components in a Hausdorff smooth manifold `M` modelled on `I`: a
smooth embedding of the disjoint union of `n` circles into `M`.  The ambient space is part of the
notion: `M` is a smooth manifold and a Hausdorff space (the fields `isManifold` and `t2Space`; a
space that is not one carries no link), so that smoothness of a curve does not depend on the
charts and an injective immersion of the circles is an embedding.  The `i`-th circle is
`ℝ / 2πℤ`, so the `i`-th component is a smooth `2π`-periodic curve `toFun i : ℝ → M`; its
differential vanishes nowhere, and two parameters (on the same or on different components) have
the same image only if they are the same point of the same circle.  The number `n` of components
may be zero (the empty link); a parametrized knot is a link with one component.

See more: cdm-vassiliev-book p.17
See more: cdm-vassiliev-book p.18
See more: cdm-vassiliev-book p.20
Convention: the parametrizing circle is `ℝ` modulo `2π`, as for the circle `{(cos t, sin t)}`; the ambient space is any Hausdorff smooth manifold, of any dimension and possibly with boundary, the source's case being `ℝ³`; the number of components may be zero. -/
structure Link (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (n : ℕ) where
  /-- The ambient space is a smooth manifold: its charts are smoothly compatible. -/
  [isManifold : IsManifold I ∞ M]
  /-- The ambient space is a Hausdorff space. -/
  [t2Space : T2Space M]
  /-- The `i`-th component, as a periodic curve. -/
  toFun (i : Fin n) : ℝ → M
  /-- Each component is a smooth curve. -/
  contMDiff' (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (toFun i)
  /-- Each component has period `2π`. -/
  periodic' (i : Fin n) : Function.Periodic (toFun i) (2 * Real.pi)
  /-- The differential of each component vanishes nowhere. -/
  mfderiv_ne_zero' (i : Fin n) (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) I (toFun i) t ≠ 0
  /-- Distinct points of the circles have distinct images. -/
  injective' (i j : Fin n) (s t : ℝ) :
    toFun i s = toFun j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)

namespace Link

instance : CoeFun (Link I M n) (fun _ => Fin n → ℝ → M) := ⟨toFun⟩

/-- Two links with the same components are equal. -/
@[ext] theorem ext {L L' : Link I M n} (h : ∀ i t, L i t = L' i t) : L = L' := by
  cases L; cases L'
  congr
  funext i t
  exact h i t

/-- Each component of a link is a smooth curve. -/
theorem contMDiff (L : Link I M n) (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (L i) := L.contMDiff' i

/-- Each component of a link has period `2π`. -/
theorem periodic (L : Link I M n) (i : Fin n) : Function.Periodic (L i) (2 * Real.pi) :=
  L.periodic' i

/-- The differential of a component of a link vanishes nowhere. -/
theorem mfderiv_ne_zero (L : Link I M n) (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (L i) t ≠ 0 := L.mfderiv_ne_zero' i t

/-- Two parameters with the same image lie on the same component and differ by a multiple of
the period. -/
theorem injective (L : Link I M n) {i j : Fin n} {s t : ℝ} (h : L i s = L j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := L.injective' i j s t h

/-- The image of a link: the union of the images of its components.

See more: cdm-vassiliev-book p.18 -/
def carrier (L : Link I M n) : Set M := ⋃ i, Set.range (L i)

/-- Components of a link picked out by an injection of index sets have distinct images. -/
theorem injective_comp_embedding {m : ℕ} (L : Link I M n) (f : Fin m ↪ Fin n) (i j : Fin m)
    (s t : ℝ) (h : L (f i) s = L (f j) t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  ⟨f.injective (L.injective h).1, (L.injective h).2⟩

/-- The sublink of `L` formed by the components picked out by an injection `f` of index sets, with
the labelling induced by `f`.

See more: budney-jsj-knot-complements p.3
Convention: index sets are the sets `Fin n`; the subset of indices is the image of an injection `f : Fin m ↪ Fin n`, which also numbers the sublink: its `j`-th component is the `f j`-th component of `L`. -/
def sublink {m : ℕ} (L : Link I M n) (f : Fin m ↪ Fin n) : Link I M m where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun j := L (f j)
  contMDiff' j := L.contMDiff (f j)
  periodic' j := L.periodic (f j)
  mfderiv_ne_zero' j := L.mfderiv_ne_zero (f j)
  injective' := L.injective_comp_embedding f

/-- The `i`-th component of a link, as a knot: a link is a family of disjoint knots, and this is
the `i`-th of them.

See more: budney-jsj-knot-complements p.3
Convention: index sets are the sets `Fin n`; the `i`-th knot of the family is kept with its parametrization, as a link with one component. -/
def component (L : Link I M n) (i : Fin n) : Link I M 1 :=
  L.sublink ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The link `L` with its components relabelled by a permutation `σ`: the sublink of `L` along
the bijection `σ` of the index set.  The `j`-th component of `L.reindex σ` is the `σ j`-th
component of `L` (not the `σ⁻¹ j`-th), so that `(L.reindex σ).reindex τ = L.reindex (σ * τ)`. -/
def reindex (L : Link I M n) (σ : Equiv.Perm (Fin n)) : Link I M n := L.sublink σ.toEmbedding

/-- The map of the parameter line that is `t ↦ -t` if `b` is true and the identity otherwise. -/
def flip (b : Bool) (t : ℝ) : ℝ := bif b then -t else t

theorem flip_true (t : ℝ) : flip true t = -t := rfl

theorem flip_false (t : ℝ) : flip false t = t := rfl

theorem flip_flip (b : Bool) (t : ℝ) : flip b (flip b t) = t := by
  cases b <;> simp [flip]

theorem contMDiff_flip (b : Bool) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (flip b) := by
  cases b
  · exact contMDiff_id
  · exact contMDiff_iff_contDiff.2 contDiff_neg

theorem mfderiv_comp_flip {f : ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f) (b : Bool) (t : ℝ)
    (h : mfderiv 𝓘(ℝ, ℝ) I f (flip b t) ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => f (flip b t)) t ≠ 0 := by
  cases b
  · exact h
  · have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I f (flip true t) :=
      (hf.mdifferentiable (by simp)) _
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (flip true) t :=
      ((contMDiff_flip true).mdifferentiable (by simp)) _
    have h3 : mfderiv 𝓘(ℝ, ℝ) I (f ∘ flip true) t =
        (mfderiv 𝓘(ℝ, ℝ) I f (flip true t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (flip true) t) :=
      mfderiv_comp t h1 h2
    have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (flip true) t = -ContinuousLinearMap.id ℝ ℝ := by
      rw [mfderiv_eq_fderiv]
      have : flip true = fun t : ℝ => -t := rfl
      rw [this]
      exact (hasFDerivAt_id t).neg.fderiv
    intro h0
    apply h
    have h5 : mfderiv 𝓘(ℝ, ℝ) I (f ∘ flip true) t = 0 := h0
    rw [h3, h4] at h5
    refine ContinuousLinearMap.ext fun v => ?_
    have h6 : (mfderiv 𝓘(ℝ, ℝ) I f (flip true t)) ((-ContinuousLinearMap.id ℝ ℝ) (-v)) = 0 :=
      congrArg (fun φ => φ (-v)) h5
    have h7 : (-ContinuousLinearMap.id ℝ ℝ) (-v) = v := neg_neg (v : ℝ)
    rw [h7] at h6
    exact h6

/-- A component of a link run through `flip b` is a smooth curve. -/
theorem contMDiff_comp_flip (L : Link I M n) (i : Fin n) (b : Bool) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => L i (flip b t) :=
  (L.contMDiff i).comp (contMDiff_flip b)

/-- A component of a link run through `flip b` has period `2π`. -/
theorem periodic_comp_flip (L : Link I M n) (i : Fin n) (b : Bool) :
    Function.Periodic (fun t => L i (flip b t)) (2 * Real.pi) := by
  intro t
  cases b
  · exact L.periodic i t
  · simp only [flip, cond_true]
    rw [neg_add, ← sub_eq_add_neg]
    exact (L.periodic i).sub_eq (-t)

/-- The differential of a component of a link run through `flip b` vanishes nowhere. -/
theorem mfderiv_comp_flip_ne_zero (L : Link I M n) (i : Fin n) (b : Bool) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => L i (flip b t)) t ≠ 0 :=
  mfderiv_comp_flip (L.contMDiff i) b t (L.mfderiv_ne_zero i _)

/-- The components of a link, each run through `flip (ε i)`, have distinct images. -/
theorem injective_comp_flip (L : Link I M n) (ε : Fin n → Bool) (i j : Fin n) (s t : ℝ)
    (h : L i (flip (ε i) s) = L j (flip (ε j) t)) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨rfl, k, hk⟩ := L.injective h
  refine ⟨rfl, ?_⟩
  cases hε : ε i
  · exact ⟨k, by simpa [hε, flip] using hk⟩
  · refine ⟨-k, ?_⟩
    simp only [hε, flip, cond_true] at hk
    push_cast
    linarith

/-- The link `L` with the orientation of the `i`-th component reversed for every `i` with
`ε i = true`: such a component is run through by `t ↦ L i (-t)`.

See more: budney-jsj-knot-complements p.3
Convention: the signs are booleans: `ε i = true` is the sign `−` and reverses the `i`-th component, by the reversal `t ↦ -t` of its parameter; `ε i = false` is the sign `+` and leaves it unchanged. -/
def reorient (L : Link I M n) (ε : Fin n → Bool) : Link I M n where
  isManifold := L.isManifold
  t2Space := L.t2Space
  injective' := L.injective_comp_flip ε
  toFun i t := L i (flip (ε i) t)
  contMDiff' i := L.contMDiff_comp_flip i (ε i)
  periodic' i := L.periodic_comp_flip i (ε i)
  mfderiv_ne_zero' i := L.mfderiv_comp_flip_ne_zero i (ε i)

/-- The reverse (or inverse) of a link: every component is composed with the reversal `t ↦ -t` of
the parametrizing circle, so that it carries the opposite orientation.

See more: cdm-vassiliev-book p.23
Convention: the parametrization reversal of the circle `ℝ` modulo `2π` is `t ↦ -t`; for a link with several components, every component is reversed. -/
def reverse (L : Link I M n) : Link I M n := L.reorient fun _ => true

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A component of a link followed by a smooth map is a smooth curve. -/
theorem contMDiff_comp_left (L : Link I M n) {f : M → M'} (hf : ContMDiff I I' ∞ f) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) I' ∞ fun t => f (L i t) :=
  hf.comp (L.contMDiff i)

/-- A component of a link followed by a map has period `2π`. -/
theorem periodic_comp_left {N : Type*} (L : Link I M n) (f : M → N) (i : Fin n) :
    Function.Periodic (fun t => f (L i t)) (2 * Real.pi) :=
  fun t => congrArg f (L.periodic i t)

/-- The differential of a component of a link followed by a smooth immersion vanishes nowhere. -/
theorem mfderiv_comp_left_ne_zero (L : Link I M n) {f : M → M'} (hf : ContMDiff I I' ∞ f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I' (fun t => f (L i t)) t ≠ 0 := by
  have h1 : MDifferentiableAt I I' f (L i t) := (hf.mdifferentiable (by simp)) _
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) I (L i) t := ((L.contMDiff i).mdifferentiable (by simp)) _
  have h3 : mfderiv 𝓘(ℝ, ℝ) I' (f ∘ L i) t =
      (mfderiv I I' f (L i t)).comp (mfderiv 𝓘(ℝ, ℝ) I (L i) t) := mfderiv_comp t h1 h2
  intro h0
  have h4 : mfderiv 𝓘(ℝ, ℝ) I' (f ∘ L i) t = 0 := h0
  rw [h3] at h4
  apply L.mfderiv_ne_zero i t
  refine ContinuousLinearMap.ext fun v => ?_
  apply hd (L i t)
  have h5 : (mfderiv I I' f (L i t)) ((mfderiv 𝓘(ℝ, ℝ) I (L i) t) v) = 0 :=
    congrArg (fun φ => φ v) h4
  rw [h5]
  exact (map_zero _).symm

/-- The components of a link followed by an injective map have distinct images. -/
theorem injective_comp_left {N : Type*} (L : Link I M n) {f : M → N}
    (hinj : Function.Injective f) (i j : Fin n) (s t : ℝ) (h : f (L i s) = f (L j t)) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  L.injective (hinj h)

/-- The image of a link under a smooth injective immersion `f : M → M'` into a Hausdorff smooth
manifold `M'`: each component is post-composed with `f`. -/
def map [IsManifold I' ∞ M'] [T2Space M'] (L : Link I M n) (f : M → M')
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) : Link I' M' n where
  toFun i t := f (L i t)
  contMDiff' := L.contMDiff_comp_left hf
  periodic' := L.periodic_comp_left f
  mfderiv_ne_zero' := L.mfderiv_comp_left_ne_zero hf hd
  injective' := L.injective_comp_left hinj

@[simp] theorem map_apply [IsManifold I' ∞ M'] [T2Space M'] (L : Link I M n) (f : M → M')
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) (i : Fin n) (t : ℝ) :
    L.map f hf hinj hd i t = f (L i t) := rfl

/-- The image of the link `L.map f _ _ _` is the image under `f` of the image of `L`. -/
theorem carrier_map [IsManifold I' ∞ M'] [T2Space M'] (L : Link I M n) (f : M → M')
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) :
    (L.map f hf hinj hd).carrier = f '' L.carrier := by
  ext x
  simp only [carrier, Set.mem_iUnion, Set.mem_range, Set.mem_image, map_apply]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨L i t, ⟨i, t, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, rfl⟩

end Map

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A curve in a normed space with nonzero velocity at `t` has nonzero differential at `t`. -/
theorem mfderiv_ne_zero_of_deriv_ne_zero {γ : ℝ → F} {t : ℝ} (h : deriv γ t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t ≠ 0 := by
  rw [mfderiv_eq_fderiv]
  intro h0
  apply h
  rw [← fderiv_apply_one_eq_deriv, h0]
  rfl

/-- A link in a real normed space from a family of smooth periodic curves with nowhere vanishing
velocity that are injective modulo the period and have pairwise disjoint images. -/
def ofContDiff (γ : Fin n → ℝ → F) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi)) (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Link 𝓘(ℝ, F) F n where
  toFun := γ
  contMDiff' i := (hγ i).contMDiff
  periodic' := hper
  mfderiv_ne_zero' i t := mfderiv_ne_zero_of_deriv_ne_zero (hderiv i t)
  injective' := hinj

@[simp] theorem ofContDiff_apply (γ : Fin n → ℝ → F) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi)) (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) (i : Fin n)
    (t : ℝ) : ofContDiff γ hγ hper hderiv hinj i t = γ i t := rfl

/-- The components of a link in a normed space are smooth curves in the usual sense. -/
theorem contDiff (L : Link 𝓘(ℝ, F) F n) (i : Fin n) : ContDiff ℝ ∞ (L i) :=
  contMDiff_iff_contDiff.1 (L.contMDiff i)

/-- The velocity of a component of a link in a normed space vanishes nowhere. -/
theorem deriv_ne_zero (L : Link 𝓘(ℝ, F) F n) (i : Fin n) (t : ℝ) : deriv (L i) t ≠ 0 := by
  intro h0
  apply L.mfderiv_ne_zero i t
  rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h0, ContinuousLinearMap.toSpanSingleton_zero]
  rfl

end NormedSpace

/-- Two parametrized links are isotopic if a smooth isotopy carries one to the other: there is a
family `F u` of links, depending smoothly on the real parameter `u` jointly with the parameter of
the circles, with `F 0 = L` and `F 1 = L'`.  Components keep their labels and their orientations:
this is the equivalence of oriented links with numbered components.

See more: cdm-vassiliev-book p.19
See more: cdm-vassiliev-book p.21
Convention: the parameter of the family runs over the whole real line and the two links sit at `0` and `1`; a smooth family over any interval reduces to this by a smooth change of parameter. -/
def IsotopicB (L L' : Link I M n) : Prop :=
  ∃ F : ℝ → Link I M n,
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧
      F 0 = L ∧ F 1 = L'

/-- Two parametrized links are equivalent as oriented links with unnumbered components if they
are isotopic after a relabelling of the components: oriented links are parametrized links up to
orientation-preserving diffeomorphisms of the parametrizing circles, and these may permute the
circles.  For knots this is isotopy of parametrized knots.

See more: cdm-vassiliev-book p.18
See more: cdm-vassiliev-book p.19
See more: cdm-vassiliev-book p.21
Convention: of the two variants in the source this is the equivalence of links with unnumbered components; the orientations of the components are kept (oriented links). With numbered components the relation is `Knot.Link.IsotopicB`. -/
def Equivalent (L L' : Link I M n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), (L.reindex σ).IsotopicB L'

/-- Two parametrized links are equivalent as unoriented links with unnumbered components if they
are isotopic after a relabelling of the components and a reversal of the orientation of some of
them: unoriented links are parametrized links up to all diffeomorphisms of the parametrizing
circles.

See more: cdm-vassiliev-book p.18
See more: cdm-vassiliev-book p.19
See more: cdm-vassiliev-book p.21
Convention: unnumbered and unoriented components: any relabelling of the components and the reversal of any of them are allowed, as for the source's unoriented knots, the classes of parametrized knots under all diffeomorphisms of the circle. -/
def UnorientedEquivalent (L L' : Link I M n) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool), ((L.reindex σ).reorient ε).IsotopicB L'

end Link

end Knot

/-
Tests for the triples for nearly symmetric almost complex structures.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct.Sanity
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.HeegaardFloer.NearlySymmetricPlane
import Canon.Lemmas.HeegaardFloer.AngleTorusMetric
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.ShearedSquare
import Canon.Lemmas.HeegaardFloer.ShearedStructure
import Canon.Lemmas.HeegaardFloer.SkewMetric
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Tactic

/-!
# Tests for nearly symmetric almost complex structures

* The set of the nearly symmetric structures for `(j, η, V)` contains the complex structure of
  the symmetric product, so it is empty only when the conditions on the marked points, the open
  set and the Kähler form fail; the members of a nearly symmetric path are nearly symmetric
  structures; the tori are Lagrangian for the form and totally real for such a structure;
  the taming condition does not
  depend on the order of the points, and at a tuple of distinct points it is an open condition.
* On the plane with the two vertical lines of real part `±1` and the marked points `-2`, `0`,
  `2`: with the three disks about the marked points, a sheared structure other than the complex
  one is nearly symmetric; a field with another value at a marked point, a field that is not
  smooth, a field whose square is not `-1` and, without marked points, the conjugate structure
  are not.  A sheared structure is nearly symmetric exactly when its shear is smooth and vanishes
  on the disks, so one with a kink is not.
* On the torus of two angles with its meridian and longitude, the Heegaard diagram of genus one
  of the three-sphere, a marked point off the circles, a neighbourhood of it and the flat area
  form: the complex structure is nearly symmetric, and none is when the marked point is on a
  circle.
* The conditions on `(j, η, V)` on the plane and on its symmetric square: examples, and failures
  of each of them.
* Marked points in every region: a larger set still meets every region, the points off the
  curves do, and points on the curves do not count; without curves, on a connected surface, a
  set meets the one region exactly when it is not empty; the two lines cut the plane into three
  regions, the two circles of the torus cut it into one.
-/

namespace HeegaardFloer
namespace NearlySymmetricTripleSanity

open scoped Manifold ContDiff
open VietaModel (vieta)
open NearlySymmetricPlane
open ShearedStructure
open ShearedSquare

/-! ### General properties -/

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}
  {a b : Fin d → Set S} {B : Set S} {V : Set X}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The tori of a triple contain no unordered tuple with a marked point: the marked points lie
off the curves, as the source asks. -/
theorem notMem_torus_of_mem_marked (h : IsNearlySymmetric.Data q a b B V g)
    {p : Fin d → S} {k : Fin d} (hk : p k ∈ B) : q p ∉ torus.model q a ∪ torus.model q b :=
  fun hT => Set.disjoint_left.mp h.2.2.2.2.2.1 (h.2.2.2.2.1 ⟨p, ⟨k, hk⟩, rfl⟩) hT

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The marked points are automatically off the curves, when no curve is empty and the open set
contains their divisors and misses the tori: a marked point on
a curve, with one point on each of the other curves of its family, would give a point of a torus
that contains a marked point. -/
theorem disjoint_marked_iUnion
    (h : IsNearlySymmetricData q B (torus.model q a ∪ torus.model q b) V g)
    (ha : ∀ k, (a k).Nonempty) (hb : ∀ k, (b k).Nonempty) : Disjoint B (⋃ k, a k ∪ b k) := by
  classical
  refine Set.disjoint_left.mpr fun z hzB hz => ?_
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
  choose ca hca using ha
  choose cb hcb using hb
  rcases hk with hk | hk
  · refine SymmetricProductSanity.notMem_of_mem_basepoints h (p := Function.update ca k z) (k := k)
      (by simpa using hzB) (Or.inl ⟨Function.update ca k z, fun j => ?_, rfl⟩)
    by_cases hj : j = k
    · subst hj
      simpa using hk
    · simpa [Function.update_of_ne hj] using hca j
  · refine SymmetricProductSanity.notMem_of_mem_basepoints h (p := Function.update cb k z) (k := k)
      (by simpa using hzB) (Or.inr ⟨Function.update cb k z, fun j => ?_, rfl⟩)
    by_cases hj : j = k
    · subst hj
      simpa using hk
    · simpa [Function.update_of_ne hj] using hcb j

/-- The tori of a triple do not meet the diagonal. -/
theorem notMem_torus_of_not_injective (h : IsNearlySymmetric.Data q a b B V g)
    {p : Fin d → S} (hp : ¬ Function.Injective p) : q p ∉ torus.model q a ∪ torus.model q b :=
  fun hT => Set.disjoint_left.mp h.2.2.2.2.2.1 (h.2.2.2.1 ⟨p, hp, rfl⟩) hT

/-- The Kähler form `η(v, w) = g(i v, w)` of a triple is alternating. -/
theorem kahlerForm_antisymm (h : IsNearlySymmetric.Data q a b B V g) (x : S) (v w : ℂ) :
    g.inner x (Complex.I * v) w = -g.inner x (Complex.I * w) v := by
  have e1 := h.2.2.2.2.2.2 x (Complex.I * v) w
  have e3 : Complex.I * (Complex.I * v) = -v := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [e3] at e1
  have e4 : g.inner x (-v) (Complex.I * w) = -g.inner x v (Complex.I * w) :=
    congrArg (fun L => L (Complex.I * w)) ((g.inner x).map_neg v)
  have e2 := (g.symm x v (Complex.I * w) : g.inner x v (Complex.I * w) = _)
  linarith

/-- The Kähler form of a triple vanishes on the pairs of equal vectors. -/
theorem kahlerForm_self (h : IsNearlySymmetric.Data q a b B V g) (x : S) (v : ℂ) :
    g.inner x (Complex.I * v) v = 0 := by
  have := kahlerForm_antisymm h x v v
  linarith

/-- The Kähler form of a triple is positive on every complex line, with its orientation:
`η(v, i v) = g(v, v)` is positive for every tangent vector `v ≠ 0`. -/
theorem kahlerForm_pos (h : IsNearlySymmetric.Data q a b B V g) (x : S) {v : ℂ}
    (hv : v ≠ 0) : 0 < g.inner x (Complex.I * v) (Complex.I * v) := by
  rw [h.2.2.2.2.2.2 x v v]
  exact g.pos x v hv

/-- The open set of a triple can be shrunk to one whose closure does not meet the tori.  In a
model of the symmetric product that is a regular space, if the tori form a compact set and the
unordered tuples with a repeated or a marked point a closed set, then a triple contains one
whose open set has closure off the tori: the tori then have a neighbourhood on which the
nearly symmetric structures may be varied. -/
theorem exists_data_subset [RegularSpace X]
    (h : IsNearlySymmetric.Data q a b B V g)
    (hT : IsCompact (torus.model q a ∪ torus.model q b))
    (hZ : IsClosed (q '' {p | ¬ Function.Injective p} ∪ q '' {p | ∃ k, p k ∈ B})) :
    ∃ V' ⊆ V, IsNearlySymmetric.Data q a b B V' g ∧
      Disjoint (closure V') (torus.model q a ∪ torus.model q b) := by
  obtain ⟨hfin, hoff, hV, hdiag, hBV, hdisj, hg⟩ := h
  have hZV : q '' {p | ¬ Function.Injective p} ∪ q '' {p | ∃ k, p k ∈ B} ⊆ V :=
    Set.union_subset hdiag hBV
  obtain ⟨U, W, hU, hW, hTU, hZW, hUW⟩ :=
    SeparatedNhds.of_isCompact_isClosed hT hZ (hdisj.symm.mono_right hZV)
  refine ⟨V ∩ W, Set.inter_subset_left,
    ⟨hfin, hoff, hV.inter hW, fun x hx => ⟨hdiag hx, hZW (Or.inl hx)⟩, fun x hx => ⟨hBV hx, hZW (Or.inr hx)⟩,
      hdisj.mono_left Set.inter_subset_left, hg⟩, Set.disjoint_left.mpr fun x hx hxT => ?_⟩
  have hsub : closure (V ∩ W) ⊆ Uᶜ :=
    closure_minimal (fun y hy hyU => Set.disjoint_left.mp hUW hyU hy.2) hU.isClosed_compl
  exact hsub hx (hTU hxT)

/-- The triples whose marked points meet every region, for which the claims about holomorphic
disks are made, unfolded: an open set that contains the diagonal and the tuples with a marked
point and does not meet the tori, a metric for which multiplication by `i` is an isometry, and a
marked point in every component of the complement of the curves. -/
theorem data_and_meetsEveryRegion_iff :
    IsNearlySymmetric.Data q a b B V g ∧ MeetsEveryRegion a b B ↔
      B.Finite ∧ (∀ z ∈ B, ∀ k, z ∉ a k ∧ z ∉ b k) ∧ IsOpen V ∧ (∀ p, ¬ Function.Injective p → q p ∈ V) ∧ (∀ p k, p k ∈ B → q p ∈ V) ∧
        (∀ p, (∀ k, p k ∈ a k) → q p ∉ V) ∧ (∀ p, (∀ k, p k ∈ b k) → q p ∉ V) ∧
        (∀ (x : S) (v w : ℂ), g.inner x (Complex.I * v) (Complex.I * w) = g.inner x v w) ∧
        ∀ x ∉ ⋃ k, a k ∪ b k, (B ∩ connectedComponentIn (⋃ k, a k ∪ b k)ᶜ x).Nonempty := by
  constructor
  · rintro ⟨⟨hfin, hoff, hV, hdiag, hBV, hdisj, hg⟩, hB⟩
    exact ⟨hfin, fun z hz k => ⟨fun h => Set.disjoint_left.mp hoff hz (Set.mem_iUnion_of_mem k (Or.inl h)),
        fun h => Set.disjoint_left.mp hoff hz (Set.mem_iUnion_of_mem k (Or.inr h))⟩, hV, fun p hp => hdiag ⟨p, hp, rfl⟩, fun p k hk => hBV ⟨p, ⟨k, hk⟩, rfl⟩,
      fun p hp hpV => Set.disjoint_left.mp hdisj hpV (Or.inl ⟨p, hp, rfl⟩),
      fun p hp hpV => Set.disjoint_left.mp hdisj hpV (Or.inr ⟨p, hp, rfl⟩), hg,
      fun x hx => let ⟨z, hz, hz'⟩ := hB x hx; ⟨z, hz, hz'⟩⟩
  · rintro ⟨hfin, hoff, hV, hdiag, hBV, ha, hb, hg, hB⟩
    refine ⟨⟨hfin, Set.disjoint_left.mpr ?_, hV, ?_, ?_, Set.disjoint_left.mpr ?_, hg⟩, fun x hx =>
      let ⟨z, hz, hz'⟩ := hB x hx; ⟨z, hz, hz'⟩⟩
    · intro z hz hzU
      obtain ⟨k, hk | hk⟩ := Set.mem_iUnion.mp hzU
      · exact (hoff z hz k).1 hk
      · exact (hoff z hz k).2 hk
    · rintro x ⟨p, hp, rfl⟩
      exact hdiag p hp
    · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
      exact hBV p k hk
    · rintro x hxV (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ha p hp hxV
      · exact hb p hp hxV

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- A path that is nearly symmetric for a triple is the complex structure of the symmetric
product at every unordered tuple with a marked point. -/
theorem eq_I_smul_of_mem_marked (h : IsNearlySymmetric.Data q a b B V g)
    (hJ : IsNearlySymmetricPathFor q V g J) {p : Fin d → S} {k : Fin d} (hk : p k ∈ B) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (v : Fin d → ℂ) : J s (q p) v = Complex.I • v :=
  SymmetricProductSanity.eq_I_smul_of_mem_basepoints h.2.2 hJ hk hs v

/-- A path that is nearly symmetric for a triple is the complex structure of the symmetric
product on the diagonal. -/
theorem eq_I_smul_of_not_injective (h : IsNearlySymmetric.Data q a b B V g)
    (hJ : IsNearlySymmetricPathFor q V g J) {p : Fin d → S} (hp : ¬ Function.Injective p)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (v : Fin d → ℂ) : J s (q p) v = Complex.I • v :=
  SymmetricProductSanity.eq_I_smul_of_not_injective h.2.2 hJ hp hs v

/-- A nearly symmetric structure comes with admissible marked points, open set and Kähler form,
its square is `-1`, and it is multiplication by `i` on the diagonal and at the tuples with a
marked point. -/
theorem properties_of_model {J : ∀ x : X,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (h : IsNearlySymmetric.model q a b B V g J) :
    IsNearlySymmetric.Data q a b B V g ∧ (∀ x v, J x (J x v) = -v) ∧
      (∀ p : Fin d → S, (¬ Function.Injective p ∨ ∃ k, p k ∈ B) → ∀ v : Fin d → ℂ,
        J (q p) v = Complex.I • v) :=
  ⟨h.1, fun x v => h.2.1.1 0 (Set.left_mem_Icc.mpr zero_le_one) x v, fun p hp v =>
    hp.elim (fun hp => eq_I_smul_of_not_injective h.1 h.2 hp (Set.left_mem_Icc.mpr zero_le_one) v)
      fun ⟨_, hk⟩ => eq_I_smul_of_mem_marked h.1 h.2 hk (Set.left_mem_Icc.mpr zero_le_one) v⟩

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- A structure taken for every parameter from a smooth path of almost complex structures is
one itself. -/
theorem isAlmostComplexPath_apply (h : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (fun _ => J s) :=
  ⟨fun _ _ => h.1 s hs, h.2.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn
    fun _ _ => ⟨hs, Set.mem_univ _⟩⟩

/-- The members of a path of nearly symmetric structures are nearly symmetric structures, and
the constant path at a nearly symmetric structure is a path of them. -/
theorem model_apply_of_path (h : IsNearlySymmetric.Data q a b B V g)
    (hJ : IsNearlySymmetricPathFor q V g J) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsNearlySymmetric.model q a b B V g (J s) :=
  ⟨h, isAlmostComplexPath_apply hJ.1 hs, fun _ _ => hJ.2.1 s hs, fun _ _ => hJ.2.2 s hs⟩

/-- The tori are totally real for a nearly symmetric structure.  At a tuple `p` on the torus of
`a` or on that of `b`, the tangent vectors of the torus have as entries real multiples of fixed
tangent vectors `τ k` of the curves; `J` sends none of them, other than zero, to another one. -/
theorem tori_totallyReal {J : ∀ x : X,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (h : IsNearlySymmetric.model q a b B V g J) {v w τ : Fin d → ℂ} {x : Fin d → S}
    {r t : Fin d → ℝ} (hx : (∀ k, x k ∈ a k) ∨ ∀ k, x k ∈ b k)
    (hv : ∀ k, v k = r k * τ k) (hw : ∀ k, w k = t k * τ k)
    (hJ : mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) q x w =
      J (q x) (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) q x v)) :
    v = 0 :=
  SymmetricProductSanity.eq_zero_of_isNearlySymmetricPathFor h.2
    (Set.left_mem_Icc.mpr zero_le_one)
    (fun hV => Set.disjoint_left.mp h.1.2.2.2.2.2.1 hV
      (hx.elim (fun hx => Or.inl ⟨x, hx, rfl⟩) fun hx => Or.inr ⟨x, hx, rfl⟩))
    hv hw h.1.2.2.2.2.2.2 hJ

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The tori are Lagrangian: the form `η × ⋯ × η` of admissible data vanishes on two tangent
vectors of the product whose entries are real multiples of the same vectors `τ k`, as the tangent
vectors of a product of curves are. -/
theorem tori_lagrangian (h : IsNearlySymmetric.Data q a b B V g) (p : Fin d → S)
    {v w τ : Fin d → ℂ} {r t : Fin d → ℝ} (hv : ∀ k, v k = r k * τ k)
    (hw : ∀ k, w k = t k * τ k) : ∑ k, g.inner (p k) (Complex.I * v k) (w k) = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  have e5 : (Complex.I * v k : ℂ) = (r k : ℝ) • (Complex.I * τ k) := by
    rw [hv k, Complex.real_smul]
    ring
  have e6 : (w k : ℂ) = (t k : ℝ) • τ k := by rw [hw k, Complex.real_smul]
  have e7 : g.inner (p k) ((r k : ℝ) • (Complex.I * τ k)) ((t k : ℝ) • τ k) =
      r k * (t k * g.inner (p k) (Complex.I * τ k) (τ k)) :=
    (congrArg (fun L => L ((t k : ℝ) • τ k))
      ((g.inner (p k)).map_smul (r k) (Complex.I * τ k))).trans
      (congrArg (fun y => r k • y) ((g.inner (p k) (Complex.I * τ k)).map_smul (t k) (τ k)))
  rw [e5, e6, e7, kahlerForm_self h, mul_zero, mul_zero]

/-- The pairing `η × ⋯ × η` does not depend on the order of the factors, so it induces a form
on the symmetric product. -/
theorem sum_inner_comp_perm (p : Fin d → S) (v w : Fin d → ℂ) (σ : Equiv.Perm (Fin d)) :
    ∑ k, g.inner ((p ∘ σ) k) (Complex.I * (v ∘ σ) k) ((w ∘ σ) k) =
      ∑ k, g.inner (p k) (Complex.I * v k) (w k) :=
  Equiv.sum_comp σ fun k => g.inner (p k) (Complex.I * v k) (w k)

end General

/-! ### Triples on the symmetric product -/

section Canonical

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- A triple on the symmetric product, in terms of the points of the unordered tuples: the set
`V` is open, it contains every unordered tuple with a repeated point and every unordered tuple
with a marked point, it does not meet the two tori, and multiplication by `i` is an isometry of
the metric. -/
theorem data_iff_points :
    IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g ↔
      B.Finite ∧ Disjoint B (⋃ k, a k ∪ b k) ∧ IsOpen V ∧
        (∀ s : SymmetricProductSpace S d, ¬ (SymmetricProductSpace.points s).Nodup → s ∈ V) ∧
        (∀ s : SymmetricProductSpace S d,
          (∃ x ∈ SymmetricProductSpace.points s, x ∈ B) → s ∈ V) ∧
        Disjoint V (torus a ∪ torus b) ∧
        ∀ (x : S) (v w : ℂ), g.inner x (Complex.I * v) (Complex.I * w) = g.inner x v w := by
  constructor
  · rintro ⟨hfin, hoff, hV, hdiag, hBV, hdisj, hg⟩
    refine ⟨hfin, hoff, hV, fun s hs => ?_, fun s hs => ?_, hdisj, hg⟩
    · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective s
      exact hdiag ⟨p, fun hp => hs (SymmetricProductSpace.nodup_points_mk.2 hp), rfl⟩
    · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective s
      obtain ⟨x, hx, hxB⟩ := hs
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hx
      exact hBV ⟨p, ⟨k, hxB⟩, rfl⟩
  · rintro ⟨hfin, hoff, hV, hdiag, hBV, hdisj, hg⟩
    refine ⟨hfin, hoff, hV, ?_, ?_, hdisj, hg⟩
    · rintro x ⟨p, hp, rfl⟩
      exact hdiag _ fun h => hp (SymmetricProductSpace.nodup_points_mk.1 h)
    · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
      exact hBV _ ⟨p k, SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩, hk⟩

/-- A triple in a model of the symmetric product whose quotient map is continuous and does not
depend on the order of the points gives a triple on the symmetric product: its open set is the
set of the unordered tuples of the tuples of points that the model sends into the open set of
the model. -/
theorem data_image_preimage {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X} {W : Set X} (hq : Continuous q)
    (hσ : ∀ (p : Fin d → S) (σ : Equiv.Perm (Fin d)), q (p ∘ σ) = q p)
    (h : IsNearlySymmetric.Data q a b B W g) :
    IsNearlySymmetric.Data SymmetricProductSpace.mk a b B (SymmetricProductSpace.mk '' (q ⁻¹' W)) g := by
  obtain ⟨hfin, hoff, hW, hdiag, hBW, hdisj, hg⟩ := h
  have hmem : ∀ p : Fin d → S,
      SymmetricProductSpace.mk p ∈ SymmetricProductSpace.mk '' (q ⁻¹' W) → q p ∈ W := by
    rintro p ⟨p', hp', h⟩
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 h
    rw [hσ]
    exact hp'
  refine ⟨hfin, hoff, SymmetricProductSpace.isOpenMap_mk _ (hW.preimage hq), ?_, ?_,
    Set.disjoint_left.mpr ?_, hg⟩
  · rintro x ⟨p, hp, rfl⟩
    exact ⟨p, hdiag ⟨p, hp, rfl⟩, rfl⟩
  · rintro x ⟨p, hp, rfl⟩
    exact ⟨p, hBW ⟨p, hp, rfl⟩, rfl⟩
  · rintro x hxV (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact Set.disjoint_left.mp hdisj (hmem p hxV) (Or.inl ⟨p, hp, rfl⟩)
    · exact Set.disjoint_left.mp hdisj (hmem p hxV) (Or.inr ⟨p, hp, rfl⟩)

/-- The complex structure `Sym^d(j)` is nearly symmetric for every choice of the marked points,
the open set and the Kähler form. -/
theorem isNearlySymmetric_smul_I (h : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g) :
    IsNearlySymmetric a b B V g (fun _ =>
      ((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) :=
  ⟨h, ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.2.2.2.1 g⟩

/-- The space of the nearly symmetric structures is not empty exactly when the conditions on
the marked points, the open set and the Kähler form hold. -/
theorem exists_isNearlySymmetric_iff :
    (∃ J, IsNearlySymmetric a b B V g J) ↔
      IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g :=
  ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨_, isNearlySymmetric_smul_I h⟩⟩

variable {J : ∀ x : SymmetricProductSpace S d,
  TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- Off `V` the taming condition is not empty: the quotient map is there a local diffeomorphism,
so for every tangent vector `v ≠ 0` of the product there is a `w` sent to `J` of the image of
`v`, and `ω(v, w) > 0` for it. -/
theorem exists_pairing_pos (h : IsNearlySymmetric a b B V g J) {p : Fin d → S}
    (hp : SymmetricProductSpace.mk p ∉ V) {v : Fin d → ℂ} (hv : v ≠ 0) :
    ∃ w : Fin d → ℂ,
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p w =
        J (SymmetricProductSpace.mk p)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v) ∧
        0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  have hinj : Function.Injective p := by
    by_contra hn
    exact hp (h.1.2.2.2.1 ⟨p, hn, rfl⟩)
  obtain ⟨w, hw⟩ := (SymmetricProductSpace.bijective_mfderiv_mk hinj).2
    (J (SymmetricProductSpace.mk p)
      (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v))
  have hw' := (ComplexStructurePath.mfderiv_mk_real p w).trans hw
  exact ⟨w, hw', h.2.2.2 0 (Set.left_mem_Icc.mpr zero_le_one) p hp v w hv hw'⟩

/-- The opposite `-i` of the complex structure is not nearly symmetric, on a surface with a
point at which it could differ: it does not tame `η × ⋯ × η` off `V`. -/
theorem not_isNearlySymmetric_neg_smul_I [NeZero d] (hV : V ≠ Set.univ) :
    ¬ IsNearlySymmetric a b B V g (fun _ =>
      -((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) := by
  intro h
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem V).1 hV
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  have hinj : Function.Injective p := by
    by_contra hn
    exact hx (h.1.2.2.2.1 ⟨p, hn, rfl⟩)
  have hv : (fun _ => 1 : Fin d → ℂ) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  obtain ⟨w, hw, hpos⟩ := exists_pairing_pos h hx hv
  rw [ComplexStructurePath.mfderiv_mk_real, ComplexStructurePath.mfderiv_mk_real] at hw
  have hw1 : w = -(Complex.I • fun _ => 1 : Fin d → ℂ) := by
    refine (SymmetricProductSpace.bijective_mfderiv_mk hinj).1 ?_
    set D : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p with hD
    have hw' : D w = -(Complex.I • D fun _ => 1) := hw
    change D w = D (-(Complex.I • fun _ => 1 : Fin d → ℂ))
    rw [hw', map_neg, map_smul]
  subst hw1
  have h1 : ∀ k, g.inner (p k) (Complex.I * (1 : ℂ)) (-(Complex.I • fun _ => 1 : Fin d → ℂ) k) < 0 := by
    intro k
    have e : (-(Complex.I • fun _ => 1 : Fin d → ℂ) k : ℂ) = -Complex.I := by simp
    rw [e, mul_one]
    have h2 := g.pos (p k) Complex.I Complex.I_ne_zero
    have h3 : g.inner (p k) Complex.I (-Complex.I) = -g.inner (p k) Complex.I Complex.I :=
      (g.inner (p k) Complex.I).map_neg Complex.I
    linarith
  exact absurd hpos (not_lt.mpr (Finset.sum_nonpos fun k _ => (h1 k).le))

/-- At a tuple of distinct points, taming is an open condition on the endomorphism: the space
of the nearly symmetric structures is open, point by point, in that of the almost complex
structures equal to the complex one on `V`. -/
theorem isOpen_setOf_tames {p : Fin d → S} (hp : Function.Injective p) :
    IsOpen {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p w =
        L (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v) →
      0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k)} := by
  set D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p with hD
  have hbij : Function.Bijective D := by
    have := SymmetricProductSpace.bijective_mfderiv_mk hp
    exact (funext (ComplexStructurePath.mfderiv_mk_real p) : ⇑D = _) ▸ this
  let e : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ) :=
    (LinearEquiv.ofBijective (D : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)) hbij).toContinuousLinearEquiv
  have he : ∀ v, e v = D v := fun _ => rfl
  let G : ∀ k, ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun k => g.inner (p k)
  let Q : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → (Fin d → ℂ) → ℝ :=
    fun L v => ∑ k, G k (Complex.I * v k) (e.symm (L (D v)) k)
  have hset : ∀ L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (∀ v w : Fin d → ℂ, v ≠ 0 → D w = L (D v) → 0 < ∑ k, G k (Complex.I * v k) (w k)) ↔
        ∀ v ∈ Metric.sphere (0 : Fin d → ℂ) 1, 0 < Q L v := by
    intro L
    constructor
    · intro h v hv
      refine h v _ (ne_zero_of_mem_unit_sphere ⟨v, hv⟩) ?_
      rw [← he, e.apply_symm_apply]
    · intro h v w hv hw
      have hw' : w = e.symm (L (D v)) := by rw [← hw, ← he, e.symm_apply_apply]
      subst hw'
      have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin d → ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have hQ : Q L (‖v‖⁻¹ • v) = ‖v‖⁻¹ * ‖v‖⁻¹ * Q L v := by
        simp only [Q, Pi.smul_apply, map_smul, mul_smul_comm, smul_eq_mul, Finset.mul_sum,
          FunLike.coe_smul, Pi.smul_apply]
        exact Finset.sum_congr rfl fun k _ => by ring
      have := h _ hu
      rw [hQ] at this
      exact pos_of_mul_pos_right this (by positivity)
  have hQc : Continuous fun z : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × (Fin d → ℂ) => Q z.1 z.2 := by
    fun_prop
  rw [isOpen_iff_mem_nhds]
  intro L hL
  have hL' := (hset L).1 hL
  filter_upwards [(isCompact_sphere (0 : Fin d → ℂ) 1).eventually_forall_of_forall_eventually
    (x₀ := L) (P := fun L v => 0 < Q L v) fun v hv => hQc.continuousAt.eventually (lt_mem_nhds (hL' v hv))] with L' hL''
  exact (hset L').2 hL''

end Canonical

/-! ### The plane with two lines -/

/-- The three marked points form a finite set. -/
theorem finite_marked : marked.Finite := by simp [marked]

/-- The three marked points lie off the two lines. -/
theorem disjoint_marked_lines : Disjoint marked (⋃ k, lineA k ∪ lineB k) := by
  rw [iUnion_lines, Set.disjoint_left]
  intro z hz hl
  rcases hz with rfl | rfl | rfl <;> rcases hl with h | h <;> norm_num at h

/-- On the plane, as the symmetric product of one copy of itself, with the vertical lines of
real part `1` and `-1` and the marked points `-2`, `0`, `2`: the three open disks of radius
`1 / 2` about the marked points and the standard area form make up a triple. -/
theorem data_disks :
    IsNearlySymmetric.Data (fun p : Fin 1 → ℂ => p) lineA lineB marked disks planeMetric :=
  ⟨finite_marked, disjoint_marked_lines, isNearlySymmetricData_disks⟩

/-- On the first symmetric product of the plane, with the two vertical lines and the three
marked points: the unordered tuples of one point of the three open disks about the marked
points, and the standard area form, make up a triple. -/
theorem data_mk_image_disks :
    IsNearlySymmetric.Data SymmetricProductSpace.mk lineA lineB marked
      ((SymmetricProductSpace.mk : (Fin 1 → ℂ) → SymmetricProductSpace ℂ 1) '' disks)
      planeMetric :=
  data_image_preimage (q := fun p : Fin 1 → ℂ => p) continuous_id
    (fun p σ => by rw [Subsingleton.elim σ 1]; rfl) data_disks

/-- With the open strip between the two lines in place of the middle disk one still has a
triple, since the strip does not meet the lines; but the closure of the strip contains the
lines, which have no neighbourhood off it. -/
theorem data_stripDisks_and_not_disjoint_closure :
    IsNearlySymmetric.Data (fun p : Fin 1 → ℂ => p) lineA lineB marked stripDisks
        planeMetric ∧
      ¬ Disjoint (closure stripDisks)
        (torus.model (fun p : Fin 1 → ℂ => p) lineA ∪ torus.model (fun p : Fin 1 → ℂ => p) lineB) :=
  ⟨⟨finite_marked, disjoint_marked_lines, isNearlySymmetricData_stripDisks⟩, not_disjoint_closure_stripDisks⟩

/-- The marked point `0` alone, with the disk about it, gives a triple for the two lines: a
triple may have any marked points off the curves, also when the regions to the right and to the
left of the lines contain none. -/
theorem data_disk :
    IsNearlySymmetric.Data (fun p : Fin 1 → ℂ => p) lineA lineB {0} {x | ‖x 0‖ < 1 / 2}
      planeMetric :=
  ⟨Set.finite_singleton _, disjoint_marked_lines.mono_left (by simp [marked]),
    isNearlySymmetricData_disk⟩

/-- The disk about `0` alone gives no triple for the three marked points: it does not contain
the marked points `2` and `-2`. -/
theorem not_data_marked_disk :
    ¬ IsNearlySymmetric.Data (fun p : Fin 1 → ℂ => p) lineA lineB marked
      {x | ‖x 0‖ < 1 / 2} planeMetric := fun h => by
  have h2 : (fun _ => 2 : Fin 1 → ℂ) ∈ {x : Fin 1 → ℂ | ‖x 0‖ < 1 / 2} :=
    h.2.2.2.2.1 ⟨fun _ => 2, ⟨0, by simp [marked]⟩, rfl⟩
  rw [Set.mem_ofPred_eq] at h2
  norm_num at h2

/-- On the first symmetric product of the plane, the unordered tuples of one point of the disk
about `0` give no triple for the three marked points. -/
theorem not_data_mk_image_disk :
    ¬ IsNearlySymmetric.Data SymmetricProductSpace.mk lineA lineB marked
      ((SymmetricProductSpace.mk : (Fin 1 → ℂ) → SymmetricProductSpace ℂ 1) ''
        {x | ‖x 0‖ < 1 / 2}) planeMetric := fun h => by
  obtain ⟨p, hp, hp2⟩ := h.2.2.2.2.1 ⟨fun _ => 2, ⟨0, by simp [marked]⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p fun _ => 2).1 hp2
  have h0 : p 0 = 2 := by
    have := congrFun hσ (σ⁻¹ 0)
    simpa using this.symm
  rw [Set.mem_ofPred_eq, h0] at hp
  norm_num at hp

/-- An open set that meets one of the lines gives no triple: the whole plane contains the
marked points, and it is not the open set of a triple for the two lines. -/
theorem not_data_univ :
    ¬ IsNearlySymmetric.Data (fun p : Fin 1 → ℂ => p) lineA lineB marked Set.univ
      planeMetric := fun h =>
  Set.disjoint_left.mp h.2.2.2.2.2.1 (Set.mem_univ fun _ => (1 : ℂ))
    (Or.inl ⟨fun _ => 1, fun _ => by simp [lineA], rfl⟩)

/-- An open set that meets the second line only gives no triple: the complement of the first
line is open, contains the three marked points and misses the first line, but it meets the
second line. -/
theorem not_data_compl_lineA :
    ¬ IsNearlySymmetric.Data (fun p : Fin 1 → ℂ => p) lineA lineB marked
      {x | (x 0).re ≠ 1} planeMetric := fun h =>
  Set.disjoint_left.mp h.2.2.2.2.2.1
    (show (fun _ => -1 : Fin 1 → ℂ) ∈ {x : Fin 1 → ℂ | (x 0).re ≠ 1} by
      rw [Set.mem_ofPred_eq]
      norm_num)
    (Or.inr ⟨fun _ => -1, fun _ => by simp [lineB], rfl⟩)

/-- The three closed disks of radius `1 / 2` about the marked points give no triple: their union
contains the divisors of the marked points and misses the lines, but it is not open. -/
theorem not_data_closedDisks :
    ¬ IsNearlySymmetric.Data (fun p : Fin 1 → ℂ => p) lineA lineB marked
      ({x | ‖x 0‖ ≤ 1 / 2} ∪ {x | ‖x 0 - 2‖ ≤ 1 / 2} ∪ {x | ‖x 0 + 2‖ ≤ 1 / 2})
      planeMetric := fun h => by
  have hc : Continuous fun t : ℝ => (fun _ : Fin 1 => (t : ℂ)) :=
    continuous_pi fun _ => Complex.continuous_ofReal
  have hpre := h.2.2.1.preimage hc
  have hmem : (1 / 2 : ℝ) ∈ (fun t : ℝ => (fun _ : Fin 1 => (t : ℂ))) ⁻¹'
      ({x | ‖x 0‖ ≤ 1 / 2} ∪ {x | ‖x 0 - 2‖ ≤ 1 / 2} ∪ {x | ‖x 0 + 2‖ ≤ 1 / 2}) := by
    refine Or.inl (Or.inl ?_)
    show ‖((1 / 2 : ℝ) : ℂ)‖ ≤ 1 / 2
    rw [Complex.norm_real]
    norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre (1 / 2) hmem
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  have hδε : min ε 1 ≤ ε := min_le_left _ _
  have hδ1 : min ε 1 ≤ 1 := min_le_right _ _
  have hy : (1 / 2 + min ε 1 / 2 : ℝ) ∈ Metric.ball (1 / 2 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  have key : ∀ c : ℝ, ‖((1 / 2 + min ε 1 / 2 : ℝ) : ℂ) + (c : ℂ)‖ = |1 / 2 + min ε 1 / 2 + c| := by
    intro c
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  rcases hball hy with (h1 | h2) | h3
  · have h1' : ‖((1 / 2 + min ε 1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ)‖ ≤ 1 / 2 := by simpa using h1
    rw [key, abs_of_pos (by positivity)] at h1'
    linarith
  · have h2' : ‖((1 / 2 + min ε 1 / 2 : ℝ) : ℂ) + ((-2 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
      have : ((1 / 2 + min ε 1 / 2 : ℝ) : ℂ) + ((-2 : ℝ) : ℂ) =
          ((1 / 2 + min ε 1 / 2 : ℝ) : ℂ) - 2 := by
        push_cast
        ring
      rw [this]
      exact h2
    rw [key, abs_of_neg (by linarith)] at h2'
    linarith
  · have h3' : ‖((1 / 2 + min ε 1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
      have : ((1 / 2 + min ε 1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) =
          ((1 / 2 + min ε 1 / 2 : ℝ) : ℂ) + 2 := by
        push_cast
        ring
      rw [this]
      exact h3
    rw [key, abs_of_pos (by positivity)] at h3'
    linarith

/-- The three disks with a Riemannian metric that is not Hermitian give no triple: for the
metric `u.re * v.re + 2 * u.im * v.im` of the plane, multiplication by `i` sends the vector `1`
of square length `1` to the vector `i` of square length `2`, so the metric is not that of a
Kähler form. -/
theorem not_data_disks_skewMetric :
    ¬ IsNearlySymmetric.Data (fun p : Fin 1 → ℂ => p) lineA lineB marked disks
      SkewMetric.skewMetric := fun h =>
  SkewMetric.not_skewMetric_mul_I h.2.2.2.2.2.2

/-- On the first symmetric product of the plane, the unordered tuples of one point of the three
disks give no triple with the metric `u.re * v.re + 2 * u.im * v.im`, which is not Hermitian,
though they give one with the standard metric. -/
theorem not_data_mk_image_disks_skewMetric :
    ¬ IsNearlySymmetric.Data SymmetricProductSpace.mk lineA lineB marked
      ((SymmetricProductSpace.mk : (Fin 1 → ℂ) → SymmetricProductSpace ℂ 1) '' disks)
      SkewMetric.skewMetric := fun h =>
  SkewMetric.not_skewMetric_mul_I h.2.2.2.2.2.2

/-! ### The symmetric square of the plane -/

/-- The two vertical lines, as a family of two curves of the plane. -/
def twoLines : Fin 2 → Set ℂ := ![{z | z.re = 1}, {z | z.re = -1}]

/-- In the symmetric square of the plane: the unordered pairs close to the diagonal, and those
with a point close to one of the marked points `0`, `2`, `-2`. -/
def squareNeighbourhood : Set (Fin 2 → ℂ) :=
  {x | ‖x 0 ^ 2 - 4 * x 1‖ < 1} ∪ {x | ‖x 1‖ < 1 / 2} ∪ {x | ‖x 1 - 2 * x 0 + 4‖ < 1} ∪
    {x | ‖x 1 + 2 * x 0 + 4‖ < 1}

/-- For a point `u` on the line of real part `1` and a point `v` on the line of real part `-1`,
the unordered pair `{u, v}` stays away from the diagonal and from the three marked points. -/
theorem bounds_of_re {u v : ℂ} (hu : u.re = 1) (hv : v.re = -1) :
    4 ≤ ‖(u + v) ^ 2 - 4 * (u * v)‖ ∧ 1 ≤ ‖u * v‖ ∧ 3 ≤ ‖u * v - 2 * (u + v) + 4‖ ∧
      3 ≤ ‖u * v + 2 * (u + v) + 4‖ := by
  have key : ∀ z : ℂ, |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm
  have h1 : 2 ≤ ‖u - v‖ := by
    have := key (u - v)
    rw [Complex.sub_re, hu, hv] at this
    norm_num at this
    exact this
  have h2 : 1 ≤ ‖u‖ := by
    have := key u
    rw [hu] at this
    norm_num at this
    exact this
  have h3 : 1 ≤ ‖v‖ := by
    have := key v
    rw [hv] at this
    norm_num at this
    exact this
  have h4 : 1 ≤ ‖u - 2‖ := by
    have := key (u - 2)
    rw [Complex.sub_re, hu] at this
    norm_num at this
    exact this
  have h5 : 3 ≤ ‖v - 2‖ := by
    have := key (v - 2)
    rw [Complex.sub_re, hv] at this
    norm_num at this
    exact this
  have h6 : 3 ≤ ‖u + 2‖ := by
    have := key (u + 2)
    rw [Complex.add_re, hu] at this
    norm_num at this
    exact this
  have h7 : 1 ≤ ‖v + 2‖ := by
    have := key (v + 2)
    rw [Complex.add_re, hv] at this
    norm_num at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (u + v) ^ 2 - 4 * (u * v) = (u - v) ^ 2 by ring, norm_pow]
    nlinarith
  · rw [norm_mul]
    nlinarith
  · rw [show u * v - 2 * (u + v) + 4 = (u - 2) * (v - 2) by ring, norm_mul]
    nlinarith
  · rw [show u * v + 2 * (u + v) + 4 = (u + 2) * (v + 2) by ring, norm_mul]
    nlinarith

/-- A point of the tori of the two lines in the symmetric square of the plane stays away from
the diagonal and from the three marked points. -/
theorem bounds_of_mem_torus {x : Fin 2 → ℂ}
    (hx : x ∈ torus.model vieta twoLines ∪ torus.model vieta twoLines) :
    4 ≤ ‖x 0 ^ 2 - 4 * x 1‖ ∧ 1 ≤ ‖x 1‖ ∧ 3 ≤ ‖x 1 - 2 * x 0 + 4‖ ∧
      3 ≤ ‖x 1 + 2 * x 0 + 4‖ := by
  rw [Set.union_self, twoLines, SymmetricProductSanity.torus_vieta] at hx
  obtain ⟨u, hu, v, hv, rfl⟩ := hx
  simpa using bounds_of_re hu hv

/-- In the symmetric square of the plane, with the two vertical lines of real part `1` and `-1`
for both families of curves, so that both tori are the set of the unordered pairs with a point
on each line, and the marked points `-2`, `0`, `2`: the set of the pairs close to the diagonal
or with a point close to a marked point, and the standard area form, make up a triple. -/
theorem data_vieta :
    IsNearlySymmetric.Data vieta twoLines twoLines marked squareNeighbourhood
      planeMetric := by
  refine ⟨finite_marked, ?_, ?_, ?_, ?_, ?_, planeMetric_mul_I⟩
  · rw [Set.disjoint_left]
    intro z hz hl
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hl
    rw [Set.union_self] at hk
    refine Set.disjoint_left.mp disjoint_marked_lines hz ?_
    rw [iUnion_lines]
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr hk
  · exact (((isOpen_lt (by fun_prop) continuous_const).union
      (isOpen_lt (by fun_prop) continuous_const)).union
      (isOpen_lt (by fun_prop) continuous_const)).union
      (isOpen_lt (by fun_prop) continuous_const)
  · rintro x ⟨p, hp, rfl⟩
    have h01 : p 0 = p 1 := by
      by_contra hne
      refine hp fun i j hij => ?_
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne
    refine Or.inl (Or.inl (Or.inl ?_))
    have h0 : vieta p 0 ^ 2 - 4 * vieta p 1 = 0 := by
      simp only [vieta, Matrix.cons_val_zero, Matrix.cons_val_one, h01]
      ring
    rw [Set.mem_ofPred_eq, h0, norm_zero]
    exact one_pos
  · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
    simp only [marked, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    have hx0 : vieta p 0 = p 0 + p 1 := rfl
    have hx1 : vieta p 1 = p 0 * p 1 := rfl
    rcases hk with hk | hk | hk
    · refine Or.inr ?_
      have h0 : vieta p 1 + 2 * vieta p 0 + 4 = 0 := by
        rw [hx0, hx1]
        fin_cases k
        · have hk' : p 0 = -2 := hk
          linear_combination (p 1 + 2) * hk'
        · have hk' : p 1 = -2 := hk
          linear_combination (p 0 + 2) * hk'
      rw [Set.mem_ofPred_eq, h0, norm_zero]
      exact one_pos
    · refine Or.inl (Or.inl (Or.inr ?_))
      have h0 : vieta p 1 = 0 := by
        rw [hx1]
        fin_cases k
        · have hk' : p 0 = 0 := hk
          linear_combination p 1 * hk'
        · have hk' : p 1 = 0 := hk
          linear_combination p 0 * hk'
      rw [Set.mem_ofPred_eq, h0, norm_zero]
      norm_num
    · refine Or.inl (Or.inr ?_)
      have h0 : vieta p 1 - 2 * vieta p 0 + 4 = 0 := by
        rw [hx0, hx1]
        fin_cases k
        · have hk' : p 0 = 2 := hk
          linear_combination (p 1 - 2) * hk'
        · have hk' : p 1 = 2 := hk
          linear_combination (p 0 - 2) * hk'
      rw [Set.mem_ofPred_eq, h0, norm_zero]
      exact one_pos
  · rw [Set.disjoint_left]
    intro x hx hxT
    obtain ⟨b1, b2, b3, b4⟩ := bounds_of_mem_torus hxT
    rcases hx with ((h | h) | h) | h <;> · rw [Set.mem_ofPred_eq] at h; linarith

/-- The closure of the open set of the triple of the two lines in the symmetric square of the
plane does not meet the tori: the tori have a neighbourhood off the open set. -/
theorem disjoint_closure_squareNeighbourhood :
    Disjoint (closure squareNeighbourhood)
      (torus.model vieta twoLines ∪ torus.model vieta twoLines) := by
  have hcl : closure squareNeighbourhood ⊆
      {x | ‖x 0 ^ 2 - 4 * x 1‖ ≤ 1} ∪ {x | ‖x 1‖ ≤ 1 / 2} ∪ {x | ‖x 1 - 2 * x 0 + 4‖ ≤ 1} ∪
        {x | ‖x 1 + 2 * x 0 + 4‖ ≤ 1} :=
    closure_minimal
      (Set.union_subset_union
        (Set.union_subset_union
          (Set.union_subset_union (fun x (h : ‖x 0 ^ 2 - 4 * x 1‖ < 1) => le_of_lt h)
            fun x (h : ‖x 1‖ < 1 / 2) => le_of_lt h)
          fun x (h : ‖x 1 - 2 * x 0 + 4‖ < 1) => le_of_lt h)
        fun x (h : ‖x 1 + 2 * x 0 + 4‖ < 1) => le_of_lt h)
      ((((isClosed_le (by fun_prop) continuous_const).union
        (isClosed_le (by fun_prop) continuous_const)).union
        (isClosed_le (by fun_prop) continuous_const)).union
        (isClosed_le (by fun_prop) continuous_const))
  rw [Set.disjoint_left]
  intro x hx hxT
  obtain ⟨b1, b2, b3, b4⟩ := bounds_of_mem_torus hxT
  rcases hcl hx with ((h | h) | h) | h <;> · rw [Set.mem_ofPred_eq] at h; linarith

/-- On the symmetric square of the plane, with the two vertical lines for both families of
curves and the three marked points: the unordered pairs whose sum and product lie in the open
set of the model make up, with the standard area form, a triple. -/
theorem data_mk_image_squareNeighbourhood :
    IsNearlySymmetric.Data SymmetricProductSpace.mk twoLines twoLines marked
      ((SymmetricProductSpace.mk : (Fin 2 → ℂ) → SymmetricProductSpace ℂ 2) ''
        (vieta ⁻¹' squareNeighbourhood)) planeMetric := by
  refine data_image_preimage (q := vieta) ?_ (fun p σ => ?_)
    data_vieta
  · exact continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 0).add (continuous_apply 1)
      · exact (continuous_apply 0).mul (continuous_apply 1)
  · exact SymmetricProductSanity.comp_perm SymmetricProductSanity.isSymmetricProduct_vieta p σ

/-- In the symmetric square of the plane, without curves and with the marked point `0`: the open
set of the unordered pairs `{u, v}` with `|u v| < 1` contains the pairs with the marked point,
and it gives no triple, since it does not contain the diagonal. -/
theorem not_data_vieta_mul :
    ¬ IsNearlySymmetric.Data vieta noCurves noCurves {0} {x | ‖x 1‖ < 1} planeMetric :=
  fun h => by
    have h2 : vieta (fun _ => 2) ∈ {x : Fin 2 → ℂ | ‖x 1‖ < 1} :=
      h.2.2.2.1 ⟨fun _ => 2, fun hinj => absurd (hinj (a₁ := 0) (a₂ := 1) rfl) (by decide), rfl⟩
    have h4 : vieta (fun _ => 2) 1 = 4 := by
      simp only [vieta, Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_num
    rw [Set.mem_ofPred_eq, h4] at h2
    norm_num at h2

/-! ### Structures on the symmetric products of the plane -/

/-- On the symmetric square of the plane, with the two lines and the three marked points, the
complex structure is nearly symmetric for the neighbourhood of the diagonal and of the divisors
of the marked points. -/
theorem isNearlySymmetric_square :
    IsNearlySymmetric twoLines twoLines marked
      ((SymmetricProductSpace.mk : (Fin 2 → ℂ) → SymmetricProductSpace ℂ 2) ''
        (vieta ⁻¹' squareNeighbourhood)) planeMetric (fun _ =>
      ((Complex.I • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).restrictScalars ℝ :
        (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ))) :=
  isNearlySymmetric_smul_I data_mk_image_squareNeighbourhood

/-- With the disk about `0` alone, no structure on the first symmetric product of the plane is
nearly symmetric for the three marked points. -/
theorem not_exists_isNearlySymmetric_mk_image_disk :
    ¬ ∃ J, IsNearlySymmetric lineA lineB marked
      ((SymmetricProductSpace.mk : (Fin 1 → ℂ) → SymmetricProductSpace ℂ 1) ''
        {x | ‖x 0‖ < 1 / 2}) planeMetric J := fun h =>
  not_data_mk_image_disk (exists_isNearlySymmetric_iff.1 h)

/-- On the plane with the two lines, the three marked points and the three disks, the sheared
structure is nearly symmetric, and it is not the complex structure: at the point `4` it differs
from multiplication by `i`. -/
theorem model_shearedJ_and_ne :
    IsNearlySymmetric.model (fun p : Fin 1 → ℂ => p) lineA lineB marked disks planeMetric
        (shearedJ outerBump) ∧
      shearedJ outerBump (fun _ => 4) (fun _ => 1) ≠ Complex.I • (fun _ => 1 : Fin 1 → ℂ) := by
  refine ⟨⟨data_disks, isNearlySymmetricPathFor_shearedJ contDiff_outerBump
    fun _ => outerBump_eq_zero_of_mem_disks⟩, fun h => ?_⟩
  have h1 := congrArg Complex.re (congrFun h 0)
  rw [shearedJ_apply] at h1
  simp at h1
  exact outerBump_four.ne' h1

/-- A smooth almost complex structure that tames the area form and differs from `i` at a marked
point is not nearly symmetric. -/
theorem not_model_shearedJ_const :
    ¬ IsNearlySymmetric.model (fun p : Fin 1 → ℂ => p) lineA lineB marked disks planeMetric
      (shearedJ fun _ => 1) := fun h => by
  have h0 : shearedJ (fun _ => 1) (fun _ => 0) (fun _ => 1) =
      Complex.I • (fun _ => 1 : Fin 1 → ℂ) :=
    h.2.2.1 0 (Set.left_mem_Icc.mpr zero_le_one) (fun _ => 0)
      (Or.inl (Or.inl (by simp))) (fun _ => 1)
  have h1 := congrArg Complex.re (congrFun h0 0)
  rw [shearedJ_apply] at h1
  simp at h1

/-- The conjugate structure `-i` is not nearly symmetric on the plane without marked points
and with the empty open set: it does not tame the area form. -/
theorem not_model_empty_neg_I :
    IsNearlySymmetric.Data (fun p : Fin 1 → ℂ => p) lineA lineB ∅ ∅ planeMetric ∧
      ¬ IsNearlySymmetric.model (fun p : Fin 1 → ℂ => p) lineA lineB ∅ ∅ planeMetric
        (fun _ => -planeI) :=
  ⟨⟨Set.finite_empty, Set.empty_disjoint _,
      SymmetricProductSanity.isNearlySymmetricData_one_empty _⟩,
    fun h => SymmetricProductSanity.not_isNearlySymmetricPathFor_one_neg_mulI
      Set.empty_ne_univ h.2⟩

/-- A field that is `i` on the disks, has square `-1` and tames the area form but jumps at the
circle of radius `3` is not nearly symmetric: it is not smooth. -/
theorem not_model_shearedJ_jump :
    ¬ IsNearlySymmetric.model (fun p : Fin 1 → ℂ => p) lineA lineB marked disks planeMetric
      (shearedJ fun x => if 3 < (x 0).re then 1 else 0) := fun h => by
  obtain ⟨-, ⟨-, hsm⟩, -, -⟩ := h
  let T := TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)
  have hsec : Continuous fun x : ℝ =>
      ((0 : ℝ), ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 1 → ℂ)).symm
        ((fun _ => (x : ℂ)), (fun _ => (1 : ℂ))) : T)) :=
    continuous_const.prodMk ((tangentBundleModelSpaceHomeomorph _).symm.continuous.comp
      ((continuous_pi fun _ => Complex.continuous_ofReal).prodMk continuous_const))
  have hsnd : Continuous fun z : T => ((z.2 : Fin 1 → ℂ) 0).re :=
    Complex.continuous_re.comp ((continuous_apply 0).comp
      (contMDiff_snd_tangentBundle_modelSpace (n := ∞) (Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)).continuous)
  have hf : Continuous fun x : ℝ => if 3 < x then (1 : ℝ) else 0 := by
    refine (hsnd.comp (hsm.continuousOn.comp_continuous hsec
      fun x => ⟨⟨le_rfl, zero_le_one⟩, Set.mem_univ _⟩)).congr fun x => ?_
    show ((shearedJ (fun x => if 3 < (x 0).re then 1 else 0) (fun _ => (x : ℂ))
      (fun _ => (1 : ℂ))) 0).re = _
    rw [shearedJ_apply]
    simp
  have hopen : IsOpen ((fun x : ℝ => if 3 < x then (1 : ℝ) else 0) ⁻¹' Set.Iio (1 / 2)) :=
    isOpen_Iio.preimage hf
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 3 (by norm_num)
  have := hball (show (3 : ℝ) + ε / 2 ∈ Metric.ball (3 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  rw [Set.mem_preimage, if_pos (by linarith), Set.mem_Iio] at this
  norm_num at this

/-- The sheared structure of a function is nearly symmetric on the plane, for the three disks,
exactly when the function is smooth and vanishes on the disks: finitely many derivatives of the
structure are not enough. -/
theorem model_shearedJ_iff {f : (Fin 1 → ℂ) → ℝ} :
    IsNearlySymmetric.model (fun p : Fin 1 → ℂ => p) lineA lineB marked disks planeMetric
        (shearedJ f) ↔ ContDiff ℝ ∞ f ∧ ∀ x ∈ disks, f x = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨data_disks, isNearlySymmetricPathFor_shearedJ h.1 h.2⟩⟩
  have hre : ∀ x, ((shearedJ f x (fun _ => 1)) 0).re = f x := fun x => by
    rw [shearedJ_apply]
    simp
  refine ⟨?_, fun x hx => ?_⟩
  · have hsec : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) ∞
        fun x : Fin 1 → ℂ =>
          ((0 : ℝ), (⟨x, fun _ => (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))) := by
      refine contMDiff_const.prodMk fun x => ?_
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨contMDiffAt_id, ?_⟩
      simp only [trivializationAt_model_space_apply]
      exact contMDiffAt_const
    have h1 := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) (Fin 1 → ℂ)
      𝓘(ℝ, Fin 1 → ℂ)).comp (h.2.1.2.comp_contMDiff hsec
        fun x => ⟨Set.left_mem_Icc.mpr zero_le_one, Set.mem_univ _⟩)
    have e : f = fun x => rePart (shearedJ f x fun _ => 1) := funext fun x => (hre x).symm
    rw [e]
    exact rePart.contDiff.comp h1.contDiff
  · have h0 := h.2.2.1 0 (Set.left_mem_Icc.mpr zero_le_one) x hx (fun _ => 1)
    rw [← hre x]
    refine (congrArg (fun v : Fin 1 → ℂ => (v 0).re) h0).trans ?_
    simp

/-- A sheared structure that is `i` on the disks and continuously differentiable, but not twice,
is not nearly symmetric. -/
theorem not_model_shearedJ_kink :
    ¬ IsNearlySymmetric.model (fun p : Fin 1 → ℂ => p) lineA lineB marked disks planeMetric
      (shearedJ fun x => ((x 0).re - 3) * |(x 0).re - 3| + ((x 0).re - 3) ^ 2) := fun h => by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => (fun _ => ((t + 3 : ℝ) : ℂ) : Fin 1 → ℂ) :=
    contDiff_pi.2 fun _ => Complex.ofRealCLM.contDiff.comp (contDiff_id.add contDiff_const)
  have h2 := ((model_shearedJ_iff.1 h).1.comp h1).sub (contDiff_id.pow 2)
  refine Real.not_contDiff_two_mul_abs (contDiff_infty.1 ?_ 2)
  simpa [Function.comp_def] using h2

/-- A smooth field that is `i` on the disks and tames the area form but whose square is not
`-1` is not nearly symmetric. -/
theorem not_model_scaled :
    ¬ IsNearlySymmetric.model (fun p : Fin 1 → ℂ => p) lineA lineB marked disks planeMetric
      (fun x => (1 + outerBump x) • planeI) := fun h => by
  have h0 : ((1 + outerBump fun _ => 4) • planeI)
      (((1 + outerBump fun _ => 4) • planeI) (fun _ => 1)) =
        -(fun _ => 1 : Fin 1 → ℂ) :=
    h.2.1.1 0 (Set.left_mem_Icc.mpr zero_le_one) (fun _ => 4) (fun _ => 1)
  have h1 := congrArg Complex.re (congrFun h0 0)
  have e : ∀ (c : ℝ) (v : Fin 1 → ℂ), (c • planeI) v =
      c • (Complex.I • v) := fun c v => rfl
  rw [e, e] at h1
  simp at h1
  nlinarith [outerBump_four]

/-- On the symmetric square of the plane, with the two lines and the marked point `0`, let `V`
be the pairs close to the diagonal or with a point close to `0`.  For every smooth `F` of absolute
value at most `1 / 4` that vanishes on `V`, the field `(v, w) ↦ (i v, i w + F conj v)` is nearly
symmetric: the nearly symmetric structures fill a neighbourhood of `Sym^2(j)` in these
directions. -/
theorem model_squareJ {F : (Fin 2 → ℂ) → ℂ} (hF : ContDiff ℝ ∞ F) (hle : ∀ x, ‖F x‖ ≤ 1 / 4)
    (hzero : ∀ x ∈ {x : Fin 2 → ℂ | ‖x 0 ^ 2 - 4 * x 1‖ < 1} ∪ {x | ‖x 1‖ < 1 / 2}, F x = 0) :
    IsNearlySymmetric.model vieta twoLines twoLines {0}
      ({x | ‖x 0 ^ 2 - 4 * x 1‖ < 1} ∪ {x | ‖x 1‖ < 1 / 2}) planeMetric (squareJ F) := by
  have hlines : ∀ k, twoLines k ∪ twoLines k ⊆ {z : ℂ | z.re = 1 ∨ z.re = -1} := by
    intro k z hz
    rw [Set.union_self] at hz
    fin_cases k
    · exact Or.inl hz
    · exact Or.inr hz
  refine ⟨⟨Set.finite_singleton _, ?_, SymmetricProductSanity.isNearlySymmetricData_vieta_tori
      (fun z (hz : z ∈ {z : ℂ | z.re = 1} ∪ {z : ℂ | z.re = 1}) => ?_)
      (fun z (hz : z ∈ {z : ℂ | z.re = -1} ∪ {z : ℂ | z.re = -1}) => ?_)⟩,
    isAlmostComplexPath_field (contDiff_squareJ hF) (squareJ_squareJ F),
    fun _ _ x hx v => squareJ_of_eq_zero (hzero x hx) v, fun _ _ p hp v w hv hw => ?_⟩
  · rw [Set.disjoint_singleton_left, Set.mem_iUnion]
    rintro ⟨k, hk⟩
    rcases hlines k hk with e | e <;> norm_num at e
  · rw [Set.union_self, Set.mem_ofPred_eq] at hz
    linarith
  · rw [Set.union_self, Set.mem_ofPred_eq] at hz
    linarith
  rw [SymmetricProductSanity.mfderiv_vieta, SymmetricProductSanity.mfderiv_vieta] at hw
  have hw' : (![w 0 + w 1, p 1 * w 0 + p 0 * w 1] : Fin 2 → ℂ) =
      squareJ F (vieta p) ![v 0 + v 1, p 1 * v 0 + p 0 * v 1] := hw
  rw [squareJ_apply] at hw'
  have e0 : w 0 + w 1 = Complex.I * (v 0 + v 1) := by simpa using congrFun hw' 0
  have e1 : p 1 * w 0 + p 0 * w 1 = Complex.I * (p 1 * v 0 + p 0 * v 1) +
      F (vieta p) * (starRingEnd ℂ) (v 0 + v 1) := by simpa using congrFun hw' 1
  have hu : 1 ≤ ‖p 1 - p 0‖ := by
    have h1 : ¬ ‖vieta p 0 ^ 2 - 4 * vieta p 1‖ < 1 := fun h => hp (Or.inl h)
    rw [show vieta p 0 ^ 2 - 4 * vieta p 1 = (p 1 - p 0) ^ 2 by
      simp only [vieta, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring, norm_pow] at h1
    nlinarith [norm_nonneg (p 1 - p 0)]
  set G := w 0 - Complex.I * v 0 with hG
  have hG' : (p 1 - p 0) * G = F (vieta p) * (starRingEnd ℂ) (v 0 + v 1) := by
    rw [hG]
    linear_combination e1 - p 0 * e0
  have hGle : ‖G‖ ≤ (‖v 0‖ + ‖v 1‖) / 4 := by
    have h1 := congrArg norm hG'
    rw [norm_mul, norm_mul, Complex.norm_conj] at h1
    have h2 : ‖F (vieta p)‖ * ‖v 0 + v 1‖ ≤ 1 / 4 * (‖v 0‖ + ‖v 1‖) :=
      mul_le_mul (hle _) (norm_add_le _ _) (norm_nonneg _) (by norm_num)
    nlinarith [norm_nonneg G]
  rw [Fin.sum_univ_two, planeMetric_inner_I_mul, planeMetric_inner_I_mul]
  have ew0 : w 0 = Complex.I * v 0 + G := by rw [hG]; ring
  have ew1 : w 1 = Complex.I * v 1 - G := by rw [hG]; linear_combination e0
  have key : ((starRingEnd ℂ) (v 0) * w 0).im + ((starRingEnd ℂ) (v 1) * w 1).im =
      ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ((starRingEnd ℂ) (v 0 - v 1) * G).im := by
    rw [ew0, ew1, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  rw [key]
  have hlow : -((‖v 0‖ + ‖v 1‖) * ‖G‖) ≤ ((starRingEnd ℂ) (v 0 - v 1) * G).im := by
    have h1 := (abs_le.1 (Complex.abs_im_le_norm ((starRingEnd ℂ) (v 0 - v 1) * G))).1
    rw [norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_sub_le (v 0) (v 1), norm_nonneg G]
  have hpos : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    rcases eq_or_ne (v 0) 0 with h0 | h0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun k => by
        fin_cases k
        · exact h0
        · exact h1)
      have := norm_pos_iff.2 h1
      positivity
    · have := norm_pos_iff.2 h0
      positivity
  nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖), norm_nonneg (v 0), norm_nonneg (v 1)]

/-- Taming is weaker than compatibility: with the bump function the structure on the symmetric
square is nearly symmetric, and at the pair `{2, -2}` it does not preserve the form induced by
the product area form. -/
theorem model_squareBump_and_not_compatible :
    IsNearlySymmetric.model vieta twoLines twoLines {0}
        ({x | ‖x 0 ^ 2 - 4 * x 1‖ < 1} ∪ {x | ‖x 1‖ < 1 / 2}) planeMetric (squareJ squareBump) ∧
      vieta ![2, -2] ∉ ({x | ‖x 0 ^ 2 - 4 * x 1‖ < 1} ∪ {x | ‖x 1‖ < 1 / 2} : Set (Fin 2 → ℂ)) ∧
      ∃ v w v' w' : Fin 2 → ℂ,
        mfderiv (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 2 → ℂ) vieta ![2, -2]
            v' = squareJ squareBump (vieta ![2, -2])
          (mfderiv (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 2 → ℂ) vieta ![2, -2]
            v) ∧
        mfderiv (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 2 → ℂ) vieta ![2, -2]
            w' = squareJ squareBump (vieta ![2, -2])
          (mfderiv (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 2 → ℂ) vieta ![2, -2]
            w) ∧
        ∑ k, planeMetric.inner ((![2, -2] : Fin 2 → ℂ) k) (Complex.I * v' k) (w' k) ≠
          ∑ k, planeMetric.inner ((![2, -2] : Fin 2 → ℂ) k) (Complex.I * v k) (w k) := by
  have hq : vieta (![2, -2] : Fin 2 → ℂ) = ![0, -4] := by
    funext k
    fin_cases k <;> norm_num [vieta]
  refine ⟨model_squareJ contDiff_squareBump norm_squareBump_le fun x => squareBump_eq_zero,
    ?_, ![1, 0], ![0, Complex.I],
    ![Complex.I - 1 / 16, 1 / 16], ![Complex.I / 16, -1 - Complex.I / 16], ?_, ?_, ?_⟩
  · rw [hq]
    rintro (h | h) <;> rw [Set.mem_ofPred_eq] at h <;> norm_num at h
  · rw [SymmetricProductSanity.mfderiv_vieta, SymmetricProductSanity.mfderiv_vieta, hq]
    refine Eq.trans ?_ (squareJ_apply squareBump ![0, -4] _).symm
    rw [squareBump_pair]
    funext k
    fin_cases k <;> simp <;> ring
  · rw [SymmetricProductSanity.mfderiv_vieta, SymmetricProductSanity.mfderiv_vieta, hq]
    refine Eq.trans ?_ (squareJ_apply squareBump ![0, -4] _).symm
    rw [squareBump_pair]
    funext k
    fin_cases k <;> simp [Complex.ext_iff] <;> ring
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    erw [planeMetric_inner_I_mul, planeMetric_inner_I_mul, planeMetric_inner_I_mul,
      planeMetric_inner_I_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- Infinitely many marked points are not allowed: the real segment from `-1/4` to `1/4` lies
in the disk about `0`, off the lines, and it is no set of marked points. -/
theorem not_data_segment :
    ¬ IsNearlySymmetric.Data (fun p : Fin 1 → ℂ => p) lineA lineB
      ((fun t : ℝ => (t : ℂ)) '' Set.Icc (-1 / 4) (1 / 4)) {x | ‖x 0‖ < 1 / 2} planeMetric :=
  fun h => (Set.Icc_infinite (by norm_num : (-1 / 4 : ℝ) < 1 / 4))
    ((Set.finite_image_iff Complex.ofReal_injective.injOn).1 h.1)

/-! ### The torus with its meridian and longitude -/

/-- The meridian: the circle of the points of second angle `π`. -/
noncomputable def meridianSet : Fin 1 → Set AngleTorus :=
  fun _ => {p | p.2 = Circle.exp Real.pi}

/-- The longitude: the circle of the points of first angle `π`. -/
noncomputable def longitudeSet : Fin 1 → Set AngleTorus :=
  fun _ => {p | p.1 = Circle.exp Real.pi}

/-- The unordered tuples of one point whose two angles lie in the right half of the circle: a
neighbourhood of the marked point `(1, 1)` away from the meridian and the longitude. -/
noncomputable def torusNeighbourhood : Set (SymmetricProductSpace AngleTorus 1) :=
  (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) ''
    {p | 0 < ((p 0).1 : ℂ).re ∧ 0 < ((p 0).2 : ℂ).re}

/-- The circle point of angle `π` has real part `-1`. -/
theorem re_exp_pi : ((Circle.exp Real.pi : Circle) : ℂ).re = -1 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi]

/-- On the torus, the Heegaard diagram of genus one of the three-sphere: with the marked point
`(1, 1)`, the neighbourhood of it and the flat area form, the complex structure of the first
symmetric product is nearly symmetric. -/
theorem isNearlySymmetric_torus :
    IsNearlySymmetric meridianSet longitudeSet {AngleTorus.mk 1 1} torusNeighbourhood
      AngleTorus.flatMetric (fun _ =>
        ((Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ :
          (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) := by
  refine isNearlySymmetric_smul_I ⟨Set.finite_singleton _, ?_, ?_, ?_, ?_, ?_,
    AngleTorus.flatMetric_mul_I⟩
  · rw [Set.disjoint_singleton_left, Set.mem_iUnion]
    rintro ⟨k, h | h⟩
    all_goals
      have h' : ((1 : Circle) : ℂ).re = ((Circle.exp Real.pi : Circle) : ℂ).re :=
        congrArg (fun u : Circle => (u : ℂ).re) h
      rw [re_exp_pi] at h'
      norm_num at h'
  · refine SymmetricProductSpace.isOpenMap_mk _ (IsOpen.inter ?_ ?_)
    · exact isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_subtype_val.comp (AngleTorus.continuous_fst.comp (continuous_apply 0))))
    · exact isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_subtype_val.comp (AngleTorus.continuous_snd.comp (continuous_apply 0))))
  · rintro x ⟨p, hp, rfl⟩
    exact absurd (Function.injective_of_subsingleton p) hp
  · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
    refine ⟨p, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, ← Subsingleton.elim k 0, Set.mem_singleton_iff.mp hk]
    exact ⟨by show 0 < ((1 : Circle) : ℂ).re; norm_num,
      by show 0 < ((1 : Circle) : ℂ).re; norm_num⟩
  · rw [Set.disjoint_left]
    rintro x ⟨p, ⟨h1, h2⟩, rfl⟩ (⟨p', hp', he⟩ | ⟨p', hp', he⟩)
    · obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 he
      have : (p' (σ 0)).2 = Circle.exp Real.pi := hp' (σ 0)
      rw [Function.comp_apply, this, re_exp_pi] at h2
      linarith
    · obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 he
      have : (p' (σ 0)).1 = Circle.exp Real.pi := hp' (σ 0)
      rw [Function.comp_apply, this, re_exp_pi] at h1
      linarith

/-- When the marked point lies on the meridian, no structure on the first symmetric product of
the torus is nearly symmetric, for any open set and any metric. -/
theorem not_exists_isNearlySymmetric_torus (V : Set (SymmetricProductSpace AngleTorus 1))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p) :
    ¬ ∃ J, IsNearlySymmetric meridianSet longitudeSet
      {AngleTorus.mk 1 (Circle.exp Real.pi)} V g J :=
  fun ⟨_, h⟩ => Set.disjoint_left.mp h.1.2.1 rfl (Set.mem_iUnion_of_mem 0 (Or.inl rfl))

/-- The meridian and the longitude cut the torus into one region, the open square of the
angles strictly between `-π` and `π`: one marked point off them meets every region. -/
theorem meetsEveryRegion_torus : MeetsEveryRegion meridianSet longitudeSet {AngleTorus.mk 1 1} := by
  intro x hx
  refine ⟨_, rfl, ?_⟩
  let Q : Set ℂ := {z | -Real.pi < z.re} ∩ {z | z.re < Real.pi} ∩
    ({z | -Real.pi < z.im} ∩ {z | z.im < Real.pi})
  have hQ : IsPreconnected (AngleTorus.proj '' Q) :=
    ((((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))).isPreconnected).image _
      AngleTorus.continuous_proj.continuousOn
  have hoff : ∀ θ : ℝ, -Real.pi < θ → θ < Real.pi → Circle.exp θ ≠ Circle.exp Real.pi := by
    intro θ h1 h2 h
    have h3 := congrArg (fun u : Circle => (u : ℂ).arg) h
    simp only [Circle.arg_exp h1 h2.le,
      Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at h3
    linarith
  have hsub : AngleTorus.proj '' Q ⊆ (⋃ k, meridianSet k ∪ longitudeSet k)ᶜ := by
    rintro _ ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩ hz
    obtain ⟨k, h | h⟩ := Set.mem_iUnion.mp hz
    · exact hoff _ h3 h4 h
    · exact hoff _ h1 h2 h
  have hmem : ∀ u : Circle, u ≠ Circle.exp Real.pi → -Real.pi < (u : ℂ).arg ∧ (u : ℂ).arg < Real.pi :=
    fun u hu => ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hu (by
      rw [← h, Circle.exp_arg])⟩
  refine hQ.subset_connectedComponentIn ?_ hsub ?_
  · refine ⟨((x.1 : ℂ).arg : ℂ) + ((x.2 : ℂ).arg : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · have := hmem x.1 fun h => hx (Set.mem_iUnion_of_mem 0 (Or.inr h))
      exact ⟨by simpa using this.1, by simpa using this.2⟩
    · have := hmem x.2 fun h => hx (Set.mem_iUnion_of_mem 0 (Or.inl h))
      exact ⟨by simpa using this.1, by simpa using this.2⟩
    · rw [AngleTorus.proj_ofReal_add, Circle.exp_arg, Circle.exp_arg]
      rfl
  · refine ⟨0, ?_, ?_⟩
    · simp [Q, Real.pi_pos]
    · simp [AngleTorus.proj]

/-! ### Marked points in every region -/

section Regions

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S} {B B' : Set S}

/-- A larger set of marked points still meets every region. -/
theorem meetsEveryRegion_mono (h : MeetsEveryRegion a b B) (hB : B ⊆ B') :
    MeetsEveryRegion a b B' := fun x hx =>
  let ⟨z, hz, hz'⟩ := h x hx
  ⟨z, hB hz, hz'⟩

/-- The set of all the points off the curves meets every region. -/
theorem meetsEveryRegion_compl : MeetsEveryRegion a b (⋃ k, a k ∪ b k)ᶜ := fun x hx =>
  ⟨x, hx, mem_connectedComponentIn hx⟩

/-- Marked points on the curves do not count: a set meets every region if and only if its
points off the curves do. -/
theorem meetsEveryRegion_diff_iff :
    MeetsEveryRegion a b (B \ ⋃ k, a k ∪ b k) ↔ MeetsEveryRegion a b B :=
  ⟨fun h => meetsEveryRegion_mono h Set.sdiff_subset, fun h x hx =>
    let ⟨z, hz, hz'⟩ := h x hx
    ⟨z, ⟨hz, connectedComponentIn_subset _ _ hz'⟩, hz'⟩⟩

/-- Without curves, on a connected surface, there is one region: a set meets every region if
and only if it is not empty. -/
theorem meetsEveryRegion_empty_iff [PreconnectedSpace S] [Nonempty S] :
    MeetsEveryRegion (fun _ : Fin d => (∅ : Set S)) (fun _ => ∅) B ↔ B.Nonempty := by
  have h : (⋃ _ : Fin d, (∅ : Set S) ∪ ∅) = ∅ := by simp
  unfold MeetsEveryRegion
  rw [h]
  constructor
  · intro hB
    obtain ⟨z, hz, -⟩ := hB (Classical.arbitrary S) (Set.notMem_empty _)
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩ x -
    refine ⟨z, hz, ?_⟩
    rw [Set.compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ z

end Regions

/-- In the complement of the two lines, the component of a point stays on its side of each of
the lines. -/
theorem re_lt_iff_of_mem_connectedComponentIn {x z : ℂ} (hx : x ∉ ⋃ k, lineA k ∪ lineB k)
    (hz : z ∈ connectedComponentIn (⋃ k, lineA k ∪ lineB k)ᶜ x) {c : ℝ}
    (hc : c = 1 ∨ c = -1) : z.re < c ↔ x.re < c := by
  rw [iUnion_lines] at hx hz
  have hsub : connectedComponentIn ({z : ℂ | z.re = 1 ∨ z.re = -1}ᶜ) x ⊆
      {w : ℂ | w.re < c} ∪ {w : ℂ | c < w.re} := by
    intro w hw
    have hwF := connectedComponentIn_subset _ _ hw
    have hne : w.re ≠ c := by
      rcases hc with rfl | rfl
      · exact fun h => hwF (Or.inl h)
      · exact fun h => hwF (Or.inr h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hxmem : x ∈ connectedComponentIn ({z : ℂ | z.re = 1 ∨ z.re = -1}ᶜ) x :=
    mem_connectedComponentIn hx
  rcases isPreconnected_connectedComponentIn.subset_or_subset
    (show IsOpen {w : ℂ | w.re < c} from isOpen_lt Complex.continuous_re continuous_const)
    (show IsOpen {w : ℂ | c < w.re} from isOpen_lt continuous_const Complex.continuous_re)
    (Set.disjoint_left.mpr fun w (hw : w.re < c) (hw' : c < w.re) => lt_asymm hw hw') hsub
    with h | h
  · exact ⟨fun _ => h hxmem, fun _ => h hz⟩
  · exact ⟨fun hzc => absurd hzc (not_lt.mpr (le_of_lt (h hz))),
      fun hxc => absurd hxc (not_lt.mpr (le_of_lt (h hxmem)))⟩

/-- The two vertical lines cut the plane into three regions, the half-plane to the left, the
strip between the lines and the half-plane to the right: a set of marked points meets every
region if and only if it has a point in each of the three. -/
theorem meetsEveryRegion_lines_iff {B : Set ℂ} :
    MeetsEveryRegion lineA lineB B ↔
      (∃ z ∈ B, z.re < -1) ∧ (∃ z ∈ B, -1 < z.re ∧ z.re < 1) ∧ ∃ z ∈ B, 1 < z.re := by
  have hoff : ∀ {x : ℂ}, x.re ≠ 1 → x.re ≠ -1 → x ∉ ⋃ k, lineA k ∪ lineB k := by
    intro x h1 h2
    rw [iUnion_lines]
    rintro (h | h)
    · exact h1 h
    · exact h2 h
  constructor
  · intro h
    have hm : (-2 : ℂ) ∉ ⋃ k, lineA k ∪ lineB k := hoff (by norm_num) (by norm_num)
    have h0 : (0 : ℂ) ∉ ⋃ k, lineA k ∪ lineB k := hoff (by norm_num) (by norm_num)
    have h2 : (2 : ℂ) ∉ ⋃ k, lineA k ∪ lineB k := hoff (by norm_num) (by norm_num)
    obtain ⟨z₁, hz₁, hz₁'⟩ := h (-2) hm
    obtain ⟨z₂, hz₂, hz₂'⟩ := h 0 h0
    obtain ⟨z₃, hz₃, hz₃'⟩ := h 2 h2
    refine ⟨⟨z₁, hz₁, ?_⟩, ⟨z₂, hz₂, ?_, ?_⟩, ⟨z₃, hz₃, ?_⟩⟩
    · exact (re_lt_iff_of_mem_connectedComponentIn hm hz₁' (Or.inr rfl)).2 (by norm_num)
    · have := (re_lt_iff_of_mem_connectedComponentIn h0 hz₂' (c := -1) (Or.inr rfl)).not.2
        (by norm_num)
      have hne : z₂.re ≠ -1 := fun hh =>
        connectedComponentIn_subset _ _ hz₂' (by rw [iUnion_lines]; exact Or.inr hh)
      exact lt_of_le_of_ne (not_lt.mp this) (Ne.symm hne)
    · exact (re_lt_iff_of_mem_connectedComponentIn h0 hz₂' (Or.inl rfl)).2 (by norm_num)
    · have := (re_lt_iff_of_mem_connectedComponentIn h2 hz₃' (c := 1) (Or.inl rfl)).not.2
        (by norm_num)
      have hne : z₃.re ≠ 1 := fun hh =>
        connectedComponentIn_subset _ _ hz₃' (by rw [iUnion_lines]; exact Or.inl hh)
      exact lt_of_le_of_ne (not_lt.mp this) (Ne.symm hne)
  · rintro ⟨⟨z₁, hz₁, h1⟩, ⟨z₂, hz₂, h2, h2'⟩, ⟨z₃, hz₃, h3⟩⟩ x hx
    rw [iUnion_lines] at hx ⊢
    have hx1 : x.re ≠ 1 := fun h => hx (Or.inl h)
    have hx2 : x.re ≠ -1 := fun h => hx (Or.inr h)
    rcases lt_or_gt_of_ne hx2 with h | h
    · refine ⟨z₁, hz₁, ?_⟩
      refine (convex_halfSpace_re_lt (-1)).isPreconnected.subset_connectedComponentIn
        (show x ∈ {c : ℂ | c.re < -1} from h) (fun y (hy : y.re < -1) => ?_)
        (show z₁ ∈ {c : ℂ | c.re < -1} from h1)
      rintro (h' | h') <;> linarith
    · rcases lt_or_gt_of_ne hx1 with h' | h'
      · refine ⟨z₂, hz₂, ?_⟩
        refine ((convex_halfSpace_re_gt (-1)).inter
          (convex_halfSpace_re_lt 1)).isPreconnected.subset_connectedComponentIn
          (show x ∈ {c : ℂ | -1 < c.re} ∩ {c : ℂ | c.re < 1} from ⟨h, h'⟩) (fun y hy => ?_)
          (show z₂ ∈ {c : ℂ | -1 < c.re} ∩ {c : ℂ | c.re < 1} from ⟨h2, h2'⟩)
        have hy1 : -1 < y.re := hy.1
        have hy2 : y.re < 1 := hy.2
        rintro (h'' | h'') <;> linarith
      · refine ⟨z₃, hz₃, ?_⟩
        refine (convex_halfSpace_re_gt 1).isPreconnected.subset_connectedComponentIn
          (show x ∈ {c : ℂ | 1 < c.re} from h') (fun y (hy : 1 < y.re) => ?_)
          (show z₃ ∈ {c : ℂ | 1 < c.re} from h3)
        rintro (h'' | h'') <;> linarith

/-- The three marked points `-2`, `0`, `2` meet every region of the plane with the two lines. -/
theorem meetsEveryRegion_lines_marked : MeetsEveryRegion lineA lineB marked :=
  fun _ hx => exists_marked_mem_connectedComponentIn hx

/-- The marked point `0` alone does not meet every region of the plane with the two lines: the
regions to the right and to the left of the lines contain no marked point.  Yet it is the
marked point of a triple, see `data_disk`. -/
theorem not_meetsEveryRegion_lines_zero : ¬ MeetsEveryRegion lineA lineB {0} := fun h => by
  obtain ⟨⟨z, hz, hz'⟩, -⟩ := meetsEveryRegion_lines_iff.1 h
  rw [Set.mem_singleton_iff] at hz
  rw [hz] at hz'
  norm_num at hz'

/-- Two of the three regions are not enough: the marked points `0` and `2` do not meet every
region, the half-plane to the left of the lines containing none of them. -/
theorem not_meetsEveryRegion_lines_pair : ¬ MeetsEveryRegion lineA lineB {0, 2} := fun h => by
  obtain ⟨⟨z, hz, hz'⟩, -⟩ := meetsEveryRegion_lines_iff.1 h
  rcases hz with rfl | hz
  · norm_num at hz'
  · rw [Set.mem_singleton_iff] at hz
    rw [hz] at hz'
    norm_num at hz'

/-- A marked point on a curve serves no region: the points `-2`, `1`, `2` do not meet every
region, the point `1` lying on a line and not in the strip between the lines. -/
theorem not_meetsEveryRegion_lines_on : ¬ MeetsEveryRegion lineA lineB {-2, 1, 2} := fun h => by
  obtain ⟨-, ⟨z, hz, hz', hz''⟩, -⟩ := meetsEveryRegion_lines_iff.1 h
  rcases hz with rfl | rfl | hz
  · norm_num at hz'
  · norm_num at hz''
  · rw [Set.mem_singleton_iff] at hz
    rw [hz] at hz''
    norm_num at hz''

/-- The three marked points meet every region of the two lines, taken as a family of two curves
as for the symmetric square of the plane. -/
theorem meetsEveryRegion_twoLines : MeetsEveryRegion twoLines twoLines marked := by
  intro x hx
  have hU : (⋃ k, twoLines k ∪ twoLines k) = ⋃ k, lineA k ∪ lineB k := by
    rw [iUnion_lines]
    ext z
    simp only [Set.mem_iUnion, Set.union_self, twoLines]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact Or.inl hk
      · exact Or.inr hk
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  rw [hU] at hx ⊢
  exact exists_marked_mem_connectedComponentIn hx

end NearlySymmetricTripleSanity
end HeegaardFloer

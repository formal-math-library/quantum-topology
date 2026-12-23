/-
Data for nearly symmetric structures on the symmetric product of a stabilised surface.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath
import Canon.Lemmas.FloerAnalysis.Stab.SplitTorus
import Canon.Lemmas.FloerAnalysis.Stab.TransportedMetric
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Data for split structures

The open set of the split paths contains the diagonal and the tuples with a marked point, and its
closure misses the tori of the stabilised diagram when the closure of the old open set misses the
old tori.

## Main results

* `FloerAnalysis.Stab.exists_cutoff`: a cut-off equal to one near the new curves.
* `FloerAnalysis.Stab.disjoint_closure_splitNearDiagonal`: the closure misses the tori.
* `FloerAnalysis.Stab.isNearlySymmetric_splitPath`: the split structures are nearly symmetric
  for the curves of the stabilised diagram.
-/

open Topology Set SymmetricProductSpace Filter HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis
namespace Stab

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] [Nonempty S']
  {d : ℕ} (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W)
  (hd : Disjoint f.target W) {K₀ : Set S} {K₁ : Set S'}
  {V : Set (SymmetricProductSpace S d)}

/-- A tuple of the product piece whose old part lies in `V` lies in `splitNearDiagonal`. -/
theorem mem_splitNearDiagonal_of_mem {x : SymmetricProductSpace S d} {e : S'}
    (hp : (x, e) ∈ (splitChart f hW hd).source) (hx : x ∈ V) :
    splitChart f hW hd (x, e) ∈ splitNearDiagonal f hW hd K₀ K₁ V :=
  Or.inr ⟨(x, e), ⟨⟨hx, mem_univ _⟩, hp⟩, rfl⟩

variable (hK₀f : K₀ ⊆ f.source) (hK₁W : K₁ ⊆ W)

include hK₀f hK₁W in
/-- The core lies in the product piece. -/
theorem mem_source_of_mem_core {x : SymmetricProductSpace S d} {e : S'}
    (hx : ∀ a ∈ points x, a ∈ K₀) (he : e ∈ K₁) : (x, e) ∈ (splitChart f hW hd).source :=
  (mem_splitChart_source f hW hd).2 ⟨fun a ha => hK₀f (hx a ha), hK₁W he⟩

include hK₀f hK₁W in
/-- The tuples with a point of `B'` lie in `splitNearDiagonal` when no such point is in `K₁` and
the old tuples that contain one lie in `V`. -/
theorem divisor_subset_splitNearDiagonal {B' : Set S'} (hB₁ : Disjoint B' K₁)
    (hB₀ : ∀ x : SymmetricProductSpace S d, (∀ a ∈ points x, a ∈ K₀) →
      (∃ a ∈ points x, f a ∈ B') → x ∈ V) :
    SymmetricProductSpace.mk '' {p : Fin (d + 1) → S' | ∃ k, p k ∈ B'} ⊆
      splitNearDiagonal f hW hd K₀ K₁ V := by
  rintro _ ⟨p, ⟨k, hk⟩, rfl⟩
  by_contra hn
  obtain ⟨⟨x, e⟩, ⟨hx, he⟩, hpe⟩ := not_not.1 fun h => hn (Or.inl h)
  have hmem : p k ∈ points (SymmetricProductSpace.mk p) := mem_points_mk.2 ⟨k, rfl⟩
  rw [← hpe, splitChart_apply, points_appendPoint, points_map] at hmem
  rcases Multiset.mem_cons.1 hmem with h | h
  · exact Set.disjoint_left.1 hB₁ hk (h ▸ he)
  · obtain ⟨a, ha, hae⟩ := Multiset.mem_map.1 h
    exact hn (hpe ▸ mem_splitNearDiagonal_of_mem f hW hd
      (mem_source_of_mem_core f hW hd hK₀f hK₁W hx he) (hB₀ x hx ⟨a, ha, hae ▸ hk⟩))

variable (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  (hVK : ∀ x, (∃ a ∈ points x, a ∉ K₀) → x ∈ V)

include hK₀f hK₁W hV in
/-- The tuples with a repeated point lie in `splitNearDiagonal`. -/
theorem diagonal_subset_splitNearDiagonal :
    SymmetricProductSpace.mk '' {p : Fin (d + 1) → S' | ¬ Function.Injective p} ⊆
      splitNearDiagonal f hW hd K₀ K₁ V := by
  rintro _ ⟨p, hp, rfl⟩
  by_contra hn
  obtain ⟨⟨x, e⟩, ⟨hx, he⟩, hpe⟩ := not_not.1 fun h => hn (Or.inl h)
  obtain ⟨r, rfl⟩ := mk_surjective x
  have hrs : ∀ k, r k ∈ f.source := fun k => hK₀f (hx _ (mem_points_mk.2 ⟨k, rfl⟩))
  have hnV : SymmetricProductSpace.mk r ∉ V := fun h => hn (hpe ▸
    mem_splitNearDiagonal_of_mem f hW hd (mem_source_of_mem_core f hW hd hK₀f hK₁W hx he) h)
  have hinj : Function.Injective r := by
    by_contra h
    exact hnV (hV ⟨r, h, rfl⟩)
  have hcons : Function.Injective (Fin.cons e (fun k => f (r k)) : Fin (d + 1) → S') := by
    refine Fin.cons_injective_iff.2 ⟨?_, fun i j h => hinj (f.injOn (hrs i) (hrs j) h)⟩
    rintro ⟨k, hk⟩
    have hk' : f (r k) = e := hk
    exact Set.disjoint_left.1 hd (f.map_source (hrs k)) (hk' ▸ hK₁W he)
  have hmk : SymmetricProductSpace.mk (Fin.cons e (fun k => f (r k)) : Fin (d + 1) → S') =
      SymmetricProductSpace.mk p := by
    rw [← hpe, splitChart_apply, map_mk, appendPoint_mk]
    rfl
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff _ _).1 hmk
  exact hp (hcons.comp σ.injective)

include hK₀f hK₁W hVK in
/-- A tuple made of an old tuple off the closure of `V` and a point inside `K₁` is off the
closure of `splitNearDiagonal`. -/
theorem notMem_closure_splitNearDiagonal {x : SymmetricProductSpace S d} {e : S'}
    (hx : x ∉ closure V) (he : e ∈ interior K₁) :
    gluePoint f (x, e) ∉ closure (splitNearDiagonal f hW hd K₀ K₁ V) := by
  have hK : ∀ y, y ∉ V → ∀ a ∈ points y, a ∈ K₀ := fun y hy a ha =>
    not_not.1 fun h => hy (hVK y ⟨a, ha, h⟩)
  have hp : (x, e) ∈ (splitChart f hW hd).source :=
    mem_source_of_mem_core f hW hd hK₀f hK₁W (hK x fun h => hx (subset_closure h))
      (interior_subset he)
  set O := ((closure V)ᶜ ×ˢ interior K₁) ∩ (splitChart f hW hd).source with hO
  have hOo : IsOpen (splitChart f hW hd '' O) :=
    (splitChart f hW hd).isOpen_image_of_subset_source
      ((isClosed_closure.isOpen_compl.prod isOpen_interior).inter
        (splitChart f hW hd).open_source) inter_subset_right
  intro hcl
  obtain ⟨_, ⟨⟨y, c⟩, ⟨⟨hy, hc⟩, hys⟩, rfl⟩, hmem⟩ :=
    mem_closure_iff.1 hcl _ hOo ⟨(x, e), ⟨⟨hx, he⟩, hp⟩, rfl⟩
  have hyV : y ∉ V := fun h => hy (subset_closure h)
  rcases hmem with h | ⟨⟨y', c'⟩, ⟨⟨hy', -⟩, hs'⟩, he'⟩
  · exact h ⟨(y, c), ⟨hK y hyV, interior_subset hc⟩, rfl⟩
  · exact hyV (Prod.mk.inj ((splitChart f hW hd).injOn hs' hys he') |>.1 ▸ hy')

include hK₀f hK₁W hVK in
/-- **The closure of `splitNearDiagonal` misses the torus of a stabilised family.** -/
theorem disjoint_closure_splitNearDiagonal {a : Fin d → Set S} {A : Set S'}
    (hA : A ⊆ interior K₁) (hda : Disjoint (closure V) (torus a)) :
    Disjoint (closure (splitNearDiagonal f hW hd K₀ K₁ V))
      (torus (Fin.cons A fun k => f '' a k)) := by
  rw [torus_cons]
  refine Set.disjoint_right.2 ?_
  rintro _ ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩
  exact notMem_closure_splitNearDiagonal f hW hd hK₀f hK₁W hVK
    (fun h => Set.disjoint_left.1 hda h hx) (hA he)

omit [TopologicalSpace S] [Nonempty S'] in
/-- A smooth cut-off with values in `[0, 1]` that vanishes off `K` and is one near a closed set
inside `K`. -/
theorem exists_cutoff [ChartedSpace ℂ S'] [RiemannSurface S'] [CompactSpace S'] {A K : Set S'}
    (hA : IsClosed A) (hAK : A ⊆ interior K) :
    ∃ χ : S' → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ e, χ e ∈ Icc (0 : ℝ) 1) ∧
      (∀ e ∉ K, χ e = 0) ∧ ∀ᶠ e in 𝓝ˢ A, χ e = 1 := by
  obtain ⟨χ, h0, h1, hI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓘(ℝ, ℂ))
    (n := ⊤) isOpen_interior.isClosed_compl hA (disjoint_compl_left.mono_right hAK)
  exact ⟨χ, χ.contMDiff, hI, fun e he =>
    h0.self_of_nhdsSet e (fun h => he (interior_subset h)), h1⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S']
  [RiemannSurface S'] (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
  (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {χ : S' → ℝ}

include hf hf' hK₀f hK₁W hV hVK in
/-- **The split structures are nearly symmetric for the curves of the stabilised diagram**, and
the closure of their open set misses both new tori. -/
theorem isNearlySymmetric_splitPath (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁) (hVo : IsOpen V)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    (hg' : ∀ (p : S') (v w : ℂ), g'.inner p (Complex.I * v) (Complex.I * w) = g'.inner p v w)
    (hgf : ∀ x ∈ K₀, ∀ v w : ℂ, g'.inner (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x w) = g.inner x v w)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ e ∉ K₁, χ e = 0) {a b : Fin d → Set S} {A A' : Set S'} (hA : A ⊆ interior K₁)
    (hA' : A' ⊆ interior K₁) (hVt : Disjoint (closure V) (torus a ∪ torus b)) {B' : Set S'}
    (hBf : B'.Finite) (hBoff : Disjoint B' (⋃ k, (Fin.snoc (fun i => f '' a i) A : _ → Set S') k ∪
      (Fin.snoc (fun i => f '' b i) A' : _ → Set S') k))
    (hB₁ : Disjoint B' K₁) (hB₀ : ∀ x : SymmetricProductSpace S d, (∀ p ∈ points x, p ∈ K₀) →
      (∃ p ∈ points x, f p ∈ B') → x ∈ V) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsNearlySymmetric (Fin.snoc (fun i => f '' a i) A) (Fin.snoc (fun i => f '' b i) A') B'
        (splitNearDiagonal f hW hd K₀ K₁ V) g' (splitPath f hW hd χ J s) ∧
      Disjoint (closure (splitNearDiagonal f hW hd K₀ K₁ V))
        (torus (Fin.snoc (fun i => f '' a i) A) ∪ torus (Fin.snoc (fun i => f '' b i) A')) := by
  have hdis : Disjoint (closure (splitNearDiagonal f hW hd K₀ K₁ V))
      (torus (Fin.snoc (fun i => f '' a i) A) ∪ torus (Fin.snoc (fun i => f '' b i) A')) := by
    rw [torus_snoc, torus_snoc, disjoint_union_right]
    exact ⟨disjoint_closure_splitNearDiagonal f hW hd hK₀f hK₁W hVK hA
        (hVt.mono_right subset_union_left),
      disjoint_closure_splitNearDiagonal f hW hd hK₀f hK₁W hVK hA'
        (hVt.mono_right subset_union_right)⟩
  refine ⟨⟨⟨hBf, hBoff, isOpen_splitNearDiagonal f hW hd hK₀ hK₀f hK₁ hK₁W hVo,
    diagonal_subset_splitNearDiagonal f hW hd hK₀f hK₁W hV,
    divisor_subset_splitNearDiagonal f hW hd hK₀f hK₁W hB₁ hB₀, hdis.mono_left subset_closure,
    hg'⟩, ?_⟩, hdis⟩
  exact isNearlySymmetricPathFor_const
    (isNearlySymmetricPathFor_splitPath f hW hd hf hf' hK₀ hK₀f hK₁ hK₁W hV hVK hg hJ hχ hχI hχ0
      hg' hgf) hs

end Stab
end FloerAnalysis

/-
Tests for the complex models of the symmetric products of a Riemann surface.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.Grid.CliffordDiagram
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.NearlySymmetricPlane
import Canon.Lemmas.HeegaardFloer.VietaQuotient
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# Tests for the symmetric products

* The tori: the subset `γ_1 × ⋯ × γ_d` grows with the curves, is empty when a curve is, and does
  not depend on the order of the curves.  In the symmetric product, an unordered tuple lies in
  it exactly when its points can be numbered so that the `k`-th lies on `γ_k`; an unordered pair
  lies in `A × B` exactly when one of its orderings does; the torus of two disjoint sets misses
  the diagonal; and for pairwise disjoint compact curves the torus is homeomorphic to their
  product.  The tori of `d` horizontal and `d` vertical lines of a product meet in `d!` points,
  those of the standard diagram of genus one in one point.  On a Riemann surface the torus of
  disjoint curves is totally real: no velocity of it other than `0` is `i` times a velocity.
* The tori of a Heegaard diagram: each of the two is homeomorphic to a product of circles and
  totally real, and they meet transversally; those of a grid diagram of size `n`, on the Clifford
  torus of the three-sphere, meet in `n!` points.
* The symmetric product: the space of unordered tuples of points of a Riemann surface is a
  symmetric product in the sense of the models, and every model is homeomorphic to it,
  compatibly with the quotient maps and the tori.  The plane is its own first symmetric product,
  and `ℂ²` is the symmetric square of the plane by the sum and the product of a pair; the
  ordered pairs are not, and complex conjugation is not a model, not being holomorphic.
* Nearly symmetric paths: the tori avoid the marked points and the diagonal, where the path is
  the complex structure; the standard structure of `ℂ²`, the symmetric square of the plane, is
  nearly symmetric for a marked point and two tori of curves in opposite half planes; on the
  plane a structure other than the standard one is nearly symmetric, the conjugate structure is
  not, and the identity is not an almost complex structure.
-/

namespace HeegaardFloer
namespace SymmetricProductSanity

open scoped Manifold ContDiff Topology
open VietaModel (vieta)
open NearlySymmetricPlane (planeMetric planeMetric_mul_I planeMetric_inner_I_mul)

/-! ### The tori -/

section Torus

variable {S : Type*} {d : ℕ} {X : Type*}

/-- The torus grows with the curves. -/
theorem torus_mono (q : (Fin d → S) → X) {γ γ' : Fin d → Set S} (h : ∀ k, γ k ⊆ γ' k) :
    torus.model q γ ⊆ torus.model q γ' := by
  rintro x ⟨p, hp, rfl⟩
  exact ⟨p, fun k => h k (hp k), rfl⟩

/-- If one of the subsets is empty, so is the torus. -/
theorem torus_eq_empty (q : (Fin d → S) → X) {γ : Fin d → Set S} (k : Fin d) (h : γ k = ∅) :
    torus.model q γ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨p, hp, rfl⟩
  have := hp k
  rw [h] at this
  exact this

/-- In the symmetric product of one copy of the plane, the torus of a subset is that subset. -/
theorem torus_one (γ : Fin 1 → Set ℂ) :
    torus.model (fun p : Fin 1 → ℂ => p) γ = {x | x 0 ∈ γ 0} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp 0
  · intro hx
    refine ⟨x, fun k => ?_, rfl⟩
    rw [Subsingleton.elim k 0]
    exact hx

/-- For the identity map of the ordered pairs of points of the plane, the subset `A × B` is the
product of the two sets. -/
theorem torus_id_two (A B : Set ℂ) :
    torus.model (fun p : Fin 2 → ℂ => p) ![A, B] = {x | x 0 ∈ A ∧ x 1 ∈ B} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp 0, hp 1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨x, fun k => by fin_cases k <;> assumption, rfl⟩

end Torus

/-! ### The symmetric product as a complex manifold -/

section IsSymmetricProduct

/-- The symmetric product of one copy of the plane is the plane. -/
theorem isSymmetricProduct_one : IsSymmetricProduct (fun p : Fin 1 → ℂ => p) := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, Topology.IsQuotientMap.id, ?_⟩
  · intro p
    rw [mdifferentiableAt_iff]
    refine ⟨continuousAt_id, ?_⟩
    simp only [mfld_simps]
    exact differentiableWithinAt_id
  · intro p p'
    constructor
    · rintro rfl
      exact ⟨1, rfl⟩
    · rintro ⟨σ, rfl⟩
      funext k
      simp [Subsingleton.elim (σ k) k]

/-- The two components of the derivative at `p` of the map `(a, b) ↦ (a + b, a b)`. -/
noncomputable def vietaDerivComponent (p : Fin 2 → ℂ) : Fin 2 → (Fin 2 → ℂ) →L[ℂ] ℂ :=
  ![ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 +
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1,
    p 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 +
      p 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1]

/-- The derivative at `p` of the map `(a, b) ↦ (a + b, a b)`. -/
noncomputable def vietaDeriv (p : Fin 2 → ℂ) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi (vietaDerivComponent p)

/-- The derivative of `(a, b) ↦ (a + b, a b)` sends `(w₀, w₁)` to `(w₀ + w₁, b w₀ + a w₁)`. -/
theorem vietaDeriv_apply (p w : Fin 2 → ℂ) :
    vietaDeriv p w = ![w 0 + w 1, p 1 * w 0 + p 0 * w 1] := by
  funext i
  fin_cases i <;> simp [vietaDeriv, vietaDerivComponent]

/-- The map `(a, b) ↦ (a + b, a b)` is complex differentiable. -/
theorem hasFDerivAt_vieta (p : Fin 2 → ℂ) : HasFDerivAt vieta (vietaDeriv p) p := by
  have hv : vieta = fun x i =>
      (![fun x : Fin 2 → ℂ => x 0 + x 1, fun x => x 0 * x 1] : Fin 2 → (Fin 2 → ℂ) → ℂ) i x := by
    funext x i
    fin_cases i <;> rfl
  rw [hv, vietaDeriv, hasFDerivAt_pi]
  intro i
  fin_cases i
  · exact (hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin 2) p).add
      (hasFDerivAt_apply (𝕜 := ℂ) (1 : Fin 2) p)
  · have := (hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin 2) p).mul
      (hasFDerivAt_apply (𝕜 := ℂ) (1 : Fin 2) p)
    refine HasFDerivAt.congr_fderiv this ?_
    ext w
    simp [vietaDerivComponent]
    ring

/-- The symmetric square of the plane is `ℂ²`: an unordered pair of complex numbers is given by
its sum and its product, the coefficients of the quadratic polynomial with these roots. -/
theorem isSymmetricProduct_vieta : IsSymmetricProduct vieta := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, VietaModel.isQuotientMap_vieta,
    VietaModel.vieta_eq_vieta_iff⟩
  intro p
  rw [mdifferentiableAt_iff]
  refine ⟨VietaModel.continuous_vieta.continuousAt, ?_⟩
  simp only [mfld_simps]
  exact (hasFDerivAt_vieta p).differentiableAt.differentiableWithinAt

/-- In the symmetric square `ℂ²` of the plane, the subset `A × B` is the set of the pairs
`(a + b, a b)` with `a` in `A` and `b` in `B`. -/
theorem torus_vieta (A B : Set ℂ) :
    torus.model vieta ![A, B] = {x | ∃ a ∈ A, ∃ b ∈ B, x = ![a + b, a * b]} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p 0, hp 0, p 1, hp 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨![a, b], fun k => by fin_cases k <;> simpa, rfl⟩

/-- The product of two copies of the plane, with the identity map, is not its symmetric square:
the two orderings of a pair of distinct points are not identified. -/
theorem not_isSymmetricProduct_id_two : ¬ IsSymmetricProduct (fun p : Fin 2 → ℂ => p) := by
  rintro ⟨-, -, -, -, -, h⟩
  have h1 := (h ![0, 1] ![1, 0]).mpr ⟨Equiv.swap 0 1, by
    funext k
    fin_cases k <;> simp⟩
  have h2 := congrFun h1 0
  simp at h2

/-- Complex conjugation does not exhibit the plane as its own symmetric product: it is a
homeomorphism, but it is not holomorphic. -/
theorem not_isSymmetricProduct_conj :
    ¬ IsSymmetricProduct (fun (p : Fin 1 → ℂ) (k : Fin 1) => (starRingEnd ℂ) (p k)) := by
  rintro ⟨-, -, -, h, -, -⟩
  have h0 := h 0
  rw [mdifferentiableAt_iff] at h0
  have h1 := h0.2
  simp only [mfld_simps] at h1
  have h2 : DifferentiableAt ℂ (fun (p : Fin 1 → ℂ) (k : Fin 1) => (starRingEnd ℂ) (p k)) 0 :=
    h1.differentiableAt (Filter.mem_of_superset Filter.univ_mem fun x _ => ⟨x, rfl⟩)
  have h3 : DifferentiableAt ℂ (fun z : ℂ => (starRingEnd ℂ) z) 0 := by
    have h4 : DifferentiableAt ℂ (fun z : ℂ => (fun _ : Fin 1 => z)) 0 := by fun_prop
    have h5 := (differentiableAt_apply (𝕜 := ℂ) (0 : Fin 1) _).comp (0 : ℂ) (h2.comp (0 : ℂ) h4)
    exact h5
  obtain ⟨f', hf'⟩ := h3
  have h6 := (hf'.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
  have h7 := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) h6
  simp only [ContinuousLinearMap.coe_restrictScalars'] at h7
  have h8 : f' Complex.I = Complex.I * f' 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h9 : f' 1 = 1 := by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h6
    simpa using this
  rw [h8, h9] at h7
  have h10 := congrArg Complex.im h7
  norm_num at h10

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}

/-- The quotient map does not see the order of the points. -/
theorem comp_perm (hq : IsSymmetricProduct q) (p : Fin d → S) (σ : Equiv.Perm (Fin d)) :
    q (p ∘ σ) = q p :=
  ((hq.2.2.2.2.2 p (p ∘ σ)).mpr ⟨σ, rfl⟩).symm

/-- The torus of a family of curves does not depend on the order of the curves. -/
theorem torus_comp_perm (hq : IsSymmetricProduct q) (γ : Fin d → Set S)
    (σ : Equiv.Perm (Fin d)) : torus.model q (γ ∘ σ) = torus.model q γ := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p ∘ σ.symm, fun k => ?_, comp_perm hq p σ.symm⟩
    have := hp (σ.symm k)
    simpa using this
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p ∘ σ, fun k => hp (σ k), comp_perm hq p σ⟩

/-- The torus is the set of the unordered tuples `{x_1, …, x_d}` with `x_k ∈ γ_k`: the image of a
`d`-tuple of points lies in `γ_1 × ⋯ × γ_d` exactly when the points can be numbered so that the
`k`-th lies on `γ_k`. -/
theorem mem_torus_iff (hq : IsSymmetricProduct q) (γ : Fin d → Set S) (p : Fin d → S) :
    q p ∈ torus.model q γ ↔ ∃ σ : Equiv.Perm (Fin d), ∀ k, p (σ k) ∈ γ k := by
  constructor
  · rintro ⟨p', hp', h⟩
    obtain ⟨σ, rfl⟩ := (hq.2.2.2.2.2 p p').1 h.symm
    exact ⟨σ, hp'⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨p ∘ σ, hσ, comp_perm hq p σ⟩

/-- Every model of the symmetric product is the symmetric product itself: it is homeomorphic to
the space of unordered tuples with the quotient topology, compatibly with the two quotient maps,
and the homeomorphism carries the tori to the tori. -/
theorem exists_homeomorph_symmetricProductSpace (hq : IsSymmetricProduct q) :
    ∃ h : SymmetricProductSpace S d ≃ₜ X, (∀ p, h (SymmetricProductSpace.mk p) = q p) ∧
      ∀ γ : Fin d → Set S, h '' torus γ = torus.model q γ := by
  have hπ : Topology.IsQuotientMap
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) :=
    SymmetricProductSpace.isQuotientMap_mk
  have hqm := hq.2.2.2.2.1
  have hfib := hq.2.2.2.2.2
  have h1 : Function.FactorsThrough q
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) := by
    intro p p' h
    exact (hfib p p').mpr ((SymmetricProductSpace.mk_eq_mk_iff p p').mp h)
  have h2 : Function.FactorsThrough
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) q := by
    intro p p' h
    exact (SymmetricProductSpace.mk_eq_mk_iff p p').mpr ((hfib p p').mp h)
  let qc : C(Fin d → S, X) := ⟨q, hqm.continuous⟩
  have hq' : Topology.IsQuotientMap ⇑qc := hqm
  have e1 : ∀ p, hπ.lift qc h1 (SymmetricProductSpace.mk p) = q p := fun p =>
    DFunLike.congr_fun (hπ.lift_comp qc h1) p
  have e2 : ∀ p, hq'.lift SymmetricProductSpace.mk h2 (q p) = SymmetricProductSpace.mk p :=
    fun p => DFunLike.congr_fun (hq'.lift_comp SymmetricProductSpace.mk h2) p
  refine ⟨⟨⟨hπ.lift qc h1, hq'.lift SymmetricProductSpace.mk h2, ?_, ?_⟩,
    (hπ.lift qc h1).continuous, (hq'.lift SymmetricProductSpace.mk h2).continuous⟩, e1,
    fun γ => ?_⟩
  · intro s
    obtain ⟨p, rfl⟩ := hπ.surjective s
    rw [e1, e2]
  · intro x
    obtain ⟨p, rfl⟩ := hqm.surjective x
    rw [e2, e1]
  · ext x
    constructor
    · rintro ⟨s, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, (e1 p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨SymmetricProductSpace.mk p, ⟨p, hp, rfl⟩, e1 p⟩

/-- On the product of pairwise disjoint subsets the quotient map is injective. -/
theorem injOn_of_pairwise_disjoint (hq : IsSymmetricProduct q) {γ : Fin d → Set S}
    (hγ : Pairwise (Function.onFun Disjoint γ)) : Set.InjOn q {p | ∀ k, p k ∈ γ k} := by
  intro p hp p' hp' h
  obtain ⟨σ, rfl⟩ := (hq.2.2.2.2.2 p p').mp h
  funext k
  by_contra hne
  have hk : σ k ≠ k := fun e => hne (by simp [e])
  exact Set.disjoint_left.mp (hγ hk) (hp (σ k)) (hp' k)

/-- For pairwise disjoint compact subsets `γ_1, …, γ_d` of the surface, the subset
`γ_1 × ⋯ × γ_d` of the symmetric product is homeomorphic to the product of the `γ_k`, by the
quotient map: for circles it is a torus. -/
theorem exists_homeomorph_torus (hq : IsSymmetricProduct q) {γ : Fin d → Set S}
    (hγ : Pairwise (Function.onFun Disjoint γ)) (hc : ∀ k, IsCompact (γ k)) :
    ∃ h : {p : Fin d → S | ∀ k, p k ∈ γ k} ≃ₜ torus.model q γ, ∀ p, (h p : X) = q p := by
  have hK : IsCompact {p : Fin d → S | ∀ k, p k ∈ γ k} := by
    have := isCompact_univ_pi hc
    simpa [Set.pi] using this
  have : CompactSpace {p : Fin d → S | ∀ k, p k ∈ γ k} := isCompact_iff_compactSpace.mp hK
  have : T2Space X := hq.2.2.1
  have hcont : Continuous fun p : {p : Fin d → S | ∀ k, p k ∈ γ k} => q p :=
    hq.2.2.2.2.1.continuous.comp continuous_subtype_val
  have hinj : Function.Injective fun p : {p : Fin d → S | ∀ k, p k ∈ γ k} => q p :=
    fun p p' h => Subtype.ext (injOn_of_pairwise_disjoint hq hγ p.2 p'.2 h)
  have hemb := (hcont.isClosedEmbedding hinj).isEmbedding
  have hrange : Set.range (fun p : {p : Fin d → S | ∀ k, p k ∈ γ k} => q p) = torus.model q γ := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, p.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange), fun p => rfl⟩

end IsSymmetricProduct

/-! ### The tori in the symmetric product -/

section CanonicalTorus

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- An unordered tuple lies in the torus `γ_1 × ⋯ × γ_d` exactly when its points can be numbered
so that the `k`-th lies on `γ_k`. -/
theorem mk_mem_torus_iff (γ : Fin d → Set S) (p : Fin d → S) :
    SymmetricProductSpace.mk p ∈ torus γ ↔ ∃ σ : Equiv.Perm (Fin d), ∀ k, p (σ k) ∈ γ k := by
  constructor
  · rintro ⟨p', hp', h⟩
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 h.symm
    exact ⟨σ, hp'⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨p ∘ σ, hσ, ((SymmetricProductSpace.mk_eq_mk_iff p (p ∘ σ)).2 ⟨σ, rfl⟩).symm⟩

/-- The points of the torus are the unordered tuples of the entries of a tuple of points on the
curves. -/
theorem mem_torus_iff_points (γ : Fin d → Set S) (s : SymmetricProductSpace S d) :
    s ∈ torus γ ↔ ∃ p : Fin d → S, (∀ k, p k ∈ γ k) ∧
      SymmetricProductSpace.points s = (List.ofFn p : Multiset S) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, SymmetricProductSpace.points_mk p⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, SymmetricProductSpace.ext ((SymmetricProductSpace.points_mk p).trans h.symm)⟩

/-- The torus in the symmetric product does not depend on the order of the curves. -/
theorem torus_comp_perm_mk (γ : Fin d → Set S) (σ : Equiv.Perm (Fin d)) :
    torus (γ ∘ σ) = torus γ := by
  have key : ∀ (p : Fin d → S) (τ : Equiv.Perm (Fin d)),
      SymmetricProductSpace.mk (p ∘ τ) = SymmetricProductSpace.mk p := fun p τ =>
    ((SymmetricProductSpace.mk_eq_mk_iff p (p ∘ τ)).2 ⟨τ, rfl⟩).symm
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p ∘ σ.symm, fun k => ?_, key p σ.symm⟩
    have := hp (σ.symm k)
    simpa using this
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p ∘ σ, fun k => hp (σ k), key p σ⟩

/-- An unordered pair lies in the torus `A × B` exactly when one of its two orderings lies in
the product of the two sets. -/
theorem mk_mem_torus_two (A B : Set S) (x y : S) :
    (SymmetricProductSpace.mk ![x, y] : SymmetricProductSpace S 2) ∈ torus ![A, B] ↔
      (x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B) := by
  rw [mk_mem_torus_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    have h0 := hσ 0
    have h1 := hσ 1
    have hinj : σ 0 ≠ σ 1 := fun e => by simpa using σ.injective e
    rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with e0 | e0 <;>
      rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with e1 | e1
    · exact absurd (e0.trans e1.symm) hinj
    · left
      simpa [e0, e1] using And.intro h0 h1
    · right
      simpa [e0, e1] using And.intro h0 h1
    · exact absurd (e0.trans e1.symm) hinj
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact ⟨1, fun k => by fin_cases k <;> simpa⟩
    · refine ⟨Equiv.swap 0 1, fun k => ?_⟩
      fin_cases k <;> simpa

/-- The torus of two disjoint sets misses the diagonal: it contains no unordered pair with a
repeated point. -/
theorem mk_notMem_torus_of_disjoint {A B : Set S} (h : Disjoint A B) (x : S) :
    (SymmetricProductSpace.mk ![x, x] : SymmetricProductSpace S 2) ∉ torus ![A, B] := by
  rw [mk_mem_torus_two]
  rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact Set.disjoint_left.mp h h0 h1

/-- The torus of the same set twice meets the diagonal: it is then no torus. -/
theorem mk_mem_torus_same {A : Set S} {x : S} (hx : x ∈ A) :
    (SymmetricProductSpace.mk ![x, x] : SymmetricProductSpace S 2) ∈ torus ![A, A] :=
  (mk_mem_torus_two A A x x).2 (Or.inl ⟨hx, hx⟩)

/-- For pairwise disjoint compact subsets `γ_1, …, γ_d` of a Hausdorff space, the torus in the
symmetric product is homeomorphic to the product of the `γ_k`, by the quotient map: for `d`
disjoint circles on a surface it is a torus of dimension `d`. -/
theorem exists_homeomorph_torus_mk [T2Space S] {γ : Fin d → Set S}
    (hγ : Pairwise (Function.onFun Disjoint γ)) (hc : ∀ k, IsCompact (γ k)) :
    ∃ h : {p : Fin d → S | ∀ k, p k ∈ γ k} ≃ₜ torus γ,
      ∀ p, (h p : SymmetricProductSpace S d) = SymmetricProductSpace.mk p := by
  have hK : IsCompact {p : Fin d → S | ∀ k, p k ∈ γ k} := by
    have := isCompact_univ_pi hc
    simpa [Set.pi] using this
  have : CompactSpace {p : Fin d → S | ∀ k, p k ∈ γ k} := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous fun p : {p : Fin d → S | ∀ k, p k ∈ γ k} =>
      (SymmetricProductSpace.mk (p : Fin d → S) : SymmetricProductSpace S d) :=
    (SymmetricProductSpace.mk (S := S) (d := d)).continuous.comp continuous_subtype_val
  have hinj : Function.Injective fun p : {p : Fin d → S | ∀ k, p k ∈ γ k} =>
      (SymmetricProductSpace.mk (p : Fin d → S) : SymmetricProductSpace S d) := by
    intro p p' h
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).mp h
    refine Subtype.ext (funext fun k => ?_)
    by_contra hne
    have hk : σ k ≠ k := fun e => hne (by rw [hσ, Function.comp_apply, e])
    have h1 : (p' : Fin d → S) k ∈ γ (σ k) := by
      rw [hσ]
      exact p.2 (σ k)
    exact Set.disjoint_left.mp (hγ hk) h1 (p'.2 k)
  have hemb := (hcont.isClosedEmbedding hinj).isEmbedding
  have hrange : Set.range (fun p : {p : Fin d → S | ∀ k, p k ∈ γ k} =>
      (SymmetricProductSpace.mk (p : Fin d → S) : SymmetricProductSpace S d)) = torus γ := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, p.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange), fun p => rfl⟩

/-- The intersection points of two tori: the unordered tuples of points, one on each curve of
the first family, that lie on the curves of the second family in some order. -/
theorem mem_inter_torus_iff (α β : Fin d → Set S) (s : SymmetricProductSpace S d) :
    s ∈ torus α ∩ torus β ↔ ∃ (p : Fin d → S) (σ : Equiv.Perm (Fin d)),
      (∀ k, p k ∈ α k ∧ p k ∈ β (σ k)) ∧ SymmetricProductSpace.mk p = s := by
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hβ⟩
    obtain ⟨σ, hσ⟩ := (mk_mem_torus_iff β p).1 hβ
    refine ⟨p, σ.symm, fun k => ⟨hp k, ?_⟩, rfl⟩
    simpa using hσ (σ.symm k)
  · rintro ⟨p, σ, hp, rfl⟩
    refine ⟨⟨p, fun k => (hp k).1, rfl⟩, (mk_mem_torus_iff β p).2 ⟨σ.symm, fun k => ?_⟩⟩
    simpa using (hp (σ.symm k)).2

/-- Value (grid diagrams). In a product `A × B`, for `d` distinct horizontal lines and `d`
distinct vertical lines, the two tori meet in exactly `d!` points: the generators of a grid
diagram are the bijections from the horizontal to the vertical lines. -/
theorem ncard_inter_torus_grid {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a : Fin d → A} {b : Fin d → B} (ha : Function.Injective a) (hb : Function.Injective b) :
    (torus (fun k => {x : A × B | x.2 = b k}) ∩ torus (fun k => {x : A × B | x.1 = a k})).ncard =
      d.factorial := by
  let g : Equiv.Perm (Fin d) → SymmetricProductSpace (A × B) d :=
    fun σ => SymmetricProductSpace.mk fun k => (a (σ k), b k)
  have hg : Function.Injective g := by
    intro σ σ' h
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
    ext k : 1
    have h1 := congrFun hτ k
    simp only [Function.comp_apply, Prod.mk.injEq] at h1
    obtain ⟨h2, h3⟩ := h1
    rw [← hb h3] at h2
    exact (ha h2).symm
  have hrange : Set.range g =
      torus (fun k => {x : A × B | x.2 = b k}) ∩ torus (fun k => {x : A × B | x.1 = a k}) := by
    ext s
    rw [mem_inter_torus_iff]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨_, σ, fun k => ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨p, σ, hp, rfl⟩
      refine ⟨σ, congrArg (fun q => SymmetricProductSpace.mk q) (funext fun k => ?_)⟩
      exact Prod.ext (hp k).2.symm (hp k).1.symm
  rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Example (the standard diagram of genus one). On the closed surface `Circle × Circle` the
circles `u ↦ (u, 1)` and `u ↦ (1, u)` give two tori in the first symmetric product, which meet
in the one point `(1, 1)`. -/
theorem inter_torus_genus_one :
    torus (fun _ : Fin 1 => {x : Circle × Circle | x.2 = 1}) ∩
        torus (fun _ : Fin 1 => {x : Circle × Circle | x.1 = 1}) =
      {SymmetricProductSpace.mk fun _ : Fin 1 => ((1 : Circle), (1 : Circle))} := by
  ext s
  rw [mem_inter_torus_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, σ, hp, rfl⟩
    exact congrArg (fun q => SymmetricProductSpace.mk q) (funext fun k => Prod.ext (hp k).2 (hp k).1)
  · rintro rfl
    exact ⟨_, 1, fun k => ⟨rfl, rfl⟩, rfl⟩

end CanonicalTorus

/-! ### The symmetric product of a Riemann surface -/

section Canonical

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The space of unordered tuples of points of a Riemann surface, with its quotient map, is a
symmetric product in the sense of the models. -/
theorem isSymmetricProduct_mk :
    IsSymmetricProduct (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) :=
  ⟨inferInstance, inferInstance, inferInstance, SymmetricProductSpace.mdifferentiable_mk,
    SymmetricProductSpace.isQuotientMap_mk, SymmetricProductSpace.mk_eq_mk_iff⟩

/-- The vector `ζ` is a *velocity* of the subset `T` of the symmetric product at `x`: the
derivative at time `0`, in the chart at `x`, of a path in `T` that is at `x` at time `0` and is
continuous and differentiable there. -/
def IsVelocity (T : Set (SymmetricProductSpace S d)) (x : SymmetricProductSpace S d)
    (ζ : Fin d → ℂ) : Prop :=
  ∃ c : ℝ → SymmetricProductSpace S d, c 0 = x ∧ (∀ t, c t ∈ T) ∧ ContinuousAt c 0 ∧
    HasDerivAt (fun t => chartAt (Fin d → ℂ) x (c t)) ζ 0

/-- The velocities of the torus of pairwise disjoint compact sets are the images of the tangent
vectors of the sets under the derivative of the quotient map. -/
theorem exists_tangent_of_isVelocity_torus {γ : Fin d → Set S}
    (hγ : Pairwise (Function.onFun Disjoint γ)) (hc : ∀ k, IsCompact (γ k)) {p : Fin d → S}
    (hp : ∀ k, p k ∈ γ k) {ζ : Fin d → ℂ}
    (h : IsVelocity (torus γ) (SymmetricProductSpace.mk p) ζ) :
    ∃ v : Fin d → ℂ, (∀ k, IsTangentVector (γ k) (p k) (v k)) ∧
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v = ζ := by
  obtain ⟨c, hc0, hcT, hcc, hcd⟩ := h
  obtain ⟨e, he⟩ := exists_homeomorph_torus_mk hγ hc
  let P : ℝ → {p : Fin d → S | ∀ k, p k ∈ γ k} := fun t => e.symm ⟨c t, hcT t⟩
  have hP : ∀ t, SymmetricProductSpace.mk (P t : Fin d → S) = c t := fun t => by
    rw [← he, e.apply_symm_apply]
  have hP0 : (P 0 : Fin d → S) = p := by
    have : P 0 = ⟨p, hp⟩ := by
      apply e.injective
      apply Subtype.ext
      rw [he, he, hP, hc0]
    rw [this]
  have hPc : ContinuousAt (fun t => (P t : Fin d → S)) 0 := by
    have h1 : ContinuousAt (fun t => (⟨c t, hcT t⟩ : torus γ)) 0 :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.2 hcc
    exact continuous_subtype_val.continuousAt.comp (e.symm.continuous.continuousAt.comp h1)
  let J := ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)
  let mk := (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d)
  let F := writtenInExtChartAt J 𝓘(ℂ, Fin d → ℂ) p mk
  have hrange : Set.range J = Set.univ := Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  have hF : ContDiffAt ℂ 1 F (extChartAt J p p) := by
    have := (contMDiffAt_iff.1 (SymmetricProductSpace.contMDiff_mk (S := S) p)).2
    rwa [hrange, contDiffWithinAt_univ] at this
  have hL : fderiv ℂ F (extChartAt J p p) = mfderiv J 𝓘(ℂ, Fin d → ℂ) mk p := by
    rw [(SymmetricProductSpace.mdifferentiable_mk p).mfderiv, hrange, fderivWithin_univ]
  have hpinj : Function.Injective p := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (hγ hne) (hp i) (hij ▸ hp j)
  have hbij := SymmetricProductSpace.bijective_mfderiv_mk hpinj
  rw [← hL] at hbij
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℂ F (extChartAt J p p))
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have hFL : HasStrictFDerivAt F (L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (extChartAt J p p) :=
    hF.hasStrictFDerivAt one_ne_zero
  let z : ℝ → Fin d → ℂ := fun t => extChartAt J p (P t)
  have hz0 : z 0 = extChartAt J p p := by simp only [z, hP0]
  have hzc : Filter.Tendsto z (𝓝 0) (𝓝 (extChartAt J p p)) := by
    rw [← hz0]
    refine ContinuousAt.comp (g := extChartAt J p) (f := fun t => (P t : Fin d → S)) ?_ hPc
    rw [hP0]
    exact continuousAt_extChartAt p
  have hFz : ∀ᶠ t in 𝓝 0, F (z t) = chartAt (Fin d → ℂ) (mk p) (c t) := by
    have h1 : ∀ᶠ t in 𝓝 0, (P t : Fin d → S) ∈ (extChartAt J p).source :=
      hPc (by simpa only [hP0] using extChartAt_source_mem_nhds p)
    filter_upwards [h1] with t ht
    show chartAt (Fin d → ℂ) (mk p) (mk ((extChartAt J p).symm (extChartAt J p (P t)))) = _
    rw [(extChartAt J p).left_inv ht]
    exact congrArg _ (hP t)
  have hz : HasDerivAt z (L.symm ζ) 0 := by
    have h1 := hFL.to_localInverse.hasFDerivAt.restrictScalars ℝ
    have h2 : F (extChartAt J p p) = chartAt (Fin d → ℂ) (mk p) (c 0) := by
      rw [← hz0, hFz.self_of_nhds]
    rw [h2] at h1
    refine (h1.comp_hasDerivAt (0 : ℝ) hcd).congr_of_eventuallyEq ?_
    filter_upwards [hFz, hzc.eventually hFL.eventually_left_inverse] with t h3 h4
    rw [Function.comp_apply, ← h3, h4]
  refine ⟨L.symm ζ, fun k => ⟨fun t => (P t : Fin d → S) k, congrFun hP0 k, fun t => (P t).2 k,
    (continuous_apply k).continuousAt.comp hPc, hasDerivAt_pi.1 hz k⟩, ?_⟩
  rw [← hL]
  exact L.apply_symm_apply ζ

/-- The torus of disjoint curves is totally real: for pairwise disjoint compact sets, each with at
most one tangent line at every point, no non-zero velocity of the torus is `i` times a velocity,
for the complex structure of the symmetric product. -/
theorem eq_zero_of_isVelocity_torus {γ : Fin d → Set S}
    (hγ : Pairwise (Function.onFun Disjoint γ)) (hc : ∀ k, IsCompact (γ k))
    (hline : ∀ k, ∀ x ∈ γ k, ∃ τ : ℂ, ∀ a, IsTangentVector (γ k) x a → ∃ r : ℝ, a = r * τ)
    {x : SymmetricProductSpace S d} {ζ : Fin d → ℂ} (h : IsVelocity (torus γ) x ζ)
    (hI : IsVelocity (torus γ) x (Complex.I • ζ)) : ζ = 0 := by
  obtain ⟨p, hp, rfl⟩ : x ∈ torus γ := by
    obtain ⟨c, rfl, hcT, -⟩ := h
    exact hcT 0
  obtain ⟨v, hv, rfl⟩ := exists_tangent_of_isVelocity_torus hγ hc hp h
  obtain ⟨w, hw, hwv⟩ := exists_tangent_of_isVelocity_torus hγ hc hp hI
  have hpinj : Function.Injective p := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (hγ hne) (hp i) (hij ▸ hp j)
  have hwv' : w = Complex.I • v := (SymmetricProductSpace.bijective_mfderiv_mk hpinj).1
    (hwv.trans (map_smul _ _ _).symm)
  have hv0 : v = 0 := by
    funext k
    obtain ⟨τ, hτ⟩ := hline k (p k) (hp k)
    obtain ⟨r, hr⟩ := hτ _ (hv k)
    obtain ⟨s, hs⟩ := hτ _ (hw k)
    rw [hwv', Pi.smul_apply, hr, smul_eq_mul] at hs
    rw [hr]
    rcases eq_or_ne τ 0 with rfl | h0
    · exact mul_zero _
    · have h1 : Complex.I * r = s := mul_right_cancel₀ h0 ((mul_assoc _ _ _).trans hs)
      have h2 : r = 0 := by simpa using congrArg Complex.im h1
      rw [h2, Complex.ofReal_zero, zero_mul]
      rfl
  rw [hv0]
  exact map_zero _

/-- A circle in the plane has one tangent line at every point. -/
theorem exists_tangentLine_sphere {a x : ℂ} (hx : x ∈ Metric.sphere a 1) :
    ∃ τ : ℂ, ∀ b, IsTangentVector (Metric.sphere a 1) x b → ∃ r : ℝ, b = r * τ := by
  refine ⟨Complex.I * (x - a), fun b ⟨c, hc0, hcT, _, hcd⟩ => ?_⟩
  have hcd' : HasDerivAt c b 0 := hcd
  have h1 : HasDerivAt (fun t => ‖c t - a‖ ^ 2) (2 * inner ℝ (c 0 - a) b) 0 :=
    (hcd'.sub_const a).norm_sq
  have h2 : (fun t => ‖c t - a‖ ^ 2) = fun _ => (1 : ℝ) := funext fun t => by
    rw [← dist_eq_norm, Metric.mem_sphere.1 (hcT t), one_pow]
  rw [h2, hc0] at h1
  have h3 := h1.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  have h4 : Complex.normSq (x - a) = 1 := by
    rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, Metric.mem_sphere.1 hx, one_pow]
  rw [Complex.inner] at h3
  have h5 : b = b * (starRingEnd ℂ) (x - a) * (x - a) := by
    rw [mul_assoc, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, h4, Complex.ofReal_one, mul_one]
  generalize b * (starRingEnd ℂ) (x - a) = w at h3 h5
  have h6 : w = (w.im : ℂ) * Complex.I := Complex.ext (by simpa using h3) (by simp)
  exact ⟨w.im, by rw [← mul_assoc, ← h6, ← h5]⟩

/-- Example: the torus of the unit circles about `0, 3, 6, …` in the plane is totally real. -/
theorem eq_zero_of_isVelocity_torus_sphere {x : SymmetricProductSpace ℂ d} {ζ : Fin d → ℂ}
    (h : IsVelocity (torus fun k : Fin d => Metric.sphere (3 * (k : ℕ) : ℂ) 1) x ζ)
    (hI : IsVelocity (torus fun k : Fin d => Metric.sphere (3 * (k : ℕ) : ℂ) 1) x
      (Complex.I • ζ)) : ζ = 0 := by
  refine eq_zero_of_isVelocity_torus (fun i j hij => ?_) (fun k => isCompact_sphere _ _)
    (fun k x hx => exists_tangentLine_sphere hx) h hI
  have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
    have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
      Int.one_le_abs (sub_ne_zero.2 fun e => hij (Fin.ext (by exact_mod_cast e)))
    exact_mod_cast this
  have h2 : dist (3 * (i : ℕ) : ℂ) (3 * (j : ℕ)) = 3 * |((i : ℕ) : ℝ) - (j : ℕ)| := by
    rw [dist_eq_norm, ← mul_sub, norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  exact (Metric.closedBall_disjoint_closedBall (by rw [h2]; linarith)).mono
    Metric.sphere_subset_closedBall Metric.sphere_subset_closedBall

end Canonical

/-! ### The tori of a Heegaard diagram -/

section HeegaardDiagram

open Set CurveFamily FloerAnalysis.Grid

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M} {ι : S → M}

omit [Nonempty S] in
/-- The circles of a Heegaard diagram are two families of smooth closed curves on its Riemann
surface, which cross wherever they meet. -/
theorem exists_curves_diagram (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) :
    ∃ a b : Fin (g + k - 1) → Circle → S, IsCurveFamily a ∧ IsCurveFamily b ∧ Crosses a b ∧
      (∀ i, ι ⁻¹' range (α i) = range (a i)) ∧ ∀ i, ι ⁻¹' range (β i) = range (b i) := by
  have hι := h.complexStructure.isEmbedding.injective
  have key : ∀ {γ : Fin (g + k - 1) → Circle → M}, (∀ i, range (γ i) ⊆ H₁ ∩ H₂) →
      ∃ c : Fin (g + k - 1) → Circle → S, (∀ i u, ι (c i u) = γ i u) ∧
        ∀ i, ι ⁻¹' range (γ i) = range (c i) := fun {γ} hγ => by
    have h1 : ∀ i u, ∃ p, ι p = γ i u := fun i u =>
      (h.complexStructure.range_eq ▸ hγ i (mem_range_self u) :)
    choose c hc using h1
    refine ⟨c, hc, fun i => ?_⟩
    rw [← show ι ∘ c i = γ i from funext (hc i), range_comp, hι.preimage_image]
  obtain ⟨a, ha, ha'⟩ := key h.isPointed.lower_subset
  obtain ⟨b, hb, hb'⟩ := key h.isPointed.upper_subset
  obtain ⟨h1, h2, h3⟩ := DiagramClasses.isCurveFamily_and_crosses h fun i u => ⟨ha i u, hb i u⟩
  exact ⟨a, b, h1, h2, h3, ha', hb'⟩

/-- Property (p. 10 and Lemma 2.10 of the source). For a Heegaard diagram with a complex structure
on its surface, the torus `T_α` of the attaching circles is homeomorphic to a product of circles and
totally real in the symmetric product. -/
theorem isTotallyReal_torus_diagram (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) :
    Nonempty ((Fin (g + k - 1) → Circle) ≃ₜ torus fun i => ι ⁻¹' range (α i)) ∧
      ∀ x ζ, IsVelocity (torus fun i => ι ⁻¹' range (α i)) x ζ →
        IsVelocity (torus fun i => ι ⁻¹' range (α i)) x (Complex.I • ζ) → ζ = 0 := by
  obtain ⟨a, -, ha, -, -, hα, -⟩ := exists_curves_diagram h
  rw [show (fun i => ι ⁻¹' range (α i)) = fun i => range (a i) from funext hα]
  have hK : ∀ i, IsCompact (range (a i)) := fun i => isCompact_range (ha.continuous i)
  refine ⟨?_, fun x ζ hζ hI => eq_zero_of_isVelocity_torus ha.disjoint hK (fun i x hx => ?_) hζ hI⟩
  · obtain ⟨e, -⟩ := exists_homeomorph_torus_mk (γ := fun i => range (a i)) ha.disjoint hK
    let G : (Fin (g + k - 1) → Circle) ≃ {p : Fin (g + k - 1) → S | ∀ i, p i ∈ range (a i)} :=
      Equiv.ofBijective (fun u => ⟨fun i => a i (u i), fun i => mem_range_self (u i)⟩)
        ⟨fun u v huv => funext fun i => ha.injective i (congrFun (congrArg Subtype.val huv) i),
          fun p => ⟨fun i => (p.2 i).choose, Subtype.ext (funext fun i => (p.2 i).choose_spec)⟩⟩
    have hG : Continuous G := Continuous.subtype_mk
      (continuous_pi fun i => (ha.continuous i).comp (continuous_apply i)) _
    exact ⟨hG.homeoOfEquivCompactToT2.trans e⟩
  · obtain ⟨s, rfl⟩ := hx
    exact ⟨velocity (a i) s, fun v hv =>
      (isTangentVector_range_iff (ha.contMDiff i) (ha.injective i) (ha.velocity_ne_zero i)).1 hv⟩

/-- Property (p. 11 of the source). The tori `T_α` and `T_β` of a Heegaard diagram meet
transversally: at a common point they have no common velocity other than `0`. -/
theorem eq_zero_of_isVelocity_both (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    {x : SymmetricProductSpace S (g + k - 1)} {ζ : Fin (g + k - 1) → ℂ}
    (hα : IsVelocity (torus fun i => ι ⁻¹' range (α i)) x ζ)
    (hβ : IsVelocity (torus fun i => ι ⁻¹' range (β i)) x ζ) : ζ = 0 := by
  obtain ⟨a, b, ha, hb, hab, hα', hβ'⟩ := exists_curves_diagram h
  simp only [hα'] at hα
  simp only [hβ'] at hβ
  have hx : ∀ {γ : Fin (g + k - 1) → Set S}, IsVelocity (torus γ) x ζ → x ∈ torus γ := by
    rintro γ ⟨c, rfl, hc, -⟩
    exact hc 0
  obtain ⟨p, σ, hp, rfl⟩ := (mem_inter_torus_iff _ _ x).1 ⟨hx hα, hx hβ⟩
  rw [← torus_comp_perm_mk _ σ] at hβ
  obtain ⟨v, hv, rfl⟩ := exists_tangent_of_isVelocity_torus ha.disjoint
    (fun i => isCompact_range (ha.continuous i)) (fun i => (hp i).1) hα
  obtain ⟨v', hv', hvv'⟩ := exists_tangent_of_isVelocity_torus (γ := fun i => range (b (σ i)))
    (fun i j hij => hb.disjoint (σ.injective.ne hij))
    (fun i => isCompact_range (hb.continuous (σ i))) (fun i => (hp i).2) hβ
  have hpinj : Function.Injective p := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (ha.disjoint hne) (hp i).1 (hij ▸ (hp j).1)
  obtain rfl : v' = v := (SymmetricProductSpace.bijective_mfderiv_mk hpinj).1 hvv'
  suffices hv0 : v' = 0 by
    rw [hv0]
    exact map_zero _
  funext i
  obtain ⟨⟨s, hs⟩, t, ht⟩ := hp i
  obtain ⟨r, hr⟩ := (isTangentVector_range_iff (ha.contMDiff i) (ha.injective i)
    (ha.velocity_ne_zero i)).1 (hs ▸ hv i)
  obtain ⟨r', hr'⟩ := (isTangentVector_range_iff (hb.contMDiff (σ i)) (hb.injective (σ i))
    (hb.velocity_ne_zero (σ i))).1 (ht ▸ hv' i)
  have h0 := hab i (σ i) s t (hs.trans ht.symm)
  have h1 := congrArg (fun z => ((starRingEnd ℂ) (velocity (a i) s) * z).im) (hr'.symm.trans hr)
  simp only [mul_left_comm _ (Complex.ofReal _), Complex.im_ofReal_mul,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im, mul_zero, mul_eq_zero, h0, or_false] at h1
  rw [hr', h1, Complex.ofReal_zero, zero_mul, Pi.zero_apply]

/-- Example (grid diagrams). The circles of a grid diagram of size `n` on the Clifford torus form a
Heegaard diagram of the three-sphere, with `n` circles in each family; the tori `T_α` and `T_β` of
this diagram meet in exactly `n!` points. -/
theorem ncard_inter_torus_cliffordGrid {n : ℕ} (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 n Manifold3.cliffordLowerSide
        Manifold3.cliffordUpperSide (lowerGridCircle n) (upperGridCircle n)
        (cliffordInclusion ∘ whitePoint G) cliffordInclusion ∧
      ((torus fun i => cliffordInclusion ⁻¹' range (lowerGridCircle n i)) ∩
        torus fun i => cliffordInclusion ⁻¹' range (upperGridCircle n i)).ncard = n.factorial := by
  have hι := isEmbedding_cliffordInclusion.injective
  let c (i : Fin (1 + n - 1)) : Circle := gridAngle n (i.cast (Nat.add_sub_cancel_left 1 n) : Fin n)
  have hc : Function.Injective c := gridAngle_natCast_injective.comp (Fin.cast_injective _)
  have hl : (fun i => cliffordInclusion ⁻¹' range (lowerGridCircle n i)) =
      fun i => {p : AngleTorus | p.2 = c i} := funext fun i => by
    rw [lowerGridCircle, range_comp, hι.preimage_image]
    exact ext fun p => mem_range_horizontal
  have hu : (fun i => cliffordInclusion ⁻¹' range (upperGridCircle n i)) =
      fun i => {p : AngleTorus | p.1 = c i} := funext fun i => by
    rw [upperGridCircle, range_comp, hι.preimage_image]
    exact ext fun p => mem_range_vertical
  refine ⟨isComplexHeegaardDiagram_cliffordGrid G hn, ?_⟩
  rw [hl, hu]
  exact (ncard_inter_torus_grid hc hc).trans (congrArg _ (Nat.add_sub_cancel_left 1 n))

end HeegaardDiagram

/-! ### Nearly symmetric almost complex structures -/

section IsNearlySymmetricPath

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {B : Set S} {T V : Set X}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Data for nearly symmetric structures, chosen for a set of points and a subset of the
symmetric product, are data for smaller ones. -/
theorem isNearlySymmetricData_mono (h : IsNearlySymmetricData q B T V g)
    {B' : Set S} {T' : Set X} (hB : B' ⊆ B) (hT : T' ⊆ T) :
    IsNearlySymmetricData q B' T' V g := by
  obtain ⟨hV, hdiag, hBV, hdisj, hg⟩ := h
  refine ⟨hV, hdiag, subset_trans (Set.image_mono ?_) hBV, hdisj.mono_right hT, hg⟩
  rintro p ⟨k, hk⟩
  exact ⟨k, hB hk⟩

/-- Each structure of a nearly symmetric path has square `-1`. -/
theorem apply_apply_of_isNearlySymmetricPathFor (h : IsNearlySymmetricPathFor q V g J) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : X) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    J s x (J s x v) = -v :=
  h.1.1 s hs x v

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Data for nearly symmetric structures exist only when the subset `T` (the two tori) contains
no unordered tuple with one of the marked points. -/
theorem notMem_of_mem_basepoints (h : IsNearlySymmetricData q B T V g) {p : Fin d → S}
    {k : Fin d} (hk : p k ∈ B) : q p ∉ T := by
  obtain ⟨-, -, hBV, hdisj, -⟩ := h
  exact fun hT => Set.disjoint_left.mp hdisj (hBV ⟨p, ⟨k, hk⟩, rfl⟩) hT

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Data for nearly symmetric structures exist only when the subset `T` does not meet the
diagonal. -/
theorem notMem_of_not_injective (h : IsNearlySymmetricData q B T V g) {p : Fin d → S}
    (hp : ¬ Function.Injective p) : q p ∉ T := by
  obtain ⟨-, hdiag, -, hdisj, -⟩ := h
  exact fun hT => Set.disjoint_left.mp hdisj (hdiag ⟨p, hp, rfl⟩) hT

/-- At the unordered tuples that contain a marked point, a nearly symmetric path is the complex
structure of the symmetric product. -/
theorem eq_I_smul_of_mem_basepoints (hd : IsNearlySymmetricData q B T V g)
    (h : IsNearlySymmetricPathFor q V g J) {p : Fin d → S}
    {k : Fin d} (hk : p k ∈ B) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (v : Fin d → ℂ) :
    J s (q p) v = Complex.I • v := by
  obtain ⟨-, -, hBV, -, -⟩ := hd
  exact h.2.1 s hs _ (hBV ⟨p, ⟨k, hk⟩, rfl⟩) v

/-- On the diagonal a nearly symmetric path is the complex structure of the symmetric
product. -/
theorem eq_I_smul_of_not_injective (hd : IsNearlySymmetricData q B T V g)
    (h : IsNearlySymmetricPathFor q V g J) {p : Fin d → S}
    (hp : ¬ Function.Injective p) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (v : Fin d → ℂ) :
    J s (q p) v = Complex.I • v := by
  obtain ⟨-, hdiag, -, -, -⟩ := hd
  exact h.2.1 s hs _ (hdiag ⟨p, hp, rfl⟩) v

/-- The tori are totally real for a nearly symmetric path: off `V`, a tangent vector `v` of the
product each of whose entries is a real multiple of the same vector as the entry of `w`, with
`w` sent to `J_s` of the image of `v`, is zero.  For tangent vectors of a torus both families
consist of tangent vectors of the curves, so no non-zero tangent vector of a torus is sent by
`J_s` to a tangent vector of the torus. -/
theorem eq_zero_of_isNearlySymmetricPathFor (h : IsNearlySymmetricPathFor q V g J) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {p : Fin d → S} (hp : q p ∉ V) {v w τ : Fin d → ℂ}
    {r t : Fin d → ℝ} (hv : ∀ k, v k = r k * τ k) (hw : ∀ k, w k = t k * τ k)
    (hg : ∀ (x : S) (a b : ℂ), g.inner x (Complex.I * a) (Complex.I * b) = g.inner x a b)
    (hJ : mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) q p w =
      J s (q p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) q p v)) :
    v = 0 := by
  by_contra hv0
  have hpos := h.2.2 s hs p hp v w hv0 hJ
  have hzero : ∀ k, g.inner (p k) (Complex.I * v k) (w k) = 0 := by
    intro k
    have h1 : ∀ a : ℂ, g.inner (p k) (Complex.I * a) a = 0 := by
      intro a
      have e1 := hg (p k) (Complex.I * a) a
      have e2 := (g.symm (p k) (Complex.I * a) a : g.inner (p k) (Complex.I * a) a = _)
      have e3 : Complex.I * (Complex.I * a) = -a := by
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      rw [e3] at e1
      have e4 : g.inner (p k) (-a) (Complex.I * a) = -g.inner (p k) a (Complex.I * a) :=
        congrArg (fun L => L (Complex.I * a)) ((g.inner (p k)).map_neg a)
      linarith
    have e5 : (Complex.I * v k : ℂ) = (r k : ℝ) • (Complex.I * τ k) := by
      rw [hv k, Complex.real_smul]
      ring
    have e6 : (w k : ℂ) = (t k : ℝ) • τ k := by
      rw [hw k, Complex.real_smul]
    have e7 : g.inner (p k) ((r k : ℝ) • (Complex.I * τ k)) ((t k : ℝ) • τ k) =
        r k * (t k * g.inner (p k) (Complex.I * τ k) (τ k)) :=
      (congrArg (fun L => L ((t k : ℝ) • τ k))
        ((g.inner (p k)).map_smul (r k) (Complex.I * τ k))).trans
        (congrArg (fun y => r k • y) ((g.inner (p k) (Complex.I * τ k)).map_smul (t k) (τ k)))
    rw [e5, e6, e7, h1, mul_zero, mul_zero]
  rw [Finset.sum_eq_zero fun k _ => hzero k] at hpos
  exact lt_irrefl _ hpos

end General

/-- A constant family of endomorphisms of a vector space with square `-1` is a smooth path of
almost complex structures on it. -/
theorem isAlmostComplexPath_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (hL : ∀ v, L (L v) = -v) :
    IsAlmostComplexPath 𝓘(ℝ, E) (X := E) (fun _ _ => L) := by
  refine ⟨fun s _ p v => hL v, ContMDiff.contMDiffOn fun a => ?_⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) E => a.2.proj) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))).comp contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) E => L a.2.2) :=
    L.contMDiff.comp ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp contMDiff_snd)
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨h1.contMDiffAt, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact h2.contMDiffAt

/-- A constant family of endomorphisms whose square is not `-1` is not a path of almost complex
structures: the identity of the plane is not one. -/
theorem not_isAlmostComplexPath_id :
    ¬ IsAlmostComplexPath 𝓘(ℝ, ℂ) (X := ℂ) (fun _ _ => ContinuousLinearMap.id ℝ ℂ) := by
  intro h
  have h1 := h.1 0 (Set.left_mem_Icc.mpr zero_le_one) 0 (1 : ℂ)
  have h2 : (1 : ℂ) = -1 := h1
  norm_num at h2

/-- Multiplication by `i` on `ℂ^d`, as a real linear map: the standard complex structure. -/
noncomputable def mulI (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ

/-- The standard complex structure multiplies every coordinate by `i`. -/
theorem mulI_apply (d : ℕ) (v : Fin d → ℂ) : mulI d v = Complex.I • v :=
  rfl

/-- The standard complex structure has square `-1`. -/
theorem mulI_mulI (d : ℕ) (v : Fin d → ℂ) : mulI d (mulI d v) = -v := by
  rw [mulI_apply, mulI_apply, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- The derivative of the identity map of the plane, from the product of one copy of the plane
to its symmetric product. -/
theorem mfderiv_id_pi_one (p w : Fin 1 → ℂ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 1 → ℂ)
      (fun p : Fin 1 → ℂ => p) p w = w := by
  have h : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 1 → ℂ)
      (fun p : Fin 1 → ℂ => p) p (ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) := by
    refine ⟨continuousAt_id, ?_⟩
    simp only [mfld_simps]
    exact hasFDerivWithinAt_id _ _
  rw [h.mfderiv]
  rfl

/-- On the plane, as the symmetric product of one copy of itself, with the marked point `0` and
the unit circle: the open disk of radius `1 / 2` and the standard area form are data for nearly
symmetric structures. -/
theorem isNearlySymmetricData_one_ball :
    IsNearlySymmetricData (fun p : Fin 1 → ℂ => p) {0} {x | ‖x 0‖ = 1} {x | ‖x 0‖ < 1 / 2}
      planeMetric := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_, ?_, ?_, planeMetric_mul_I⟩
  · rintro x ⟨p, hp, rfl⟩
    exact absurd (Function.injective_of_subsingleton p) hp
  · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
    rw [Subsingleton.elim k 0, Set.mem_singleton_iff] at hk
    simp [hk]
  · rw [Set.disjoint_left]
    intro x hx hx1
    rw [Set.mem_ofPred_eq] at hx hx1
    linarith

/-- On the plane, the standard complex structure is nearly symmetric for every subset `V` and
the standard area form: it tames this form everywhere. -/
theorem isNearlySymmetricPathFor_one_mulI (V : Set (Fin 1 → ℂ)) :
    IsNearlySymmetricPathFor (fun p : Fin 1 → ℂ => p) V planeMetric (fun _ _ => mulI 1) := by
  refine ⟨isAlmostComplexPath_const (mulI 1) (mulI_mulI 1), fun s _ x _ v => rfl, ?_⟩
  · intro s _ p _ v w hv hw
    rw [mfderiv_id_pi_one, mfderiv_id_pi_one] at hw
    have hw' : w = Complex.I • v := hw
    have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun k => by rw [Subsingleton.elim k 0, h0]; rfl)
    rw [Fin.sum_univ_one, hw', planeMetric_inner_I_mul]
    have : ((starRingEnd ℂ) (v 0) * (Complex.I • v) 0).im = Complex.normSq (v 0) := by
      simp [Complex.normSq_apply]
    rw [this]
    exact Complex.normSq_pos.mpr hv0

/-- The real linear map `x + i y ↦ -2 y + i x / 2` of the plane: an almost complex structure that
is not the standard one. -/
noncomputable def skewJ : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v _ => ⟨-2 * (v 0).im, (v 0).re / 2⟩
      map_add' := fun v w => by
        funext k
        apply Complex.ext <;> simp <;> ring
      map_smul' := fun c v => by
        funext k
        apply Complex.ext <;> simp <;> ring }

/-- The value of the skew structure. -/
theorem skewJ_apply (v : Fin 1 → ℂ) (k : Fin 1) :
    skewJ v k = ⟨-2 * (v 0).im, (v 0).re / 2⟩ :=
  rfl

/-- The skew structure is not the standard complex structure. -/
theorem skewJ_ne_mulI : skewJ ≠ mulI 1 := by
  intro h
  have h1 := congrArg (fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => (L (fun _ => 1) 0).im) h
  simp only [skewJ_apply, mulI_apply] at h1
  norm_num at h1

/-- On the plane without marked points, the empty set and the standard area form are data for
nearly symmetric structures, for any subset `T`. -/
theorem isNearlySymmetricData_one_empty (T : Set (Fin 1 → ℂ)) :
    IsNearlySymmetricData (fun p : Fin 1 → ℂ => p) ∅ T ∅ planeMetric := by
  refine ⟨isOpen_empty, ?_, ?_, Set.empty_disjoint T, planeMetric_mul_I⟩
  · rintro x ⟨p, hp, rfl⟩
    exact absurd (Function.injective_of_subsingleton p) hp
  · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
    exact absurd hk (Set.notMem_empty _)

/-- On the plane, the skew structure `x + i y ↦ -2 y + i x / 2` is nearly symmetric for the
empty set and the standard area form: it tames this form. -/
theorem isNearlySymmetricPathFor_one_skewJ :
    IsNearlySymmetricPathFor (fun p : Fin 1 → ℂ => p) ∅ planeMetric (fun _ _ => skewJ) := by
  refine ⟨isAlmostComplexPath_const skewJ ?_, fun s _ x hx => absurd hx (Set.notMem_empty x),
    ?_⟩
  · intro v
    funext k
    rw [Subsingleton.elim k 0]
    apply Complex.ext <;> simp [skewJ_apply] <;> ring
  · intro s _ p _ v w hv hw
    rw [mfderiv_id_pi_one, mfderiv_id_pi_one] at hw
    have hw' : w = skewJ v := hw
    have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun k => by rw [Subsingleton.elim k 0, h0]; rfl)
    rw [Fin.sum_univ_one, hw', planeMetric_inner_I_mul, skewJ_apply]
    have h1 : ((starRingEnd ℂ) (v 0) * (⟨-2 * (v 0).im, (v 0).re / 2⟩ : ℂ)).im =
        (v 0).re ^ 2 / 2 + 2 * (v 0).im ^ 2 := by
      simp
      ring
    rw [h1]
    have h2 : (v 0).re ≠ 0 ∨ (v 0).im ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hv0 (Complex.ext hcon.1 hcon.2)
    rcases h2 with h2 | h2
    · have := sq_pos_of_ne_zero h2
      positivity
    · have := sq_pos_of_ne_zero h2
      positivity

/-- The conjugate complex structure `-i` is not nearly symmetric for the standard area form,
whatever the set `V`, unless `V` is the whole plane: it does not tame a positive area form. -/
theorem not_isNearlySymmetricPathFor_one_neg_mulI {V : Set (Fin 1 → ℂ)} (hV : V ≠ Set.univ) :
    ¬ IsNearlySymmetricPathFor (fun p : Fin 1 → ℂ => p) V planeMetric
      (fun _ _ => -mulI 1) := by
  rintro ⟨-, -, htame⟩
  obtain ⟨x, hxV⟩ := (Set.ne_univ_iff_exists_notMem V).1 hV
  have h1 := htame 0 (Set.left_mem_Icc.mpr zero_le_one) x hxV (fun _ => 1) (fun _ => -Complex.I)
    (fun h => one_ne_zero (congrFun h 0)) (by
      rw [mfderiv_id_pi_one, mfderiv_id_pi_one]
      funext k
      show -Complex.I = -(Complex.I • (fun _ : Fin 1 => (1 : ℂ))) k
      simp)
  rw [Fin.sum_univ_one, planeMetric_inner_I_mul] at h1
  simp at h1
  linarith

/-- The derivative of the map `(a, b) ↦ (a + b, a b)` between real manifolds. -/
theorem mfderiv_vieta (p w : Fin 2 → ℂ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 2 → ℂ) vieta p w =
      ![w 0 + w 1, p 1 * w 0 + p 0 * w 1] := by
  have h : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 2 → ℂ)
      vieta p ((vietaDeriv p).restrictScalars ℝ) := by
    refine ⟨VietaModel.continuous_vieta.continuousAt, ?_⟩
    simp only [mfld_simps]
    exact ((hasFDerivAt_vieta p).restrictScalars ℝ).hasFDerivWithinAt
  rw [h.mfderiv]
  exact vietaDeriv_apply p w

/-- On the symmetric square `ℂ²` of the plane, with the marked point `0` and the set of the
unordered pairs `{a, b}` with `|a - b| ≥ 2` and `|a b| ≥ 1`: the set of the pairs with
`|a - b| < 1` or `|a b| < 1 / 2` and the standard area form are data for nearly symmetric
structures. -/
theorem isNearlySymmetricData_vieta :
    IsNearlySymmetricData vieta {0} {x | 4 ≤ ‖x 0 ^ 2 - 4 * x 1‖ ∧ 1 ≤ ‖x 1‖}
      ({x | ‖x 0 ^ 2 - 4 * x 1‖ < 1} ∪ {x | ‖x 1‖ < 1 / 2}) planeMetric := by
  refine ⟨(isOpen_lt (by fun_prop) continuous_const).union
      (isOpen_lt (by fun_prop) continuous_const), ?_, ?_, ?_, planeMetric_mul_I⟩
  · rintro x ⟨p, hp, rfl⟩
    have h01 : p 0 = p 1 := by
      by_contra hne
      refine hp fun i j hij => ?_
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne
    left
    have h0 : vieta p 0 ^ 2 - 4 * vieta p 1 = 0 := by
      simp only [vieta, Matrix.cons_val_zero, Matrix.cons_val_one, h01]
      ring
    rw [Set.mem_ofPred_eq, h0, norm_zero]
    exact one_pos
  · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
    right
    rw [Set.mem_singleton_iff] at hk
    have h0 : vieta p 1 = 0 := by
      fin_cases k <;> simp_all [vieta]
    rw [Set.mem_ofPred_eq, h0, norm_zero]
    norm_num
  · rw [Set.disjoint_left]
    rintro x hx ⟨h1, h2⟩
    rcases hx with h | h
    · rw [Set.mem_ofPred_eq] at h
      linarith
    · rw [Set.mem_ofPred_eq] at h
      linarith

/-- On the symmetric square `ℂ²` of the plane, the standard complex structure is nearly symmetric
for this set and the standard area form: away from the diagonal it tames the form induced by
the product of the standard area forms. -/
theorem isNearlySymmetricPathFor_vieta :
    IsNearlySymmetricPathFor vieta ({x | ‖x 0 ^ 2 - 4 * x 1‖ < 1} ∪ {x | ‖x 1‖ < 1 / 2})
      planeMetric (fun _ _ => mulI 2) := by
  refine ⟨isAlmostComplexPath_const (mulI 2) (mulI_mulI 2), fun s _ x _ v => rfl, ?_⟩
  · intro s _ p hp v w hv hw
    have hpV : vieta p ∉ {x : Fin 2 → ℂ | ‖x 0 ^ 2 - 4 * x 1‖ < 1} := fun h =>
      hp (Or.inl h)
    have h01 : p 1 - p 0 ≠ 0 := by
      intro h
      apply hpV
      have h0 : vieta p 0 ^ 2 - 4 * vieta p 1 = 0 := by
        simp only [vieta, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (p 1 - p 0) * h
      rw [Set.mem_ofPred_eq, h0, norm_zero]
      exact one_pos
    rw [mfderiv_vieta, mfderiv_vieta] at hw
    have hw' : (![w 0 + w 1, p 1 * w 0 + p 0 * w 1] : Fin 2 → ℂ) =
        Complex.I • ![v 0 + v 1, p 1 * v 0 + p 0 * v 1] := hw
    have e0 : w 0 + w 1 = Complex.I * (v 0 + v 1) := by
      simpa using congrFun hw' 0
    have e1 : p 1 * w 0 + p 0 * w 1 = Complex.I * (p 1 * v 0 + p 0 * v 1) := by
      simpa using congrFun hw' 1
    have hw0 : w 0 = Complex.I * v 0 := by
      have : (p 1 - p 0) * (w 0 - Complex.I * v 0) = 0 := by linear_combination e1 - p 0 * e0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h01)
    have hw1 : w 1 = Complex.I * v 1 := by linear_combination e0 - hw0
    rw [Fin.sum_univ_two, hw0, hw1, planeMetric_inner_I_mul, planeMetric_inner_I_mul]
    have key : ∀ z : ℂ, ((starRingEnd ℂ) z * (Complex.I * z)).im = Complex.normSq z := by
      intro z
      simp [Complex.normSq_apply]
    rw [key, key]
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hv (funext fun k => by fin_cases k <;> simp [hcon.1, hcon.2])
    rcases hv' with h | h
    · have := Complex.normSq_pos.mpr h
      have := Complex.normSq_nonneg (v 1)
      linarith
    · have := Complex.normSq_pos.mpr h
      have := Complex.normSq_nonneg (v 0)
      linarith

/-- In the symmetric square of the plane, take curves `α₁`, `β₁` in the half plane of real
part at least `1`, curves `α₂`, `β₂` in the half plane of real part at most `-1`, and the marked
point `0`: the set of the pairs `{a, b}` with `|a - b| < 1` or `|a b| < 1 / 2` and the standard
area form are data for nearly symmetric structures, for the two tori `α₁ × α₂` and
`β₁ × β₂`. -/
theorem isNearlySymmetricData_vieta_tori {α₁ α₂ β₁ β₂ : Set ℂ}
    (h₁ : ∀ a ∈ α₁ ∪ β₁, 1 ≤ a.re) (h₂ : ∀ b ∈ α₂ ∪ β₂, b.re ≤ -1) :
    IsNearlySymmetricData vieta {0} (torus.model vieta ![α₁, α₂] ∪ torus.model vieta ![β₁, β₂])
      ({x | ‖x 0 ^ 2 - 4 * x 1‖ < 1} ∪ {x | ‖x 1‖ < 1 / 2}) planeMetric := by
  refine isNearlySymmetricData_mono isNearlySymmetricData_vieta subset_rfl ?_
  have key : ∀ a b : ℂ, 1 ≤ a.re → b.re ≤ -1 →
      (![a + b, a * b] : Fin 2 → ℂ) ∈ {x : Fin 2 → ℂ | 4 ≤ ‖x 0 ^ 2 - 4 * x 1‖ ∧ 1 ≤ ‖x 1‖} := by
    intro a b ha hb
    have e : (a + b) ^ 2 - 4 * (a * b) = (a - b) ^ 2 := by ring
    have h1 : 2 ≤ ‖a - b‖ := by
      have := Complex.abs_re_le_norm (a - b)
      rw [Complex.sub_re] at this
      have h3 : 2 ≤ |a.re - b.re| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      linarith
    have h2 : 1 ≤ ‖a‖ := by
      have := Complex.abs_re_le_norm a
      rw [abs_of_nonneg (by linarith)] at this
      linarith
    have h3 : 1 ≤ ‖b‖ := by
      have := Complex.abs_re_le_norm b
      rw [abs_of_nonpos (by linarith)] at this
      linarith
    refine ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e, norm_pow]
      nlinarith
    · show 1 ≤ ‖a * b‖
      rw [norm_mul]
      nlinarith
  rintro x (hx | hx)
  · rw [torus_vieta] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact key a b (h₁ a (Or.inl ha)) (h₂ b (Or.inl hb))
  · rw [torus_vieta] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact key a b (h₁ a (Or.inr ha)) (h₂ b (Or.inr hb))

/-- There are no data for nearly symmetric structures when a torus passes through a marked
point: in the symmetric square of the plane, with marked point `0`, there are none for a subset
that contains the unordered pair `{0, 1}`. -/
theorem not_isNearlySymmetricData_vieta_of_mem {T : Set (Fin 2 → ℂ)}
    (hT : (![1, 0] : Fin 2 → ℂ) ∈ T) (V : Set (Fin 2 → ℂ))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : ℂ => TangentSpace 𝓘(ℝ, ℂ) p) :
    ¬ IsNearlySymmetricData vieta {0} T V g := by
  intro h
  refine notMem_of_mem_basepoints h (p := ![0, 1]) (k := 0) (by simp) ?_
  have : vieta ![0, 1] = ![1, 0] := by
    funext k
    fin_cases k <;> simp [vieta]
  rw [this]
  exact hT

end IsNearlySymmetricPath

end SymmetricProductSanity
end HeegaardFloer

/-
Tests for the filtered hat complex of a doubly pointed Heegaard diagram.
-/
import Canon.GridConcordance.HolomorphicHatComplex
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.HeegaardFloer.Holomorphic.HatComplex.Sanity
import Canon.HeegaardFloer.Holomorphic.KnotFiltered.Sanity
import Canon.Alexander.NormalizedPolynomial.Sanity
import Canon.KnotFloer.Tau.Sanity
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.GridConcordance.Algebra.PointComplex
import Canon.Lemmas.Knot.CliffordUnknot
import Canon.Lemmas.Knot.LinkAmbient
import Canon.Lemmas.KnotFloer.CliffordTriple
import Canon.Lemmas.Manifold3.CliffordKnotDiagram
import Canon.Models.GridConcordance.TrefoilComplex

/-!
# Tests for the filtered hat complex of a doubly pointed Heegaard diagram

* A copy of a complex over `F₂[U]` at `U = 0` is unique up to filtered homotopy equivalence and
  has the Euler characteristic of that complex.  For the complex `∂b = U a + c` of the
  right-handed trefoil it is the model with the one arrow from `(-1, 0)` to `(-2, -1)`; neither
  its dual nor a complex with one generator is one.
* The Riemann sphere with the basepoints `0` and `∞` has as hat complex of the unknot one
  generator of grading and level `0`, and nothing else; without curves there is none for the
  trefoil, and none when the basepoints coincide.
* On the genus one diagram of the round unknot through the Clifford torus the hat complex of a
  generic path is, up to equivalence, one generator of grading and level `0`; such paths exist,
  and every hat complex on this diagram is one generator in degree `0` with homology `F₂`.
* Where the disk counts are finite, the homology of a hat complex is `F₂` in grading zero, and
  it is unique up to equivalence when the generators are joined by classes of disks.
* Two hat complexes of the same data differ by a bijection of generators that carries one
  differential to the other; their gradings differ along a class by `μ - 2 n_w` and `n_z - n_w`.
* The Euler characteristic of a hat complex is the normalised Alexander polynomial of the knot.
-/

namespace GridConcordance.HolomorphicHatComplexTest

open scoped Manifold ContDiff LaurentPolynomial

open Metric (sphere)
open HeegaardFloer IsHolomorphicHatComplex
open GridConcordance.FilteredComplex

/-! ### Setting `U` to zero -/

section Copy

variable {G : Type*} {M A : G → ℤ}
  {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2))}
  {C C' : FilteredComplex}

/-- Property. Two copies of the same data are filtered homotopy equivalent. -/
theorem equivalent_of_isCopy (h : IsCopy M A δ C) (h' : IsCopy M A δ C') : C.Equivalent C' := by
  obtain ⟨e, hM, hA, hd⟩ := h
  obtain ⟨e', hM', hA', hd'⟩ := h'
  refine Equivalent.of_generatorEquiv (e.trans e'.symm) (fun x => ?_) (fun x => ?_) fun x => ?_
  · rw [hM, hM', Equiv.trans_apply, Equiv.apply_symm_apply]
  · rw [hA, hA', Equiv.trans_apply, Equiv.apply_symm_apply]
  · ext y
    obtain ⟨y, rfl⟩ := (e.trans e'.symm).surjective y
    rw [Finsupp.mapDomain_apply (Equiv.injective _), hd, hd', Equiv.trans_apply,
      Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Property. The Euler characteristic of a copy is the signed count of the generators. -/
theorem eulerCharacteristic_of_isCopy (h : IsCopy M A δ C) :
    C.eulerCharacteristic = IsKnotFilteredComplex.eulerSum M A := by
  obtain ⟨e, hM, hA, -⟩ := h
  exact finsum_eq_of_bijective e e.bijective fun x => by rw [hM, hA]

/-- Value. One generator and the zero differential give the complex with one generator. -/
theorem isCopy_point [Unique G] : IsCopy M A 0 (point (M default) (A default)) :=
  ⟨Equiv.ofUnique _ G, fun x => rfl, fun x => rfl, fun x y => by simp⟩

/-- **Value (the right-handed trefoil).** With `∂b = U a + c`, generators `a`, `b`, `c` of
gradings `0, -1, -2` and levels `1, 0, -1`, setting `U = 0` leaves the arrow from `b` to `c`. -/
theorem isCopy_rightTrefoil : IsCopy ![0, -1, -2] ![1, 0, -1]
    (Finsupp.linearCombination (MvPolynomial (Fin 1) (ZMod 2))
      ![0, Finsupp.single (0 : Fin 3) (MvPolynomial.X 0) + Finsupp.single 2 1, 0])
    trefoilComplex := by
  refine ⟨Equiv.refl _, fun x => rfl, fun x => rfl, fun x y => ?_⟩
  show trefoilD (Finsupp.single x 1) y = _
  rw [trefoilD_single, Equiv.refl_apply, Equiv.refl_apply, Finsupp.linearCombination_single,
    one_smul]
  fin_cases x <;> fin_cases y <;> simp

/-- **Example (the arrow of the trefoil).** The copy of the complex of the right-handed trefoil
has an arrow from a generator of grading `-1` and level `0` to one of grading `-2` and level
`-1`. -/
theorem exists_isCopy_rightTrefoil : ∃ (C : FilteredComplex) (x y : C.Generator),
    IsCopy ![0, -1, -2] ![1, 0, -1]
      (Finsupp.linearCombination (MvPolynomial (Fin 1) (ZMod 2))
        ![0, Finsupp.single (0 : Fin 3) (MvPolynomial.X 0) + Finsupp.single 2 1, 0]) C ∧
      C.maslov x = -1 ∧ C.level x = 0 ∧ C.maslov y = -2 ∧ C.level y = -1 ∧
        C.d (Finsupp.single x 1) y = 1 :=
  ⟨trefoilComplex, (1 : Fin 3), (2 : Fin 3), isCopy_rightTrefoil, rfl, rfl, rfl, rfl, by
    show trefoilD (Finsupp.single 1 1) 2 = 1
    rw [trefoilD_single]; simp⟩

/-- Non-example. The dual of the model of the trefoil is not a copy of its complex. -/
theorem not_isCopy_rightTrefoil_dual : ¬ IsCopy ![0, -1, -2] ![1, 0, -1]
    (Finsupp.linearCombination (MvPolynomial (Fin 1) (ZMod 2))
      ![0, Finsupp.single (0 : Fin 3) (MvPolynomial.X 0) + Finsupp.single 2 1, 0])
    trefoilComplex.dual := by
  rintro ⟨e, hM, hA, -⟩
  have h1 := hA (0 : Fin 3)
  have h2 := hM (0 : Fin 3)
  change -(1 : ℤ) = _ at h1
  change -(0 : ℤ) = _ at h2
  generalize e (0 : Fin 3) = i at h1 h2
  fin_cases i <;> simp at h1 h2

/-- Non-example. A complex with another number of generators is no copy. -/
theorem not_isCopy_rightTrefoil_point (m a : ℤ) : ¬ IsCopy ![0, -1, -2] ![1, 0, -1]
    (Finsupp.linearCombination (MvPolynomial (Fin 1) (ZMod 2))
      ![0, Finsupp.single (0 : Fin 3) (MvPolynomial.X 0) + Finsupp.single 2 1, 0])
    (point m a) :=
  fun ⟨e, _⟩ => absurd (Fintype.card_congr (α := Unit) (β := Fin 3) e) (by simp)

end Copy

/-! ### General properties -/

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {C : FilteredComplex}

/-- **Property.** The Euler characteristic of a hat complex of a knot is the normalised
Alexander polynomial of the knot. -/
theorem isNormalizedAlexanderPolynomial_eulerCharacteristic
    (h : IsHolomorphicHatComplex a b w z J K C) :
    Alexander.IsNormalizedAlexanderPolynomial ↥K.complement C.eulerCharacteristic := by
  obtain ⟨M, A, δ, P, F, hF, hC⟩ := h
  exact eulerCharacteristic_of_isCopy hC ▸ hF.euler

/-- Property. The generators are as many as the points of `T_α ∩ T_β`. -/
theorem nonempty_generator_equiv (h : IsHolomorphicHatComplex a b w z J K C) :
    Nonempty (C.Generator ≃ ↥(torus a ∩ torus b)) :=
  let ⟨_, _, _, _, _, _, e, _⟩ := h
  ⟨e⟩

/-- Non-example. One point cannot serve as both basepoints. -/
theorem not_isHolomorphicHatComplex_self : ¬ IsHolomorphicHatComplex a b w w J K C :=
  fun ⟨_, _, _, _, _, hF, _⟩ => KnotFilteredSanity.not_isKnotFilteredComplex_self hF

/-- **Property (uniqueness).** Two hat complexes of the same data have the same generators with the
same differential. -/
theorem exists_equiv_d_eq {C' : FilteredComplex} (h : IsHolomorphicHatComplex a b w z J K C)
    (h' : IsHolomorphicHatComplex a b w z J K C') : ∃ σ : C.Generator ≃ C'.Generator,
      ∀ x y, C'.d (Finsupp.single (σ x) 1) (σ y) = C.d (Finsupp.single x 1) y := by
  obtain ⟨M, A, δ, P, F, hF, e, -, -, hd⟩ := h
  obtain ⟨M', A', δ', P', F', hF', e', -, -, hd'⟩ := h'
  refine ⟨e.trans e'.symm, fun x y => ?_⟩
  rw [hd, hd', Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, hF.differential_eq, hF'.differential_eq]

/-- **Property (the conventions).** The generators are points of `T_α ∩ T_β`, and for a class `φ`
from `x` to `y` the gradings differ by `μ(φ) - 2 n_w(φ)` and the levels by `n_z(φ) - n_w(φ)`: the
basepoint `z` raises the level and `w` lowers it. -/
theorem exists_equiv_relative (h : IsHolomorphicHatComplex a b w z J K C) :
    ∃ e : C.Generator ≃ ↥(torus a ∩ torus b),
      ∀ (x y : C.Generator) (φ : WhitneyClass (torus a) (torus b)
          (e x : SymmetricProductSpace S d) (e y)) (μ nw nz : ℤ),
        HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ →
        HasClassMultiplicity SymmetricProductSpace.mk a b w φ nw →
        HasClassMultiplicity SymmetricProductSpace.mk a b z φ nz →
          C.maslov x - C.maslov y = μ - 2 * nw ∧ C.level x - C.level y = nz - nw := by
  obtain ⟨M, A, δ, P, F, hF, e, hM, hA, -⟩ := h
  refine ⟨e, fun x y φ μ nw nz hμ hw hz => ⟨?_, ?_⟩⟩
  · rw [hM, hM]
    exact hF.relative.1 _ _ φ μ nw hμ hw
  · rw [hA, hA]
    exact hF.relative.2 _ _ φ nw nz hw hz

end General

/-! ### Homology and uniqueness on a diagram -/

section Homology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {C C' : FilteredComplex}

/-- On a diagram of a knot a class of disks has one Maslov index and one multiplicity at `w`. -/
theorem index_and_multiplicity_unique (h : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    {x y : SymmetricProductSpace S d} (φ : WhitneyClass (torus a) (torus b) x y) :
    (∀ μ μ', HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ →
      HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ' → μ = μ') ∧
      ∀ n n', HasClassMultiplicity SymmetricProductSpace.mk a b w φ n →
        HasClassMultiplicity SymmetricProductSpace.mk a b w φ n' → n = n' := by
  have hn := KnotFilteredSanity.IsDiagramOf.notMem h
  obtain ⟨H₁, H₂, α, β, ι, -, hc, ha, hb⟩ := h
  have hsurf := hc.complexStructure.range_eq
  have hinj : Function.Injective ι := hc.complexStructure.isEmbedding.injective
  choose α' hα' using fun i u => hsurf.symm.subset (hc.isPointed.lower_subset i ⟨u, rfl⟩)
  choose β' hβ' using fun i u => hsurf.symm.subset (hc.isPointed.upper_subset i ⟨u, rfl⟩)
  have hab : ∀ i u, ι (α' i u) = α i u ∧ ι (β' i u) = β i u := fun i u => ⟨hα' i u, hβ' i u⟩
  obtain rfl : a = fun i => Set.range (α' i) := funext fun i => by
    rw [ha i]; ext q
    exact ⟨fun ⟨u, hu⟩ => ⟨u, hinj (by rw [hα', hu])⟩, fun ⟨u, hu⟩ => ⟨u, by rw [← hu, hα']⟩⟩
  obtain rfl : b = fun i => Set.range (β' i) := funext fun i => by
    rw [hb i]; ext q
    exact ⟨fun ⟨u, hu⟩ => ⟨u, hinj (by rw [hβ', hu])⟩, fun ⟨u, hu⟩ => ⟨u, by rw [← hu, hβ']⟩⟩
  exact ⟨fun μ μ' h h' => (HatComplexSanity.existsUnique_isMaslovIndex_of_diagram hc hab φ).unique
    h h', fun n n' h h' => DiagramClasses.hasClassMultiplicity_unique (fun k => (hn k).1)
      (fun k => (hn k).2.1) h h'⟩

/- `hfin`: between two generators only finitely many powers of `U` have a non-zero count, which
admissibility gives in the source and which the conventions of the counts leave open. -/
variable (hfin : ∀ x y : ↥(torus a ∩ torus b), (Function.support fun k : Fin 1 →₀ ℕ =>
    diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
        ∀ (i : Fin 1) n,
          HasClassMultiplicity SymmetricProductSpace.mk a b w φ n ↔ n = k i).Finite)

include hfin

/-- **Property.** A hat complex has a cycle of grading zero that is no boundary, and every cycle is
a boundary or differs from it by one. -/
theorem exists_cycle_grading_zero (h : IsHolomorphicHatComplex a b w z J K C) :
    ∃ c ∈ C.grading 0, C.d c = 0 ∧ c ∉ LinearMap.range C.d ∧
      ∀ c', C.d c' = 0 → c' ∈ LinearMap.range C.d ∨ c' - c ∈ LinearMap.range C.d := by
  obtain ⟨M, A, δ, P, F, hF, e, hM, -, hd⟩ := h
  have : Finite ↥(torus a ∩ torus b) := Finite.of_equiv _ e
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := ‹Finite ↥(torus a ∩ torus b)›
  let D : (↥(torus a ∩ torus b) →₀ ZMod 2) →ₗ[ZMod 2] (↥(torus a ∩ torus b) →₀ ZMod 2) :=
    IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk a b w J
  let E : (C.Generator →₀ ZMod 2) ≃ₗ[ZMod 2] (↥(torus a ∩ torus b) →₀ ZMod 2) := Finsupp.domLCongr e
  have hED : ∀ v, E (C.d v) = D (E v) := by
    refine LinearMap.congr_fun (f := E.toLinearMap ∘ₗ C.d) (g := D ∘ₗ E.toLinearMap) ?_
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    have h1 : E (C.d (Finsupp.single x 1)) y = C.d (Finsupp.single x 1) (e.symm y) := by
      simp [E, Finsupp.domLCongr_apply, Finsupp.domCongr_apply]
    have h2 : E (Finsupp.single x 1) = Finsupp.single (e x) 1 := Finsupp.domLCongr_single e x 1
    show E (C.d (Finsupp.single x 1)) y = D (E (Finsupp.single x 1)) y
    rw [h1, h2, hd, hF.differential_eq, Equiv.apply_symm_apply]
    show _ = IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk a b w J _ _
    rw [KnotFilteredSanity.hatDifferential_eq_hatFloerDifferential _ _ _ _ _ fun _ _ φ =>
        index_and_multiplicity_unique hF.diagram φ]
    exact LinkComplexSanity.constantCoeff_minusDifferential_single SymmetricProductSpace.mk a b
      (fun _ : Fin 1 => w) J hfin _ _
  have hrange : ∀ v, E v ∈ LinearMap.range D ↔ v ∈ LinearMap.range C.d := fun v => by
    refine ⟨fun ⟨u, hu⟩ => ⟨E.symm u, E.injective ?_⟩, fun ⟨u, hu⟩ => ⟨E u, ?_⟩⟩
    · rw [hED, E.apply_symm_apply, hu]
    · rw [← hED, hu]
  have hsph : IsKnotFilteredComplex.IsSphereHomology D M := hF.hat_homology
  obtain ⟨c, hcM, hc0, hcr, hall⟩ := hsph
  refine ⟨E.symm c, ?_, E.injective (by rw [hED, E.apply_symm_apply, map_zero]; exact hc0),
    fun hc => hcr (by rw [← E.apply_symm_apply c]; exact (hrange _).2 hc), fun c' hc' => ?_⟩
  · rw [FilteredComplex.grading, Finsupp.mem_supported]
    intro x hx
    have hx' : e x ∈ c.support := by
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
      rw [Finsupp.mem_support_iff]
      simpa [E, Finsupp.domLCongr_apply, Finsupp.domCongr_apply] using hx
    exact (hM x).trans ((Finsupp.mem_supported _ _).1 hcM hx')
  · refine (hall (E c') (by rw [← hED, hc', map_zero])).imp (hrange _).1 fun h1 => ?_
    refine (hrange _).1 ?_
    rwa [map_sub, E.apply_symm_apply]

/-- **Property (the homology is `F₂`).** The cycles of a hat complex have one dimension more than
its boundaries. -/
theorem finrank_ker_eq (h : IsHolomorphicHatComplex a b w z J K C) :
    Module.finrank (ZMod 2) (LinearMap.ker C.d) =
      Module.finrank (ZMod 2) (LinearMap.range C.d) + 1 := by
  obtain ⟨c, -, hc0, hcr, hall⟩ := exists_cycle_grading_zero hfin h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk : LinearMap.ker C.d = LinearMap.range C.d ⊔ Submodule.span (ZMod 2) {c} := by
    refine le_antisymm (fun v hv => ?_) (sup_le ?_ ?_)
    · rcases hall v hv with h1 | h1
      · exact Submodule.mem_sup_left h1
      · exact Submodule.mem_sup.2 ⟨v - c, h1, c, Submodule.mem_span_singleton_self c,
          sub_add_cancel v c⟩
    · rintro _ ⟨u, rfl⟩
      exact LinearMap.congr_fun C.d_comp_d u
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 hc0
  have hinf : LinearMap.range C.d ⊓ Submodule.span (ZMod 2) {c} = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hv.2
    rcases em (r = 0) with rfl | hr0
    · rw [← hr, zero_smul]; exact Submodule.zero_mem _
    · rw [LinkComplexSanity.eq_one_of_ne_zero r hr0, one_smul] at hr
      exact absurd (hr ▸ hv.1) hcr
  have hne : c ≠ 0 := fun h0 => hcr (h0 ▸ Submodule.zero_mem _)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range C.d)
    (Submodule.span (ZMod 2) {c})
  rw [hinf, finrank_bot, ← hk, finrank_span_singleton hne] at h1
  omega

/-- **Property (uniqueness of the gradings).** When any two generators are joined by a class of
disks with an index and multiplicities, two hat complexes of the same data are equivalent, by a
bijection of generators that keeps gradings, levels and differential. -/
theorem equivalent_of_joined
    (hjoin : ∀ x y : ↥(torus a ∩ torus b), ∃ (φ : WhitneyClass (torus a) (torus b)
      (x : SymmetricProductSpace S d) y) (μ nw nz : ℤ),
        HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ∧
        HasClassMultiplicity SymmetricProductSpace.mk a b w φ nw ∧
        HasClassMultiplicity SymmetricProductSpace.mk a b z φ nz)
    (h : IsHolomorphicHatComplex a b w z J K C) (h' : IsHolomorphicHatComplex a b w z J K C') :
    C.Equivalent C' := by
  obtain ⟨c₁, hg₁, hz₁, hr₁, hall⟩ := exists_cycle_grading_zero hfin h
  obtain ⟨c₂, hg₂, hz₂, hr₂, -⟩ := exists_cycle_grading_zero hfin h'
  obtain ⟨M, A, δ, P, F, hF, e, hM, hA, hd⟩ := h
  obtain ⟨M', A', δ', P', F', hF', hC'⟩ := h'
  have hδ : δ = δ' := hF.differential_eq.trans hF'.differential_eq.symm
  subst hδ
  obtain ⟨e', hM', hA', hd'⟩ := id hC'
  have : Finite ↥(torus a ∩ torus b) := Finite.of_equiv _ e
  obtain ⟨x₀⟩ : Nonempty ↥(torus a ∩ torus b) := by
    by_contra hne
    have : IsEmpty C.Generator := ⟨fun x => hne ⟨e x⟩⟩
    exact hr₁ (by rw [show c₁ = 0 from Finsupp.ext fun x => isEmptyElim x]; exact zero_mem _)
  have hMk : ∀ x, M' x = M x + (M' x₀ - M x₀) := fun x => by
    obtain ⟨φ, μ, nw, nz, hμ, hw, hz⟩ := hjoin x x₀
    have h1 := hF.relative.1 x x₀ φ μ nw hμ hw
    have h2 := hF'.relative.1 x x₀ φ μ nw hμ hw
    omega
  have hAk : ∀ x, A' x = A x + (A' x₀ - A x₀) := fun x => by
    obtain ⟨φ, μ, nw, nz, hμ, hw, hz⟩ := hjoin x x₀
    have h1 := hF.relative.2 x x₀ φ nw nz hw hz
    have h2 := hF'.relative.2 x x₀ φ nw nz hw hz
    omega
  -- the cycle of `C'` transported to `C` has grading minus the shift
  let σ : C'.Generator ≃ C.Generator := e'.trans e.symm
  let T : (C'.Generator →₀ ZMod 2) ≃ₗ[ZMod 2] (C.Generator →₀ ZMod 2) := Finsupp.domLCongr σ
  have hT : ∀ v, T (C'.d v) = C.d (T v) := by
    refine LinearMap.congr_fun (f := T.toLinearMap ∘ₗ C'.d) (g := C.d ∘ₗ T.toLinearMap) ?_
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    have h1 : T (C'.d (Finsupp.single x 1)) y = C'.d (Finsupp.single x 1) (σ.symm y) := by
      simp [T, Finsupp.domLCongr_apply, Finsupp.domCongr_apply]
    have h2 : T (Finsupp.single x 1) = Finsupp.single (σ x) 1 := Finsupp.domLCongr_single σ x 1
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe]
    rw [h1, h2, hd, hd']
    simp [σ]
  have hk0 : M' x₀ - M x₀ = 0 := by
    by_contra hk
    have hcyc : C.d (T c₂) = 0 := by rw [← hT, hz₂, map_zero]
    rcases hall _ hcyc with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact hr₂ ⟨T.symm u, T.injective (by rw [hT, T.apply_symm_apply, hu])⟩
    · classical
      refine hr₁ ⟨-u.filter (fun x => C.maslov x = 1), Finsupp.ext fun y => ?_⟩
      rw [map_neg, Finsupp.neg_apply]
      have hsplit : u = u.filter (fun x => C.maslov x = 1) + u.filter (fun x => ¬C.maslov x = 1) :=
        (Finsupp.filter_add_filter_not u _).symm
      have hgr : ∀ (p : ℤ → Prop) [DecidablePred fun x => p (C.maslov x)],
          C.d (u.filter fun x => p (C.maslov x)) ∈
            Finsupp.supported (ZMod 2) (ZMod 2) {y | p (C.maslov y + 1)} := fun p _ => by
        rw [← Finsupp.sum_single (u.filter _), map_finsuppSum]
        refine Submodule.sum_mem _ fun x hx => ?_
        show C.d (Finsupp.single x _) ∈ _
        rw [← mul_one ((u.filter _) x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
        refine Submodule.smul_mem _ _ ((Finsupp.mem_supported _ _).2 fun y hy => ?_)
        rw [Finsupp.support_filter, Finset.mem_filter] at hx
        show p (C.maslov y + 1)
        rw [C.maslov_of_mem_support x y hy, sub_add_cancel]
        exact hx.2
      by_cases hy : C.maslov y = 0
      · have hrest : C.d (u.filter fun x => ¬C.maslov x = 1) y = 0 := by
          by_contra hne
          exact (Finsupp.mem_supported _ _).1 (hgr (fun m => ¬m = 1))
            (Finsupp.mem_support_iff.2 hne) (by omega)
        have h2 : T c₂ y = 0 := by
          by_contra hne
          have hne' : c₂ (σ.symm y) ≠ 0 := by
            simpa [T, Finsupp.domLCongr_apply, Finsupp.domCongr_apply] using hne
          have hg : C'.maslov (σ.symm y) = 0 :=
            (Finsupp.mem_supported _ _).1 hg₂ (Finsupp.mem_support_iff.2 hne')
          rw [hM', hMk] at hg
          rw [hM] at hy
          simp [σ] at hg
          omega
        have h3 := congrArg (fun v : C.Generator →₀ ZMod 2 => v y) hu
        simp only [Finsupp.sub_apply, h2, zero_sub] at h3
        rw [hsplit, map_add, Finsupp.add_apply, hrest, add_zero] at h3
        rw [h3, neg_neg]
      · have h1 : c₁ y = 0 := by
          by_contra hne
          exact hy ((Finsupp.mem_supported _ _).1 hg₁ (Finsupp.mem_support_iff.2 hne))
        have h2 : C.d (u.filter fun x => C.maslov x = 1) y = 0 := by
          by_contra hne
          have h3 := (Finsupp.mem_supported _ _).1 (hgr (fun m => m = 1))
            (Finsupp.mem_support_iff.2 hne)
          exact hy (by have h4 : C.maslov y + 1 = 1 := h3; omega)
        rw [h1, h2, neg_zero]
  have hMM : M' = M := funext fun x => by rw [hMk x, hk0, add_zero]
  subst hMM
  have hAA : A' = A := by
    have heq : IsKnotFilteredComplex.eulerSum M' A' =
        LaurentPolynomial.T (A' x₀ - A x₀) * IsKnotFilteredComplex.eulerSum M' A := by
      have := Fintype.ofFinite ↥(torus a ∩ torus b)
      rw [KnotFilteredSanity.eulerSum_eq_sum, KnotFilteredSanity.eulerSum_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_smul_comm, ← LaurentPolynomial.T_add]
      congr 2
      have := hAk x
      omega
    have hk : A' x₀ - A x₀ = 0 := by
      have h1 := hF'.euler
      rw [heq] at h1
      exact
        (Alexander.NormalizedPolynomialSanity.IsNormalizedAlexanderPolynomial.ne_zero_and_not_neg
          hF.euler).2.2 _ h1
    exact funext fun x => by rw [hAk x, hk, add_zero]
  subst hAA
  exact equivalent_of_isCopy ⟨e, hM, hA, hd⟩ hC'

end Homology

/-! ### Genus zero -/

section GenusZero

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface

variable {J : ℝ → ∀ x : SymmetricProductSpace (OnePoint ℂ) 0,
  TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x}
  {a b : Fin 0 → Set (OnePoint ℂ)} {C : FilteredComplex}

/-- **Example.** The hat complex of the unknot on the Riemann sphere with the basepoints `0`
and `∞`: one generator of grading and level `0`. -/
theorem isHolomorphicHatComplex_sphere_unknot :
    IsHolomorphicHatComplex a b ((0 : ℂ) : OnePoint ℂ) (OnePoint.infty : OnePoint ℂ) J
      Knot.unknot.toSphere (point 0 0) := by
  obtain ⟨hU⟩ := PointModel.nonempty_unique_torus_inter a b
  exact ⟨0, 0, 0, _, _, KnotFilteredSanity.isKnotFilteredComplex_sphere_unknot a b J,
    isCopy_point (M := 0) (A := 0)⟩

/-- **Value.** Every hat complex of the unknot on that diagram is equivalent to this one, and has
one generator, of grading and level `0`. -/
theorem eq_of_isHolomorphicHatComplex_sphere_unknot
    (h : IsHolomorphicHatComplex a b ((0 : ℂ) : OnePoint ℂ) (OnePoint.infty : OnePoint ℂ) J
      Knot.unknot.toSphere C) :
    C.Equivalent (point 0 0) ∧ Nat.card C.Generator = 1 ∧
      ∀ x, C.maslov x = 0 ∧ C.level x = 0 := by
  obtain ⟨M, A, δ, P, F, hF, hC⟩ := h
  obtain ⟨hU⟩ := PointModel.nonempty_unique_torus_inter a b
  obtain ⟨rfl, rfl, rfl⟩ := KnotFilteredSanity.eq_zero_of_isKnotFilteredComplex_zero hF
  refine ⟨equivalent_of_isCopy hC (isCopy_point (M := 0) (A := 0)), ?_⟩
  obtain ⟨e, hM, hA, -⟩ := hC
  exact ⟨by rw [Nat.card_congr e, Nat.card_unique], fun x => ⟨hM x, hA x⟩⟩

/-- Non-example. Without curves there is no hat complex of the trefoil. -/
theorem not_isHolomorphicHatComplex_trefoil {w z : OnePoint ℂ} (h : Int.gcd 2 3 = 1) :
    ¬ IsHolomorphicHatComplex a b w z J (Knot.torusKnot 2 3 h) C :=
  fun ⟨_, _, _, _, _, hF, _⟩ => KnotFilteredSanity.not_isKnotFilteredComplex_zero_trefoil h hF

end GenusZero

/-! ### Genus one -/

section GenusOne

open HeegaardFloer.TorusModel Real

/-- **Example (genus one).** For a generic path the hat complex of the round unknot on its
diagram of genus one exists and is equivalent to one generator of grading and level `0`. -/
theorem holdsForGenericPath_clifford
    (hT : ∃ J₀, IsNearlySymmetric (meridian (Circle.exp π)) (longitude (Circle.exp π))
      CliffordTriple.markedPoint CliffordTriple.nearSet AngleTorus.flatMetric J₀) :
    HoldsForGenericPath hT fun J => ∃ C, IsHolomorphicHatComplex (meridian (Circle.exp π))
      (longitude (Circle.exp π)) (AngleTorus.mk 1 (Circle.exp (-(π / 2))))
      (AngleTorus.mk (Circle.exp (π / 2)) 1) J Knot.cliffordUnknot C ∧
        C.Equivalent (point 0 0) := by
  refine GenericPathSanity.holdsForGenericPath_of_forall fun J hJ => ?_
  obtain ⟨hU⟩ := LinkComplexSanity.generators_angleTorus_unique (x₀ := π) (y₀ := π)
  have : Unique ↥(torus (meridian (Circle.exp π)) ∩ torus (longitude (Circle.exp π))) := hU
  have hidx : ∀ (x y : ↥(torus (meridian (Circle.exp π)) ∩ torus (longitude (Circle.exp π))))
      (φ : WhitneyClass (torus (meridian (Circle.exp π))) (torus (longitude (Circle.exp π)))
        (x : SymmetricProductSpace AngleTorus 1) y),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk (meridian (Circle.exp π))
        (longitude (Circle.exp π)) φ 1 :=
    fun x y φ h1 => one_ne_zero ((isMaslovIndex_iff x.2 y.2 φ 1).1 h1)
  refine ⟨point 0 0, ⟨0, 0, 0, _, _,
    ⟨KnotFilteredSanity.isDiagramOf_clifford, (VanishingDifferential.minusDifferential_eq_zero J hidx _).symm,
      ⟨hJ.1, fun x y φ h1 => absurd h1 (hidx x y φ)⟩,
      fun x y φ h1 => absurd h1 (hidx x y φ),
      ⟨fun x y φ μ n hμ hn => ?_, fun x y φ nw nz hw hz => ?_⟩, ?_, ?_,
      fun _ => rfl, fun _ => rfl⟩, isCopy_point (M := 0) (A := 0)⟩, Equivalent.refl _⟩
  · rw [(isMaslovIndex_iff x.2 y.2 φ μ).1 hμ,
      LinkComplexSanity.eq_zero_of_hasClassMultiplicity_angleTorus
        KnotFloer.offAxes_cliffordBasepoints.1 hn]
    rfl
  · rw [LinkComplexSanity.eq_zero_of_hasClassMultiplicity_angleTorus
        KnotFloer.offAxes_cliffordBasepoints.1 hw,
      LinkComplexSanity.eq_zero_of_hasClassMultiplicity_angleTorus
        KnotFloer.offAxes_cliffordBasepoints.2 hz]
    rfl
  · rw [show IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk
        (meridian (Circle.exp π)) (longitude (Circle.exp π))
        (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) J = 0 from
      VanishingDifferential.linearCombination_diskCount_eq_zero J hidx
        fun _ _ φ => HasClassMultiplicity SymmetricProductSpace.mk _ _ _ φ 0]
    exact (KnotFilteredSanity.isSphereHomology_zero_iff_of_unique 0).2 rfl
  · rw [KnotFilteredSanity.eulerSum_unique]
    simpa using KnotFilteredSanity.isNormalizedAlexanderPolynomial_one_cliffordUnknot

/-- **Example (unconditional).** Some nearly symmetric path of almost complex structures has one
generator of grading and level `0` as hat complex of the round unknot on the diagram of genus
one. -/
theorem exists_isHolomorphicHatComplex_clifford :
    ∃ (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
        TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) (C : FilteredComplex),
      IsHolomorphicHatComplex (meridian (Circle.exp π)) (longitude (Circle.exp π))
        (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) (AngleTorus.mk (Circle.exp (π / 2)) 1) J
        Knot.cliffordUnknot C ∧ C.Equivalent (point 0 0) := by
  obtain ⟨J, -, -, C, hC⟩ := GenericPathSanity.exists_of_holdsForGenericPath_mk (U := ⊤)
    (holdsForGenericPath_clifford ⟨_, CliffordTriple.isNearlySymmetric⟩)
  exact ⟨J, C, hC⟩

/-- **Value (uniqueness of the gradings).** Every hat complex of the round unknot on the diagram
of genus one, for whatever path, is one generator of grading and level `0`; its cycles have one
dimension and no boundary is non-zero. -/
theorem eq_of_isHolomorphicHatComplex_clifford
    {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    {C : FilteredComplex}
    (h : IsHolomorphicHatComplex (meridian (Circle.exp π)) (longitude (Circle.exp π))
      (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) (AngleTorus.mk (Circle.exp (π / 2)) 1) J
      Knot.cliffordUnknot C) :
    C.Equivalent (point 0 0) ∧ (∀ x, C.maslov x = 0 ∧ C.level x = 0) ∧
      Module.finrank (ZMod 2) (LinearMap.ker C.d) = 1 ∧ C.d = 0 := by
  obtain ⟨M, A, δ, P, F, hF, hC⟩ := h
  obtain ⟨hU⟩ := LinkComplexSanity.generators_angleTorus_unique (x₀ := π) (y₀ := π)
  have : Unique ↥(torus (meridian (Circle.exp π)) ∩ torus (longitude (Circle.exp π))) := hU
  have hδ : δ = 0 := hF.differential_eq.trans (LinkComplexSanity.minusDifferential_angleTorus _ J)
  have hM : M default = 0 := by
    have h1 := hF.hat_homology
    rw [show IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk
        (meridian (Circle.exp π)) (longitude (Circle.exp π))
        (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) J = 0 from
      VanishingDifferential.linearCombination_diskCount_eq_zero J
        (fun x y φ h' => one_ne_zero ((isMaslovIndex_iff x.2 y.2 φ 1).1 h'))
        fun _ _ φ => HasClassMultiplicity SymmetricProductSpace.mk _ _ _ φ 0] at h1
    exact (KnotFilteredSanity.isSphereHomology_zero_iff_of_unique M).1 h1
  have hA : A default = 0 := by
    have h1 := hF.euler
    rw [KnotFilteredSanity.eulerSum_unique, hM, Int.negOnePow_zero, Units.val_one, one_smul] at h1
    exact KnotFilteredSanity.T_injective
      ((Alexander.NormalizedPolynomialSanity.eq_of_isNormalizedAlexanderPolynomial h1
      KnotFilteredSanity.isNormalizedAlexanderPolynomial_one_cliffordUnknot).trans LaurentPolynomial.T_zero.symm)
  subst hδ
  refine ⟨?_, ?_⟩
  · have h0 := equivalent_of_isCopy hC (isCopy_point (M := M) (A := A))
    rwa [hM, hA] at h0
  obtain ⟨e, hMe, hAe, hd⟩ := hC
  have hd0 : C.d = 0 := Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => by
    simpa using hd x y)
  refine ⟨fun x => ⟨?_, ?_⟩, ?_, hd0⟩
  · rw [hMe, Unique.eq_default (e x), hM]
  · rw [hAe, Unique.eq_default (e x), hA]
  · have : Unique C.Generator := e.unique
    rw [hd0, LinearMap.ker_zero, finrank_top, Module.finrank_finsupp_self, Fintype.card_unique]

end GenusOne

end GridConcordance.HolomorphicHatComplexTest

/-
The signature of a closed topological manifold is that of its integral intersection form.
-/
import Canon.Lemmas.BordismPresentation.Signature.FormSignature
import Canon.Lemmas.Inertia.ToQuadraticForm
import Canon.Lemmas.LinearAlgebra.TorsionQuotientBilinear
import Canon.Lemmas.SingularCohomology.FreeRank
import Canon.Lemmas.SingularCohomology.IntegralClasses
import Canon.Lemmas.TopManifold.Closed
import Canon.TopManifold.Signature

/-!
# The signature of the integral intersection form

The signature of a closed topological manifold `M` with a fundamental cycle is defined, in dimension
`4k`, by the intersection form on `H^{2k}(M; ℝ)`.  The integral classes modulo torsion have an
intersection form too, and its signature is the same: these classes span the real cohomology, so the
matrix of the integral form in a basis has the inertia of the real form.

## Main results

* `Checks.Signature.manifoldSignature_eq_signature_toMatrix`: the matrix of the integral form, in
  any basis, has the signature of the manifold.
* `Checks.Signature.exists_manifoldSignature_eq`: the form and a basis exist.
-/

open AlgebraicTopology Module
open scoped Manifold

noncomputable section

namespace Checks.Signature

variable {X : Type} [TopologicalSpace X] {m : ℕ}

/-- The real class of a torsion class vanishes. -/
theorem intClassMap_eq_zero_of_mem_torsion {a : singularCohomologyB ℤ X ℤ m}
    (ha : a ∈ Submodule.torsion ℤ (singularCohomologyB ℤ X ℤ m)) : intClassMap X m a = 0 := by
  obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff a).1 ha
  have h : ((r : ℤ) : ℝ) • intClassMap X m a = 0 :=
    ((intClassMap X m).map_smulₛₗ (r : ℤ) a).symm.trans
      ((congrArg (intClassMap X m) hr).trans (map_zero _))
  exact (smul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero r.2))

/-- The real classes of representatives of a basis of the cohomology modulo torsion span the real
cohomology, when the integral classes do. -/
theorem span_range_intClassMap_eq_top {ι : Type*} [Fintype ι]
    (hspan : Submodule.span ℝ (Set.range (intClassMap X m)) = ⊤)
    (b : Basis ι ℤ (singularCohomologyB ℤ X ℤ m ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ X ℤ m)))
    {x : ι → singularCohomologyB ℤ X ℤ m} (hx : ∀ i, Submodule.Quotient.mk (x i) = b i) :
    Submodule.span ℝ (Set.range fun i => intClassMap X m (x i)) = ⊤ := by
  refine eq_top_iff.2 (hspan ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨a, rfl⟩
  have ha : a - ∑ i, b.repr (Submodule.Quotient.mk a) i • x i ∈
      Submodule.torsion ℤ (singularCohomologyB ℤ X ℤ m) := by
    refine (Submodule.Quotient.eq _).1 ?_
    refine (b.sum_repr (Submodule.Quotient.mk a)).symm.trans ?_
    exact (Finset.sum_congr rfl fun i _ => by rw [← hx i]; rfl).trans
      (map_sum (Submodule.mkQ _) _ _).symm
  have h := intClassMap_eq_zero_of_mem_torsion ha
  rw [map_sub, sub_eq_zero, map_sum] at h
  rw [h]
  refine Submodule.sum_mem _ fun i _ => ?_
  have e : intClassMap X m (b.repr (Submodule.Quotient.mk a) i • x i) =
      (b.repr (Submodule.Quotient.mk a) i : ℝ) • intClassMap X m (x i) :=
    (intClassMap X m).map_smulₛₗ _ _
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The real cocycle of an integral cocycle, as a cocycle relative to the empty set. -/
def realCocycle (φ : singularCocyclesB ℤ X ℤ m) : relativeCocycles ℝ X ℝ (∅ : Set X) m :=
  ⟨intCochain φ.1, LinearMap.mem_ker.2 (singularCochainMap_restrict_empty ℝ m _),
    intCochain_mem_singularCocycles φ.2⟩

/-- A coboundary is a coboundary relative to the empty set. -/
theorem mem_relativeCoboundaries_empty {θ : singularCochain X ℝ m}
    (h : θ ∈ singularCoboundariesB ℝ X ℝ m) : θ ∈ relativeCoboundaries ℝ X ℝ (∅ : Set X) m := by
  cases m with
  | zero => exact h
  | succ n =>
    obtain ⟨χ, rfl⟩ := h
    exact Submodule.mem_map.2
      ⟨χ, LinearMap.mem_ker.2 (singularCochainMap_restrict_empty ℝ n χ), rfl⟩

/-- A coboundary vanishes on a cycle. -/
theorem linearCombination_eq_zero_of_mem {N : ℕ} {θ : singularCochain X ℤ N}
    (h : θ ∈ singularCoboundariesB ℤ X ℤ N) {z : singularChain X N}
    (hz : singularChainBoundary X N z = 0) : Finsupp.linearCombination ℤ θ z = 0 := by
  cases N with
  | zero =>
    rw [(Submodule.mem_bot ℤ).1 h]
    simp
  | succ n => exact linearCombination_eq_zero_of_mem_singularCoboundaries h z hz

/-- The matrix of a form on the cohomology modulo torsion given by the cup product, in a basis, has
the signature of the real form given by the cup product. -/
theorem signature_toMatrix_eq {z : singularChain X (m + m)}
    (hz : singularChainBoundary X (m + m) z = 0) (hm : Even m)
    (hspan : Submodule.span ℝ (Set.range (intClassMap X m)) = ⊤)
    {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ X ℤ m ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ X ℤ m))}
    (hQ : ∀ φ ψ : singularCocyclesB ℤ X ℤ m,
      Q (Submodule.Quotient.mk (Submodule.Quotient.mk φ))
          (Submodule.Quotient.mk (Submodule.Quotient.mk ψ)) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) m m φ.1 ψ.1) z)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (singularCohomologyB ℤ X ℤ m ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ X ℤ m)))
    {S : Set X} (hS : S = ∅) {F : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S m)}
    (hF : ∀ φ : relativeCocycles ℝ X ℝ S m, F (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m φ.1 φ.1) z) :
    ((LinearMap.BilinForm.toMatrix b Q).map (Int.cast : ℤ → ℝ)).signature =
      (sigPos F : ℤ) - (sigNeg F : ℤ) := by
  subst hS
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (b i)
  choose φ hφ using fun i => singularCohomologyB.exists_mk_eq (x i)
  set A := (LinearMap.BilinForm.toMatrix b Q).map (Int.cast : ℤ → ℝ) with hA
  have hAij : ∀ i j, A i j =
      Manifold.IntersectionForm.cupPairing ∅ z (realCocycle (φ i)) (realCocycle (φ j)) := by
    intro i j
    rw [hA, Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply, ← hx i, ← hx j, ← hφ i, ← hφ j,
      hQ, Manifold.IntersectionForm.cupPairing_apply]
    show _ = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m
      (intCochain (φ i).1) (intCochain (φ j).1)) z
    rw [cochainCup_intCochain, linearCombination_intCochain]
  have hsymm : A.IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    rw [hA, Matrix.map_apply, Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply,
      LinearMap.BilinForm.toMatrix_apply, ← hx i, ← hx j, ← hφ i, ← hφ j, hQ, hQ]
    have h := cochainCup_sub_mem_singularCoboundaries (LinearMap.mul ℤ ℤ) (φ j).2 (φ i).2
    rw [(hm.mul_right m).neg_one_pow, one_smul] at h
    have h' := linearCombination_eq_zero_of_mem h hz
    rw [linearCombination_sub_fun, sub_eq_zero] at h'
    exact congrArg Int.cast (h'.trans (by rw [LinearMap.flip_mul]))
  let r : (ι → ℝ) →ₗ[ℝ] relativeCohomology ℝ X ℝ (∅ : Set X) m :=
    Submodule.mkQ _ ∘ₗ Fintype.linearCombination ℝ fun i => realCocycle (φ i)
  have hr : Function.Surjective r := by
    intro y
    obtain ⟨θ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    let η : singularCohomologyB ℝ X ℝ m := Submodule.Quotient.mk ⟨θ.1, θ.2.2⟩
    have hη : η ∈ Submodule.span ℝ (Set.range fun i => intClassMap X m (x i)) :=
      span_range_intClassMap_eq_top hspan b hx ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hη
    refine ⟨c, (Submodule.Quotient.eq _).2 (mem_relativeCoboundaries_empty ?_)⟩
    have hc' : (Submodule.Quotient.mk (∑ i, c i • (⟨intCochain (φ i).1,
        intCochain_mem_singularCocycles (φ i).2⟩ : singularCocyclesB ℝ X ℝ m)) :
          singularCohomologyB ℝ X ℝ m) = η := by
      rw [← hc]
      refine (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [← hφ i]
      rfl
    have h := (Submodule.Quotient.eq _).1 hc'
    have h' := Submodule.mem_comap.1 h
    convert h' using 1
    simp [Fintype.linearCombination_apply, realCocycle]
  have hFr : ∀ v, F (r v) = A.toQuadraticForm' v := by
    intro v
    have e : F (r v) = Manifold.IntersectionForm.cupPairing ∅ z
        (∑ i, v i • realCocycle (φ i)) (∑ i, v i • realCocycle (φ i)) := hF _
    rw [e]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, ← hAij]
    simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply, Finset.mul_sum, hsymm.apply]
  obtain ⟨h₁, h₂⟩ := Matrix.posInertia_eq_sigPos_toQuadraticForm A hsymm
  rw [Matrix.signature, h₁, h₂]
  have := Module.Finite.of_surjective r hr
  exact BordismPresentation.SignatureLayer.sigPos_sub_sigNeg_eq_of_surjective hr hFr

section Compact

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [T2Space X] [CompactSpace X]

include I

/-- Integral classes span the real cohomology of a compact manifold in a positive degree. -/
theorem span_range_intClassMap_of_compactSpace (hm : m ≠ 0) :
    Submodule.span ℝ (Set.range (intClassMap X m)) = ⊤ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace I X
  exact span_range_intClassMap (hN.1 _)

/-- The cohomology modulo torsion of a compact manifold in a positive degree has a finite
basis. -/
theorem exists_basis_quotient_torsion (hm : m ≠ 0) :
    ∃ n : ℕ, Nonempty (Basis (Fin n) ℤ (singularCohomologyB ℤ X ℤ m ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ X ℤ m))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace I X
  set κ := singularCohomologyB.kronecker ℤ X ℤ (n + 1)
  have hK : LinearMap.ker κ ≤ Submodule.torsion ℤ _ := fun c hc => by
    obtain ⟨k, hk, hkc⟩ := exists_zsmul_eq_zero_of_kronecker_eq_zero (hN.1 n) hc
    exact (Submodule.mem_torsion_iff c).2 ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩, hkc⟩
  have := hN.1 (n + 1)
  have : Module.Finite ℤ (singularCohomologyB ℤ X ℤ (n + 1) ⧸ LinearMap.ker κ) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange κ).symm
  have : Module.Finite ℤ (singularCohomologyB ℤ X ℤ (n + 1) ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ X ℤ (n + 1))) :=
    Module.Finite.of_surjective (Submodule.factor hK) (Submodule.factor_surjective hK)
  have := Module.free_of_finite_type_torsion_free' (R := ℤ)
    (M := singularCohomologyB ℤ X ℤ (n + 1) ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ X ℤ (n + 1)))
  exact ⟨_, ⟨Module.finBasis ℤ _⟩⟩

end Compact

/-- A closed topological manifold with a fundamental cycle has an intersection form on its middle
cohomology modulo torsion. -/
theorem exists_isIntersectionForm (hX : TopManifold.IsClosedManifold (m + m) X)
    {z : singularChain X (m + m)} (hz : TopManifold.IsFundamentalCycle z) :
    ∃ Q, TopManifold.IsIntersectionForm hX z hz Q := by
  let P : singularCocyclesB ℤ X ℤ m →ₗ[ℤ] singularCocyclesB ℤ X ℤ m →ₗ[ℤ] ℤ :=
    ((cochainCup (S := TopCat.toSSet.obj (TopCat.of X)) (LinearMap.mul ℤ ℤ) m m).compr₂
      (cochainEval ℤ ℤ z)).domRestrict₁₂ _ _
  exact ⟨LinearMap.torsionQuotient₂ (P.liftQ₂ _ _
    (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ => linearCombination_eq_zero_of_mem
      (cochainCup_mem_singularCoboundaries_left (LinearMap.mul ℤ ℤ) hφ ψ.2) hz.1))
    (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ => linearCombination_eq_zero_of_mem
      (cochainCup_mem_singularCoboundaries_right (LinearMap.mul ℤ ℤ) ψ.2 hφ) hz.1))),
    fun φ ψ => rfl⟩

variable {k : ℕ}

/-- **Every basis gives the signature**: the signature of a closed topological manifold of dimension
`4k`, `k ≥ 1`, is that of the matrix of its intersection form on `H^{2k}(M; ℤ)` modulo torsion in
any basis. -/
theorem manifoldSignature_eq_signature_toMatrix (hk : k ≠ 0)
    {hX : TopManifold.IsClosedManifold (2 * k + 2 * k) X} {z : singularChain X (2 * k + 2 * k)}
    {hz : TopManifold.IsFundamentalCycle z}
    {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ X ℤ (2 * k) ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ X ℤ (2 * k)))}
    (hQ : TopManifold.IsIntersectionForm hX z hz Q) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (singularCohomologyB ℤ X ℤ (2 * k) ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ X ℤ (2 * k)))) :
    manifoldSignature hX z hz =
      ((LinearMap.BilinForm.toMatrix b Q).map (Int.cast : ℤ → ℝ)).signature := by
  have := hX.1
  have := hX.2.1
  have := hX.chartedSpace
  exact (signature_toMatrix_eq hz.1 (even_two_mul k)
    (span_range_intClassMap_of_compactSpace (𝓡 (2 * k + 2 * k)) (by omega)) hQ b rfl
    (middleIntersectionForm_mk hz)).symm

/-- **The integral form has the signature of the manifold**: for a closed topological manifold of
dimension `4k`, `k ≥ 1`, oriented by `z`, the intersection form on `H^{2k}(M; ℤ)` modulo torsion
exists, this group has a finite basis, and the matrix of the form has the signature of the
manifold. -/
theorem exists_manifoldSignature_eq (hk : k ≠ 0)
    (hX : TopManifold.IsClosedManifold (2 * k + 2 * k) X) {z : singularChain X (2 * k + 2 * k)}
    (hz : TopManifold.IsFundamentalCycle z) :
    ∃ (Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ X ℤ (2 * k) ⧸
          Submodule.torsion ℤ (singularCohomologyB ℤ X ℤ (2 * k))))
        (n : ℕ) (b : Basis (Fin n) ℤ (singularCohomologyB ℤ X ℤ (2 * k) ⧸
          Submodule.torsion ℤ (singularCohomologyB ℤ X ℤ (2 * k)))),
        TopManifold.IsIntersectionForm hX z hz Q ∧ manifoldSignature hX z hz =
          ((LinearMap.BilinForm.toMatrix b Q).map (Int.cast : ℤ → ℝ)).signature := by
  have := hX.1
  have := hX.2.1
  have := hX.chartedSpace
  obtain ⟨n, ⟨b⟩⟩ := exists_basis_quotient_torsion (X := X) (m := 2 * k) (𝓡 (2 * k + 2 * k))
    (by omega)
  obtain ⟨Q, hQ⟩ := exists_isIntersectionForm hX hz
  exact ⟨Q, n, b, hQ, manifoldSignature_eq_signature_toMatrix hk hQ b⟩

end Checks.Signature

/-
The signature of a compact manifold with boundary is that of its integral intersection form.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.BordismPresentation.Signature.FormSignature
import Canon.Lemmas.Inertia.ToQuadraticForm
import Canon.Lemmas.LinearAlgebra.TorsionQuotientBilinear
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.RelativeCohomology.CapCycle
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.RelativeCohomology.RealClass
import Canon.Lemmas.RelativeCohomology.TorsionKernel
import Canon.Lemmas.SingularCohomology.IntegralClasses

/-!
# The signature of a manifold with boundary and the integral intersection form

The intersection form of a compact oriented manifold `W` of dimension `4k` is the bilinear form
`(a, b) ↦ ⟨a ∪ b, [W, ∂W]⟩` on `H^{2k}(W, ∂W; ℤ)`, and its signature is the number of positive minus
the number of negative eigenvalues of its matrix in a basis of this group modulo torsion.
`Manifold.IsSignature` takes the form on `H^{2k}(W, ∂W; ℝ)`.  The two agree.

## Main definitions

* `Checks.IntegralSignature.IsIntegralSignature`: the signature of the integral form.

## Main results

* `Checks.IntegralSignature.isSignature_iff_integral`: the two signatures agree.
-/

open AlgebraicTopology Module
open scoped Manifold ContDiff

noncomputable section

namespace Checks.IntegralSignature

section Pair

variable {X : Type} [TopologicalSpace X] {S : Set X} {q : ℕ}

/-- The real class of a torsion class vanishes. -/
theorem torsion_le_ker_realClass :
    Submodule.torsion ℤ (relativeCohomology ℤ X ℤ S q) ≤ LinearMap.ker (realClass X S q) := by
  intro a ha
  obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff a).1 ha
  have h : (r : ℤ) • realClass X S q a = 0 :=
    ((realClass X S q).map_smul (r : ℤ) a).symm.trans
      ((congrArg (realClass X S q) hr).trans (map_zero _))
  rw [← Int.cast_smul_eq_zsmul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero r.2))

/-- Integral classes span the real relative cohomology when the relative homology is finitely
generated. -/
theorem span_range_realClass (hfin : Module.Finite ℤ (relativeCycles X S q ⧸
      (relativeTrivialCycles X S q).comap (relativeCycles X S q).subtype)) :
    Submodule.span ℝ (Set.range (realClass X S q)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  set T := (relativeTrivialCycles X S q).comap (relativeCycles X S q).subtype
  let ev : relativeCycles X S q →ₗ[ℤ] ℝ := Finsupp.linearCombination ℤ φ.1 ∘ₗ Submodule.subtype _
  have hev : ∀ z ∈ T, ev z = 0 := fun z hz =>
    relativeCohomology.evalChain_eq_zero_of_mem_trivial (Submodule.Quotient.mk φ) z hz
  obtain ⟨n, r, g, hg⟩ := exists_sum_mul_eq_of_finite (T.liftQ ev hev).toAddMonoidHom
  have hT : ∀ i, ∀ z ∈ T, ((g i).toIntLinearMap ∘ₗ T.mkQ) z = 0 := fun i z hz =>
    (congrArg (g i) ((Submodule.Quotient.mk_eq_zero T).2 hz)).trans (map_zero _)
  choose α hα hαg using fun i => exists_mem_relativeCocycles_eq_int
    ((g i).toIntLinearMap ∘ₗ T.mkQ) (fun z hz => hT i z (Submodule.mem_sup_left hz))
    fun w z hz => hT i z (Submodule.mem_sup_right ⟨w, hz.symm⟩)
  have h : Submodule.Quotient.mk φ =
      ∑ i, r i • realClass X S q (Submodule.Quotient.mk ⟨α i, hα i⟩) := by
    refine (relativeCohomology.existsUnique_evalChain_eq ev hev).unique (fun z => rfl) fun z => ?_
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hg (T.mkQ z)).symm
    rw [map_smul, evalChain_realClass z.2, hαg, smul_eq_mul]
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The integral relative cohomology modulo torsion of a pair with finitely generated homology has
a finite basis. -/
theorem exists_basis_relative {m : ℕ}
    (hfin : ∀ q, Module.Finite ℤ (relativeCycles X S q ⧸
      (relativeTrivialCycles X S q).comap (relativeCycles X S q).subtype)) :
    ∃ n : ℕ, Nonempty (Basis (Fin n) ℤ (relativeCohomology ℤ X ℤ S (m + 1) ⧸
      Submodule.torsion ℤ (relativeCohomology ℤ X ℤ S (m + 1)))) := by
  set T := (relativeTrivialCycles X S (m + 1)).comap (relativeCycles X S (m + 1)).subtype
  have := hfin (m + 1)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := relativeCycles X S (m + 1) ⧸ T)
  let e : relativeCohomology ℤ X ℤ S (m + 1) →ₗ[ℤ] (s → ℤ) := LinearMap.pi fun y =>
    relativeCohomology.evalChain ℤ ℤ y.1.out.1 y.1.out.2
  have he : LinearMap.ker e ≤ Submodule.torsion ℤ (relativeCohomology ℤ X ℤ S (m + 1)) := by
    intro c hc
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    let ev : relativeCycles X S (m + 1) →ₗ[ℤ] ℤ :=
      Finsupp.linearCombination ℤ φ.1 ∘ₗ Submodule.subtype _
    have hev : ∀ z ∈ T, ev z = 0 := fun z hz => Int.cast_injective (α := ℝ) <| by
      rw [Int.cast_zero, ← relativeCohomology.evalChain_eq_zero_of_mem_trivial
        (realClass X S (m + 1) (Submodule.Quotient.mk φ)) z hz, evalChain_realClass z.2]
      rfl
    have h0 : T.liftQ ev hev = 0 := LinearMap.ext_on hs fun y hy => by
      have h := congrFun (LinearMap.mem_ker.1 hc) ⟨y, hy⟩
      have h' : T.mkQ y.out = y := Quotient.out_eq y
      rw [← h', LinearMap.zero_apply]
      exact h
    obtain ⟨k, hk, hkc⟩ := relativeCohomology.exists_zsmul_eq_zero (hfin m)
      (c := Submodule.Quotient.mk φ) fun z hz => LinearMap.congr_fun h0 (T.mkQ ⟨z, hz⟩)
    exact (Submodule.mem_torsion_iff _).2 ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩, hkc⟩
  have : Module.Finite ℤ (relativeCohomology ℤ X ℤ S (m + 1) ⧸ LinearMap.ker e) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange e).symm
  have : Module.Finite ℤ (relativeCohomology ℤ X ℤ S (m + 1) ⧸
      Submodule.torsion ℤ (relativeCohomology ℤ X ℤ S (m + 1))) :=
    Module.Finite.of_surjective (Submodule.factor he) (Submodule.factor_surjective he)
  have := Module.free_of_finite_type_torsion_free' (R := ℤ)
    (M := relativeCohomology ℤ X ℤ S (m + 1) ⧸
      Submodule.torsion ℤ (relativeCohomology ℤ X ℤ S (m + 1)))
  exact ⟨_, ⟨Module.finBasis ℤ _⟩⟩

variable {z : singularChain X (q + q)}

/-- The cup product of real cocycles of integral ones has the value of the integral cup product. -/
theorem cupPairing_realCocycle (α β : relativeCocycles ℤ X ℤ S q) :
    Manifold.IntersectionForm.cupPairing S z (realCocycle X S q α) (realCocycle X S q β) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) q q α.1 β.1) z := by
  rw [Manifold.IntersectionForm.cupPairing_apply]
  show Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) q q
    (intCochain α.1) (intCochain β.1)) z = _
  rw [cochainCup_intCochain, linearCombination_intCochain]

/-- The intersection form on the integral relative cohomology modulo torsion exists. -/
theorem exists_relativeForm
    (hz : singularChainBoundary X (q + q) z ∈ singularChainsIn X S (q + q - 1)) :
    ∃ Q : LinearMap.BilinForm ℤ (relativeCohomology ℤ X ℤ S q ⧸
        Submodule.torsion ℤ (relativeCohomology ℤ X ℤ S q)),
      ∀ α β : relativeCocycles ℤ X ℤ S q,
        Q (Submodule.Quotient.mk (Submodule.Quotient.mk α))
            (Submodule.Quotient.mk (Submodule.Quotient.mk β)) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) q q α.1 β.1) z := by
  let P : relativeCocycles ℤ X ℤ S q →ₗ[ℤ] relativeCocycles ℤ X ℤ S q →ₗ[ℤ] ℤ :=
    ((cochainCup (S := TopCat.toSSet.obj (TopCat.of X)) (LinearMap.mul ℤ ℤ) q q).compr₂
      (cochainEval ℤ ℤ z)).domRestrict₁₂ _ _
  have hP : ∀ α β, (P α β : ℝ) =
      Manifold.IntersectionForm.cupPairing S z (realCocycle X S q α) (realCocycle X S q β) :=
    fun α β => (cupPairing_realCocycle α β).symm
  have hreal : ∀ α : relativeCocycles ℤ X ℤ S q,
      α ∈ (relativeCoboundaries ℤ X ℤ S q).submoduleOf (relativeCocycles ℤ X ℤ S q) →
        realCocycle X S q α ∈ (relativeCoboundaries ℝ X ℝ S q).submoduleOf _ := fun α hα =>
    (Submodule.Quotient.mk_eq_zero _).1 ((congrArg (realClass X S q)
      ((Submodule.Quotient.mk_eq_zero _).2 hα)).trans (map_zero _))
  exact ⟨LinearMap.torsionQuotient₂ (P.liftQ₂ _ _
    (fun α hα => LinearMap.mem_ker.2 (LinearMap.ext fun β => Int.cast_injective (α := ℝ) <| by
      rw [hP, Manifold.IntersectionForm.cupPairing_eq_zero_left hz (hreal α hα)]; simp))
    fun α hα => LinearMap.mem_ker.2 (LinearMap.ext fun β => Int.cast_injective (α := ℝ) <| by
      rw [LinearMap.flip_apply, hP,
        Manifold.IntersectionForm.cupPairing_eq_zero_right hz (hreal α hα)]; simp)),
    fun α β => rfl⟩

/-- The matrix of the integral form in a basis has the signature of the real form. -/
theorem signature_toMatrix_relative
    (hz : singularChainBoundary X (q + q) z ∈ singularChainsIn X S (q + q - 1)) (hq : Even q)
    (hspan : Submodule.span ℝ (Set.range (realClass X S q)) = ⊤)
    {Q : LinearMap.BilinForm ℤ (relativeCohomology ℤ X ℤ S q ⧸
      Submodule.torsion ℤ (relativeCohomology ℤ X ℤ S q))}
    (hQ : ∀ α β : relativeCocycles ℤ X ℤ S q,
      Q (Submodule.Quotient.mk (Submodule.Quotient.mk α))
          (Submodule.Quotient.mk (Submodule.Quotient.mk β)) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) q q α.1 β.1) z)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (relativeCohomology ℤ X ℤ S q ⧸
      Submodule.torsion ℤ (relativeCohomology ℤ X ℤ S q)))
    {F : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S q)}
    (hF : ∀ φ : relativeCocycles ℝ X ℝ S q, F (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) q q φ.1 φ.1) z) :
    ((LinearMap.BilinForm.toMatrix b Q).map (Int.cast : ℤ → ℝ)).signature =
      (sigPos F : ℤ) - (sigNeg F : ℤ) := by
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (b i)
  choose α hα using fun i => Submodule.Quotient.mk_surjective _ (x i)
  set A := (LinearMap.BilinForm.toMatrix b Q).map (Int.cast : ℤ → ℝ) with hA
  have hAij : ∀ i j, A i j = Manifold.IntersectionForm.cupPairing S z
      (realCocycle X S q (α i)) (realCocycle X S q (α j)) := fun i j => by
    rw [hA, Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply, ← hx i, ← hx j, ← hα i, ← hα j,
      hQ, cupPairing_realCocycle]
  have hsymm : A.IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    rw [hAij, hAij, cupPairing_realCocycle, cupPairing_realCocycle]
    have h := linearCombination_eq_zero_of_mem_relativeCoboundaries
      (cochainCup_sub_mem_relativeCoboundaries (LinearMap.mul ℤ ℤ) (α j).2 (α i).2) hz
    rw [(hq.mul_right q).neg_one_pow, one_smul, linearCombination_sub_fun, sub_eq_zero] at h
    exact congrArg Int.cast (h.trans (by rw [LinearMap.flip_mul]))
  -- the real classes of the basis span
  let f := (Submodule.torsion ℤ _).liftQ (realClass X S q) torsion_le_ker_realClass
  have hfx : ∀ i, f (b i) = Submodule.Quotient.mk (realCocycle X S q (α i)) := fun i => by
    rw [← hx i, ← hα i]
    rfl
  let r : (ι → ℝ) →ₗ[ℝ] relativeCohomology ℝ X ℝ S q :=
    Submodule.mkQ _ ∘ₗ Fintype.linearCombination ℝ fun i => realCocycle X S q (α i)
  have hr : Function.Surjective r := by
    refine LinearMap.range_eq_top.1 (eq_top_iff.2 (hspan ▸ Submodule.span_le.2 ?_))
    rintro _ ⟨a, rfl⟩
    refine ⟨fun i => b.repr (Submodule.Quotient.mk a) i, ?_⟩
    have h : realClass X S q a = ∑ i, b.repr (Submodule.Quotient.mk a) i • f (b i) :=
      (congrArg f (b.sum_repr (Submodule.Quotient.mk a))).symm.trans
        (by simp only [map_sum, map_smul])
    refine (map_sum (Submodule.mkQ _) _ _).trans
      ((Finset.sum_congr rfl fun i _ => ?_).trans h.symm)
    rw [hfx, ← Int.cast_smul_eq_zsmul ℝ]
    rfl
  have hFr : ∀ v, F (r v) = A.toQuadraticForm' v := fun v => by
    have e : F (r v) = Manifold.IntersectionForm.cupPairing S z
        (∑ i, v i • realCocycle X S q (α i)) (∑ i, v i • realCocycle X S q (α i)) := hF _
    rw [e]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, ← hAij]
    simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply, Finset.mul_sum, hsymm.apply]
  obtain ⟨h₁, h₂⟩ := Matrix.posInertia_eq_sigPos_toQuadraticForm A hsymm
  rw [Matrix.signature, h₁, h₂]
  have := Module.Finite.of_surjective r hr
  exact BordismPresentation.SignatureLayer.sigPos_sub_sigNeg_eq_of_surjective hr hFr

end Pair

open Manifold

/-- The integer `s` is the signature of the **integral intersection form** of the manifold `W` of
dimension `4k` with boundary: the number of positive minus the number of negative eigenvalues of the
matrix, in a basis `v` of `H^{2k}(W, ∂W; ℤ)` modulo torsion, of the form
`(a, b) ↦ ⟨a ∪ b, [W, ∂W]⟩`. -/
def IsIntegralSignature {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold J 1 W] (k : ℕ) (o : Manifold.Orientation J W) (s : ℤ) : Prop :=
  ∃ (z : singularChain W (2 * k + 2 * k))
    (Q : LinearMap.BilinForm ℤ (relativeCohomology ℤ W ℤ (J.boundary W) (2 * k) ⧸
      Submodule.torsion ℤ (relativeCohomology ℤ W ℤ (J.boundary W) (2 * k))))
    (n : ℕ) (v : Basis (Fin n) ℤ _), IsFundamentalCycle o z ∧
      (∀ α β : relativeCocycles ℤ W ℤ (J.boundary W) (2 * k),
        Q (Submodule.Quotient.mk (Submodule.Quotient.mk α))
            (Submodule.Quotient.mk (Submodule.Quotient.mk β)) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) _ _ α.1 β.1) z) ∧
      s = ((LinearMap.BilinForm.toMatrix v Q).map (Int.cast : ℤ → ℝ)).signature

variable {d : ℕ} [NeZero d] {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace d) W] [IsManifold (𝓡∂ d) ∞ W]
  {o : Manifold.Orientation (𝓡∂ d) W} {k : ℕ} {s : ℤ}

/-- **The signature of a compact manifold with boundary is that of its integral intersection form**,
in the dimensions `4k` with `k ≥ 1`. -/
theorem isSignature_iff_integral : IsSignature (k + 1) o s ↔ IsIntegralSignature (k + 1) o s := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) ((𝓡∂ d).boundary W) :=
    BoundaryChart.boundaryChartedSpace d W
  have : CompactSpace ((𝓡∂ d).boundary W) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ d) (M := W) (n := ∞) (by simp)).isCompact
  obtain ⟨_, hW⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ d) W
  obtain ⟨_, hb⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 (d - 1)) ((𝓡∂ d).boundary W)
  have hfin := finite_relativeCycles_quotient hW hb
  rw [isSignature_iff_exists_sigPos_sub_sigNeg]
  constructor
  · rintro ⟨z, F, hz, hF, rfl⟩
    obtain ⟨Q, hQ⟩ := exists_relativeForm hz.2.1
    obtain ⟨n, ⟨v⟩⟩ := exists_basis_relative (m := 2 * k + 1) hfin
    exact ⟨z, Q, n, v, hz, hQ, (signature_toMatrix_relative hz.2.1 (even_two_mul _)
      (span_range_realClass (hfin _)) hQ v hF).symm⟩
  · rintro ⟨z, Q, n, v, hz, hQ, rfl⟩
    obtain ⟨F, hF⟩ := IntersectionForm.exists_quadraticForm_of_boundary_mem hz.2.1
    exact ⟨z, F, hz, hF, signature_toMatrix_relative hz.2.1 (even_two_mul _)
      (span_range_realClass (hfin _)) hQ v hF⟩

end Checks.IntegralSignature

/-
Tests for the classical observables of a local L∞ algebra.
-/
import Canon.FieldTheory.BV.Observables
import Canon.FieldTheory.BV.ClassicalTheory.Sanity
import Canon.FieldTheory.BV.LocalLInfinity.Sanity
import Canon.Lemmas.FieldTheory.BV.CELeibniz
import Canon.Lemmas.FieldTheory.BV.Convenient.Value
import Canon.Lemmas.FieldTheory.BV.Descent
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SmoothingSlot
import Canon.Lemmas.FieldTheory.BV.ObservableMul
import Canon.Lemmas.FieldTheory.BV.PointTheory
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Algebra
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Antisymmetry
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Jacobi
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Leibniz
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Sanity checks for classical observables

On a point: the differential and the bracket of coordinate functions, for a potential, for a
linear theory and for two scalars, where the Koszul sign shows.  On the line: the evaluation at a
point is an observable on exactly the opens that contain it, its values on sections over them do
not depend on an extension, and its first derivative is not smooth, while that of the smeared
scalar `∫ f φ` is `f`.
-/

namespace BVTheory.ObservablesTests

open scoped Manifold ContDiff Matrix Topology
open MeasureTheory Finset PointModel LInfinityTests

noncomputable section

variable {N : ℕ} {deg : Fin N → ℤ}

/-! ### The product and the unit -/

theorem observableMul_of_smooth {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} (A B : Jet E) {m : ℕ}
    {s : Kernel E m} (hs : IsSmoothKernel s) : observableMul A B m s = jetMul A B m s :=
  if_pos hs

theorem observableMul_of_not_smooth {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} (A B : Jet E) {m : ℕ}
    {s : Kernel E m} (hs : ¬IsSmoothKernel s) : observableMul A B m s = 0 :=
  if_neg hs

/-- The product of two coordinates in its two places. -/
theorem observableMul_coord (a b : Fin N) (s : Kernel (bundle deg) 2) :
    observableMul (coord a) (coord b) 2 s =
      (-1 : ℝ) ^ (deg a * deg b) * s (origin 2) ![a, b] +
        (-1 : ℝ) ^ (deg a * deg b) * reindex (Equiv.swap 0 1) s (origin 2) ![a, b] := by
  rw [observableMul_of_smooth _ _ (isSmoothKernel_point s)]
  simp only [jetMul, Finset.sum_apply]
  rw [Finset.sum_eq_single ⟨(1, 1), by simp⟩]
  · show shuffleProduct (coord a 1) (coord b 1) s = _
    have he : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    simp only [shuffleProduct, FunctionalTests.shuffles_one_one, he]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    have ht : ∀ t : Kernel (bundle deg) 2, tensor (coord a 1) (coord b 1) t =
        (-1 : ℝ) ^ (deg a * deg b) * t (origin 2) ![a, b] := fun t => by
      simp only [tensor, coord_one]
      rw [show Fin.append (origin 1) (origin 1) = origin 2 from Subsingleton.elim _ _,
        show Fin.append (fun _ => a) (fun _ => b) = ![a, b] by funext i; fin_cases i <;> rfl]
      simp [FieldBundle.wordDegree]
    rw [ht, ht]
    simp [reindex, koszulSign, Function.comp_def]
  · intro p _ hp
    rcases Classical.em (p.1.1 = 1) with h1 | h1
    · have h2 : p.1.2 ≠ 1 := fun h2 => hp (Subtype.ext (Prod.ext h1 h2))
      show shuffleProduct (coord a p.1.1) (coord b p.1.2) _ = 0
      rw [coord_eq_zero b h2]
      exact Finset.sum_eq_zero fun _ _ => by
        show coord a p.1.1 (0 : Kernel (bundle deg) p.1.1) = 0
        simp [coord, ofCoeff]
    · show shuffleProduct (coord a p.1.1) (coord b p.1.2) _ = 0
      rw [coord_eq_zero a h1]
      exact Finset.sum_eq_zero fun _ _ => rfl
  · simp

/-- The product of the field with its antifield has both orders with coefficient one; the square
of the field has coefficient two; the antifield squares to zero. -/
theorem observableMul_values :
    observableMul (coord (deg := ![0, 1]) 0) (coord 1) 2
        (fun _ β => if β = ![1, 0] then 1 else 0) = 1 ∧
      observableMul (coord (deg := ![0, 1]) 0) (coord 0) 2 (fun _ _ => 1) = 2 ∧
      observableMul (coord (deg := ![0, 1]) 1) (coord 1) 2 (fun _ _ => 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [observableMul_coord]
     simp [reindex, koszulSign, Fin.prod_univ_two, Equiv.swap_apply_def, Function.comp_def,
       funext_iff, Fin.forall_fin_two]
     try norm_num)

/-- Multiplying the field by the unit gives the field back. -/
theorem observableMul_one_coord (s : Kernel (bundle deg) 1) (a : Fin N) :
    observableMul (observableOne (bundle deg)) (coord a) 1 s = s (origin 1) fun _ => a := by
  refine (observableMul_of_smooth _ _ (isSmoothKernel_point s)).trans ?_
  simp only [jetMul, Finset.sum_apply]
  rw [Finset.sum_eq_single ⟨(0, 1), by simp⟩]
  · show shuffleProduct (observableOne (bundle deg) 0) (coord a 1) (castKernel _ s) = _
    have he : shuffles 0 1 = {1} := by decide
    simp only [shuffleProduct, he, Finset.sum_singleton, tensor, observableOne, coord_one,
      FieldBundle.wordDegree, reindex, koszulSign, castKernel]
    simp
  · intro p _ hp
    have h : p.1.1 + p.1.2 = 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
    have h2 : p.1.2 ≠ 1 := fun h2 =>
      hp (Subtype.ext (Prod.ext (show p.1.1 = 0 by omega) h2))
    have h1 : p.1.1 ≠ 0 := fun h1 => h2 (by omega)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
    show shuffleProduct (observableOne (bundle deg) p.1.1) _ _ = 0
    have : observableOne (bundle deg) p.1.1 = 0 := by rw [hk]; rfl
    rw [this]
    exact Finset.sum_eq_zero fun _ _ => rfl
  · simp

/-- The product is that of a graded commutative algebra with unit, graded by the degree and by the
support. -/
theorem observableMul_laws {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {E : FieldBundle n M} {U : Set M} {p q r : ℤ} {A B C : Jet E}
    (hA : IsClassicalObservable U p A) (hB : IsClassicalObservable U q B)
    (hC : IsClassicalObservable U r C) :
    IsClassicalObservable U (p + q) (observableMul A B) ∧
      observableMul (observableOne E) A = A ∧
      observableMul A B = (p * q).negOnePow • observableMul B A ∧
      observableMul (observableMul A B) C = observableMul A (observableMul B C) :=
  ⟨observableMul_mem hA hB, observableOne_mul hA, observableMul_comm hA hB,
    observableMul_assoc hA hB hC⟩

/-- The bracket has degree one, is graded antisymmetric, satisfies the Jacobi identity and is a
derivation of the product; it vanishes for observables on disjoint sets. -/
theorem poissonBracket_laws {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (T : LInfinityTheory n M) {U V : Set M} {p q r : ℤ}
    {A B C : Jet T.bundle} (hA : IsClassicalObservable U p A)
    (hA2 : HasSmoothFirstDerivative T.density A) (hB : IsClassicalObservable V q B)
    (hB2 : HasSmoothFirstDerivative T.density B) (hC : IsClassicalObservable V r C) :
    IsClassicalObservable (U ∪ V) (p + q + 1) (T.poissonBracket A B) ∧
      T.poissonBracket A B = -(((p + 1) * (q + 1)).negOnePow • T.poissonBracket B A) ∧
      T.poissonBracket A (T.poissonBracket B C) = T.poissonBracket (T.poissonBracket A B) C +
        ((p + 1) * (q + 1)).negOnePow • T.poissonBracket B (T.poissonBracket A C) ∧
      T.poissonBracket A (observableMul B C) = observableMul (T.poissonBracket A B) C +
        ((p + 1) * q).negOnePow • observableMul B (T.poissonBracket A C) ∧
      (Disjoint U V → T.poissonBracket A B = 0) :=
  ⟨LInfinityTheory.poissonBracket_mem hA hA2 hB,
    LInfinityTheory.poissonBracket_comm hA hA2 hB hB2,
    LInfinityTheory.poissonBracket_jacobi hA hA2 hB hB2 hC,
    LInfinityTheory.poissonBracket_observableMul hA hA2 hB hC,
    fun h => LInfinityTheory.poissonBracket_eq_zero_of_disjoint h hA hA2 hB hB2⟩

/-- On each open the observables with smooth first derivative are closed under the product, the
differential and the bracket, and the differential is a derivation of the bracket. -/
theorem smoothObservables_laws {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (T : LInfinityTheory n M) {U : TopologicalSpace.Opens M}
    {p q : ℤ} {A B : Jet T.bundle} (hA : A ∈ T.smoothObservables U p)
    (hB : B ∈ T.smoothObservables U q) :
    observableMul A B ∈ T.smoothObservables U (p + q) ∧
      T.ceDifferential A ∈ T.smoothObservables U (p + 1) ∧
      T.poissonBracket A B ∈ T.smoothObservables U (p + q + 1) ∧
      T.ceDifferential (T.poissonBracket A B) = T.poissonBracket (T.ceDifferential A) B +
        (p + 1).negOnePow • T.poissonBracket A (T.ceDifferential B) :=
  have h := T.smoothObservables_isP0AlgebraOn U
  ⟨h.mul_mem p q A hA B hB, h.d_mem p A hA, h.br_mem p q A hA B hB, h.d_br p q A hA B hB⟩

/-! ### The values -/

/-- The pairing sees only the section over `U`, not the values of the array off `U^k`. -/
theorem observableValue_congr {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : FieldBundle n M} {U : Set M} (O : Jet E)
    {k : ℕ} {s t : Kernel E k}
    (hs : ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ s (Set.univ.pi fun _ => U))
    (ht : ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ t (Set.univ.pi fun _ => U))
    (h : Set.EqOn s t (Set.univ.pi fun _ => U)) :
    observableValue U ⟨k, s, hs⟩ O = observableValue U ⟨k, t, ht⟩ O := by
  by_cases hO : IsOpen U ∧ HasCompactSupportIn (O k) U
  · have hst : s =ᶠ[𝓝ˢ (distSupport (O k))] t := by
      filter_upwards [(isOpen_set_pi Set.finite_univ fun _ _ => hO.1).mem_nhdsSet.2
        hO.2.distSupport_subset] with x hx using h hx
    have e : {r : Kernel E k | IsSmoothKernel r ∧ r =ᶠ[𝓝ˢ (distSupport (O k))] s} =
        {r | IsSmoothKernel r ∧ r =ᶠ[𝓝ˢ (distSupport (O k))] t} :=
      Set.ext fun r => and_congr_right fun _ =>
        ⟨fun hr => hr.trans hst, fun hr => hr.trans hst.symm⟩
    by_cases H : IsDistribution (O k) ∧
        ∃ c, O k '' {r | IsSmoothKernel r ∧ r =ᶠ[𝓝ˢ (distSupport (O k))] t} = {c}
    · obtain ⟨hD, c, hc⟩ := H
      exact (observableValue_eq_of_image_eq hO.1 ⟨k, s, hs⟩ hD hO.2 (e ▸ hc)).trans
        (observableValue_eq_of_image_eq hO.1 ⟨k, t, ht⟩ hD hO.2 hc).symm
    · rw [observableValue, dif_neg, observableValue, dif_neg]
      exacts [fun ⟨_, hD, _, hc⟩ => H ⟨hD, hc⟩, fun ⟨_, hD, _, hc⟩ => H ⟨hD, e ▸ hc⟩]
  · rw [observableValue, dif_neg, observableValue, dif_neg] <;> exact fun h' => hO ⟨h'.1, h'.2.2.1⟩

/-- The extension exists and does not matter: some smooth array on `M^k` agrees with the section
near the support, and at every such array the observable takes the same value. -/
theorem observableValue_representative {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {E : FieldBundle n M} {U : Set M} (hU : IsOpen U) {d : ℤ} {O : Jet E}
    (hO : IsClassicalObservable U d O) (a : SectionOver E U) :
    (∃ t : Kernel E a.degree, IsSmoothKernel t ∧
      ∃ W, IsOpen W ∧ distSupport (O a.degree) ⊆ W ∧ Set.EqOn t a.kernel W) ∧
    ∀ (t : Kernel E a.degree) (W : Set (Fin a.degree → M)), IsSmoothKernel t → IsOpen W →
      distSupport (O a.degree) ⊆ W → Set.EqOn t a.kernel W →
        observableValue U a O = O a.degree t := by
  have hc := (hO.hasCompactSupportIn a.degree).isCompact_distSupport
  have hsub := (hO.hasCompactSupportIn a.degree).distSupport_subset
  refine ⟨exists_isSmoothKernel_eqOn a.contMDiffOn hU hc hsub, fun t W ht hW hKW he => ?_⟩
  exact observableValue_eq hU a (hO.isDistribution _) hc hsub ht fun x hx => by
    filter_upwards [hW.mem_nhds (hKW hx)] with y hy using he hy

/-- The pairing with a section over an open is linear on the observables of the open. -/
theorem observableValue_linear {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {E : FieldBundle n M} {U : Set M} {d : ℤ} (hU : IsOpen U) (a : SectionOver E U) (c : ℝ)
    {O O' : Jet E} (hO : IsClassicalObservable U d O) (hO' : IsClassicalObservable U d O') :
    observableValue U a (O + O') = observableValue U a O + observableValue U a O' ∧
      observableValue U a (c • O) = c * observableValue U a O :=
  ⟨observableValue_add hU a hO hO', observableValue_smul hU a c hO⟩

/-- The pairing is linear in the section. -/
theorem observableValue_section {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {E : FieldBundle n M} {U : Set M} {d : ℤ} (hU : IsOpen U) {O : Jet E}
    (hO : IsClassicalObservable U d O) (a b : ℝ) {k : ℕ} {s t : Kernel E k}
    (hs : ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ s (Set.univ.pi fun _ => U))
    (ht : ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ t (Set.univ.pi fun _ => U))
    (h : ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ (a • s + b • t)
      (Set.univ.pi fun _ => U)) :
    observableValue U ⟨k, a • s + b • t, h⟩ O =
      a * observableValue U ⟨k, s, hs⟩ O + b * observableValue U ⟨k, t, ht⟩ O := by
  have hc := (hO.hasCompactSupportIn k).isCompact_distSupport
  have hsub := (hO.hasCompactSupportIn k).distSupport_subset
  have hD := hO.isDistribution k
  obtain ⟨s', hs', V, hV, hKV, hes⟩ := exists_isSmoothKernel_eqOn hs hU hc hsub
  obtain ⟨t', ht', W, hW, hKW, het⟩ := exists_isSmoothKernel_eqOn ht hU hc hsub
  have has := hs'.const_smul a
  have hbt := ht'.const_smul b
  rw [observableValue_eq hU ⟨k, a • s + b • t, h⟩ hD hc hsub (has.add hbt) fun x hx => by
      filter_upwards [hV.mem_nhds (hKV hx), hW.mem_nhds (hKW hx)] with y hy hy'
      simp [hes hy, het hy'],
    observableValue_eq hU ⟨k, s, hs⟩ hD hc hsub hs' fun x hx =>
      hes.eventuallyEq_of_mem (hV.mem_nhds (hKV hx)),
    observableValue_eq hU ⟨k, t, ht⟩ hD hc hsub ht' fun x hx =>
      het.eventuallyEq_of_mem (hW.mem_nhds (hKW hx)),
    hD.map_add _ _ ((isAdmissible_iff hc).2 has) ((isAdmissible_iff hc).2 hbt),
    hD.map_smul _ _ ((isAdmissible_iff hc).2 hs'), hD.map_smul _ _ ((isAdmissible_iff hc).2 ht')]

/-- Only linear functionals are paired with sections: on the point the coordinate has the value one
at the constant section one, and its square the value zero. -/
theorem observableValue_square :
    observableValue Set.univ ⟨1, fun _ _ => 1, contMDiffOn_const⟩ (coord (deg := ![0]) 0) = 1 ∧
      observableValue Set.univ ⟨1, fun _ _ => 1, contMDiffOn_const⟩
        (fun k s => coord (deg := ![0]) 0 k s ^ 2) = 0 := by
  refine ⟨(observableValue_eq isOpen_univ _ (isDistribution_ofCoeff _) (isCompact_pow _)
    (fun _ _ _ _ => trivial) (isSmoothKernel_point _) fun _ _ => .rfl).trans (coord_one 0 _), ?_⟩
  rw [observableValue, dif_neg]
  intro h
  have h' := h.2.1.map_smul 2 (fun _ _ => 1) ⟨isSmoothKernel_point _, isCompact_pow _⟩
  simp only [coord_one] at h'
  norm_num at h'

/-- The product of observables on two sets is one on any set that contains both. -/
theorem observableMul_mem_union {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {E : FieldBundle n M} {U V W : Set M} (hUW : U ⊆ W) (hVW : V ⊆ W) {p q : ℤ} {A B : Jet E}
    (hA : IsClassicalObservable U p A) (hB : IsClassicalObservable V q B) :
    IsClassicalObservable W (p + q) (observableMul A B) :=
  observableMul_mem
    ⟨hA.isDistribution, hA.isSymmetric, hA.isOfDegree, fun k => (hA.hasCompactSupportIn k).mono hUW⟩
    ⟨hB.isDistribution, hB.isSymmetric, hB.isOfDegree, fun k => (hB.hasCompactSupportIn k).mono hVW⟩

/-! ### Membership -/

/-- The unit is an observable of degree zero on the empty set. -/
theorem observableOne_mem (T : LInfinityTheory 1 (FunctionalTests.Space 1)) :
    observableOne T.bundle ∈ T.observables ⊥ 0 := by
  have hs : ∀ s : Kernel T.bundle 0, IsSmoothKernel s := fun s => by
    rw [show s = fun _ => s Fin.elim0 from funext fun x => congrArg s (Subsingleton.elim _ _)]
    exact contMDiff_const
  have h0 : IsDistribution (observableOne T.bundle 0) ∧
      HasCompactSupportIn (observableOne T.bundle 0) ∅ := by
    refine ⟨⟨fun s t _ _ => rfl, fun c s _ => rfl, fun s h => absurd
      ⟨hs s, (Set.toFinite _).isCompact⟩ h, fun s _ hd => ?_, fun s _ => ?_,
      fun m σ hσ _ => ?_⟩, ∅, subset_rfl, isCompact_empty, fun _ _ i => i.elim0⟩
    · show s Fin.elim0 Fin.elim0 = 0
      by_contra h
      refine Set.disjoint_left.mp hd (subset_tsupport _ (show
        (Fin.elim0 : Fin 0 → FunctionalTests.Space 1) ∈ Function.support s from
          fun h0 => h (congrFun h0 _))) fun W _ hW => ?_
      refine ⟨fun _ _ => 1, ⟨hs _, (Set.toFinite _).isCompact.of_isClosed_subset
        (isClosed_tsupport _) (Set.subset_univ _)⟩, fun x _ => ?_, one_ne_zero⟩
      rwa [Subsingleton.elim x Fin.elim0]
    · show T.bundle.projectKernel s Fin.elim0 Fin.elim0 = s Fin.elim0 Fin.elim0
      simp [FieldBundle.projectKernel]
      exact congrArg _ (Subsingleton.elim _ _)
    · have ht : ContMDiff (𝓡 m) 𝓘(ℝ, (Fin 0 → Fin T.bundle.size) → ℝ) ∞ fun t =>
          σ t (Fin.elim0 : Fin 0 → FunctionalTests.Space 1) :=
        hσ.comp (contMDiff_id.prodMk contMDiff_const)
      exact contDiff_pi.mp (contMDiff_iff_contDiff.mp ht) Fin.elim0
  have hz : ∀ k, (0 : Functional T.bundle k) ∈
      observableTerms T.bundle k (∅ : Set (FunctionalTests.Space 1)) 0 :=
    fun k => zero_mem _
  show IsClassicalObservable _ _ _
  rw [TopologicalSpace.Opens.coe_bot]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro (_ | k)
  · exact h0.1
  · exact (hz _).1
  · intro π s _
    show reindex π s Fin.elim0 Fin.elim0 = s Fin.elim0 Fin.elim0
    simp [reindex, koszulSign]
    exact congrArg₂ s (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · exact (hz _).2.2.1
  · intro s _ h
    exact h Fin.elim0 Fin.elim0 (by simp [FieldBundle.wordDegree])
  · exact (hz _).2.2.2
  · exact h0.2
  · exact (hz _).2.1

/-! ### The differential -/

/-- The differential of a local L∞ algebra keeps the observables over an open, raises their degree
by one, squares to zero and is a derivation of the product. -/
theorem ceDifferential_laws {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [MeasurableSpace M] (T : LInfinityTheory n M) {U : Set M} {p q : ℤ} {A B : Jet T.bundle}
    (hA : IsClassicalObservable U p A) (hB : IsClassicalObservable U q B) :
    IsClassicalObservable U (p + 1) (T.ceDifferential A) ∧
      T.ceDifferential (T.ceDifferential A) = 0 ∧
      T.ceDifferential (observableMul A B) =
        observableMul (T.ceDifferential A) B +
          p.negOnePow • observableMul A (T.ceDifferential B) :=
  ⟨T.ceDifferential_mem hA, T.ceDifferential_ceDifferential hA,
    T.ceDifferential_observableMul hA hB⟩

theorem ceDifferential_of_not_smooth {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M] (T : LInfinityTheory n M)
    (O : Jet T.bundle) {m : ℕ} {s : Kernel T.bundle m} (hs : ¬IsSmoothKernel s) :
    T.ceDifferential O m s = 0 :=
  if_neg hs

theorem shuffles_zero_right (m : ℕ) : shuffles m 0 = {1} := by
  ext π
  simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    have h' : StrictMono π.symm := fun i j hij =>
      h (show (⟨i, i.2⟩ : Fin m) < ⟨j, j.2⟩ from hij)
    have e := Subsingleton.elim (h'.orderIsoOfSurjective _ π.symm.surjective) (OrderIso.refl _)
    refine Equiv.ext fun i => ?_
    have := congrArg (fun f : Fin (m + 0) ≃o Fin (m + 0) => f (π i)) e
    simp at this
    exact this.symm
  · rintro rfl
    exact ⟨fun i j hij => hij, Subsingleton.strictMono _⟩

/-- The differential on a linear observable only sees the brackets that end in its place. -/
theorem ceDifferential_coord (T : (k : ℕ) → MultiOp (bundle deg) k) (a : Fin N) (m : ℕ)
    (w : Kernel (bundle deg) m) :
    ∑ p : antidiagonal m, ∑ π ∈ shuffles p.1.1 p.1.2, coord a (1 + p.1.2) (applyFirst (T p.1.1)
      (reindex π (castKernel (Finset.mem_antidiagonal.mp p.2).symm (parity w)))) =
        T m (parity w) 0 a := by
  rw [Finset.sum_eq_single ⟨(m, 0), by simp⟩]
  · dsimp only
    rw [shuffles_zero_right, Finset.sum_singleton, coord_one]
    simp only [applyFirst]
    refine congrFun (congrFun (congrArg (T m) (funext fun x => funext fun α => ?_)) _) a
    simp [reindex, koszulSign, castKernel]
    refine (congrArg (· * _) (Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
      if_neg fun h : i < j ∧ j < i => lt_asymm h.1 h.2)).trans ((one_mul _).trans ?_)
    exact congrArg₂ (parity w) (funext fun i => Fin.append_left x _ i)
      (funext fun i => Fin.append_left α _ i)
  · intro p _ hp
    refine Finset.sum_eq_zero fun π _ => ?_
    have h : p.1.1 + p.1.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
    have h2 : 1 + p.1.2 ≠ 1 := fun h2 =>
      hp (Subtype.ext (Prod.ext (show p.1.1 = m by omega) (show p.1.2 = 0 by omega)))
    rw [coord_eq_zero a h2]
    rfl
  · simp

/-- The differential of the antifield is the derivative of the potential, that of the field is
zero. -/
theorem ceDifferential_potential (c : ℕ → ℝ) (h0 : c 0 = 0) (h1 : c 1 ≠ 0) (m : ℕ)
    (w : Kernel (bundle ![0, 1]) m) :
    (potentialTheory 0 c h0 h1).ceDifferential (coord (deg := ![0, 1]) 1) m w =
        c m * w (origin m) (fun _ => 0) ∧
      (potentialTheory 0 c h0 h1).ceDifferential (coord (deg := ![0, 1]) 0) m w = 0 := by
  have hs := isSmoothKernel_point w
  constructor <;>
    refine (if_pos hs).trans
      ((ceDifferential_coord (deg := ![0, 1]) (potentialBracket 0 c) _ m w).trans ?_)
  · simp [potentialBracket, parity, FieldBundle.wordDegree]
    exact Or.inl rfl
  · simp [potentialBracket]

/-- It is the differential of the classical theory with the same action. -/
theorem ceDifferential_eq_classical (q : ℝ) (hq : q ≠ 0) :
    (ClassicalTests.phiCubed q).IsObservableDifferential (ClassicalTests.coordJet 1)
      ((potentialTheory 0 (fun k => if k = 1 then q else if k = 2 then 6 else 0) (by simp)
        (by simpa using hq)).ceDifferential (coord (deg := ![0, 1]) 1)) := by
  suffices h : (potentialTheory 0 (fun k => if k = 1 then q else if k = 2 then 6 else 0)
      (by simp) (by simpa using hq)).ceDifferential (coord (deg := ![0, 1]) 1) =
        ClassicalTests.dPsi q from h ▸ (ClassicalTests.isObservableDifferential_psi q).1
  funext m w
  refine ((ceDifferential_potential _ _ _ m w).1).trans ?_
  show _ = ∑ α, _
  rw [Finset.sum_eq_single fun _ => 0]
  · simp
  · intro α _ hα
    exact mul_eq_zero_of_left (if_neg fun h => hα (funext h)) _
  · simp

theorem observableMul_coord_zero (a b : Fin N) (k : ℕ) :
    observableMul (coord (deg := deg) a) (coord b) k 0 = 0 := by
  rw [observableMul_of_smooth _ _ (isSmoothKernel_point _)]
  simp only [jetMul, Finset.sum_apply]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
  simp [tensor, castKernel, reindex, coord, ofCoeff]

/-- The differential of a product of two coordinates for a linear theory. -/
theorem linear_ceDifferential_mul (A : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N)
    (w : Kernel (bundle deg) 2) :
    ∑ p : antidiagonal 2, ∑ π ∈ shuffles p.1.1 p.1.2,
      observableMul (coord (deg := deg) a) (coord b) (1 + p.1.2)
        (applyFirst (linearBracket A p.1.1)
          (reindex π (castKernel (Finset.mem_antidiagonal.mp p.2).symm (parity w)))) =
      ∑ π : Equiv.Perm (Fin 2), observableMul (coord a) (coord b) 2
        (applyFirst (linearBracket A 1) (l := 1) (reindex π (parity w))) := by
  rw [Finset.sum_eq_single ⟨(1, 1), by simp⟩]
  · dsimp only
    rw [FunctionalTests.shuffles_one_one]
    refine Finset.sum_congr rfl fun π _ => ?_
    refine congrArg _ (congrArg _ (congrArg _ ?_))
    funext x α
    simp [castKernel]
  · intro p _ hp
    refine Finset.sum_eq_zero fun π _ => ?_
    have h : p.1.1 + p.1.2 = 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
    have h1 : p.1.1 ≠ 1 := fun h1 =>
      hp (Subtype.ext (Prod.ext h1 (show p.1.2 = 1 by omega)))
    rw [linearBracket_eq_zero A h1]
    exact observableMul_coord_zero a b _
  · simp

/-- The differential passes the first antifield with a sign: `d(ξ₁ ξ₂) = φ₁ ξ₂ - ξ₁ φ₂`. -/
theorem ceDifferential_odd_product :
    twoScalars.ceDifferential
        (observableMul (coord (deg := ![0, 0, 1, 1]) 2) (coord (deg := ![0, 0, 1, 1]) 3)) 2
        (fun _ (β : Fin 2 → Fin 4) => if β = ![0, 3] then 1 else 0) = 1 ∧
      twoScalars.ceDifferential
        (observableMul (coord (deg := ![0, 0, 1, 1]) 2) (coord (deg := ![0, 0, 1, 1]) 3)) 2
        (fun _ (β : Fin 2 → Fin 4) => if β = ![1, 2] then 1 else 0) = -1 := by
  have he : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  constructor <;>
  · refine (if_pos (isSmoothKernel_point (deg := ![0, 0, 1, 1]) _)).trans
      ((linear_ceDifferential_mul (deg := ![0, 0, 1, 1]) _ 2 3 _).trans ?_)
    rw [he, Finset.sum_insert (by decide), Finset.sum_singleton, observableMul_coord,
      observableMul_coord]
    simp [applyFirst, linearBracket, parity, FieldBundle.wordDegree, reindex,
      koszulSign, Fin.prod_univ_two, Equiv.swap_apply_def, Function.comp_def, Fin.append,
      Fin.addCases, funext_iff, Fin.forall_fin_two]

/-- The differential of the field times its antifield is the mass times the square of the field. -/
theorem ceDifferential_product (q : ℝ) :
    (oneScalar q).ceDifferential
      (observableMul (coord (deg := ![0, 1]) 0) (coord (deg := ![0, 1]) 1)) 2 (fun _ _ => 1) =
        2 * q := by
  have he : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  refine (if_pos (isSmoothKernel_point (deg := ![0, 1]) _)).trans
    ((linear_ceDifferential_mul (deg := ![0, 1]) _ 0 1 _).trans ?_)
  rw [he, Finset.sum_insert (by decide), Finset.sum_singleton, observableMul_coord,
    observableMul_coord]
  simp [applyFirst, linearBracket, Fin.sum_univ_two, parity,
    FieldBundle.wordDegree, reindex, koszulSign, Fin.prod_univ_two, Equiv.swap_apply_def,
    Function.comp_def, Fin.append, Fin.addCases]
  ring

/-! ### The bracket -/

theorem poissonBracket_of_not_smooth {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M] (T : LInfinityTheory n M)
    (A B : Jet T.bundle) {m : ℕ} {s : Kernel T.bundle m} (hs : ¬IsSmoothKernel s) :
    T.poissonBracket A B m s = 0 :=
  if_neg hs

section FirstSlot

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ}

/-- The product of a function `f` of the first point, in the component `c`, and an array `w` of the
other points. -/
def firstSlot (f : M → ℝ) (c : Fin E.size) (w : Kernel E k) : Kernel E (1 + k) := fun y α =>
  if α (Fin.castAdd k 0) = c then f (y (Fin.castAdd k 0)) * w (y ∘ Fin.natAdd 1) (α ∘ Fin.natAdd 1)
  else 0

theorem isTestKernel_firstSlot [IsManifold (𝓡 n) ∞ M] [T2Space M] {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) (c : Fin E.size)
    {w : Kernel E k} (hw : IsTestKernel w) : IsTestKernel (firstSlot f c w) := by
  refine ⟨contMDiff_pi_space.2 fun α => ?_, HasCompactSupport.intro (isCompact_univ_pi fun i =>
    hfc.isCompact.union (isCompact_iUnion fun j : Fin k =>
      hw.2.image (continuous_apply j))) fun y hy => ?_⟩
  · by_cases hα : α (Fin.castAdd k 0) = c
    · simp only [firstSlot, if_pos hα]
      exact (hf.comp (contMDiff_pow_apply _)).mul
        ((contMDiff_pi_space.1 hw.1 _).comp (contMDiff_pow_comp _))
    · simp only [firstSlot, if_neg hα]
      exact contMDiff_const
  · funext α
    by_cases h0 : f (y (Fin.castAdd k 0)) = 0
    · simp [firstSlot, h0]
    · by_cases h1 : w (y ∘ Fin.natAdd 1) = 0
      · simp [firstSlot, h1]
      · refine absurd (fun i _ => ?_) hy
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · exact Or.inl (by rw [Subsingleton.elim i 0]; exact subset_tsupport _ h0)
        · exact Or.inr (Set.mem_iUnion.2 ⟨j, _, subset_tsupport _ h1, rfl⟩)

/-- The derivative, integrated against a function, is the functional on the product. -/
theorem integral_mul_firstDerivative [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M]
    {μ : Measure M} {F : Functional E (1 + k)} {δ : M → Fin E.size → Functional E k}
    (h : IsFirstDerivative μ F δ) {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hfc : HasCompactSupport f) (c : Fin E.size) {w : Kernel E k} (hw : IsTestKernel w) :
    ∫ x, f x * δ x c w ∂μ = F (firstSlot f c w) := by
  rw [h.apply_eq _ (isTestKernel_firstSlot hf hfc c hw)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hv : ∀ a, δ x a (sliceFirst x a (firstSlot f c w)) =
      if a = c then f x * δ x c w else 0 := by
    intro a
    have es : sliceFirst x a (firstSlot f c w) = (if a = c then f x else 0) • w := by
      funext z β
      by_cases ha : a = c <;> simp [sliceFirst, firstSlot, ha, Function.comp_def]
    rw [es, (h.isDistribution x a).map_smul _ _ (hw.isAdmissible _)]
    by_cases ha : a = c <;> simp [ha]
  simp [hv]

end FirstSlot

section Uniqueness

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- A continuous function with compact support in a chart is integrated through the coordinate. -/
theorem exists_chart_integral {μ : Measure M} (hμ : IsSmoothPositiveDensity n μ) (x₀ : M) :
    ∃ (e : M → EuclideanSpace ℝ (Fin n)) (T : Set (EuclideanSpace ℝ (Fin n)))
      (e' : EuclideanSpace ℝ (Fin n) → M) (ρ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen T ∧ ContinuousOn e' T ∧ (∀ y ∈ T, 0 < ρ y) ∧ ContinuousOn ρ T ∧ e x₀ ∈ T ∧
        e' (e x₀) = x₀ ∧ ∀ f : M → ℝ, Continuous f → IsCompact (tsupport f) →
          tsupport f ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source →
            Continuous (T.indicator fun y => ρ y * f (e' y)) ∧
              HasCompactSupport (T.indicator fun y => ρ y * f (e' y)) ∧
                ∫ x, f x ∂μ = ∫ y, T.indicator (fun y => ρ y * f (e' y)) y := by
  obtain ⟨ρ, hρ, hpos, hmap⟩ := hμ x₀
  set φ := extChartAt (𝓡 n) x₀ with hφ
  have hT : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hcs : ContinuousOn φ.symm φ.target := continuousOn_extChartAt_symm x₀
  refine ⟨φ, φ.target, φ.symm, ρ, hT, hcs, hpos, hρ.continuousOn, mem_extChartAt_target x₀,
    φ.left_inv (mem_extChartAt_source x₀), fun f hf hfc hfs => ?_⟩
  have hfs' : tsupport f ⊆ φ.source := by rwa [hφ, extChartAt_source]
  have hK : IsCompact (φ '' tsupport f) := hfc.image_of_continuousOn
    ((continuousOn_extChartAt x₀).mono hfs')
  have hKT : φ '' tsupport f ⊆ φ.target := Set.image_subset_iff.2 fun x hx => φ.map_source (hfs' hx)
  have hz : ∀ y ∈ φ.target, y ∉ φ '' tsupport f → f (φ.symm y) = 0 := fun y hy hn =>
    image_eq_zero_of_notMem_tsupport fun h => hn ⟨_, h, φ.right_inv hy⟩
  have hcts : Continuous (φ.target.indicator fun y => ρ y * f (φ.symm y)) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ φ '' tsupport f
    · exact (((hρ.continuousOn.mul (hf.comp_continuousOn hcs)).congr fun z hz =>
        Set.indicator_of_mem hz _).continuousAt (hT.mem_nhds (hKT hy)))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz'
      by_cases hzT : z ∈ φ.target
      · simp [Set.indicator_of_mem hzT, hz z hzT hz']
      · simp [Set.indicator_of_notMem hzT]
  refine ⟨hcts, HasCompactSupport.intro hK fun y hy => ?_, ?_⟩
  · by_cases hyT : y ∈ φ.target
    · simp [Set.indicator_of_mem hyT, hz y hyT hy]
    · simp [Set.indicator_of_notMem hyT]
  · have hmeas : MeasurableSet φ.target := hT.measurableSet
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ.source) fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hfs' h), hmap]
    have hd : AEMeasurable φ.symm ((volume.restrict φ.target).withDensity
        fun y => ENNReal.ofReal (ρ y)) :=
      (hcs.aemeasurable hmeas).mono_ac (withDensity_absolutelyContinuous _ _)
    rw [integral_map hd hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀
        ((hρ.continuousOn.aemeasurable hmeas).ennreal_ofReal) (by simp),
      integral_indicator hmeas]
    refine setIntegral_congr_fun hmeas fun y hy => ?_
    simp [ENNReal.toReal_ofReal (hpos y hy).le]

/-- Two smooth first derivatives of one functional agree at every point on all test kernels, so
the choice among them in the bracket does no harm. -/
theorem isFirstDerivative_unique {E : FieldBundle n M} {μ : Measure M}
    (hμ : IsSmoothPositiveDensity n μ) {k : ℕ} {F : Functional E (1 + k)}
    {δ δ' : M → Fin E.size → Functional E k} (h : IsFirstDerivative μ F δ)
    (h' : IsFirstDerivative μ F δ') (x₀ : M) (c : Fin E.size) {w : Kernel E k}
    (hw : IsTestKernel w) : δ x₀ c w = δ' x₀ c w := by
  suffices key : ∀ (δ δ' : M → Fin E.size → Functional E k), IsFirstDerivative μ F δ →
      IsFirstDerivative μ F δ' → ¬δ' x₀ c w < δ x₀ c w from
    le_antisymm (not_lt.1 (key δ δ' h h')) (not_lt.1 (key δ' δ h' h))
  intro δ δ' h h' hlt
  obtain ⟨e, T, e', ρ, -, -, hpos, -, hxT, hx₀, hint⟩ := exists_chart_integral hμ x₀
  have hg : Continuous fun x => δ x c w := (h.contMDiff_apply c w hw).continuous
  have hg' : Continuous fun x => δ' x c w := (h'.contMDiff_apply c w hw).continuous
  obtain ⟨W, hW, hx₀W, hWsub⟩ : ∃ W, IsOpen W ∧ x₀ ∈ W ∧
      W ⊆ {x | δ' x c w < δ x c w} ∩ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source :=
    ⟨_, (isOpen_lt hg' hg).inter (chartAt _ x₀).open_source, ⟨hlt, mem_chart_source _ x₀⟩,
      subset_rfl⟩
  obtain ⟨f, -, hfW⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x₀).mem_iff.1
    (hW.mem_nhds hx₀W)
  have hval : ∀ (η : M → Fin E.size → Functional E k), IsFirstDerivative μ F η →
      ∫ x, f x * η x c w ∂μ = F (firstSlot f c w) := fun η hη =>
    integral_mul_firstDerivative hη f.contMDiff f.hasCompactSupport c hw
  have hsupp : ∀ (g : M → ℝ), tsupport (fun x => f x * g x) ⊆ tsupport f := fun g =>
    tsupport_mul_subset_left
  have hch : tsupport f ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source := fun x hx =>
    (hWsub (hfW hx)).2
  obtain ⟨hc1, hs1, e1⟩ := hint (fun x => f x * δ x c w) (f.continuous.mul hg)
    (f.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) (hsupp _))
    ((hsupp _).trans hch)
  obtain ⟨hc2, hs2, e2⟩ := hint (fun x => f x * δ' x c w) (f.continuous.mul hg')
    (f.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) (hsupp _))
    ((hsupp _).trans hch)
  have hzero := (e1.symm.trans ((hval δ h).trans (hval δ' h').symm)).trans e2
  have hnn : 0 ≤ fun y => T.indicator (fun y => ρ y * (f (e' y) * δ (e' y) c w)) y -
      T.indicator (fun y => ρ y * (f (e' y) * δ' (e' y) c w)) y := fun y => by
    by_cases hy : y ∈ T
    · simp only [Set.indicator_of_mem hy, Pi.zero_apply]
      by_cases hf0 : f (e' y) = 0
      · simp [hf0]
      · have hlt' := (hWsub (hfW (subset_tsupport _ hf0))).1
        have : 0 ≤ ρ y * (f (e' y) * (δ (e' y) c w - δ' (e' y) c w)) :=
          mul_nonneg (hpos y hy).le (mul_nonneg f.nonneg (sub_nonneg.2 hlt'.le))
        linarith
    · simp [Set.indicator_of_notMem hy]
  have hp := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (hc1.sub hc2) (hs1.sub hs2) hnn
    (x := e x₀) ?_
  · simp only [Pi.sub_apply] at hp
    rw [integral_sub (hc1.integrable_of_hasCompactSupport hs1)
      (hc2.integrable_of_hasCompactSupport hs2), hzero, sub_self] at hp
    exact lt_irrefl 0 hp
  · simp only [Set.indicator_of_mem hxT, hx₀, f.eq_one, one_mul, Pi.sub_apply]
    exact sub_ne_zero.2 fun he => (mul_left_cancel₀ (hpos _ hxT).ne' he ▸ hlt).false

end Uniqueness

/-- `{φ, ξ} = 1` and `{ξ, φ} = -1`. -/
theorem poissonBracket_coordinates (q : ℝ) :
    (oneScalar q).poissonBracket (coord (deg := ![0, 1]) 0) (coord (deg := ![0, 1]) 1) 0
        (fun _ _ => 1) = 1 ∧
      (oneScalar q).poissonBracket (coord (deg := ![0, 1]) 1) (coord (deg := ![0, 1]) 0) 0
        (fun _ _ => 1) = -1 :=
  ⟨(if_pos (isSmoothKernel_point (deg := ![0, 1]) _)).trans
      ClassicalTests.bracketId_coordinates.1,
    (if_pos (isSmoothKernel_point (deg := ![0, 1]) _)).trans
      ClassicalTests.bracketId_coordinates.2⟩

/-- The antifield is an observable of degree `-1` with smooth first derivative on the point, and
on no empty open. -/
theorem mem_smoothObservables_antifield (q : ℝ) :
    coord (deg := ![0, 1]) 1 ∈ (oneScalar q).smoothObservables ⊤ (-1) ∧
      coord (deg := ![0, 1]) 1 ∉ (oneScalar q).observables ⊥ (-1) ∧
      coord (deg := ![0, 1]) 1 ∉ (oneScalar q).observables ⊤ 0 := by
  obtain ⟨h, h', h''⟩ := ClassicalTests.isClassicalObservable_psi
  refine ⟨⟨?_, fun k => ⟨_, ClassicalTests.isFirstDerivative_derivCoeff _⟩⟩, ?_, ?_⟩
  · show IsClassicalObservable _ _ _
    rw [TopologicalSpace.Opens.coe_top]
    exact h
  · show ¬IsClassicalObservable _ _ _
    rw [TopologicalSpace.Opens.coe_bot]
    exact h'
  · show ¬IsClassicalObservable _ _ _
    rw [TopologicalSpace.Opens.coe_top]
    exact h''

/-- An observable with smooth first derivative on an open has its support there: the antifield is
none on the empty open. -/
theorem antifield_notMem_smoothObservables_bot (q : ℝ) :
    coord (deg := ![0, 1]) 1 ∉ (oneScalar q).smoothObservables ⊥ (-1) :=
  fun h => (mem_smoothObservables_antifield q).2.1 h.1

/-! ### The line -/

section Line

open FunctionalTests

/-- A scalar on the line with the quadratic action. -/
def lineTheory : LInfinityTheory 1 (Space 1) :=
  potentialTheory 1 (fun k => if k = 1 then 1 else 0) (by simp) (by simp)

/-- The Taylor sequence of the evaluation of the scalar at `p`. -/
def evalJet (p : Space 1) : Jet (trivialBundle 1 ![0, 1]) :=
  fun k => evalAt (fun _ => p) fun α => if k = 1 ∧ ∀ i, α i = 0 then 1 else 0

theorem evalJet_one (p : Space 1) {s : Kernel (trivialBundle 1 ![0, 1]) 1}
    (hs : IsSmoothKernel s) : evalJet p 1 s = s (fun _ => p) fun _ => 0 := by
  rw [evalJet, evalAt_apply _ _ hs, Finset.sum_eq_single fun _ => 0]
  · simp
  · intro α _ hα
    rw [if_neg fun h => hα (funext h.2), zero_mul]
  · simp

theorem distSupport_evalJet (p : Space 1) : distSupport (evalJet p 1) = {fun _ => p} :=
  distSupport_evalAt _ _ (α := fun _ => 0) (by simp)

/-- The evaluation at `p` is an observable of degree zero on the opens that contain `p` and on no
others. -/
theorem evalJet_mem_observables_iff (p : Space 1) (U : TopologicalSpace.Opens (Space 1)) :
    evalJet p ∈ lineTheory.observables U 0 ↔ p ∈ U := by
  constructor
  · intro h
    obtain ⟨C, hC, -, hsub⟩ := (show IsClassicalObservable _ _ _ from h).hasCompactSupportIn 1
    exact hC (hsub (show (fun _ => p) ∈ distSupport (evalJet p 1) by
      rw [distSupport_evalJet]; rfl) 0 trivial)
  · intro hp
    refine ⟨fun k => isDistribution_evalAt _ _, fun k π s hs => ?_, fun k s hs h => ?_,
      fun k => ⟨{p}, Set.singleton_subset_iff.2 hp, isCompact_singleton,
        (distSupport_evalAt_subset _ _).trans (by rintro x rfl i -; rfl)⟩⟩
    · by_cases hk : k = 1
      · subst hk
        obtain rfl : π = 1 := Subsingleton.elim _ _
        exact congrArg (evalJet p 1) (FunctionalTests.reindex_one s)
      · show evalJet p k _ = evalJet p k _
        simp [evalJet, evalAt, hk]
    · show evalJet p k s = 0
      rw [evalJet, evalAt_apply _ _ hs.1]
      refine Finset.sum_eq_zero fun α _ => ?_
      by_cases hα : k = 1 ∧ ∀ i, α i = 0
      · exact mul_eq_zero_of_right _ (h _ _ (by
          simp [lineTheory, potentialTheory, FieldBundle.wordDegree, hα.2]))
      · rw [if_neg hα, zero_mul]

/-- The evaluation at `p` takes the value at `p` on the fields over an open around `p`, whether
or not they extend. -/
theorem observableValue_evalJet (U : TopologicalSpace.Opens (Space 1)) {p : Space 1} (hp : p ∈ U)
    (s : Kernel (trivialBundle 1 ![0, 1]) 1)
    (hs : ContMDiffOn (powModel 1 1) 𝓘(ℝ, (Fin 1 → Fin 2) → ℝ) ∞ s
      (Set.univ.pi fun _ => (U : Set (Space 1)))) :
    observableValue (U : Set (Space 1)) ⟨1, s, hs⟩ (evalJet p) = s (fun _ => p) fun _ => 0 := by
  have hW : IsOpen (Set.univ.pi fun _ : Fin 1 => (U : Set (Space 1))) :=
    isOpen_set_pi Set.finite_univ fun _ _ => U.isOpen
  obtain ⟨χ, hχ, -, hsub, h1⟩ := exists_pow_bump (n := 1) hW
    (show (fun _ => p) ∈ Set.univ.pi fun _ : Fin 1 => (U : Set (Space 1)) from fun _ _ => hp)
  have hex : ∃ t : Kernel (trivialBundle 1 ![0, 1]) 1, IsSmoothKernel t ∧
      ∃ W, IsOpen W ∧ distSupport (evalJet p 1) ⊆ W ∧ Set.EqOn t s W := by
    refine ⟨χ • s, contMDiff_of_tsupport fun x hx => ?_, interior {x | χ x = 1}, isOpen_interior,
      ?_, fun x hx => ?_⟩
    · have hxW := hsub (tsupport_smul_subset_left χ s hx)
      exact contMDiffAt_pi_space.2 fun α => hχ.contMDiffAt.mul
        (contMDiffAt_pi_space.1 (hs.contMDiffAt (hW.mem_nhds hxW)) α)
    · rw [distSupport_evalJet]
      exact Set.singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 h1)
    · funext α
      have hx1 : x ∈ {x | χ x = 1} := interior_subset hx
      simp [show χ x = 1 from hx1]
  obtain ⟨t, ht, W, hW', hsW, heq⟩ := hex
  have he : observableValue (U : Set (Space 1)) ⟨1, s, hs⟩ (evalJet p) = evalJet p 1 t :=
    observableValue_eq U.isOpen _ (isDistribution_evalAt _ _)
      (by rw [show distSupport (evalJet p 1) = _ from distSupport_evalJet p]
          exact isCompact_singleton)
      (by rw [show distSupport (evalJet p 1) = _ from distSupport_evalJet p]
          exact Set.singleton_subset_iff.2 fun _ _ => hp)
      ht fun x hx => by filter_upwards [hW'.mem_nhds (hsW hx)] with y hy using heq hy
  rw [he, evalJet_one p ht]
  exact congrFun (heq (hsW (by rw [distSupport_evalJet]; rfl))) _

/-- No continuous density stands for the evaluation at the point `0`. -/
theorem exists_integral_bump_ne_one {g : Space 1 → ℝ} (hg : Continuous g) :
    ∃ f : ContDiffBump (0 : Space 1), ∫ x, f x * g x ≠ 1 := by
  by_contra! key
  let f : ℕ → ContDiffBump (0 : Space 1) := fun j =>
    ⟨1 / (j + 2), 1 / (j + 1), by positivity, by
      apply one_div_lt_one_div_of_lt <;> [positivity; linarith]⟩
  have hlim : Filter.Tendsto (fun j => ∫ x, f j x * g x) Filter.atTop
      (𝓝 (∫ _ : Space 1, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      ((Metric.closedBall (0 : Space 1) 1).indicator fun x => ‖g x‖)
      (fun j => ((f j).continuous.mul hg).aestronglyMeasurable) ?_ (fun j => ?_) ?_
    · exact (hg.norm.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
    · refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : Space 1) 1
      · rw [Set.indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (f j).nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) (f j).le_one
      · rw [Set.indicator_of_notMem hx, (f j).zero_of_le_dist]
        · simp
        · simp only [Metric.mem_closedBall, not_le] at hx
          refine le_trans ?_ hx.le
          exact (div_le_one (by positivity)).2 (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (measure_singleton (μ := (volume : Measure (Space 1))) 0)] with x hx
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (dist_pos.2 hx)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with j hj
      rw [(f j).zero_of_le_dist, zero_mul]
      exact le_trans (Nat.one_div_le_one_div hj) hN.le
  simp only [key, integral_zero] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

theorem isTestKernel_const (a : ℝ) :
    IsTestKernel (fun _ _ => a : Kernel (trivialBundle 1 ![0, 1]) 0) :=
  ⟨(isSmoothKernel_iff _).mpr contDiff_const, (Set.toFinite _).isCompact.of_isClosed_subset
    (isClosed_tsupport _) (Set.subset_univ _)⟩

/-- The evaluation at a point of the line has no smooth first derivative. -/
theorem not_hasSmoothFirstDerivative_evalJet :
    ¬HasSmoothFirstDerivative (volume : Measure (Space 1)) (evalJet 0) := by
  intro h
  obtain ⟨δ, hδ⟩ := h 0
  have hone := isTestKernel_const 1
  obtain ⟨f, hf⟩ := exists_integral_bump_ne_one (hδ.contMDiff_apply (0 : Fin 2) _ hone).continuous
  refine hf ((integral_mul_firstDerivative hδ f.contDiff.contMDiff f.hasCompactSupport (0 : Fin 2)
    hone).trans ?_)
  rw [evalJet_one 0 (isTestKernel_firstSlot f.contDiff.contMDiff f.hasCompactSupport _ hone).1]
  simp [firstSlot, f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)]

/-- So it is an observable, but none with smooth first derivative. -/
theorem evalJet_notMem_smoothObservables (U : TopologicalSpace.Opens (Space 1)) :
    evalJet 0 ∉ lineTheory.smoothObservables U 0 :=
  fun h => not_hasSmoothFirstDerivative_evalJet h.2

/-- Not every observable of a theory has smooth first derivative. -/
theorem exists_notMem_smoothObservables :
    ∃ T : LInfinityTheory 1 (Space 1), ∃ O ∈ T.observables ⊤ 0, O ∉ T.smoothObservables ⊤ 0 :=
  ⟨lineTheory, evalJet 0, (evalJet_mem_observables_iff 0 ⊤).2 trivial,
    evalJet_notMem_smoothObservables ⊤⟩

/-- The Taylor sequence of half the square of the scalar at `p`. -/
def evalSquareJet (p : Space 1) : Jet (trivialBundle 1 ![0, 1]) :=
  fun k => evalAt (fun _ => p) fun α => if k = 2 ∧ ∀ i, α i = 0 then 1 else 0

/-- Nor has the square of the scalar at a point, whose linear coefficient is zero: every coefficient
needs a smooth derivative. -/
theorem not_hasSmoothFirstDerivative_evalSquareJet :
    evalSquareJet 0 1 = 0 ∧
      ¬HasSmoothFirstDerivative (volume : Measure (Space 1)) (evalSquareJet 0) := by
  refine ⟨funext fun s => by simp [evalSquareJet, evalAt], fun h => ?_⟩
  obtain ⟨δ, hδ⟩ := h 1
  let b : ContDiffBump (0 : Space 1) := ⟨1, 2, one_pos, one_lt_two⟩
  have hw := isTestKernel_firstSlot (E := trivialBundle 1 ![0, 1]) b.contDiff.contMDiff
    b.hasCompactSupport (0 : Fin 2) (isTestKernel_const 1)
  obtain ⟨f, hf⟩ := exists_integral_bump_ne_one (hδ.contMDiff_apply (0 : Fin 2) _ hw).continuous
  refine hf ((integral_mul_firstDerivative hδ f.contDiff.contMDiff f.hasCompactSupport (0 : Fin 2)
    hw).trans ?_)
  rw [evalSquareJet, evalAt_apply _ _ (isTestKernel_firstSlot f.contDiff.contMDiff
    f.hasCompactSupport _ hw).1, Finset.sum_eq_single fun _ => 0]
  · simp [firstSlot, f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le),
      b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  · intro α _ hα
    rw [if_neg fun h => hα (funext h.2), zero_mul]
  · simp

/-- The Taylor sequence of the smeared scalar `∫ f φ`. -/
def smearedJet (f : Space 1 → ℝ) : Jet (trivialBundle 1 ![0, 1]) :=
  fun k => match k with
    | 1 => integralFunctional volume f (0 : Fin 2)
    | _ => 0

theorem smearedJet_one (f : Space 1 → ℝ) {s : Kernel (trivialBundle 1 ![0, 1]) 1}
    (hs : IsSmoothKernel s) :
    smearedJet f 1 s = ∫ x, f x * s (fun _ => x) (fun _ => (0 : Fin 2)) := by
  show integralFunctional volume f (0 : Fin 2) s = _
  rw [integralFunctional, onSmooth, if_pos hs]
  refine integral_congr_ae (.of_forall fun x => congrArg (f x * ·) ?_)
  simp [trivialBundle, Matrix.one_apply]

/-- The slices of an array in its one place, each read with the weight `a` in the component `0`. -/
theorem sum_evalAt_sliceFirst (a : ℝ) (x : Space 1) (s : Kernel (trivialBundle 1 ![0, 1]) (1 + 0)) :
    ∑ c : Fin 2, evalAt Fin.elim0 (fun _ => if c = 0 then a else 0) (sliceFirst x c s) =
      a * s (fun _ => x) (fun _ => (0 : Fin 2)) := by
  have hv : ∀ c : Fin 2, evalAt Fin.elim0 (fun _ => if c = 0 then a else 0)
      (sliceFirst x c s) = if c = 0 then a * s (fun _ => x) (fun _ => c) else 0 := by
    intro c
    have hsl : IsSmoothKernel (sliceFirst x c s) := (isSmoothKernel_iff _).mpr <| by
      rw [show sliceFirst x c s = fun _ => sliceFirst x c s Fin.elim0 from
        funext fun z => congrArg _ (Subsingleton.elim _ _)]
      exact contDiff_const
    rw [evalAt_apply _ _ hsl]
    refine (Fintype.sum_unique (ι := Fin 0 → Fin 2) (M := ℝ) _).trans ?_
    by_cases hc0 : c = 0
    · rw [if_pos hc0, if_pos hc0]
      refine congrArg (a * ·) (congrArg₂ s (funext fun i => ?_) (funext fun i => ?_)) <;>
        · rw [show i = Fin.castAdd 0 0 from Fin.ext (show i.val = 0 by omega)]
          exact Fin.append_left _ _ _
    · rw [if_neg hc0, if_neg hc0, zero_mul]
  rw [Finset.sum_congr rfl fun c _ => hv c, Finset.sum_ite_eq' Finset.univ (0 : Fin 2)]
  simp

/-- Its first derivative is `δ x = f x`. -/
theorem hasSmoothFirstDerivative_smearedJet (f : Space 1 → ℝ) (hf : ContDiff ℝ ∞ f) :
    HasSmoothFirstDerivative (volume : Measure (Space 1)) (smearedJet f) := by
  intro k
  match k with
  | 0 =>
    refine ⟨fun x (c : Fin 2) => evalAt Fin.elim0 fun _ => if c = 0 then f x else 0,
      fun x c => isDistribution_evalAt _ _, fun (c : Fin 2) w hw => ?_, fun s hs => ?_⟩
    · have he : (fun x => evalAt Fin.elim0 (fun _ => if c = 0 then f x else 0) w) =
          fun x => (if c = 0 then f x else 0) * w Fin.elim0 default := by
        funext x
        rw [evalAt_apply _ _ hw.1]
        exact Finset.sum_eq_single _ (fun α _ h => (h (funext fun i => i.elim0)).elim)
          fun h => (h (Finset.mem_univ _)).elim
      rw [he]
      by_cases hc0 : c = 0
      · simp only [if_pos hc0]
        exact (contMDiff_iff_contDiff.mpr hf).mul contMDiff_const
      · simp only [if_neg hc0, zero_mul]
        exact contMDiff_const
    · refine (smearedJet_one f hs.1).trans (integral_congr_ae (.of_forall fun x => ?_))
      exact (sum_evalAt_sliceFirst (f x) x s).symm
  | j + 1 =>
    refine ⟨fun _ _ => 0, fun _ _ =>
      (zero_mem (observableTerms (trivialBundle 1 ![0, 1]) (j + 1) (∅ : Set (Space 1)) 0)).1,
      fun _ _ _ => contMDiff_const, fun s _ => ?_⟩
    rw [show smearedJet f (1 + (j + 1)) = 0 by rw [show 1 + (j + 1) = j + 2 by omega]; rfl]
    simp

/-- A smeared scalar whose coefficient is a distribution is an observable of degree zero on the
opens that contain the support of the smearing function. -/
theorem isClassicalObservable_smearedJet (f : Space 1 → ℝ) (hfc : HasCompactSupport f)
    (hd : IsDistribution (smearedJet f 1)) (U : TopologicalSpace.Opens (Space 1))
    (hU : tsupport f ⊆ U) : IsClassicalObservable (U : Set (Space 1)) 0 (smearedJet f) := by
  refine ⟨fun k => ?_, fun k π s _ => ?_, fun k s hs h => ?_, fun k => ?_⟩
  · match k with
    | 0 => exact (zero_mem (observableTerms (trivialBundle 1 ![0, 1]) 0 (∅ : Set (Space 1)) 0)).1
    | 1 => exact hd
    | j + 2 =>
      exact (zero_mem (observableTerms (trivialBundle 1 ![0, 1]) (j + 2) (∅ : Set (Space 1)) 0)).1
  · match k with
    | 0 => rfl
    | 1 => exact congrArg (smearedJet f 1) (by
        rw [Subsingleton.elim π 1]; exact FunctionalTests.reindex_one s)
    | j + 2 => rfl
  · match k with
    | 0 => rfl
    | 1 =>
      rw [smearedJet_one f hs.1]
      simp [h (fun _ : Fin 1 => _) (fun _ => (0 : Fin 2))
        (by simp [FieldBundle.wordDegree])]
    | j + 2 => rfl
  · refine ⟨tsupport f, hU, hfc, fun x hx => ?_⟩
    match k with
    | 0 => exact fun i _ => i.elim0
    | 1 =>
      intro i _
      by_contra hxi
      obtain ⟨s, hs, hsW, hne⟩ := hx ((fun y : Fin 1 → Space 1 => y i) ⁻¹' (tsupport f)ᶜ)
        ((isClosed_tsupport f).isOpen_compl.preimage (continuous_apply i)) hxi
      refine hne ?_
      rw [smearedJet_one f hs.1]
      refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
      by_cases hy : f y = 0
      · simp [hy]
      · have : s (fun _ => y) = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
          hsW h' (subset_tsupport f hy)
        exact mul_eq_zero_of_right _ (congrFun this _)
    | j + 2 =>
      obtain ⟨s, -, -, hne⟩ := hx Set.univ isOpen_univ trivial
      exact absurd rfl hne

/-- The smeared scalar is an observable with smooth first derivative, `δ x = f x`, on the opens
that contain the support of `f`. -/
theorem smearedJet_mem_smoothObservables (f : Space 1 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f)
    (U : TopologicalSpace.Opens (Space 1)) (hU : tsupport f ⊆ U) :
    smearedJet f ∈ lineTheory.smoothObservables U 0 := by
  have hμ : IsSmoothPositiveDensity 1 (volume : Measure (Space 1)) :=
    lineTheory.isSmoothPositiveDensity
  exact ⟨isClassicalObservable_smearedJet f hfc (integralFunctional_spec
    (E := trivialBundle 1 ![0, 1]) hμ (contMDiff_iff_contDiff.mpr hf) hfc (0 : Fin 2)).1 U hU,
    hasSmoothFirstDerivative_smearedJet f hf⟩

/-- So on the line an observable with smooth first derivative can be nonzero: smeared with a
bump it is positive on the constant field. -/
theorem exists_smoothObservable_ne_zero :
    ∃ O ∈ lineTheory.smoothObservables ⊤ 0, O 1 (fun _ _ => 1) ≠ 0 := by
  let b : ContDiffBump (0 : Space 1) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨smearedJet b, smearedJet_mem_smoothObservables b b.contDiff b.hasCompactSupport ⊤
    (fun _ _ => trivial), ?_⟩
  show smearedJet b 1 (fun _ _ => 1 : Kernel (trivialBundle 1 ![0, 1]) 1) ≠ 0
  rw [smearedJet_one b ((isSmoothKernel_iff _).mpr contDiff_const)]
  simpa using (b.integral_pos (μ := (volume : Measure (Space 1)))).ne'

/-- The Taylor sequence of the local functional `∫ f φ²`, up to the factor two. -/
def squaredFieldJet (f : Space 1 → ℝ) : Jet (trivialBundle 1 ![0, 1]) :=
  fun k => match k with
    | 2 => fun s => ∫ x, f x * s (fun _ => x) (fun _ => (0 : Fin 2))
    | _ => 0

/-- A local functional of degree two has smooth first derivative: `δ x` is the evaluation at `x`
times `f x`. -/
theorem hasSmoothFirstDerivative_squaredFieldJet (f : Space 1 → ℝ) (hf : ContDiff ℝ ∞ f) :
    HasSmoothFirstDerivative (volume : Measure (Space 1)) (squaredFieldJet f) := by
  intro k
  by_cases hk : k = 1
  · subst hk
    refine ⟨fun x (c : Fin 2) => evalAt (fun _ => x)
        (fun α => if c = 0 ∧ α 0 = 0 then f x else 0),
      fun x c => isDistribution_evalAt _ _, fun (c : Fin 2) w hw => ?_, fun s hs => ?_⟩
    · have he : (fun x => evalAt (fun _ : Fin 1 => x)
          (fun α => if c = 0 ∧ α 0 = 0 then f x else 0) w) =
          fun x => ∑ α : Fin 1 → Fin 2, (if c = 0 ∧ α 0 = 0 then f x else 0) *
            w (fun _ => x) α := by
        funext x
        exact evalAt_apply _ _ hw.1
      rw [he]
      refine contMDiff_iff_contDiff.mpr (ContDiff.sum fun α _ => ?_)
      refine ContDiff.mul ?_ ((contDiff_pi.mp ((isSmoothKernel_iff w).mp hw.1) α).comp
        (contDiff_pi.mpr fun _ => contDiff_id))
      split
      · exact hf
      · exact contDiff_const
    · show (∫ x, f x * s (fun _ => x) (fun _ => (0 : Fin 2))) = _
      refine integral_congr_ae (.of_forall fun x => ?_)
      have hsl : ∀ c : Fin 2, IsSmoothKernel (sliceFirst x c s) := fun c =>
        (isSmoothKernel_iff _).mpr (contDiff_pi.mpr fun β =>
          (contDiff_pi.mp ((isSmoothKernel_iff s).mp hs.1) (Fin.append ![c] β)).comp
            (contDiff_pi.mpr fun i => by
              refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
                simp only [Fin.append_left, Fin.append_right]
              · exact contDiff_const
              · exact contDiff_apply ℝ _ i))
      have hz : ∀ c : Fin 2, evalAt (fun _ : Fin 1 => x)
          (fun α => if c = 0 ∧ α 0 = 0 then f x else 0) (sliceFirst x c s) =
          if c = 0 then f x * s (fun _ => x) (fun _ => (0 : Fin 2)) else 0 := by
        intro c
        rw [evalAt_apply _ _ (hsl c), Finset.sum_eq_single (fun _ => (0 : Fin 2))]
        · by_cases hc : c = 0
          · subst hc
            simp only [and_self, if_true]
            refine congrArg (f x * ·) (congrArg₂ s (funext fun i => ?_) (funext fun i => ?_))
            · fin_cases i <;> rfl
            · fin_cases i <;> rfl
          · simp [hc]
        · intro α _ hα
          rw [if_neg fun h => hα (funext fun i => by rw [Subsingleton.elim i 0]; exact h.2),
            zero_mul]
        · simp
      simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · refine ⟨fun _ _ => 0, fun _ _ =>
      (zero_mem (observableTerms (trivialBundle 1 ![0, 1]) k (∅ : Set (Space 1)) 0)).1,
      fun _ _ _ => contMDiff_const, fun s _ => ?_⟩
    have h0 : squaredFieldJet f (1 + k) = 0 := by
      match k, hk with
      | 0, _ => rfl
      | 1, h => exact absurd rfl h
      | j + 2, _ => rw [show 1 + (j + 2) = j + 3 by omega]; rfl
    rw [h0]
    simp

/-- It is no linear functional: smeared with a bump it is not zero on the constant field. -/
theorem exists_squaredFieldJet_ne_zero :
    ∃ f : Space 1 → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      squaredFieldJet f 2 (fun _ _ => 1) ≠ 0 := by
  let b : ContDiffBump (0 : Space 1) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_⟩
  show (∫ x, b x * (1 : ℝ)) ≠ 0
  simpa using (b.integral_pos (μ := (volume : Measure (Space 1)))).ne'

/-- The inverse of the coordinate, on the line without its origin. -/
def inverseCoordinate : SectionOver (trivialBundle 1 ![0, 1]) ({0}ᶜ : Set (Space 1)) where
  degree := 1
  kernel x _ := (x 0 0)⁻¹
  contMDiffOn := by
    have hc : ContMDiff (powModel 1 1) 𝓘(ℝ, ℝ) ∞ fun y : Fin 1 → Space 1 => y 0 0 :=
      ((EuclideanSpace.proj (0 : Fin 1)).contMDiff).comp (contMDiff_pow_apply 0)
    intro x hx
    refine contMDiffWithinAt_pi_space.2 fun _ => ?_
    have h0 : x 0 0 ≠ 0 := fun h => hx 0 trivial
      (show x 0 = 0 from PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact h)
    exact (((contDiffAt_inv ℝ h0).contMDiffAt).comp x hc.contMDiffAt).contMDiffWithinAt

/-- It is no section over the whole line: a section there is smooth. -/
theorem inverseCoordinate_not_global :
    ¬∃ a : SectionOver (trivialBundle 1 ![0, 1]) (Set.univ : Set (Space 1)),
      ∃ h : a.degree = 1, ∀ y, y 0 0 ≠ 0 → castKernel h a.kernel y = fun _ => (y 0 0)⁻¹ := by
  rintro ⟨⟨k, s, hs⟩, hk, h⟩
  dsimp only at hk
  subst hk
  have hsm : Continuous s := continuousOn_univ.mp (by simpa using hs.continuousOn)
  have hg : Continuous fun t : ℝ => s (fun _ => EuclideanSpace.single 0 t) fun _ => (0 : Fin 2) :=
    (continuous_apply (fun _ => (0 : Fin 2) : Fin 1 → Fin 2)).comp (hsm.comp
      (continuous_pi fun _ => (PiLp.continuous_toLp 2 fun _ : Fin 1 => ℝ).comp
        (continuous_single (A := fun _ : Fin 1 => ℝ) 0)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  obtain ⟨j, hj⟩ := exists_nat_gt (max C 1)
  have hj1 : (1 : ℝ) < j := (le_max_right C 1).trans_lt hj
  have e := hC (1 / j) ⟨by positivity, (div_le_one (by positivity)).2 hj1.le⟩
  have e2 := congrFun (h (fun _ => EuclideanSpace.single 0 (1 / (j : ℝ)))
    (by simpa using (show j ≠ 0 from fun h0 => by subst h0; norm_num at hj1)))
      (fun _ => (0 : Fin 2))
  simp [castKernel] at e2 e
  rw [e2, abs_of_pos (by linarith)] at e
  linarith [le_max_left C (1 : ℝ)]

/-- An observable with a compact support in the punctured line takes its value there. -/
theorem observableValue_inverseCoordinate :
    observableValue _ inverseCoordinate (evalJet (EuclideanSpace.single 0 2)) = 1 / 2 := by
  refine (observableValue_evalJet ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩
    (p := EuclideanSpace.single 0 2) (by simp) _ inverseCoordinate.contMDiffOn).trans ?_
  simp [inverseCoordinate]


/-! ### Smoothness of the derivative is asked -/

/-- A continuous function with compact support smears the scalar to a distribution. -/
theorem isDistribution_smearedJet_of_continuous (f : Space 1 → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) : IsDistribution (smearedJet f 1) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin 1 => tsupport f) :=
    isCompact_univ_pi fun _ => hfc
  have hc : ∀ {s : Kernel (trivialBundle 1 ![0, 1]) 1}, IsSmoothKernel s →
      Continuous fun x => f x * s (fun _ => x) (fun _ => (0 : Fin 2)) := fun hs =>
    hf.mul ((continuous_apply _).comp (hs.continuous.comp (continuous_pi fun _ => continuous_id)))
  have hint : ∀ {s : Kernel (trivialBundle 1 ![0, 1]) 1}, IsSmoothKernel s →
      Integrable fun x => f x * s (fun _ => x) (fun _ => (0 : Fin 2)) := fun hs =>
    (hc hs).integrable_of_hasCompactSupport hfc.mul_right
  refine (isDistribution_of_localised (H := smearedJet f 1) hK (fun s t hs ht => ?_)
    (fun a s hs => ?_) (fun s hs => if_neg hs) (fun φ hφ h1 s hs => ?_) (fun s hs => ?_)
    fun m σ hσ => ?_).1
  · rw [smearedJet_one f hs, smearedJet_one f ht, smearedJet_one f (hs.add ht),
      ← integral_add (hint hs) (hint ht)]
    exact integral_congr_ae (.of_forall fun x => by simp [mul_add])
  · rw [smearedJet_one f hs, smearedJet_one f (hs.const_smul a), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by simp [mul_left_comm])
  · rw [smearedJet_one f hs, smearedJet_one f (hs.mul_fun hφ)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : f x = 0
    · simp [hx]
    · simp [(h1 (fun _ => x) fun _ _ => subset_tsupport _ hx).eq_of_nhds]
  · have : (trivialBundle 1 ![0, 1]).projectKernel s = s := by
      funext x α
      simp [FieldBundle.projectKernel, trivialBundle, Matrix.one_apply]
      rw [Finset.sum_eq_single α (fun β _ hβ => if_neg fun h => hβ (funext fun i => by
        rw [Subsingleton.elim i 0]; exact h.symm)) (fun h => (h (Finset.mem_univ _)).elim)]
      simp
    rw [this]
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [smearedJet_one f (hσ' _)]
    refine JetBoundedForm.contDiff_apply_family
      (H := fun u : Space 1 → ℝ => ∫ x, f x * u x) (N := 0) hfc
      (integral_nonneg (μ := (volume : Measure (Space 1))) fun x => abs_nonneg (f x))
      (fun u v hu hv => ?_)
      (fun a u _ => by simp [mul_left_comm, integral_const_mul]) (fun u hu c hc0 hb => ?_)
      (S := fun q : EuclideanSpace ℝ (Fin m) × Space 1 =>
        σ q.1 (fun _ => q.2) (fun _ => (0 : Fin 2)))
      (contMDiff_iff_contDiff.1 ((contMDiff_pi_space.1 hσ _).comp (contDiff_fst.contMDiff.prodMk
        (contMDiff_pow_iff.2 fun _ => contDiff_snd.contMDiff))))
    · simp only [Pi.add_apply, mul_add]
      exact integral_add ((hf.mul hu.continuous).integrable_of_hasCompactSupport hfc.mul_right)
        ((hf.mul hv.continuous).integrable_of_hasCompactSupport hfc.mul_right)
    · rw [← Real.norm_eq_abs, ← integral_mul_const]
      refine norm_integral_le_of_norm_le
        ((hf.abs.integrable_of_hasCompactSupport hfc.abs).mul_const c) (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : f x = 0
      · simp [hx]
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa using hb 0 le_rfl x (subset_tsupport _ hx)

/-- The tent `1 - |x|`, cut off at zero: continuous, and not differentiable at the origin. -/
def tent (x : Space 1) : ℝ :=
  max (1 - |x 0|) 0

theorem continuous_tent : Continuous tent :=
  (continuous_const.sub (PiLp.continuous_apply 2 _ 0).abs).max continuous_const

theorem hasCompactSupport_tent : HasCompactSupport tent :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space 1) 1) fun x hx => by
    have h : ‖x‖ = |x 0| := by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    rw [Metric.mem_closedBall, dist_zero_right, not_le, h] at hx
    exact max_eq_right (by linarith)

theorem not_contDiff_tent : ¬ContDiff ℝ ∞ tent := by
  intro h
  let ι : ℝ →L[ℝ] Space 1 :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)
  have hd : DifferentiableAt ℝ (fun t : ℝ => tent (ι t)) 0 :=
    ((h.comp ι.contDiff).differentiable (by simp)) 0
  refine not_differentiableAt_abs_zero ((hd.const_sub 1).congr_of_eventuallyEq ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  simp [tent, ι, max_eq_left (show (0 : ℝ) ≤ 1 - |t| by linarith)]

open scoped Classical in
/-- The Taylor sequence of the scalar smeared with the tent. -/
def tentJet : Jet (trivialBundle 1 ![0, 1]) :=
  fun k s => if IsSmoothKernel s ∧ k = 1 then ∫ x, tent x * s (fun _ => x) (fun _ => (0 : Fin 2))
    else 0

theorem tentJet_eq : tentJet = smearedJet tent := by
  funext k s
  match k with
  | 0 => exact (if_neg fun h => by simp at h).trans rfl
  | 1 =>
    by_cases hs : IsSmoothKernel s
    · exact (if_pos ⟨hs, rfl⟩).trans (smearedJet_one tent hs).symm
    · exact (if_neg fun h => hs h.1).trans (if_neg hs).symm
  | j + 2 => exact (if_neg fun h => by simp at h).trans rfl

/-- The scalar smeared with the tent is an observable on the whole line. -/
theorem tentJet_mem_observables :
    tentJet ∈ lineTheory.observables ⊤ 0 :=
  tentJet_eq ▸ isClassicalObservable_smearedJet tent hasCompactSupport_tent
    (isDistribution_smearedJet_of_continuous tent continuous_tent hasCompactSupport_tent) ⊤
    fun _ _ => trivial

/-- Its derivative is a continuous density, the tent, in every point. -/
theorem exists_continuous_derivative_tent :
    ∃ δ : Space 1 → Fin 2 → Functional (trivialBundle 1 ![0, 1]) 0,
      (∀ x c, IsDistribution (δ x c)) ∧
        (∀ c w, IsTestKernel w → Continuous fun x => δ x c w) ∧
          ∀ s, IsTestKernel s →
            tentJet (1 + 0) s = ∫ x, ∑ c, δ x c (sliceFirst x c s) := by
  rw [tentJet_eq]
  refine ⟨fun x (c : Fin 2) => evalAt Fin.elim0 fun _ => if c = 0 then tent x else 0,
    fun x c => isDistribution_evalAt _ _, fun c w hw => ?_, fun s hs => ?_⟩
  · simp only [evalAt_apply _ _ hw.1]
    refine continuous_finsetSum _ fun α _ => Continuous.mul ?_ continuous_const
    by_cases hc0 : c = 0
    · simpa [hc0] using continuous_tent
    · simpa [hc0] using continuous_const
  · refine (smearedJet_one tent hs.1).trans (integral_congr_ae (.of_forall fun x => ?_))
    exact (sum_evalAt_sliceFirst (tent x) x s).symm

/-- But no smooth one: the tent smears the scalar to an observable whose first derivative exists
and is continuous, and which is none with smooth first derivative. -/
theorem not_hasSmoothFirstDerivative_tent :
    ¬HasSmoothFirstDerivative (volume : Measure (Space 1)) tentJet := by
  rw [tentJet_eq]
  intro h
  obtain ⟨δ, hδ⟩ := h 0
  have hone := isTestKernel_const 1
  have hg := contMDiff_iff_contDiff.1 (hδ.contMDiff_apply (0 : Fin 2) _ hone)
  refine not_contDiff_tent ?_
  suffices he : (fun x => δ x (0 : Fin 2) fun _ _ => 1) = tent by rwa [← he]
  refine Measure.eq_of_ae_eq (μ := (volume : Measure (Space 1)))
    (ae_eq_of_integral_contDiff_smul_eq hg.continuous.locallyIntegrable
      continuous_tent.locallyIntegrable fun φ hφ hφc => ?_) hg.continuous continuous_tent
  refine (integral_mul_firstDerivative hδ hφ.contMDiff hφc (0 : Fin 2) hone).trans
    ((smearedJet_one tent (isTestKernel_firstSlot hφ.contMDiff hφc _ hone).1).trans
      (integral_congr_ae (.of_forall fun x => by simp [firstSlot, mul_comm])))

/-- So it is no member of the observables with smooth first derivative. -/
theorem tentJet_notMem_smoothObservables (U : TopologicalSpace.Opens (Space 1)) :
    tentJet ∉ lineTheory.smoothObservables U 0 :=
  fun h => not_hasSmoothFirstDerivative_tent h.2

/-! ### The pairing -/

/-- The pairing of the smeared scalar with a smooth field on the whole line is `∫ f φ`. -/
theorem observableValue_smearedJet (f : Space 1 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (U : TopologicalSpace.Opens (Space 1)) (hU : tsupport f ⊆ U)
    {s : Kernel (trivialBundle 1 ![0, 1]) 1} (hs : IsSmoothKernel s) :
    observableValue (U : Set (Space 1)) ⟨1, s, hs.contMDiffOn⟩ (smearedJet f) =
      ∫ x, f x * s (fun _ => x) (fun _ => (0 : Fin 2)) := by
  rw [observableValue_smooth U.isOpen (isClassicalObservable_smearedJet f hfc
    (isDistribution_smearedJet_of_continuous f hf.continuous hfc) U hU) hs, smearedJet_one f hs]

/-- The pairing does not depend on the open set over which it is taken: on a larger one it sees
only the restriction. -/
theorem observableValue_mono {U V : Set (Space 1)} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    {d : ℤ} {O : Jet (trivialBundle 1 ![0, 1])} (hO : IsClassicalObservable U d O)
    (a : SectionOver (trivialBundle 1 ![0, 1]) V) :
    observableValue V a O = observableValue U ⟨a.degree, a.kernel,
      a.contMDiffOn.mono (Set.pi_mono fun _ _ => hUV)⟩ O := by
  have hc := (hO.hasCompactSupportIn a.degree).isCompact_distSupport
  have hsub := (hO.hasCompactSupportIn a.degree).distSupport_subset
  obtain ⟨t, ht, W, hW, hKW, he⟩ := exists_isSmoothKernel_eqOn
    (a.contMDiffOn.mono (Set.pi_mono fun _ _ => hUV)) hU hc hsub
  have hev : ∀ x ∈ distSupport (O a.degree), t =ᶠ[𝓝 x] a.kernel := fun x hx => by
    filter_upwards [hW.mem_nhds (hKW hx)] with y hy using he hy
  rw [observableValue_eq hV a (hO.isDistribution _) hc
      (hsub.trans (Set.pi_mono fun _ _ => hUV)) ht hev,
    observableValue_eq hU _ (hO.isDistribution _) hc hsub ht hev]

/-- The evaluation at a point off `U` pairs to zero with every section over `U`. -/
theorem observableValue_evalJet_of_notMem {U : Set (Space 1)} {p : Space 1} (hp : p ∉ U)
    (a : SectionOver (trivialBundle 1 ![0, 1]) U) : observableValue U a (evalJet p) = 0 := by
  obtain ⟨k, s, hs⟩ := a
  by_cases hk : k = 1
  · subst hk
    refine dif_neg fun h => ?_
    obtain ⟨C, hC, -, hsub⟩ := h.2.2.1
    exact hp (hC (hsub (show (fun _ => p) ∈ distSupport (evalJet p 1) by
      rw [distSupport_evalJet]; rfl) 0 trivial))
  · exact observableValue_of_coeff_eq_zero (funext fun t => by simp [evalJet, evalAt, hk])

theorem isSmoothKernel_scalar {s : Kernel (trivialBundle 1 ![0, 1]) 1} (hs : IsSmoothKernel s) :
    ContDiff ℝ ∞ fun x : Space 1 => s (fun _ => x) fun _ => 0 :=
  (contDiff_pi.1 ((isSmoothKernel_iff s).1 hs) _).comp (contDiff_pi.2 fun _ => contDiff_id)

open scoped Classical in
/-- The Taylor sequence of the derivative of the scalar at `p`. -/
def derivJet (p : Space 1) : Jet (trivialBundle 1 ![0, 1])
  | 1 => fun s => if IsSmoothKernel s then
      fderiv ℝ (fun x => s (fun _ => x) fun _ => 0) p (EuclideanSpace.single 0 1) else 0
  | _ => 0

theorem derivJet_one (p : Space 1) {s : Kernel (trivialBundle 1 ![0, 1]) 1}
    (hs : IsSmoothKernel s) : derivJet p 1 s =
      fderiv ℝ (fun x => s (fun _ => x) fun _ => 0) p (EuclideanSpace.single 0 1) :=
  if_pos hs

/-- It is a distribution with support at `p`. -/
theorem isDistribution_derivJet (p : Space 1) :
    IsDistribution (derivJet p 1) ∧ distSupport (derivJet p 1) ⊆ {fun _ => p} := by
  have hd {s : Kernel (trivialBundle 1 ![0, 1]) 1} (hs : IsSmoothKernel s) :
      DifferentiableAt ℝ (fun x : Space 1 => s (fun _ => x) fun _ => 0) p :=
    ((isSmoothKernel_scalar hs).differentiable (by simp)) p
  refine isDistribution_of_localised isCompact_singleton (fun s t hs ht => ?_) (fun c s hs => ?_)
    (fun s hs => if_neg hs) (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · rw [derivJet_one p hs, derivJet_one p ht, derivJet_one p (hs.add ht)]
    exact DFunLike.congr_fun (fderiv_add (hd hs) (hd ht)) _
  · rw [derivJet_one p hs, derivJet_one p (hs.const_smul c)]
    exact DFunLike.congr_fun (fderiv_const_smul (hd hs) c) _
  · rw [derivJet_one p hs, derivJet_one p (hs.mul_fun hφ)]
    refine DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq ?_) _
    have hc : Filter.Tendsto (fun (x : Space 1) (_ : Fin 1) => x) (𝓝 p) (𝓝 fun _ => p) :=
      (continuous_pi fun _ => continuous_id).tendsto p
    filter_upwards [hc.eventually (h1 _ rfl)] with x hx
    simp [hx]
  · congr 1
    funext x α
    simp [FieldBundle.projectKernel, trivialBundle, Matrix.one_apply]
    rw [Finset.sum_eq_single α (fun β _ hβ => if_neg fun h => hβ (funext fun i => by
      rw [Subsingleton.elim i 0]; exact h.symm)) (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [derivJet_one p (hσ' _)]
    have hS : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin m) × Space 1 =>
        σ q.1 (fun _ => q.2) fun _ => 0 :=
      contMDiff_iff_contDiff.1 ((contMDiff_pi_space.1 hσ _).comp (contDiff_fst.contMDiff.prodMk
        (contMDiff_pow_iff.2 fun _ => contDiff_snd.contMDiff)))
    exact (ContDiff.fderiv (f := fun t (x : Space 1) => σ t (fun _ => x) fun _ => 0) hS
      contDiff_const (by simp)).clm_apply contDiff_const

/-- The derivative at `p` takes the derivative there of a field over an open around `p`, whether
or not it extends. -/
theorem observableValue_derivJet (U : TopologicalSpace.Opens (Space 1)) {p : Space 1} (hp : p ∈ U)
    (s : Kernel (trivialBundle 1 ![0, 1]) 1)
    (hs : ContMDiffOn (powModel 1 1) 𝓘(ℝ, (Fin 1 → Fin 2) → ℝ) ∞ s
      (Set.univ.pi fun _ => (U : Set (Space 1)))) :
    observableValue (U : Set (Space 1)) ⟨1, s, hs⟩ (derivJet p) =
      fderiv ℝ (fun x => s (fun _ => x) fun _ => 0) p (EuclideanSpace.single 0 1) := by
  obtain ⟨hD, hsub⟩ := isDistribution_derivJet p
  have hpU : {fun _ => p} ⊆ Set.univ.pi fun _ : Fin 1 => (U : Set (Space 1)) :=
    Set.singleton_subset_iff.2 fun _ _ => hp
  obtain ⟨t, ht, W, hW, hpW, he⟩ := exists_isSmoothKernel_eqOn
    (E := trivialBundle 1 ![0, 1]) hs U.isOpen isCompact_singleton hpU
  have hev : t =ᶠ[𝓝 fun _ => p] s := by filter_upwards [hW.mem_nhds (hpW rfl)] with y hy using he hy
  rw [observableValue_eq U.isOpen ⟨1, s, hs⟩ hD
    (isCompact_singleton.of_isClosed_subset (isClosed_distSupport _) hsub) (hsub.trans hpU) ht
    fun x hx => by rwa [show x = fun _ => p from hsub hx], derivJet_one p ht]
  have hc : Filter.Tendsto (fun (x : Space 1) (_ : Fin 1) => x) (𝓝 p) (𝓝 fun _ => p) :=
    (continuous_pi fun _ => continuous_id).tendsto p
  exact DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq
    ((hc.eventually hev).mono fun x hx => congrFun hx _)) _

/-- The derivative of `1 / x` at `2` is `-1 / 4`: the values near the point matter, not only those
at the point. -/
theorem observableValue_derivJet_inverseCoordinate :
    observableValue _ inverseCoordinate (derivJet (EuclideanSpace.single 0 2)) = -1 / 4 := by
  refine (observableValue_derivJet ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩
    (p := EuclideanSpace.single 0 2) (by simp) _ inverseCoordinate.contMDiffOn).trans ?_
  have h := (hasDerivAt_inv (two_ne_zero (α := ℝ))).comp_hasFDerivAt_of_eq
    (EuclideanSpace.single (0 : Fin 1) (2 : ℝ))
    (EuclideanSpace.proj (0 : Fin 1) : Space 1 →L[ℝ] ℝ).hasFDerivAt (by simp)
  refine (DFunLike.congr_fun h.fderiv _).trans ?_
  simp
  norm_num

end Line

end

end BVTheory.ObservablesTests

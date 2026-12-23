/-
The first derivative of a bracket of observables with smooth first derivatives.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Determined
import Canon.Lemmas.FieldTheory.BV.Insertion.FirstPlace
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Antisymmetry

/-!
# The first derivative of a bracket

In the bracket of `A` with `B` the point of differentiation is either an argument of `B` beside
the Hamiltonian field, or, by antisymmetry, one of `A` in the bracket of `B` with `A`.  So the
bracket has as smooth first derivative the bracket of `A` with the derivative of `B` and, with
the sign of exchanging, that of `B` with the derivative of `A`.

## Main definitions

* `BVTheory.derivativeJet`: the first derivatives of the coefficients at a point and an index.
* `BVTheory.behindSum`: the terms of a coderivation with the first place beside the insertion.

## Main results

* `BVTheory.LInfinityTheory.isFirstDerivative_poissonBracket`: the derivative.
* `BVTheory.LInfinityTheory.hasSmoothFirstDerivative_poissonBracket`: the closure.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {m : ℕ}

/-- The first derivatives of all coefficients at a point and an index. -/
def derivativeJet [MeasurableSpace M] (μ : Measure M) (O : Jet E) (x : M) (c : Fin E.size) :
    Jet E :=
  fun l => firstDerivative μ (O (1 + l)) x c

/-- The terms of a coderivation on `1 + m` places with the first place beside the insertion. -/
def behindSum (e : ℤ) (P : (k : ℕ) → MultiOp E k) (O : Jet E) (s : Kernel E (1 + m)) : ℝ :=
  ∑ r : antidiagonal m, ∑ τ ∈ shuffles r.1.1 r.1.2,
    O (1 + (1 + r.1.2)) (coderivationArray e (P r.1.1)
      ((one_add_add_eq r.1.1 r.1.2).symm.trans (congrArg (1 + ·) (Finset.mem_antidiagonal.mp r.2)))
      (behindPerm τ) s)

/-- The terms with the first place beside the insertion, among all terms. -/
theorem sum_filter_eq_behindSum (e : ℤ) (P : (k : ℕ) → MultiOp E k) (O : Jet E)
    (s : Kernel E (1 + m)) :
    (∑ r : antidiagonal (1 + m), ∑ π ∈ (shuffles r.1.1 r.1.2).filter (fun π =>
      ¬(π (Fin.cast (Finset.mem_antidiagonal.mp r.2).symm (Fin.castAdd m 0)) : ℕ) < r.1.1),
        O (1 + r.1.2) (coderivationArray e (P r.1.1) (Finset.mem_antidiagonal.mp r.2) π s)) =
      behindSum e P O s := by
  classical
  have hmem : ∀ r : antidiagonal m, (r.1.1, 1 + r.1.2) ∈ antidiagonal (1 + m) := fun r => by
    have := Finset.mem_antidiagonal.mp r.2
    exact Finset.mem_antidiagonal.mpr (by omega)
  refine (Fintype.sum_of_injective (fun r : antidiagonal m =>
    (⟨(r.1.1, 1 + r.1.2), hmem r⟩ : antidiagonal (1 + m))) (fun r r' h => ?_) _ _ (fun r hr => ?_)
    fun r => ?_).symm
  · simp only [Subtype.mk.injEq, Prod.mk.injEq, add_right_inj] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  · obtain ⟨⟨a, b⟩, hab⟩ := r
    have hab' : a + b = 1 + m := Finset.mem_antidiagonal.mp hab
    obtain _ | b := b
    · refine Finset.sum_eq_zero fun π hπ => ?_
      have := (π (Fin.cast hab'.symm (Fin.castAdd m 0))).2
      exact absurd (by omega) (Finset.mem_filter.1 hπ).2
    · exact absurd ⟨⟨(a, b), Finset.mem_antidiagonal.mpr (by omega)⟩,
        Subtype.ext (Prod.ext rfl (Nat.add_comm 1 b))⟩ hr
  · obtain ⟨⟨a, b⟩, hab⟩ := r
    obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hab
    refine Finset.sum_bij (fun τ _ => behindPerm τ) (fun τ hτ => ?_)
      (fun τ _ τ' _ h => behindPerm_injective h) (fun π hπ => ?_) fun τ _ => rfl
    · refine Finset.mem_filter.2 ⟨(mem_shuffles_frontFlip_iff τ).2 hτ, ?_⟩
      simp [behindPerm_apply_zero]
    · obtain ⟨hπ, h0⟩ := Finset.mem_filter.1 hπ
      obtain ⟨τ, hτ, e⟩ := exists_frontFlip_of_mem_shuffles hπ h0
      exact ⟨τ, hτ, e⟩

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- The first derivatives of the coefficients form an observable. -/
theorem derivativeJet_mem {μ : Measure M} (hμ : IsSmoothPositiveDensity n μ) {U : Set M} {d : ℤ}
    {O : Jet E} (hO : IsClassicalObservable U d O) (hO2 : HasSmoothFirstDerivative μ O) (x : M)
    (c : Fin E.size) : IsClassicalObservable U (d + E.degree c) (derivativeJet μ O x c) :=
  isClassicalObservable_of_coeff fun l =>
    IsFirstDerivative.mem_observableTerms hμ (hO.coeff (1 + l))
      (Classical.epsilon_spec (hO2 l)) x c

namespace LInfinityTheory

variable {T : LInfinityTheory n M} {U V : Set M} {p q : ℤ} {A B : Jet T.bundle}
  (hA : IsClassicalObservable U p A) (hA2 : HasSmoothFirstDerivative T.density A)
  (hB : IsClassicalObservable V q B) (hB2 : HasSmoothFirstDerivative T.density B)
include hA hA2 hB hB2

/-- **The bracket split by the side of the first place.** -/
theorem poissonBracket_eq_behindSum {s : Kernel T.bundle (1 + m)} (hs : IsSmoothKernel s) :
    T.poissonBracket A B (1 + m) s = behindSum (p + 1) (T.hamiltonianField p A) B s -
      (-1 : ℝ) ^ ((p + 1) * (q + 1)) * behindSum (q + 1) (T.hamiltonianField q B) A s := by
  rw [poissonBracket_eq_coderivation hA hA2 hB, coderivation_apply _ _ hs,
    Finset.sum_congr rfl fun r _ => (Finset.sum_filter_add_sum_filter_not _ (fun π :
      Equiv.Perm (Fin (r.1.1 + r.1.2)) => ¬(π (Fin.cast (Finset.mem_antidiagonal.mp r.2).symm
        (Fin.castAdd m 0)) : ℕ) < r.1.1) _).symm, Finset.sum_add_distrib,
    sum_filter_eq_behindSum, sub_eq_add_neg]
  refine congrArg (_ + ·) ?_
  rw [← sum_filter_eq_behindSum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv ((Equiv.prodComm ℕ ℕ).subtypeEquiv fun r => by
    simp [Finset.mem_antidiagonal, add_comm]) _ _ fun r => ?_
  obtain ⟨⟨a, b⟩, hr⟩ := r
  have hab : a + b = 1 + m := Finset.mem_antidiagonal.mp hr
  show ∑ π ∈ (shuffles a b).filter (fun π =>
      ¬¬(π (Fin.cast hab.symm (Fin.castAdd m 0)) : ℕ) < a),
      B (1 + b) (coderivationArray (p + 1) (T.hamiltonianField p A a) hab π s) =
    -((-1 : ℝ) ^ ((p + 1) * (q + 1)) * ∑ π ∈ (shuffles b a).filter (fun π =>
      ¬(π (Fin.cast ((Nat.add_comm b a).trans hab).symm (Fin.castAdd m 0)) : ℕ) < b),
      A (1 + a) (coderivationArray (q + 1) (T.hamiltonianField q B b)
        ((Nat.add_comm b a).trans hab) π s))
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_equiv ((finCongr (Nat.add_comm a b)).permCongr.trans
    (Equiv.mulLeft (flipPerm a b))) (fun π => ?_) fun π _ => ?_
  · have hv : ∀ j : Fin (a + b), (flipPerm a b (Fin.cast (Nat.add_comm a b) j) : ℕ) < b ↔
        ¬(j : ℕ) < a := fun j => by
      induction j using Fin.addCases with
      | left i => simp [flipPerm_cast_castAdd]
      | right i =>
        rw [flipPerm_cast_natAdd]
        simp
    simp only [Finset.mem_filter, Equiv.trans_apply, Equiv.coe_mulLeft,
      flipPerm_mul_mem_shuffles_iff, Equiv.Perm.mul_apply, Equiv.permCongr_apply]
    rw [and_congr_right_iff]
    intro _
    rw [finCongr_apply, hv]
    exact Iff.rfl
  · simp only [Equiv.trans_apply, Equiv.coe_mulLeft, coderivationArray, ← degreeTwist_reindex,
      ← degreeTwist_castKernel]
    rw [apply_hamiltonianField_comm hA hA2 hB hB2 ((hs.castKernel hab.symm).reindex π),
      ← reindex_castKernel, reindex_reindex]
    rfl

omit hB hB2 in
/-- **The terms beside the field on a function of the first point times an array.** -/
theorem behindSum_firstTensor (hB : IsClassicalObservable V q B)
    (hB2 : HasSmoothFirstDerivative T.density B) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : Fin T.bundle.size) {w : Kernel T.bundle m}
    (hw : IsSmoothKernel w) :
    behindSum (p + 1) (T.hamiltonianField p A) B (firstTensor f c w) =
      ∫ x, f x * T.poissonBracket A (derivativeJet T.density B x c) m w ∂T.density := by
  have e : ∀ x, f x * T.poissonBracket A (derivativeJet T.density B x c) m w =
      ∑ r : antidiagonal m, ∑ τ ∈ shuffles r.1.1 r.1.2, f x *
        firstDerivative T.density (B (1 + (1 + r.1.2))) x c (coderivationArray (p + 1)
          (T.hamiltonianField p A r.1.1) (Finset.mem_antidiagonal.mp r.2) τ w) := fun x => by
    rw [poissonBracket_eq_coderivation hA hA2
      (derivativeJet_mem T.isSmoothPositiveDensity hB hB2 x c), coderivation_apply _ _ hw]
    simp only [derivativeJet, Finset.mul_sum]
  choose C _ hC hBC using fun l => hB.hasCompactSupportIn (1 + l)
  have hd := fun l => isFirstDerivative_firstDerivative hB2 l
  have hsm : ∀ (r : antidiagonal m) τ, IsSmoothKernel (coderivationArray (p + 1)
      (T.hamiltonianField p A r.1.1) (Finset.mem_antidiagonal.mp r.2) τ w) := fun r τ =>
    (isInsertion_hamiltonianField hA hA2 r.1.1).isSmoothKernel_applyFirst
      (((hw.degreeTwist _).castKernel _).reindex τ)
  have hint : ∀ (r : antidiagonal m) τ, Integrable (fun x => f x *
      firstDerivative T.density (B (1 + (1 + r.1.2))) x c (coderivationArray (p + 1)
        (T.hamiltonianField p A r.1.1) (Finset.mem_antidiagonal.mp r.2) τ w)) T.density :=
    fun r τ => ((hd _).isSmoothFamily (hC _) (hBC _) T.isSmoothPositiveDensity
      (hB.isDistribution _)).integrable_apply (hC _) T.isSmoothPositiveDensity c (fun _ => _)
        ((hsm r τ).comp contMDiff_snd) hf.continuous
  simp only [e]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun τ _ => hint r τ]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun τ _ => hint r τ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hG := hB.isDistribution (1 + (1 + r.1.2))
  have hGc := (hB.hasCompactSupportIn (1 + (1 + r.1.2))).isCompact_distSupport
  rw [← (hd _).apply_firstTensor_of_isSmoothKernel (hC _) (hBC _) T.isSmoothPositiveDensity hG hf c
    (hsm r τ)]
  obtain ⟨⟨a, b⟩, hab⟩ := r
  obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hab
  have hH := isInsertion_hamiltonianField hA hA2 a
  have hu : IsSmoothKernel (reindex τ (degreeTwist (p + 1) w)) := (hw.degreeTwist _).reindex τ
  have hlin : ∀ (σ : Equiv.Perm (Fin (a + (1 + b)))) (t : ℝ) (v : Kernel T.bundle (1 + (a + b))),
      reindex σ (castKernel (one_add_add_eq a b) (t • v)) =
        t • reindex σ (castKernel (one_add_add_eq a b) v) := fun σ t v =>
    funext fun x => funext fun α => by simp [reindex, castKernel, mul_left_comm]
  show B (1 + (1 + b)) (applyFirst (T.hamiltonianField p A a) (reindex (behindPerm τ)
    (castKernel (one_add_add_eq a b) (degreeTwist (p + 1) (firstTensor f c w))))) =
    B (1 + (1 + b)) (firstTensor f c (coderivationArray (p + 1) (T.hamiltonianField p A a) rfl τ w))
  have hv : IsSmoothKernel (reindex (frontFlip a b) (castKernel (one_add_add_eq a b)
      (firstTensor f c (reindex τ (degreeTwist (p + 1) w))))) :=
    ((isSmoothKernel_firstTensor hf c hu).castKernel _).reindex _
  rw [degreeTwist_firstTensor, hlin, behindPerm, ← reindex_reindex, reindex_castKernel,
    ← firstTensor_reindex, hH.applyFirst_smul _ hv, hH.applyFirst_frontFlip_firstTensor hf c hu,
    smul_smul, neg_one_zpow_mul_self, one_smul, castKernel_rfl, coderivationArray, castKernel_rfl]
  exact (hB.isSymmetric _).apply_reindex hG hGc _
    (isSmoothKernel_firstTensor hf c (hH.isSmoothKernel_applyFirst hu))

/-- **The first derivative of the bracket.** -/
theorem isFirstDerivative_poissonBracket (m : ℕ) :
    IsFirstDerivative T.density (T.poissonBracket A B (1 + m)) fun x c =>
      T.poissonBracket A (derivativeJet T.density B x c) m -
        (-1 : ℝ) ^ ((p + 1) * (q + 1)) • T.poissonBracket B (derivativeJet T.density A x c) m := by
  choose CA _ hCA hsA using fun a => hA.hasCompactSupportIn a
  choose CB _ hCB hsB using fun a => hB.hasCompactSupportIn a
  obtain ⟨hF, ⟨D, -, hD, hFD⟩, -, -⟩ := (poissonBracket_mem hA hA2 hB).coeff (1 + m)
  let C : Set M := D ∪ ⋃ a ∈ Finset.range (m + 3), CA a ∪ CB a
  have hC : IsCompact C :=
    hD.union (Finset.isCompact_biUnion _ fun a _ => (hCA a).union (hCB a))
  have hsub : ∀ a < m + 3, CA a ∪ CB a ⊆ C := fun a ha =>
    Set.subset_union_of_subset_right (subset_biUnion_of_mem (u := fun a => CA a ∪ CB a)
      (Finset.mem_range.2 ha)) _
  -- each of the two brackets is a smooth family over `C`
  have key : ∀ {W W' : Set M} {d d' : ℤ} {X Y : Jet T.bundle}, IsClassicalObservable W d X →
      HasSmoothFirstDerivative T.density X → IsClassicalObservable W' d' Y →
      HasSmoothFirstDerivative T.density Y →
      (∀ a < m + 3, distSupport (X a) ⊆ univ.pi fun _ => C) →
      (∀ a < m + 3, distSupport (Y a) ⊆ univ.pi fun _ => C) →
      IsSmoothFamily C fun x c => T.poissonBracket X (derivativeJet T.density Y x c) m := by
    intro W W' d d' X Y hX hX2 hY hY2 hXC hYC
    have hdY := fun l => isFirstDerivative_firstDerivative hY2 l
    have hY' := fun x c => derivativeJet_mem T.isSmoothPositiveDensity hY hY2 x c
    have hfam : ∀ r : antidiagonal m, IsSmoothFamily C
        (firstDerivative T.density (Y (1 + (1 + r.1.2)))) := fun r =>
      (hdY _).isSmoothFamily hC (hYC _ (by have := Finset.mem_antidiagonal.mp r.2; omega))
        T.isSmoothPositiveDensity (hY.isDistribution _)
    have hsm : ∀ (r : antidiagonal m) τ {w : Kernel T.bundle m}, IsSmoothKernel w →
        IsSmoothKernel (coderivationArray (d + 1) (T.hamiltonianField d X r.1.1)
          (Finset.mem_antidiagonal.mp r.2) τ w) := fun r τ w hw =>
      (isInsertion_hamiltonianField hX hX2 r.1.1).isSmoothKernel_applyFirst
        (((hw.degreeTwist _).castKernel _).reindex τ)
    refine ⟨fun x c => ((poissonBracket_mem hX hX2 (hY' x c)).coeff m).1, fun c w hw => ?_,
      fun x c z hz => ?_, fun x hx c => funext fun w => ?_⟩
    · simp only [poissonBracket_eq_coderivation hX hX2 (hY' _ c), coderivation_apply _ _ hw.1,
        derivativeJet]
      exact contMDiff_finsetSum fun r _ => contMDiff_finsetSum fun τ _ =>
        (hfam r).contMDiff_apply_isSmoothKernel hC c (hsm r τ hw.1)
    · by_contra hzC
      refine notMem_distSupport (isCompact_univ_pi fun _ : Fin m => hC).isClosed.isOpen_compl hzC
        (fun w hw hws => ?_) hz
      rw [poissonBracket_eq_coderivation hX hX2 (hY' x c), coderivation_apply _ _ hw.1]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun τ _ => ?_
      have hr := Finset.mem_antidiagonal.mp r.2
      obtain ⟨hd, ⟨K, hKC, hK, hsK⟩⟩ := coderivationTerm_spec
        (isInsertion_hamiltonianField hX hX2 r.1.1) ((hfam r).isDistribution x c)
        ⟨C, subset_rfl, hC, (hfam r).distSupport_subset x c⟩
        ⟨C, subset_rfl, hC, fun z c => (distSupport_hamiltonianField_subset hX hX2 hC
          (hXC _ (by omega)) z c).trans (pi_mono fun _ _ => subset_insert z C)⟩ hr τ
      have h0 := hd.apply_of_disjoint w (hw.isAdmissible _)
        (disjoint_left.2 fun y hy hy' => hws hy fun i hi => hKC (hsK hy' i hi))
      rwa [onSmooth_apply _ hw.1] at h0
    · rw [poissonBracket_eq_coderivation hX hX2 (hY' x c), Pi.zero_apply]
      by_cases hw : IsSmoothKernel w
      · rw [coderivation_apply _ _ hw]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun τ _ => ?_
        simp [derivativeJet, (hfam r).eq_zero_of_notMem x hx c]
      · simp [coderivation, onSmooth_of_not _ hw]
  have hA' : ∀ a < m + 3, distSupport (A a) ⊆ univ.pi fun _ => C := fun a ha =>
    (hsA a).trans (pi_mono fun _ _ => subset_union_left.trans (hsub a ha))
  have hB' : ∀ a < m + 3, distSupport (B a) ⊆ univ.pi fun _ => C := fun a ha =>
    (hsB a).trans (pi_mono fun _ _ => subset_union_right.trans (hsub a ha))
  have h₁ := key hA hA2 hB hB2 hA' hB'
  have h₂ := key hB hB2 hA hA2 hB' hA'
  have hfam : IsSmoothFamily C fun x c => T.poissonBracket A (derivativeJet T.density B x c) m -
      (-1 : ℝ) ^ ((p + 1) * (q + 1)) • T.poissonBracket B (derivativeJet T.density A x c) m := by
    refine ⟨fun x c => ?_, fun c w hw => (h₁.contMDiff_apply c w hw).sub
      (contMDiff_const.mul (h₂.contMDiff_apply c w hw)), fun x c z hz => ?_,
      fun x hx c => by rw [h₁.eq_zero_of_notMem x hx c, h₂.eq_zero_of_notMem x hx c]; simp⟩
    · have ha : _ ∈ observableTerms T.bundle m (U ∪ V) (p + (q + T.bundle.degree c) + 1) :=
        (poissonBracket_mem hA hA2 (derivativeJet_mem T.isSmoothPositiveDensity hB hB2 x c)).coeff m
      have hb : _ ∈ observableTerms T.bundle m (V ∪ U) (q + (p + T.bundle.degree c) + 1) :=
        (poissonBracket_mem hB hB2 (derivativeJet_mem T.isSmoothPositiveDensity hA hA2 x c)).coeff m
      rw [union_comm V U, show q + (p + T.bundle.degree c) + 1 =
        p + (q + T.bundle.degree c) + 1 by ring] at hb
      exact (Submodule.sub_mem _ ha (Submodule.smul_mem _ _ hb)).1
    · by_contra hzC
      refine notMem_distSupport (isCompact_univ_pi fun _ : Fin m => hC).isClosed.isOpen_compl hzC
        (fun w hw hws => ?_) hz
      rw [Pi.sub_apply, Pi.smul_apply,
        (h₁.isDistribution x c).apply_of_disjoint w (hw.isAdmissible _)
          (disjoint_left.2 fun y hy hy' => hws hy (h₁.distSupport_subset x c hy')),
        (h₂.isDistribution x c).apply_of_disjoint w (hw.isAdmissible _)
          (disjoint_left.2 fun y hy hy' => hws hy (h₂.distSupport_subset x c hy'))]
      simp
  refine hfam.isFirstDerivative hC T.isSmoothPositiveDensity hF
    (hFD.trans (pi_mono fun _ _ => subset_union_left)) fun f c w hf hfc hw => ?_
  have hint : ∀ {X Y : Jet T.bundle}, IsSmoothFamily C
      (fun x c => T.poissonBracket X (derivativeJet T.density Y x c) m) →
      Integrable (fun x => f x * T.poissonBracket X (derivativeJet T.density Y x c) m w)
        T.density := fun h =>
    h.integrable_apply hC T.isSmoothPositiveDensity c (fun _ => w) (hw.1.comp contMDiff_snd)
      hf.continuous
  rw [poissonBracket_eq_behindSum hA hA2 hB hB2 (isSmoothKernel_firstTensor hf c hw.1),
    behindSum_firstTensor hA hA2 hB hB2 hf c hw.1, behindSum_firstTensor hB hB2 hA hA2 hf c hw.1,
    ← integral_const_mul, ← integral_sub (hint h₁) ((hint h₂).const_mul _)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The bracket of observables with smooth first derivatives has one.** -/
theorem hasSmoothFirstDerivative_poissonBracket :
    HasSmoothFirstDerivative T.density (T.poissonBracket A B) :=
  fun m => ⟨_, isFirstDerivative_poissonBracket hA hA2 hB hB2 m⟩

end LInfinityTheory

end BVTheory

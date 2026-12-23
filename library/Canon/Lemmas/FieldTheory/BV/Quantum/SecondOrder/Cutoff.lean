/-
Cut-offs of interactions near one value of the flow operators.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Cross
import Canon.Lemmas.FieldTheory.BV.Quantum.Kernel

/-!
# Cut-offs for single values

For a smooth kernel with proper support, of any degree, a value of the flow of an interaction
at a test kernel of positive length depends on the interaction only near a compact set, and so does the linearised flow of observables with compact
support.  So finitely many such values see only the product of the interaction with cut-off
functions equal to one near the powers of a large enough compact set.

## Main results

* `BVTheory.exists_box_flowField`, `BVTheory.exists_box_flowOperator`
* `BVTheory.seriesCross_eq_sum_left_of_testKernel`: on test kernels cross terms with an observable see the
  first factor only through its values on test kernels.
-/

open scoped Manifold ContDiff Topology
open Set Filter Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ} {P : Kernel E 2}

/-- Functions with compact support on all powers, equal to one near the powers of `B`. -/
structure IsCutoffFamily (B : Set M) (χ : (l : ℕ) → (Fin l → M) → ℝ) : Prop where
  /-- They are smooth. -/
  contMDiff : ∀ l, ContMDiff (powModel n l) 𝓘(ℝ, ℝ) ∞ (χ l)
  /-- Their supports are compact. -/
  isCompact : ∀ l, IsCompact (tsupport (χ l))
  /-- They are one near the powers of `B`. -/
  eventually_eq_one : ∀ l, ∀ x ∈ Set.univ.pi (fun _ : Fin l => B), χ l =ᶠ[𝓝 x] 1

/-- A family for a set serves its subsets. -/
theorem IsCutoffFamily.mono {B B' : Set M} {χ : (l : ℕ) → (Fin l → M) → ℝ}
    (h : IsCutoffFamily (n := n) B χ) (hB : B' ⊆ B) : IsCutoffFamily (n := n) B' χ :=
  ⟨h.contMDiff, h.isCompact, fun l x hx =>
    h.eventually_eq_one l x (Set.pi_mono (fun _ _ => hB) hx)⟩

omit [TopologicalSpace M] in
/-- The coordinates of the points of a set. -/
theorem subset_pi_iUnion_image (K : Set (Fin k → M)) :
    K ⊆ Set.univ.pi fun _ => ⋃ i, (fun x : Fin k → M => x i) '' K :=
  fun x hx i _ => mem_iUnion.2 ⟨i, x, hx, rfl⟩

/-- The coordinates of a compact set form a compact set. -/
theorem isCompact_iUnion_image {K : Set (Fin k → M)} (hK : IsCompact K) :
    IsCompact (⋃ i, (fun x : Fin k → M => x i) '' K) :=
  isCompact_iUnion fun i => hK.image (continuous_apply i)

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- A tensor product at one admissible array sees both functionals only near a compact set. -/
theorem exists_box_tensor {F : Functional E k} {G : Functional E l} {s : Kernel E (k + l)}
    (h : IsTensorAdmissible F G s) (hF : IsDistribution F) (hG : IsDistribution G) :
    ∃ B : Set M, IsCompact B ∧ ∀ χ, IsCutoffFamily (n := n) B χ →
      tensor (mulFunctional (χ k) F) (mulFunctional (χ l) G) s = tensor F G s := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨X, hX, hKX⟩ := exists_compact_superset h.isCompact
  refine ⟨_, (isCompact_iUnion_image h.isCompact).union
    (isCompact_iUnion_image (h.isCompact_over X hX)), fun χ hχ => ?_⟩
  have h1 := fun x hx => hχ.eventually_eq_one k x
    (Set.pi_mono (fun _ _ => subset_union_left) (subset_pi_iUnion_image _ hx))
  have h2 := fun y hy => hχ.eventually_eq_one l y
    (Set.pi_mono (fun _ _ => subset_union_right) (subset_pi_iUnion_image _ hy))
  obtain ⟨hG', hG's⟩ := hG.cutoff_spec (hχ.contMDiff l) (hχ.isCompact l)
  replace hG's := hG's.trans inter_subset_left
  have hcl := (isClosed_tsupport s).preimage
    (contMDiff_append (n := n) (M := M) (k := k) (l := l)).continuous
  have h' : IsTensorAdmissible F (mulFunctional (χ l) G) s := by
    refine ⟨h.isSmoothKernel, fun X hX => ?_, ?_⟩
    · convert (h.isCompact_over X hX).inter_right
        (isClosed_distSupport (mulFunctional (χ l) G)) using 1
      ext y
      exact ⟨fun ⟨hy, hx⟩ => ⟨⟨hG's hy, hx⟩, hy⟩, fun ⟨⟨_, hx⟩, hy⟩ => ⟨hy, hx⟩⟩
    · convert ((h.isCompact.prod ((h.isCompact_over _ h.isCompact).inter_right
        (isClosed_distSupport (mulFunctional (χ l) G)))).inter_right hcl).image
        continuous_fst using 1
      ext x
      refine ⟨fun ⟨hx, y, hy, hxy⟩ => ?_, fun ⟨p, ⟨⟨hx, _, hy⟩, hxy⟩, e⟩ => ?_⟩
      · have hx' : x ∈ {x ∈ distSupport F | ∃ y ∈ distSupport G, Fin.append x y ∈ tsupport s} :=
          ⟨hx, y, hG's hy, hxy⟩
        exact ⟨(x, y), ⟨⟨hx', ⟨hG's hy, x, hx', hxy⟩, hy⟩, hxy⟩, rfl⟩
      · exact e ▸ ⟨hx.1, p.2, hy, hxy⟩
  rw [h'.tensor_mulFunctional hF hG' (hχ.contMDiff k)
    fun x hx ⟨y, hy, hxy⟩ => h1 x ⟨hx, y, hG's hy, hxy⟩]
  rw [tensor_apply, tensor_apply]
  refine hF.apply_congr_of_isAdmissible (h'.isAdmissible_apply hG') (h.isAdmissible_apply hG)
    fun x hx => ?_
  by_cases hxK : ∃ y ∈ distSupport G, Fin.append x y ∈ tsupport s
  · filter_upwards [mem_interior_iff_mem_nhds.1 (hKX ⟨hx, hxK⟩)] with x' hx'
    funext α
    rw [mulFunctional_apply (h.isSmoothKernel.tensorSlice x' α)]
    exact hG.apply_mul_fun_of_isAdmissible (h.isAdmissible_slice x' α) (hχ.contMDiff l)
      fun y hy => h2 y ⟨hy.2, x', hx', tsupport_tensorSlice_subset s x' α hy.1⟩
  · have e : ∀ {G₀ : Functional E l}, IsDistribution G₀ → IsTensorAdmissible F G₀ s →
        distSupport G₀ ⊆ distSupport G →
        (fun x α => G₀ (tensorSlice x α s) : Kernel E k) =ᶠ[𝓝 x] 0 := fun hG₀ h₀ hsub =>
      notMem_tsupport_iff_eventuallyEq.1 fun hx' =>
        hxK ((h₀.tsupport_apply_subset hG₀ hx').imp fun y hy => ⟨hsub hy.1, hy.2⟩)
    exact (e hG' h' hG's).trans (e hG h subset_rfl).symm

/-- The cross terms of two interactions at a test kernel of positive length see them only near a
compact set. -/
theorem exists_box_crossContract (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {F : Functional E (1 + k)}
    {G : Functional E (1 + l)} (hF : IsDistribution F ∧ HasProperSupport F)
    (hG : IsDistribution G ∧ HasProperSupport G) {w : Kernel E (k + l)} (hw : IsTestKernel w)
    (hkl : 0 < k + l) : ∃ B : Set M, IsCompact B ∧ ∀ χ, IsCutoffFamily (n := n) B χ →
      crossContract P (mulFunctional (χ (1 + k)) F) (mulFunctional (χ (1 + l)) G) w =
        crossContract P F G w := by
  have h : ∀ π ∈ crossShuffles k l, _ := fun π hπ => exists_box_tensor
    (isTensorAdmissible_crossArray hP hPp hF.2 hG.2 hπ hw.1
      (.inr (.inr ⟨hw, hkl⟩))) hF.1 hG.1
  choose! B hB hB' using h
  refine ⟨⋃ π ∈ crossShuffles k l, B π, (crossShuffles k l).isCompact_biUnion hB,
    fun χ hχ => ?_⟩
  rw [crossContract_apply, crossContract_apply]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun π hπ =>
    hB' π hπ χ (hχ.mono (subset_biUnion_of_mem (u := B) hπ)))

omit [IsManifold (𝓡 n) ∞ M] in
/-- The contraction at a test kernel of positive length sees a functional only near a compact
set. -/
theorem exists_box_contract (hP : IsSmoothKernel P) {F : Functional E (2 + m)}
    (hF : IsDistribution F) (hFp : HasProperSupport F) {w : Kernel E m} (hw : IsTestKernel w)
    (hm : 0 < m) : ∃ B : Set M, IsCompact B ∧ ∀ χ, IsCutoffFamily (n := n) B χ →
      contract P (mulFunctional (χ (2 + m)) F) w = contract P F w := by
  have h := isAdmissible_insertKernel hFp hP hw hm
  refine ⟨_, isCompact_iUnion_image h.2, fun χ hχ => ?_⟩
  rw [contract, contract, mulFunctional_apply (hP.insertKernel hw.1),
    hF.apply_mul_fun_of_isAdmissible h (hχ.contMDiff _)
      fun x hx => hχ.eventually_eq_one _ x (subset_pi_iUnion_image _ hx)]

/-- The product of a coefficient of an interaction with a symmetric cut-off is a coefficient of
observables. -/
theorem IsInteraction.mulFunctional_mem {A : Series E} (hA : IsInteraction A) (j : ℕ)
    {χ : (Fin l → M) → ℝ} (hχ : ContMDiff (powModel n l) 𝓘(ℝ, ℝ) ∞ χ)
    (hχc : IsCompact (tsupport χ)) (hχs : ∀ (π : Equiv.Perm (Fin l)) x, χ (x ∘ π) = χ x) :
    mulFunctional χ (A j l) ∈ observableTerms E l Set.univ 0 := by
  obtain ⟨h₁, h₂⟩ := (hA.isDistribution j l).cutoff_spec hχ hχc
  exact ⟨h₁, ⟨_, subset_univ _, isCompact_iUnion_image hχc,
    fun x hx => subset_pi_iUnion_image _ (h₂ hx).2⟩,
    (hA.isSymmetric j l).mulFunctional hχ hχs, (hA.isOfDegree j l).mulFunctional hχ⟩

/-- **The flow of an interaction at a test kernel of positive length** sees it only near a
compact set. -/
theorem exists_box_flowField (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {A : Series E} (hA : IsInteraction A)
    (i : ℕ) {m : ℕ} (hm : 0 < m) {w : Kernel E m} (hw : IsTestKernel w) :
    ∃ B : Set M, IsCompact B ∧ ∀ χ, IsCutoffFamily (n := n) B χ →
      flowField P (fun j l => mulFunctional (χ l) (A j l)) i m w = flowField P A i m w := by
  have hFp := fun j l => (⟨hA.isDistribution j l, hA.hasProperSupport j l⟩ :
    IsDistribution (A j l) ∧ HasProperSupport (A j l))
  obtain ⟨B₀, hB₀, hB₀'⟩ : ∃ B : Set M, IsCompact B ∧ ∀ χ, IsCutoffFamily (n := n) B χ →
      hbarShift (fun _ => contract P) (fun j l => mulFunctional (χ l) (A j l)) i m w =
        hbarShift (fun _ => contract P) A i m w := by
    rcases i with _ | j
    · exact ⟨∅, isCompact_empty, fun _ _ => rfl⟩
    · exact exists_box_contract hP (hFp j _).1 (hFp j _).2 hw hm
  have h : ∀ (q : ℕ × ℕ) (p : antidiagonal m), _ := fun q p => exists_box_crossContract hP hPp
    (hFp q.1 (1 + p.1.1)) (hFp q.2 (1 + p.1.2))
    (w := castKernel (Finset.mem_antidiagonal.mp p.2).symm w)
    (by
      obtain ⟨⟨a, b⟩, hp⟩ := p
      obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hp
      exact hw)
    (by have := Finset.mem_antidiagonal.mp p.2; omega)
  choose B hB hB' using h
  refine ⟨B₀ ∪ ⋃ q ∈ antidiagonal i, ⋃ p, B q p,
    hB₀.union ((antidiagonal i).isCompact_biUnion fun q _ => isCompact_iUnion (hB q)),
    fun χ hχ => ?_⟩
  rw [flowField, flowField, onSmooth_apply _ hw.1, onSmooth_apply _ hw.1, Pi.add_apply,
    Pi.add_apply, hB₀' χ (hχ.mono subset_union_left)]
  simp only [Pi.smul_apply, seriesCross, jetCross, Finset.sum_apply, castFunctional, smul_eq_mul]
  refine congrArg (_ + _ * ·) (Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p _ => ?_)
  exact hB' q p χ (hχ.mono (((subset_iUnion (fun p => B q p) p).trans
    (subset_biUnion_of_mem (u := fun q => ⋃ p, B q p) hq)).trans subset_union_right))

/-- **Cross terms with a functional of compact support**, as functions, see the other factor only
near a compact set. -/
theorem exists_box_crossContract_left (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {F : Functional E (1 + k)}
    (hF : IsDistribution F ∧ HasProperSupport F) {G : Functional E (1 + l)}
    (hG : IsDistribution G) (hGc : IsCompact (distSupport G)) :
    ∃ B : Set M, IsCompact B ∧ ∀ χ, IsCutoffFamily (n := n) B χ → ∀ w : Kernel E (k + l),
      IsSmoothKernel w →
        crossContract P (mulFunctional (χ (1 + k)) F) G w = crossContract P F G w := by
  set D := ⋃ i, (fun x : Fin (1 + l) → M => x i) '' distSupport G
  set C := Prod.fst '' (kernelRelation P ∩ Prod.snd ⁻¹' D)
  have hC : IsCompact C :=
    (isCompact_kernelRelation hPp (isCompact_iUnion_image hGc)).2.image continuous_fst
  have hK : IsCompact (⋃ a, distSupport F ∩ {x | x a ∈ C}) :=
    isCompact_iUnion fun a => hF.2 a C hC
  refine ⟨_, isCompact_iUnion_image hK, fun χ hχ w hw => ?_⟩
  rw [crossContract_apply, crossContract_apply]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π hπ => ?_)
  refine (isTensorAdmissible_crossArray hP hPp hF.2
    (hasProperSupport_of_isCompact hGc) hπ hw (.inr (.inl hGc))).tensor_mulFunctional hF.1 hG
    (hχ.contMDiff _) ?_
  rintro x hx ⟨y, hy, hxy⟩
  obtain ⟨a, b, hab⟩ := exists_related_crossArray P hπ
  refine hχ.eventually_eq_one _ x (subset_pi_iUnion_image _ (mem_iUnion.2 ⟨a, hx, ?_⟩))
  exact ⟨(x a, y b), ⟨hab x y (tsupport_crossArray_subset P π w hxy).1,
    subset_pi_iUnion_image _ hy b trivial⟩, rfl⟩

/-- **The linearised flow of observables** sees the interaction only near a compact set. -/
theorem exists_box_flowOperator (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {A : Series E}
    (hA : IsInteraction A) {O : Series E}
    (hO : ∀ j l, IsDistribution (O j l) ∧ IsCompact (distSupport (O j l))) (i m : ℕ) :
    ∃ B : Set M, IsCompact B ∧ ∀ χ, IsCutoffFamily (n := n) B χ →
      flowOperator P (fun j l => mulFunctional (χ l) (A j l)) O i m = flowOperator P A O i m := by
  have h : ∀ (q : ℕ × ℕ) (p : antidiagonal m), _ := fun q p => exists_box_crossContract_left hP hPp
    (⟨hA.isDistribution q.1 (1 + p.1.1), hA.hasProperSupport _ _⟩ :
      IsDistribution _ ∧ HasProperSupport _)
    (hO q.2 (1 + p.1.2)).1 (hO q.2 (1 + p.1.2)).2
  choose B hB hB' using h
  refine ⟨⋃ q ∈ antidiagonal i, ⋃ p, B q p,
    (antidiagonal i).isCompact_biUnion fun q _ => isCompact_iUnion (hB q), fun χ hχ => ?_⟩
  refine onSmooth_congr fun w hw => ?_
  simp only [Pi.add_apply, seriesCross, jetCross, Finset.sum_apply, castFunctional]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p _ => ?_)
  exact hB' q p χ (hχ.mono ((subset_iUnion (fun p => B q p) p).trans
    (subset_biUnion_of_mem (u := fun q => ⋃ p, B q p) hq))) _ (hw.castKernel _)

/-- The array to which the first factor of a term of a cross contraction with an observable is
applied is a test kernel when the argument is one. -/
theorem isTestKernel_apply_crossArray (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {G : Functional E (1 + l)}
    (hG : IsDistribution G) (hGc : IsCompact (distSupport G))
    {π : Equiv.Perm (Fin (1 + k + (1 + l)))} (hπ : π ∈ crossShuffles k l) {w : Kernel E (k + l)}
    (hw : IsTestKernel w) :
    IsTestKernel (fun x α => G (tensorSlice x α (crossArray P π w)) : Kernel E (1 + k)) := by
  have hs := isSmoothKernel_crossArray hP π hw.1
  refine ⟨isSmoothKernel_apply_tensorSlice hG hGc hs, ?_⟩
  set D := ⋃ i, (fun x : Fin (1 + l) → M => x i) '' distSupport G
  set C := Prod.fst '' (kernelRelation P ∩ Prod.snd ⁻¹' D) ∪
    ⋃ i, (fun x : Fin (k + l) → M => x i) '' tsupport w
  have hC : IsCompact C :=
    ((isCompact_kernelRelation hPp (isCompact_iUnion_image hGc)).2.image
      continuous_fst).union (isCompact_iUnion_image hw.2)
  refine (isCompact_univ_pi fun _ => hC).of_isClosed_subset (isClosed_tsupport _)
    fun x hx j _ => ?_
  have h := IsTensorAdmissible.tsupport_apply_subset (isTensorAdmissible_crossArray (F :=
    (0 : Functional E (1 + k))) (G := G) hP hPp
    (hasProperSupport_of_isCompact (by rw [distSupport_zero]; exact isCompact_empty))
    (hasProperSupport_of_isCompact hGc) hπ hw.1 (.inr (.inl hGc))) hG hx
  obtain ⟨y, hy, hxy⟩ := h
  obtain ⟨hzP, hzw⟩ := tsupport_crossArray_subset P π w hxy
  have hc := (Finset.mem_filter.1 hπ).2
  obtain ⟨p, hp⟩ : ∃ p, π (Fin.cast (two_add_add_eq k l) p) = Fin.castAdd (1 + l) j :=
    ⟨Fin.cast (two_add_add_eq k l).symm (π.symm (Fin.castAdd (1 + l) j)), by simp⟩
  revert hp
  refine Fin.addCases (fun i hp => ?_) (fun i hp => ?_) p
  · rename' i => i'
    have hside : ¬(π (Fin.cast (two_add_add_eq k l) (Fin.castAdd (k + l) (1 - i'))) : ℕ) < 1 + k := by
      have hj : (π (Fin.cast (two_add_add_eq k l) (Fin.castAdd (k + l) i')) : ℕ) < 1 + k := by
        rw [hp]; exact j.isLt
      fin_cases i' <;> intro hlt
      · exact hc ⟨fun _ => hlt, fun _ => hj⟩
      · exact hc ⟨fun _ => hj, fun _ => hlt⟩
    obtain ⟨b, hb⟩ : ∃ b, π (Fin.cast (two_add_add_eq k l) (Fin.castAdd (k + l) (1 - i'))) =
        Fin.natAdd (1 + k) b := by
      generalize π (Fin.cast (two_add_add_eq k l) (Fin.castAdd (k + l) (1 - i'))) = z at hside
      revert hside
      exact Fin.addCases (fun a h => absurd (by simp) h) (fun b _ => ⟨b, rfl⟩) z
    refine .inl ⟨(x j, y b), ⟨?_, subset_pi_iUnion_image _ hy b trivial⟩, rfl⟩
    have hz : ∀ i : Fin 2, ((Fin.append x y ∘ π) ∘ Fin.cast (two_add_add_eq k l))
        (Fin.castAdd (k + l) i) = ![x j, y b] (if i = i' then 0 else 1) := by
      intro i
      fin_cases i <;> fin_cases i' <;> simp_all
    fin_cases i'
    · exact .inl (by convert hzP using 1; funext i; fin_cases i <;> simp_all)
    · exact .inr (by convert hzP using 1; funext i; fin_cases i <;> simp_all)
  · refine .inr (mem_iUnion.2 ⟨i, _, hzw, ?_⟩)
    simp [hp]

/-- **On test kernels cross terms with an observable** see the first factor only through its
values on test kernels of positive degree. -/
theorem seriesCross_eq_sum_left_of_testKernel (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {ι : Type*} {t : Finset ι}
    {c : ι → ℝ} {X : Series E} {Xs : ι → Series E} {O : Series E}
    (hO : ∀ j l, IsDistribution (O j l) ∧ IsCompact (distSupport (O j l))) {i m : ℕ}
    (h : ∀ j ≤ i, ∀ l, 0 < l → l ≤ m + 1 → ∀ v, IsTestKernel v →
      X j l v = ∑ a ∈ t, c a * Xs a j l v)
    {w : Kernel E m} (hw : IsTestKernel w) :
    seriesCross P X O i m w = ∑ a ∈ t, c a * seriesCross P (Xs a) O i m w := by
  simp only [seriesCross, jetCross, Finset.sum_apply, castFunctional, Finset.mul_sum]
  rw [Finset.sum_comm (s := t)]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.sum_comm (s := t)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hq' := Finset.mem_antidiagonal.mp hq
  obtain ⟨⟨a, b⟩, hp⟩ := p
  obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hp
  simp only [crossContract_apply, Finset.mul_sum]
  rw [Finset.sum_comm (s := t)]
  refine Finset.sum_congr rfl fun π hπ => ?_
  simp only [tensor_apply, castKernel_rfl]
  rw [h q.1 (by omega) (1 + a) (by omega) (by omega) _
    (isTestKernel_apply_crossArray hP hPp (hO q.2 (1 + b)).1 (hO q.2 (1 + b)).2 hπ hw),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end BVTheory

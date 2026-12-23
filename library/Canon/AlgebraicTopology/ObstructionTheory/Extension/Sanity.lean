import Canon.AlgebraicTopology.ObstructionTheory.Extension

universe u v w

open Set Topology unitInterval Topology.RelCWComplex

noncomputable section

namespace ObstructionTheory.Sanity.Extension

/-- Free-homotopic maps into a discrete space agree pointwise. -/
theorem apply_eq_of_quot_eq {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    [DiscreteTopology W] {g g' : C(Z, W)} (h : Quot.mk ContinuousMap.Homotopic g = Quot.mk _ g')
    (z : Z) : g z = g' z := by
  obtain ⟨F⟩ := ContinuousMap.Homotopic.equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h)
  have := PreconnectedSpace.constant inferInstance
    (F.continuous.comp (continuous_id.prodMk continuous_const) : Continuous fun t : I ↦ F (t, z))
    (x := 0) (y := 1)
  simpa only [Function.comp_apply, ContinuousMap.Homotopy.apply_zero,
    ContinuousMap.Homotopy.apply_one] using this

section Problems

variable {X : Type u} {Y : Type v} {E : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E]

/-- Over `A = X` the only solution of the extension problem for `g|X` is `g`.
Catalogue: ht-def-extension-problem. -/
theorem extensions_univ (g : C(X, Y)) : ContinuousMap.extensions X (g.restrict univ) = {g} := by
  ext h
  simp only [ContinuousMap.extensions, mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun hh ↦ ContinuousMap.ext fun x ↦ ?_, fun hh ↦ hh ▸ rfl⟩
  simpa only [ContinuousMap.restrict_apply] using
    congrArg (fun k : C((univ : Set X), Y) ↦ k ⟨x, trivial⟩) hh

/-- Over `A = ∅` every map is a solution of the extension problem.
Catalogue: ht-def-extension-problem. -/
theorem extensions_empty (f : C((∅ : Set X), Y)) : ContinuousMap.extensions X f = univ := by
  ext g
  simp only [ContinuousMap.extensions, mem_ofPred_eq, mem_univ, iff_true]
  exact ContinuousMap.ext fun a ↦ (notMem_empty _ a.2).elim

/-- A map `A → Bool`, `0, 1 ∈ A ⊆ I`, with different values at `0` and `1` does not extend over `I`.
Catalogue: ht-def-extension-problem. -/
theorem extensions_eq_empty_of_ne {A : Set I} (h0 : (0 : I) ∈ A) (h1 : (1 : I) ∈ A)
    (f : C(A, Bool)) (hf : f ⟨0, h0⟩ ≠ f ⟨1, h1⟩) : ContinuousMap.extensions I f = ∅ := by
  ext g
  simp only [ContinuousMap.extensions, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro rfl
  exact hf (PreconnectedSpace.constant (f := g) inferInstance g.continuous (x := 0) (y := 1))

/-- The lifts of `f` along `1_B` are `f` alone (strict, not homotopy, commutativity).
Catalogue: ht-def-lifting-problem. -/
theorem lifts_id (f : C(X, Y)) : ContinuousMap.lifts (ContinuousMap.id Y) f = {f} := by
  ext g
  simp only [ContinuousMap.lifts, ContinuousMap.id_comp, ofPred_eq_eq_singleton, mem_singleton_iff]

/-- A map with a value outside the image of `p` has no lift along `p`.
Catalogue: ht-def-lifting-problem. -/
theorem lifts_eq_empty_of_notMem_range (p : C(E, Y)) (f : C(X, Y)) (x : X) (hx : f x ∉ range p) :
    ContinuousMap.lifts p f = ∅ := by
  ext g
  simp only [ContinuousMap.lifts, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  exact fun hg ↦ hx ⟨g x, DFunLike.congr_fun hg x⟩

/-- The relative lifting problem over `A = ∅` is the lifting problem.
Catalogue: ht-def-lifting-problem. -/
theorem relLifts_empty (p : C(E, Y)) (f : C(X, Y)) (g₀ : C((∅ : Set X), E)) :
    ContinuousMap.relLifts p f g₀ = ContinuousMap.lifts p f := by
  ext g
  simp only [ContinuousMap.relLifts, ContinuousMap.lifts, mem_ofPred_eq, and_iff_left_iff_imp]
  exact fun _ ↦ ContinuousMap.ext fun a ↦ (notMem_empty _ a.2).elim

/-- Over `A = X` the relative lifting problem for `g|X` has no solution other than `g`.
Catalogue: ht-def-lifting-problem. -/
theorem relLifts_univ_subset (p : C(E, Y)) (f : C(X, Y)) (g : C(X, E)) :
    ContinuousMap.relLifts p f (g.restrict univ) ⊆ {g} := by
  rintro h ⟨-, hh⟩
  exact ContinuousMap.ext fun x ↦ by
    simpa only [ContinuousMap.restrict_apply] using
      congrArg (fun k : C((univ : Set X), E) ↦ k ⟨x, trivial⟩) hh

/-- The cross section problem is the relative lifting problem for `X = B`, `f = 1_B`.
Catalogue: ht-def-cross-section-problem. -/
theorem mem_sectionExtensions_iff (p : C(E, X)) {A : Set X} (s₀ : C(A, E))
    (s : Bundle.ContinuousSection ⇑p) :
    s ∈ Bundle.ContinuousSection.extensions p s₀ ↔
      s.toContinuousMap ∈ ContinuousMap.relLifts p (ContinuousMap.id X) s₀ := by
  simp only [Bundle.ContinuousSection.extensions, ContinuousMap.relLifts, mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨ContinuousMap.ext s.proj_apply, ContinuousMap.ext h⟩,
    fun h a ↦ DFunLike.congr_fun h.2 a⟩

/-- Over `A = ∅` every section solves the cross section problem.
Catalogue: ht-def-cross-section-problem. -/
theorem sectionExtensions_empty (p : E → X) (s₀ : C((∅ : Set X), E)) :
    Bundle.ContinuousSection.extensions p s₀ = univ := by
  ext s
  simp only [Bundle.ContinuousSection.extensions, mem_ofPred_eq, mem_univ, iff_true]
  exact fun a ↦ (notMem_empty _ a.2).elim

/-- Over `A = B` the cross section problem has at most one solution.
Catalogue: ht-def-cross-section-problem. -/
theorem sectionExtensions_univ_subsingleton (p : E → X) (s₀ : C((univ : Set X), E)) :
    (Bundle.ContinuousSection.extensions p s₀).Subsingleton := fun _ hs _ hs' ↦
  DFunLike.coe_injective (funext fun b ↦ (hs ⟨b, trivial⟩).trans (hs' ⟨b, trivial⟩).symm)

/-- Over `A = ∅` every homotopy `f₀ ≃ f₁` solves the homotopy problem.
Catalogue: ht-def-homotopy-extension-homotopy-problem. -/
theorem homotopyExtensions_empty (f₀ f₁ : C(X, Y))
    (K : (f₀.restrict ∅).Homotopy (f₁.restrict ∅)) :
    ContinuousMap.homotopyExtensions f₀ f₁ K = univ := by
  ext F
  simp only [ContinuousMap.homotopyExtensions, mem_ofPred_eq, mem_univ, iff_true]
  exact fun _ a ↦ (notMem_empty _ a.2).elim

/-- Over `A = X` the homotopy problem has at most one solution (`F` is `K` at all times).
Catalogue: ht-def-homotopy-extension-homotopy-problem. -/
theorem homotopyExtensions_univ_subsingleton (f₀ f₁ : C(X, Y))
    (K : (f₀.restrict univ).Homotopy (f₁.restrict univ)) :
    (ContinuousMap.homotopyExtensions f₀ f₁ K).Subsingleton := fun _ hF _ hG ↦
  ContinuousMap.Homotopy.ext fun q ↦ (hF q.1 ⟨q.2, trivial⟩).trans (hG q.1 ⟨q.2, trivial⟩).symm

end Problems

section Cochains

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]
  {Y : Type u} [TopologicalSpace Y]

/-- A point of `(X × I)ⁿ` lies over `Xⁿ ∪ A`. -/
theorem mem_skeletonLT_of_mem_prismSkeleton {n : ℕ} (p : prismSkeleton C n) :
    p.1.1 ∈ skeletonLT C (n + 1) :=
  p.2.elim (·.1) (skeletonLT_mono le_self_add ·)

/-- The projection `(X × I)ⁿ → X`. -/
def prismProj (n : ℕ) : C(prismSkeleton C n, C) :=
  ⟨fun p ↦ ⟨p.1.1, (skeletonLT C _).subset_complex (mem_skeletonLT_of_mem_prismSkeleton C p)⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

/-- The inclusion `Xⁿ ∪ A ↪ X` as a map into the complex. -/
def skeletonIncl (n : ℕ) : C(skeletonLT C (n + 1 : ℕ), C) :=
  ⟨fun x ↦ ⟨x, (skeletonLT C _).subset_complex x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- Dimension `0`, discrete `Y`: every representative of `d(f₀, G, f₁)(e)` takes the value
`f₁(e)` at the bottom point `(0, 0)` of `∂(D⁰ × I)` (the sign `(-1)^{0+1}` reflects `I`).
Catalogue: ht-con-difference-cochain. -/
theorem differenceCochain_zero_apply [DiscreteTopology Y] (H : C(prismSkeleton C 0, Y))
    (j : cell C 0) (g : C(prismBoundary 0, Y)) (hg : Quot.mk _ g = differenceCochain C H j) :
    g ⟨(0, 0), Metric.mem_closedBall_self zero_le_one, .inr (.inl rfl)⟩ =
      H ⟨(map 0 j 0, 1), .inl ⟨closedCell_subset_skeletonLT 0 j
        ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩, .inr rfl⟩⟩ := by
  rw [differenceCochain, if_pos (c := Even 0) ⟨0, rfl⟩, deformationCochain] at hg
  exact (apply_eq_of_quot_eq hg _).trans (congrArg H (Subtype.ext (Prod.ext rfl symm_zero)))

/-- A stationary homotopy `f ≃ f` has a nullhomotopic difference cochain: `d(f, 1, f) = 0`.
Catalogue: ht-con-difference-cochain. -/
theorem differenceCochain_stationary {n : ℕ} (f : C(C, Y)) (j : cell C n) :
    ∃ y, differenceCochain C (f.comp (prismProj C n)) j = Quot.mk _ (ContinuousMap.const _ y) := by
  have hH : (if Even n then (f.comp (prismProj C n)).comp (prismSkeletonSymm C n)
      else f.comp (prismProj C n)) = f.comp (prismProj C n) := by
    split_ifs
    exacts [ContinuousMap.ext fun _ ↦ rfl, rfl]
  have hball (t : I) (x : Fin n → ℝ) (hx : x ∈ Metric.closedBall 0 1) :
      (1 - (t : ℝ)) • x ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2)]
    nlinarith [t.2.1, t.2.2, norm_nonneg x]
  have hmem (t : I) (p : prismBoundary n) :
      map n j ((1 - (t : ℝ)) • p.1.1) ∈ C :=
    closedCell_subset_complex n j ⟨_, hball t _ p.2.1, rfl⟩
  have hcont : Continuous fun q : I × prismBoundary n ↦
      map n j ((1 - (q.1 : ℝ)) • (q.2 : (Fin n → ℝ) × I).1) :=
    (continuousOn n j).comp_continuous (by fun_prop) fun q ↦ hball q.1 _ q.2.2.1
  rw [differenceCochain, hH]
  refine ⟨f ⟨map n j 0, closedCell_subset_complex n j
    ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩, Quot.sound ⟨{
    toFun := fun q ↦ f ⟨_, hmem q.1 q.2⟩
    continuous_toFun := f.continuous.comp (hcont.subtype_mk fun q ↦ hmem q.1 q.2)
    map_zero_left := fun p ↦ congrArg f (Subtype.ext (show map n j ((1 - ((0 : I) : ℝ)) •
        (p : (Fin n → ℝ) × I).1) = map n j (p : (Fin n → ℝ) × I).1 by
      rw [Set.Icc.coe_zero, sub_zero, one_smul]))
    map_one_left := fun p ↦ congrArg f (Subtype.ext (show map n j ((1 - ((1 : I) : ℝ)) •
        (p : (Fin n → ℝ) × I).1) = map n j 0 by
      rw [Set.Icc.coe_one, sub_self, zero_smul])) }⟩⟩

/-- Dimension `0`, discrete `Y`: every representative of a value of `d₀(f₀, f₁)` (any `K`) takes
the value `f₁(e)` at the bottom point of `∂(D⁰ × I)`.
Catalogue: ht-con-obstruction-class-dn-f0-f1-to-finding-a-homotopy. -/
theorem homotopyObstruction_zero_apply [DiscreteTopology Y] (f₀ f₁ : C(C, Y))
    (K : (f₀.comp ⟨inclusion base_subset_complex, continuous_inclusion _⟩).Homotopy
      (f₁.comp ⟨inclusion base_subset_complex, continuous_inclusion _⟩))
    (c : cell C 0 → Quot (@ContinuousMap.Homotopic (prismBoundary 0) Y _ _))
    (hc : c ∈ homotopyObstruction C 0 f₀ f₁ K) (j : cell C 0) (g : C(prismBoundary 0, Y))
    (hg : Quot.mk _ g = c j) :
    g ⟨(0, 0), Metric.mem_closedBall_self zero_le_one, .inr (.inl rfl)⟩ =
      f₁ ⟨map 0 j 0, closedCell_subset_complex 0 j
        ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩ := by
  obtain ⟨H, -, h₁, -, rfl⟩ := hc
  rw [differenceCochain_zero_apply C H j g hg]
  exact h₁ ⟨map 0 j 0, closedCell_subset_complex 0 j
    ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩
    (closedCell_subset_skeletonLT 0 j ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)

/-- With `f₀ = f₁ = f` and `K` the constant homotopy, `dₙ(f, f)` contains the trivial cochain.
Catalogue: ht-con-obstruction-class-dn-f0-f1-to-finding-a-homotopy. -/
theorem homotopyObstruction_refl {n : ℕ} (f : C(C, Y)) :
    ∃ c ∈ homotopyObstruction C n f f (ContinuousMap.Homotopy.refl _),
      ∀ j, ∃ y, c j = Quot.mk _ (ContinuousMap.const _ y) :=
  ⟨_, ⟨f.comp (prismProj C n), fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩,
    differenceCochain_stationary C f⟩

/-- `dₙ(f, f) = 0`: the primary obstruction to homotoping `f` to itself rel `A` contains the
trivial cochain.
Catalogue: ht-def-primary-obstruction-2. -/
theorem primaryHomotopyObstruction_self {n : ℕ} (f : C(C, Y)) :
    ∃ c ∈ primaryHomotopyObstruction C n f f, ∀ j, ∃ y, c j = Quot.mk _ (ContinuousMap.const _ y) :=
  ⟨_, ⟨f.comp (prismProj C n), fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩,
    differenceCochain_stationary C f⟩

/-- If `f₀ ≠ f₁` somewhere on `A` there is no homotopy rel `A`: `dₙ(f₀, f₁)` is empty.
Catalogue: ht-def-primary-obstruction-2. -/
theorem primaryHomotopyObstruction_eq_empty {n : ℕ} (f₀ f₁ : C(C, Y)) (a : D)
    (ha : f₀ ⟨a, base_subset_complex a.2⟩ ≠ f₁ ⟨a, base_subset_complex a.2⟩) :
    primaryHomotopyObstruction C n f₀ f₁ = ∅ := by
  ext c
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨H, -, h₁, hA, -⟩
  exact ha ((hA a 1).symm.trans (h₁ ⟨a, base_subset_complex a.2⟩
    (skeletonLT_mono zero_le (by rw [skeletonLT_zero_eq_base]; exact a.2))))

theorem deformationCochain_const_of_factor {n : ℕ} (G : C(I × skeletonLT C (n + 1 : ℕ), Y))
    (H : C(prismSkeleton C n, Y))
    (hH : ∀ (p : prismSkeleton C n) (h : p.1.1 ∈ skeletonLT C (n + 1 : ℕ)), H p = G (p.1.2, ⟨_, h⟩))
    (j : cell C n) :
    ∃ y, deformationCochain C H j = Quot.mk _ (ContinuousMap.const _ y) := by
  have hn : ((n + 1 : ℕ) : ℕ∞) = n + 1 := by norm_cast
  have hball (s : I) (x : Fin n → ℝ) (hx : x ∈ Metric.closedBall 0 1) :
      (1 - (s : ℝ)) • x ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]
    nlinarith [s.2.1, s.2.2, norm_nonneg x]
  have hmem (s : I) (p : prismBoundary n) :
      map n j ((1 - (s : ℝ)) • p.1.1) ∈ skeletonLT C (n + 1 : ℕ) := by
    rw [hn]
    exact closedCell_subset_skeletonLT n j ⟨_, hball s _ p.2.1, rfl⟩
  have hcont : Continuous fun q : I × prismBoundary n ↦
      map n j ((1 - (q.1 : ℝ)) • (q.2 : (Fin n → ℝ) × I).1) :=
    (continuousOn n j).comp_continuous (by fun_prop) fun q ↦ hball q.1 _ q.2.2.1
  have h0 : map n j 0 ∈ skeletonLT C (n + 1 : ℕ) := by
    rw [hn]
    exact closedCell_subset_skeletonLT n j ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  refine ⟨G (0, ⟨_, h0⟩), Quot.sound ⟨{
    toFun := fun q ↦ G (σ q.1 * (q.2 : (Fin n → ℝ) × I).2, ⟨_, hmem q.1 q.2⟩)
    continuous_toFun := G.continuous.comp (((continuous_symm.comp continuous_fst).mul
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).prodMk
      (hcont.subtype_mk fun q ↦ hmem q.1 q.2))
    map_zero_left := fun p ↦ ?_
    map_one_left := fun p ↦ ?_ }⟩⟩
  · refine (congrArg G (Prod.ext ?_ (Subtype.ext ?_))).trans (hH _ ?_).symm
    · change σ 0 * (p : (Fin n → ℝ) × I).2 = (p : (Fin n → ℝ) × I).2
      rw [symm_zero, one_mul]
    · change map n j ((1 - ((0 : I) : ℝ)) • p.1.1) = map n j p.1.1
      rw [Set.Icc.coe_zero, sub_zero, one_smul]
    · rw [hn]
      exact closedCell_subset_skeletonLT n j ⟨_, p.2.1, rfl⟩
  · refine congrArg G (Prod.ext ?_ (Subtype.ext ?_))
    · change σ 1 * (p : (Fin n → ℝ) × I).2 = 0
      rw [symm_one, zero_mul]
    · change map n j ((1 - ((1 : I) : ℝ)) • p.1.1) = map n j 0
      rw [Set.Icc.coe_one, sub_self, zero_smul]

/-- Davis–Kirk Definition 7.18, provable direction: a homotopy
`f₀|Xⁿ ≃ f₁|Xⁿ rel A` gives a member of `dₙ(f₀, f₁)` all of whose values are classes of constant
maps (take `H := F` on `(X × I)ⁿ`).
Catalogue: ht-def-primary-obstruction-2. -/
theorem primaryHomotopyObstruction_trivial_of_homotopyRel {n : ℕ} (f₀ f₁ : C(C, Y))
    (F : (f₀.comp (skeletonIncl C n)).HomotopyRel (f₁.comp (skeletonIncl C n))
      {x | (x : X) ∈ D}) :
    ∃ c ∈ primaryHomotopyObstruction C n f₀ f₁,
      ∀ j, ∃ y, c j = Quot.mk _ (ContinuousMap.const _ y) := by
  have hn : ((n + 1 : ℕ) : ℕ∞) = n + 1 := by norm_cast
  have hp (p : prismSkeleton C n) : p.1.1 ∈ skeletonLT C (n + 1 : ℕ) := by
    rw [hn]; exact mem_skeletonLT_of_mem_prismSkeleton C p
  let G : C(I × skeletonLT C (n + 1 : ℕ), Y) := F.toContinuousMap
  let H : C(prismSkeleton C n, Y) :=
    ⟨fun p ↦ G (p.1.2, ⟨_, hp p⟩), G.continuous.comp ((continuous_snd.comp
      continuous_subtype_val).prodMk ((continuous_fst.comp continuous_subtype_val).subtype_mk _))⟩
  refine ⟨_, ⟨H, fun x h ↦ F.apply_zero ⟨x, _⟩, fun x h ↦ F.apply_one ⟨x, _⟩,
    fun a t ↦ F.eq_fst t (x := ⟨a, _⟩) a.2, rfl⟩, fun j ↦ ?_⟩
  rw [differenceCochain]
  split_ifs
  · exact deformationCochain_const_of_factor C
      (G.comp ((ContinuousMap.mk σ continuous_symm).prodMap (ContinuousMap.id _))) _
      (fun _ _ ↦ rfl) j
  · exact deformationCochain_const_of_factor C G H (fun _ _ ↦ rfl) j

/-- Davis–Kirk Theorem 7.14/Lemma 7.3, forward direction: if `f` extends over
`Xⁿ⁺¹ ∪ A`, then `γⁿ⁺¹(f)` contains a cochain all of whose values are nullhomotopic.
Catalogue: ht-def-primary-obstruction. -/
theorem primaryObstruction_trivial_of_extends {Z : Type v} [TopologicalSpace Z] {n : ℕ}
    (f : C(D, Z)) (F : C(skeletonLT C (n + 2 : ℕ), Z))
    (hF : ∀ a : D, F ⟨a, skeletonLT_mono zero_le (by rw [skeletonLT_zero_eq_base]; exact a.2)⟩ =
      f a) :
    ∃ c ∈ primaryObstruction C n f, ∀ j, ∃ y, c j = Quot.mk _ (ContinuousMap.const _ y) := by
  have hle : (skeletonLT C (n + 1 : ℕ) : Set X) ⊆ skeletonLT C (n + 2 : ℕ) :=
    skeletonLT_mono (by exact_mod_cast (by omega : n + 1 ≤ n + 2))
  refine ⟨_, ⟨F.comp ⟨inclusion hle, continuous_inclusion hle⟩, fun a ↦ hF a, rfl⟩, fun j ↦ ?_⟩
  have hsub : closedCell (n + 1) j ⊆ skeletonLT C (n + 2 : ℕ) := by
    rw [show ((n + 2 : ℕ) : ℕ∞) = (n + 1 : ℕ) + 1 by norm_cast]
    exact closedCell_subset_skeletonLT (n + 1) j
  have hball (t : I) (p : Metric.sphere (0 : Fin (n + 1) → ℝ) 1) :
      (1 - (t : ℝ)) • (p : Fin (n + 1) → ℝ) ∈ Metric.closedBall 0 1 :=
    mem_closedBall_zero_iff.2 (by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 t.2.2)]
      linarith [t.2.1])
  have hmem (t : I) (p : Metric.sphere (0 : Fin (n + 1) → ℝ) 1) :
      map (n + 1) j ((1 - (t : ℝ)) • (p : Fin (n + 1) → ℝ)) ∈ skeletonLT C (n + 2 : ℕ) :=
    hsub ⟨_, hball t p, rfl⟩
  have hcont : Continuous fun q : I × Metric.sphere (0 : Fin (n + 1) → ℝ) 1 ↦
      map (n + 1) j ((1 - (q.1 : ℝ)) • (q.2 : Fin (n + 1) → ℝ)) :=
    (continuousOn (n + 1) j).comp_continuous (by fun_prop) fun q ↦ hball q.1 q.2
  refine ⟨F ⟨map (n + 1) j 0, hsub ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩,
    Quot.sound ⟨{
    toFun := fun q ↦ F ⟨_, hmem q.1 q.2⟩
    continuous_toFun := F.continuous.comp (hcont.subtype_mk fun q ↦ hmem q.1 q.2)
    map_zero_left := fun p ↦ congrArg F (Subtype.ext (show map (n + 1) j
        ((1 - ((0 : I) : ℝ)) • (p : Fin (n + 1) → ℝ)) = map (n + 1) j p by
      rw [Set.Icc.coe_zero, sub_zero, one_smul]))
    map_one_left := fun p ↦ congrArg F (Subtype.ext (show map (n + 1) j
        ((1 - ((1 : I) : ℝ)) • (p : Fin (n + 1) → ℝ)) = map (n + 1) j 0 by
      rw [Set.Icc.coe_one, sub_self, zero_smul])) }⟩⟩

/-- `γⁿ⁺¹(f)` is nonempty exactly when `f` extends over `Xⁿ ∪ A` (it is formed only from
extensions of `f`).
Catalogue: ht-def-primary-obstruction. -/
theorem primaryObstruction_nonempty_iff {Z : Type v} [TopologicalSpace Z] {n : ℕ} (f : C(D, Z)) :
    (primaryObstruction C n f).Nonempty ↔ ∃ g : C(skeletonLT C (n + 1 : ℕ), Z), ∀ a : D,
      g ⟨a, skeletonLT_mono zero_le (by rw [skeletonLT_zero_eq_base]; exact a.2)⟩ = f a :=
  ⟨fun ⟨_, g, hg, _⟩ ↦ ⟨g, hg⟩, fun ⟨g, hg⟩ ↦ ⟨_, g, hg, rfl⟩⟩

end Cochains

end ObstructionTheory.Sanity.Extension

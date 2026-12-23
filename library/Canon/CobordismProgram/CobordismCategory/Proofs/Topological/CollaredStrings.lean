import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.SquashLifts

/-!
# Strings with collared lifts

Moving the lifts of strings of embedded bordisms towards the cuts deforms families with free lifts
to families whose lifts are constant in time near the cuts.  These come from long manifolds with
structure.  So both kinds of families are models of the families with free lifts.

## Main results

* `ComparisonTheorems.StringFamilies.isMember_squashString`
* `ComparisonTheorems.StringFamilies.isMember_stringClass_of_isProductNear`
* `ComparisonTheorems.StringFamilies.isWeakEquivalence_collared`
* `ComparisonTheorems.StringFamilies.isWeakEquivalence_stringClass`
-/

open Set Filter CobordismProgram.Submanifolds CobordismProgram.Topological CobordismProgram.Stages
open CobordismProgram.CutsResolution FurtherTheorems.TangentialFibration
open TopCat hiding carrier
open Canon (TopologicalSimplex)
open scoped Topology unitInterval

noncomputable section

namespace ComparisonTheorems.StringFamilies

variable {d p : ℕ} {P : Type} [TopologicalSpace P]

/-! ### Families of strings -/

section Class

variable {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}
  {x : P → (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × FrameSpace θ)}

/-- The strings of long manifolds are products near the times, with locally uniform width. -/
theorem exists_isProductNear (hx : (stringClass θ p).IsMember x) (s₀ : P) :
    ∃ ε > 0, ∀ᶠ s in 𝓝 s₀, IsProductNear ε (x s) := by
  obtain ⟨N, h⟩ := hx
  obtain ⟨v, hv, hvx⟩ := h N le_rfl
  obtain ⟨ε, hε, h⟩ := hv.1.2 s₀
  refine ⟨ε, hε, h.mono fun s hs ↦ ?_⟩
  rw [← hvx s]
  rintro i z ⟨hz, hz'⟩ c h₁ h₂ h₃
  obtain ⟨e, he, rfl⟩ := (mem_memberGraph_iff hv.1.1.2.2.2.1).1 hz
  rw [time_finiteCoordinates] at h₁ h₂ h₃
  obtain ⟨h₄, h₅⟩ := isInvariantAt_familyFrame hv.1.1.2.2.2.1 (hs i) e c h₁ h₂
  refine ⟨(mem_memberGraph_iff hv.1.1.2.2.2.1).2 ⟨_, h₄.2 he, Prod.ext ?_ (h₅ he (h₄.2 he)).symm⟩,
    ?_⟩
  · rw [map_add, finiteCoordinates_single_zero]
  · rw [mem_ofPred_eq, time_add_single, time_finiteCoordinates]
    exact h₃

/-- Different times are locally uniformly separated. -/
theorem exists_areSeparated (hx : (stringClass θ p).IsMember x) (s₀ : P) :
    ∃ ε > 0, ∀ᶠ s in 𝓝 s₀, AreSeparated ε (x s).1 := by
  obtain ⟨N, h⟩ := hx
  obtain ⟨v, hv, hvx⟩ := h N le_rfl
  simp only [← hvx]
  have h : ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝 s₀,
      (v s).1 i ≠ (v s).1 j → 2 * ε ≤ |(v s).1 i - (v s).1 j| := fun i j ↦ by
    by_cases he : (v s₀).1 i = (v s₀).1 j
    · exact Eventually.of_forall fun ε ↦ eventually_of_mem
        ((hv.1.1.2.1 i j).mem_nhds he) fun s hs hne ↦ absurd hs hne
    · have hg : Continuous fun s ↦ |(v s).1 i - (v s).1 j| :=
        (((continuous_apply i).comp hv.1.1.1).sub ((continuous_apply j).comp hv.1.1.1)).abs
      have h2 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
      filter_upwards [h2.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 he))] with ε hε
      exact (hg.continuousAt.eventually_const_lt hε).mono fun s hs _ ↦ hs.le
  obtain ⟨ε, hε, hε0⟩ := ((eventually_all.2 fun i ↦ eventually_all.2 (h i)).and
    self_mem_nhdsWithin).exists
  exact ⟨ε, hε0, eventually_all.2 fun i ↦ eventually_all.2 (hε i)⟩

/-- The points of a string of long manifolds lie between the outer times. -/
theorem subset_of_isMember (hx : (stringClass θ p).IsMember x) (s : P) :
    (x s).2 ⊆ {z | GMTW.time z.1 ∈ Icc ((x s).1 0) ((x s).1 (Fin.last p))} := by
  obtain ⟨N, h⟩ := hx
  obtain ⟨v, hv, hvx⟩ := h N le_rfl
  rw [← hvx s]
  exact fun z hz ↦ hz.2

/-- The times of a string of long manifolds are in order. -/
theorem monotone_of_isMember (hx : (stringClass θ p).IsMember x) (s : P) : Monotone (x s).1 := by
  obtain ⟨N, h⟩ := hx
  obtain ⟨v, hv, hvx⟩ := h N le_rfl
  rw [← hvx s]
  exact (hv.1.1.2.2.1 s).1

/-- The times of a string of long manifolds are continuous. -/
theorem continuous_times_of_isMember (hx : (stringClass θ p).IsMember x) :
    Continuous fun s ↦ (x s).1 := by
  obtain ⟨N, h⟩ := hx
  obtain ⟨v, hv, hvx⟩ := h N le_rfl
  simp only [← hvx]
  exact hv.1.1.1

/-- The strings of long manifolds lie in one euclidean space. -/
theorem exists_forall_mem_range (hx : (stringClass θ p).IsMember x) :
    ∃ N, ∀ s, ∀ z ∈ (x s).2, z.1 ∈ LinearMap.range (finiteCoordinates (N + 1)) := by
  obtain ⟨N, h⟩ := hx
  obtain ⟨v, hv, hvx⟩ := h N le_rfl
  refine ⟨N, fun s z hz ↦ ?_⟩
  rw [← hvx s] at hz
  obtain ⟨e, -, rfl⟩ := (mem_memberGraph_iff hv.1.1.2.2.2.1).1 hz.1
  exact ⟨e, rfl⟩

end Class

/-- Over compact parameters locally uniform widths give one width. -/
theorem exists_forall_of_eventually [CompactSpace P] {Q : ℝ → P → Prop}
    (hQ : ∀ s ε ε', ε ≤ ε' → Q ε' s → Q ε s) (h : ∀ s₀, ∃ ε > 0, ∀ᶠ s in 𝓝 s₀, Q ε s) :
    ∃ ε > 0, ∀ s, Q ε s := by
  have := isCompact_univ.induction_on (X := P) (p := fun K ↦ ∃ ε > 0, ∀ s ∈ K, Q ε s)
    ⟨1, one_pos, fun _ h ↦ h.elim⟩ (fun K L hKL ⟨ε, hε, hL⟩ ↦ ⟨ε, hε, fun s hs ↦ hL s (hKL hs)⟩)
    (fun K L ⟨ε, hε, hK⟩ ⟨ε', hε', hL⟩ ↦ ⟨min ε ε', lt_min hε hε', fun s hs ↦ hs.elim
      (fun hs ↦ hQ _ _ _ (min_le_left _ _) (hK s hs))
      fun hs ↦ hQ _ _ _ (min_le_right _ _) (hL s hs)⟩) fun s₀ _ ↦ by
        obtain ⟨ε, hε, h⟩ := h s₀
        exact ⟨_, mem_nhdsWithin_of_mem_nhds h, ε, hε, fun s hs ↦ hs⟩
  simpa using this

section Free

variable {Y : Type} [TopologicalSpace Y] {η : C(Y, infiniteGrassmannian d)}
  {x : P → (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × Y)}

/-- **Moving the lifts towards the cuts** keeps families of strings with free lifts, if different
cuts are far from each other and the manifolds are products near the cuts. -/
theorem isMember_squashString (hx : (freeClass η p).IsMember x) {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ s, AreSeparated ε (x s).1)
    (hp : ∀ s, IsProductNear ε ((x s).1, planeGraph η (x s).2)) :
    (freeClass η p).IsMember fun q : P × I ↦ squashString ε q.2 (x q.1) := by
  refine ⟨?_, fun q z hz z' hz' h ↦ ?_, fun N C hC ↦ ?_⟩
  · convert FamilyClass.comp _ hx.1 (ContinuousMap.fst (α := P) (β := I)) using 1
    funext q
    exact (squashString_mapGraph ε q.2 (x q.1) _).symm.trans
      (squashString_eq_self hε (ha q.1) (monotone_of_isMember hx.1 q.1) q.2.2 (hp q.1)
        (subset_of_isMember hx.1 q.1))
  · have e := hx.2.1 q.1 hz.2 hz'.2 (by simp only [h])
    exact Prod.ext h (Prod.ext_iff.1 e).2
  · obtain ⟨M, hM⟩ := exists_forall_mem_range hx.1
    refine isClosed_of_stage (G := fun q : P × I ↦ (squashString ε q.2 (x q.1)).2) (M := M + 1)
      (fun q z hz ↦ ?_) ?_ N
    · obtain ⟨⟨y, hy⟩, -⟩ := hz
      exact hM q.1 _ ⟨_, hy, rfl⟩
    · have h₀ : Continuous fun q : EuclideanSpace ℝ (Fin (M + 1)) × P × I ↦ q.1 0 :=
        (PiLp.continuous_apply 2 _ 0).comp continuous_fst
      have hs : Continuous fun q : EuclideanSpace ℝ (Fin (M + 1)) × P × I ↦
          toCuts ε (x q.2.1).1 q.2.2 (q.1 0) :=
        (continuous_toCuts ε).comp (((continuous_times_of_isMember hx.1).comp
          (continuous_fst.comp continuous_snd)).prodMk ((continuous_subtype_val.comp
            (continuous_snd.comp continuous_snd)).prodMk h₀))
      have hc : Continuous fun q : EuclideanSpace ℝ (Fin (M + 1)) × P × I ↦
          q.1 + EuclideanSpace.single 0 (toCuts ε (x q.2.1).1 q.2.2 (q.1 0) - q.1 0) :=
        continuous_fst.add ((PiLp.continuous_toLp 2 _).comp
          ((continuous_single 0).comp (hs.sub h₀)))
      have hsnd : Continuous fun q : EuclideanSpace ℝ (Fin (M + 1)) × P × I ↦ q.2.1 :=
        continuous_fst.comp continuous_snd
      convert ((hx.2.2 (M + 1) univ isClosed_univ).preimage (continuous_fst.prodMk hsnd)).inter
        ((hx.2.2 (M + 1) C hC).preimage (hc.prodMk hsnd)) using 1
      ext q
      have key : finiteCoordinates (M + 1) q.1 + Finsupp.single 0 (toCuts ε (x q.2.1).1 q.2.2
          (GMTW.time (finiteCoordinates (M + 1) q.1)) -
            GMTW.time (finiteCoordinates (M + 1) q.1)) = finiteCoordinates (M + 1) (q.1 +
              EuclideanSpace.single 0 (toCuts ε (x q.2.1).1 q.2.2 (q.1 0) - q.1 0)) := by
        rw [map_add, finiteCoordinates_single_zero, time_finiteCoordinates]
      constructor
      · rintro ⟨y, hy, ⟨y', hy'⟩, h⟩
        refine ⟨⟨y', trivial, hy'⟩, y, hy, ?_⟩
        rw [← key]
        exact h
      · rintro ⟨⟨y', -, hy'⟩, y, hy, h⟩
        refine ⟨y, hy, ⟨y', hy'⟩, ?_⟩
        show (finiteCoordinates (M + 1) q.1 + Finsupp.single 0 _, y) ∈ (x q.2.1).2
        rw [key]
        exact h

/-- Over compact parameters there is one width for all cuts of a family of strings. -/
theorem exists_width [CompactSpace P] (hx : (freeClass η p).IsMember x) :
    ∃ ε > 0, ∀ s, AreSeparated ε (x s).1 ∧ IsProductNear ε ((x s).1, planeGraph η (x s).2) := by
  refine exists_forall_of_eventually (fun s ε ε' h hs ↦
    ⟨fun i j hij ↦ (by linarith [hs.1 i j hij]), hs.2.anti h⟩) fun s₀ ↦ ?_
  obtain ⟨ε, hε, h⟩ := exists_areSeparated hx.1 s₀
  obtain ⟨ε', hε', h'⟩ := exists_isProductNear hx.1 s₀
  exact ⟨min ε ε', lt_min hε hε', (h.and h').mono fun s hs ↦ ⟨fun i j hij ↦ by
    linarith [hs.1 i j hij, min_le_left ε ε'], hs.2.anti (min_le_right _ _)⟩⟩

end Free

section Structures

variable {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}
  {x : P → (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × FrameSpace θ)}

/-- The strings of long manifolds with structure are strings with free lifts. -/
theorem isMember_freeClass_of_isMember (hx : (stringClass θ p).IsMember x) :
    (freeClass (frames θ) p).IsMember x := by
  obtain ⟨N, h⟩ := hx
  obtain ⟨v, hv, hvx⟩ := h N le_rfl
  have h := isMember_freeClass (η := frames θ) hv ⟨_, continuous_familyFrame hv.1.1.2.2.2.1⟩
    fun q ↦ rfl
  convert h using 1
  funext s
  rw [← hvx s]
  exact congrArg (Prod.mk (v s).1) (congrArg (GMTW.restrict · _ _)
    (Set.ext fun z ↦ mem_memberGraph_iff hv.1.1.2.2.2.1))

/-- **Strings with free lifts that are constant in time near the cuts** come from long manifolds
with structure. -/
theorem isMember_stringClass_of_isProductNear (hx : (freeClass (frames θ) p).IsMember x)
    (h : ∀ s₀, ∃ ε > 0, ∀ᶠ s in 𝓝 s₀, IsProductNear ε (x s)) : (stringClass θ p).IsMember x := by
  obtain ⟨N, hN⟩ := hx.1
  obtain ⟨v, hv, hvx⟩ := hN N le_rfl
  obtain ⟨g, hg, hs, rfl⟩ := exists_lift hv hx hvx
  refine isMember_stringClass_liftString hv g hg hs fun s₀ ↦ ?_
  obtain ⟨ε, hε, h⟩ := h s₀
  obtain ⟨ε', hε', h'⟩ := hv.1.2 s₀
  refine ⟨min ε ε', lt_min hε hε', (h.and h').mono fun s hs' i e c h₁ h₂ ↦ ?_⟩
  refine ⟨(isInvariantAt_familyFrame hv.1.1.2.2.2.1 (hs'.2 i) e c (h₁.trans_le (min_le_right _ _))
    (h₂.trans_le (min_le_right _ _))).1, fun hq hq' ↦ ?_⟩
  have hm := (hv.1.1.2.2.1 s).1
  have hi : (v s).1 i ∈ Icc ((v s).1 0) ((v s).1 (Fin.last p)) := ⟨hm (Fin.zero_le i),
    hm (Fin.le_last i)⟩
  set q : familyGraph fun s ↦ (v s).2 := ⟨(e, s), hq⟩
  set q' : familyGraph fun s ↦ (v s).2 := ⟨(e + EuclideanSpace.single 0 c, s), hq'⟩
  have ht := time_clampPoint hv q
  have ht' := time_clampPoint hv q'
  have hz : (finiteCoordinates (N + 1) (clampPoint hv q).1.1, g q) ∈ (liftString g s).2 := by
    refine ⟨⟨_, (clampPoint hv q).2, Prod.ext rfl (hs q).symm⟩, ?_⟩
    rw [mem_ofPred_eq, time_finiteCoordinates]
    exact ht
  have e₀ : (clampPoint hv q).1.1 0 = clampTime ((v s).1 0) ((v s).1 (Fin.last p)) (e 0) :=
    timeMap_apply_zero
  have e₁ : (clampPoint hv q').1.1 0 = clampTime ((v s).1 0) ((v s).1 (Fin.last p)) (e 0 + c) := by
    refine timeMap_apply_zero.trans ?_
    simp [q']
  have h₃ := hs'.1 i _ hz ((clampPoint hv q').1.1 0 - (clampPoint hv q).1.1 0)
  rw [time_finiteCoordinates, add_sub_cancel] at h₃
  obtain ⟨⟨e', he', h₄⟩, -⟩ := h₃ (by
    rw [e₀]
    exact (abs_clampTime_sub_le hi _).trans_lt (h₁.trans_le (min_le_left _ _))) (by
    rw [e₁]
    exact (abs_clampTime_sub_le hi _).trans_lt (h₂.trans_le (min_le_left _ _))) ht'
  obtain ⟨h₅, h₆⟩ := Prod.ext_iff.1 h₄
  rw [← finiteCoordinates_single_zero, ← map_add] at h₅
  have h₇ := finiteCoordinates_injective _ h₅
  have h₈ : (clampPoint hv q') = ⟨(e', s), he'⟩ := by
    refine Subtype.ext (Prod.ext (Eq.trans ?_ h₇) rfl)
    ext j
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj, q, q', clampPoint, timeMap]
  rw [← hs q', h₈]
  exact h₆.symm

end Structures

/-! ### The models -/

/-- Over compact parameters strings with free lifts deform to strings that are products near the
cuts, and what is a product near the cuts stays so. -/
theorem exists_squash [CompactSpace P] {Y : Type} [TopologicalSpace Y]
    {η : C(Y, infiniteGrassmannian d)} {x : P → (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × Y)}
    (hx : (freeClass η p).IsMember x) :
    ∃ W : P × I → (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × Y), (freeClass η p).IsMember W ∧
      (∀ s, W (s, 0) = x s) ∧ (∃ ε > 0, ∀ s, IsProductNear ε (W (s, 1))) ∧
      ∃ ε > 0, ∀ q, ∀ ε' ≤ ε, IsProductNear ε' (x q.1) → IsProductNear ε' (W q) := by
  obtain ⟨ε, hε, h⟩ := exists_width hx
  exact ⟨_, isMember_squashString hx hε (fun s ↦ (h s).1) fun s ↦ (h s).2,
    fun s ↦ squashString_zero ε (x s), ⟨ε / 2, half_pos hε, fun s ↦
      isProductNear_squashString_one hε (h s).1 (h s).2⟩, ε, hε, fun q ε' hε' hq ↦
        hq.squashString hε (h q.1).1 (monotone_of_isMember hx.1 q.1) q.2.2 hε'⟩

/-- **Strings whose lifts are constant in time near the cuts** are a model of the strings with free
lifts. -/
theorem isWeakEquivalence_collared {Y : Type} [TopologicalSpace Y]
    (η : C(Y, infiniteGrassmannian d)) (p : ℕ) :
    HigherCat.IsWeakEquivalence (FamilyClass.inclHom (G := freeClass η p)
      (F := (freeClass η p).sub fun x ↦ ∃ ε > 0, IsProductNear ε x) fun _ h ↦ h.1) := by
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (FamilyClass.isWeakEquivalence_inclHom_of_deformation _ fun l x hx hb ↦ ?_)
  obtain ⟨W, hW, h₀, ⟨ε, hε, h₁⟩, ε', hε', h⟩ := exists_squash hx
  refine ⟨W, hW, h₀, ⟨FamilyClass.comp _ hW ((ContinuousMap.id _).prodMk (.const _ 1)), fun s ↦
    ⟨ε, hε, h₁ s⟩⟩, FamilyClass.comp _ hW
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(_, _)).prodMap (.id _)), fun q ↦ ?_⟩
  obtain ⟨δ, hδ, hq⟩ := hb.2 q.1
  exact ⟨min δ ε', lt_min hδ hε', h (q.1.1, q.2) _ (min_le_right _ _) (hq.anti (min_le_left _ _))⟩

/-- **Strings that come from long manifolds with structure** are a model of the strings with free
lifts to the space of frames. -/
theorem isWeakEquivalence_stringClass {X : Type} [TopologicalSpace X]
    (θ : C(X, infiniteGrassmannian d)) (p : ℕ) :
    HigherCat.IsWeakEquivalence (FamilyClass.inclHom (F := stringClass θ p)
      (G := freeClass (frames θ) p) fun _ ↦ isMember_freeClass_of_isMember) := by
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (FamilyClass.isWeakEquivalence_inclHom_of_deformation _ fun l x hx hb ↦ ?_)
  obtain ⟨W, hW, h₀, ⟨ε, hε, h₁⟩, ε', hε', h⟩ := exists_squash hx
  refine ⟨W, hW, h₀, isMember_stringClass_of_isProductNear (FamilyClass.comp _ hW
    ((ContinuousMap.id _).prodMk (.const _ 1))) fun s₀ ↦ ⟨ε, hε, .of_forall h₁⟩,
      isMember_stringClass_of_isProductNear (FamilyClass.comp _ hW
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(_, _)).prodMap (.id _))) fun q₀ ↦ ?_⟩
  obtain ⟨δ, hδ, hq⟩ := exists_isProductNear hb q₀.1
  exact ⟨min δ ε', lt_min hδ hε', (continuous_fst.tendsto q₀ |>.eventually hq).mono fun q hq ↦
    h (q.1.1, q.2) _ (min_le_right _ _) (hq.anti (min_le_left _ _))⟩

end ComparisonTheorems.StringFamilies

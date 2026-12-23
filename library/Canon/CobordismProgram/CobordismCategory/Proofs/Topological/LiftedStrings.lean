import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.FreeClass

/-!
# Long manifolds with lifts as families of strings

A straight family of long manifolds with a continuous lift of its Gauss maps gives a family of
strings with free lifts, and every family of strings with free lifts arises in this way.  If the
lift is constant in time near the cuts the strings come from long manifolds with structure.

## Main definitions

* `ComparisonTheorems.StringFamilies.liftString g`: the strings of a long manifold with a lift.
* `ComparisonTheorems.StringFamilies.withLift g`: the long manifolds with the structures of a lift.

## Main results

* `ComparisonTheorems.StringFamilies.isMember_stringClass_liftString`
* `ComparisonTheorems.StringFamilies.isMember_freeClass`
* `ComparisonTheorems.StringFamilies.exists_lift`
-/

open Set Filter CobordismProgram.Submanifolds CobordismProgram.Topological CobordismProgram.Stages
open CobordismProgram.CutsResolution CobordismProgram.Theta
open FurtherTheorems.TangentialFibration
open TopCat hiding carrier
open scoped Topology

noncomputable section

namespace ComparisonTheorems.StringFamilies

variable {d p N : ℕ} {P : Type} [TopologicalSpace P]

/-! ### Points between the outer cuts -/

/-- The time between `a` and `b` that is nearest to `x`. -/
def clampTime (a b x : ℝ) : ℝ := max a (min b x)

/-- The nearest time between two times is not farther from a time between them. -/
theorem abs_clampTime_sub_le {a b c : ℝ} (hc : c ∈ Icc a b) (x : ℝ) :
    |clampTime a b x - c| ≤ |x - c| := by
  unfold clampTime
  obtain ⟨h₁, h₂⟩ := hc
  rcases le_total b x with h | h
  · rw [min_eq_left h, max_eq_right (h₁.trans h₂), abs_of_nonneg (sub_nonneg.2 h₂),
      abs_of_nonneg (sub_nonneg.2 (h₂.trans h))]
    exact sub_le_sub_right h c
  rw [min_eq_right h]
  rcases le_total a x with h' | h'
  · rw [max_eq_right h']
  · rw [max_eq_left h', abs_of_nonpos (sub_nonpos.2 h₁), abs_of_nonpos (sub_nonpos.2 (h'.trans h₁))]
    linarith

/-- A straight member has the same value at a point and at the point moved between the outer
cuts. -/
theorem apply_timeMap_clampTime {D : FieldKind (EuclideanSpace ℝ (Fin (N + 1)))}
    {x : (Fin (p + 1) → ℝ) × Member D} (hx : IsStraight x) (hm : Monotone x.1)
    (e : EuclideanSpace ℝ (Fin (N + 1))) :
    x.2 (timeMap (clampTime (x.1 0) (x.1 (Fin.last p))) e) = x.2 e := by
  have h₀ := hm (Fin.zero_le (Fin.last p))
  rcases le_total (e 0) (x.1 0) with h | h
  · refine hx e _ (.inl ⟨h, ?_⟩)
    simp [clampTime, h, h.trans h₀]
  rcases le_total (x.1 (Fin.last p)) (e 0) with h' | h'
  · refine hx e _ (.inr ⟨h', ?_⟩)
    simp [clampTime, h', h₀]
  · refine congrArg x.2 ?_
    simp [timeMap, clampTime, h, h']

section Clamp

variable {D : FieldKind (EuclideanSpace ℝ (Fin (N + 1)))} {v : P → (Fin (p + 1) → ℝ) × Member D}
  (hv : (straightClass D d p).IsMember v)

/-- The point of a straight family moved between the outer cuts. -/
def clampPoint (q : familyGraph fun s ↦ (v s).2) : familyGraph fun s ↦ (v s).2 :=
  ⟨(timeMap (clampTime ((v q.1.2).1 0) ((v q.1.2).1 (Fin.last p))) q.1.1, q.1.2),
    (mem_familyGraph_congr (v := fun s ↦ (v s).2) (v' := fun s ↦ (v s).2)
      (apply_timeMap_clampTime (hv.2 q.1.2) (hv.1.1.2.2.1 q.1.2).1 q.1.1)).2 q.2⟩

/-- Its time lies between the outer cuts. -/
theorem time_clampPoint (q : familyGraph fun s ↦ (v s).2) :
    (clampPoint hv q).1.1 0 ∈ Icc ((v q.1.2).1 0) ((v q.1.2).1 (Fin.last p)) := by
  show timeMap _ _ 0 ∈ _
  rw [timeMap_apply_zero]
  exact ⟨le_max_left _ _, max_le ((hv.1.1.2.2.1 q.1.2).1 (Fin.zero_le _)) (min_le_left _ _)⟩

/-- Points between the outer cuts do not move. -/
theorem clampPoint_of_mem {q : familyGraph fun s ↦ (v s).2}
    (hq : q.1.1 0 ∈ Icc ((v q.1.2).1 0) ((v q.1.2).1 (Fin.last p))) : clampPoint hv q = q :=
  Subtype.ext (Prod.ext (by simp [clampPoint, timeMap, clampTime, hq.1, hq.2]) rfl)

/-- The moved point depends continuously on the point. -/
theorem continuous_clampPoint : Continuous (clampPoint hv) := by
  have ht : ∀ i, Continuous fun q : familyGraph fun s ↦ (v s).2 ↦ (v q.1.2).1 i := fun i ↦
    (continuous_apply i).comp (hv.1.1.1.comp (continuous_snd.comp continuous_subtype_val))
  have he : Continuous fun q : familyGraph fun s ↦ (v s).2 ↦ q.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have h₀ : Continuous fun q : familyGraph fun s ↦ (v s).2 ↦ q.1.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp he
  refine Continuous.subtype_mk (Continuous.prodMk (he.add ((PiLp.continuous_toLp 2 _).comp
    ((continuous_single 0).comp ((?_ : Continuous _).sub h₀)))) (continuous_snd.comp
      continuous_subtype_val)) _
  exact (ht 0).max ((ht _).min h₀)

end Clamp

/-! ### Strings of lifts -/

variable {X₀ : Type} [TopologicalSpace X₀] {θ₀ : C(X₀, infiniteGrassmannian d)}
  {v : P → (Fin (p + 1) → ℝ) × Member (kind θ₀ (N + 1))}

/-- The string of a long manifold with a lift: the part between the outer cuts. -/
def liftString {Y : Type} (g : (familyGraph fun s ↦ (v s).2) → Y) (s : P) :
    (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × Y) :=
  ((v s).1, GMTW.restrict (liftGraph g s) ((v s).1 0) ((v s).1 (Fin.last p)))

variable (hv : (straightClass (kind θ₀ (N + 1)) d p).IsMember v)

/-- The structure does not change when a point is moved between the outer cuts. -/
theorem familyFrame_clampPoint (q : familyGraph fun s ↦ (v s).2) :
    familyFrame hv.1.1.2.2.2.1 (clampPoint hv q) = familyFrame hv.1.1.2.2.2.1 q :=
  familyFrame_congr _ (apply_timeMap_clampTime (hv.2 q.1.2) (hv.1.1.2.2.1 q.1.2).1 q.1.1)

section Structures

variable {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}
  (g : C(familyGraph fun s ↦ (v s).2, FrameSpace θ))

open Classical in
/-- The long manifolds with the structures that a lift to the space of frames gives. -/
def withLift (s : P) : (Fin (p + 1) → ℝ) × Member (kind θ (N + 1)) :=
  ((v s).1, fun e ↦ if h : (e, s) ∈ familyGraph fun s ↦ (v s).2 then
    some (frameValue θ (N + 1) (g ⟨(e, s), h⟩)) else none)

/-- The value at a point of the long manifold. -/
theorem withLift_apply (q : familyGraph fun s ↦ (v s).2) :
    (withLift g q.1.2).2 q.1.1 = some (frameValue θ (N + 1) (g q)) :=
  dif_pos q.2

/-- Off the long manifold there is no value. -/
theorem withLift_of_notMem {s : P} {e : EuclideanSpace ℝ (Fin (N + 1))}
    (h : (e, s) ∉ familyGraph fun s ↦ (v s).2) : (withLift g s).2 e = none :=
  dif_neg h

/-- The points are those of the long manifolds. -/
theorem carrier_withLift (s : P) : carrier (withLift g s).2 = carrier (v s).2 := by
  ext e
  by_cases h : (e, s) ∈ familyGraph fun s ↦ (v s).2
  · exact iff_of_true (Option.isSome_iff_exists.2 ⟨_, withLift_apply g ⟨(e, s), h⟩⟩) h
  · refine iff_of_false (fun h' ↦ ?_) h
    replace h' : ((withLift g s).2 e).isSome = true := h'
    simp [withLift_of_notMem g h] at h'

variable (hg : ∀ q, frames θ (g q) = frames θ₀ (familyFrame hv.1.1.2.2.2.1 q))

include hg in
/-- The planes of the lift are the tangent planes. -/
theorem plane_lift_eq (q : familyGraph fun s ↦ (v s).2) : (g q).1.2.1.1 =
    (tangentSpan (carrier (v q.1.2).2) q.1.1).map (finiteCoordinates (N + 1)) :=
  congrArg Subtype.val (hg q)

include hg in
/-- The planes of the lift lie in the ambient space. -/
theorem plane_lift_le (q : familyGraph fun s ↦ (v s).2) :
    (g q).1.2.1.1 ≤ LinearMap.range (finiteCoordinates (N + 1)) := by
  rw [plane_lift_eq hv g hg]
  rintro _ ⟨e, -, rfl⟩
  exact ⟨e, rfl⟩

include hg in
/-- The structures form a family. -/
theorem isFamily_withLift :
    CobordismProgram.Submanifolds.IsFamily (kind θ (N + 1)) d univ fun s ↦ (withLift g s).2 := by
  have hG : familyGraph (fun s ↦ (withLift g s).2) = familyGraph fun s ↦ (v s).2 := by
    ext q
    show q.1 ∈ carrier _ ↔ q.1 ∈ carrier _
    rw [carrier_withLift]
  have hF := hv.1.1.2.2.2.1
  have hval : ∀ q : familyGraph fun s ↦ (withLift g s).2,
      fieldValue (fun s ↦ (withLift g s).2) q = frameValue θ (N + 1) (g ⟨q.1, hG.subset q.2⟩) :=
    fun q ↦ Option.some_injective _ ((some_fieldValue _ q).trans
      (withLift_apply g ⟨q.1, hG.subset q.2⟩))
  refine ⟨fun _ ↦ subset_univ _, hG ▸ hF.isSubmanifold, fun q hq _ ↦ ?_, ?_, fun q ↦ ?_⟩
  · rw [hG] at hq ⊢
    exact hF.isClosed q hq trivial
  · have hc : Continuous fun q : familyGraph fun s ↦ (withLift g s).2 ↦
        (⟨q.1, hG.subset q.2⟩ : familyGraph fun s ↦ (v s).2) :=
      continuous_subtype_val.subtype_mk _
    exact ((continuous_frameValue θ).comp (g.continuous.comp hc)).congr fun q ↦ (hval q).symm
  · rw [hval, carrier_withLift]
    exact (isThetaValue_frameValue_iff θ (plane_lift_le hv g hg _)).2
      (plane_lift_eq hv g hg ⟨q.1, hG.subset q.2⟩)

include hg in
/-- The string of a long manifold with a lift is the part between the outer cuts. -/
theorem cutGraph_withLift (s : P) : cutGraph θ (withLift g s) = liftString g s := by
  have hw := isFamily_withLift hv g hg
  refine congrArg (Prod.mk (v s).1) (congrArg (GMTW.restrict · _ _) (Set.ext fun z ↦ ?_))
  rw [mem_memberGraph_iff hw]
  have hmem : ∀ e, (e, s) ∈ familyGraph (fun s ↦ (withLift g s).2) ↔
      (e, s) ∈ familyGraph fun s ↦ (v s).2 := fun e ↦ by
    show e ∈ carrier _ ↔ e ∈ carrier _
    rw [carrier_withLift]
  have key : ∀ e h h', familyFrame hw ⟨(e, s), h⟩ = g ⟨(e, s), h'⟩ := fun e h h' ↦
    valueFrame_frameValue (plane_lift_le hv g hg _) (Option.some_injective _
      ((some_fieldValue _ _).trans (withLift_apply g ⟨(e, s), h'⟩))) _
  constructor
  · rintro ⟨e, h, rfl⟩
    exact ⟨e, (hmem e).1 h, Prod.ext rfl (key e h _)⟩
  · rintro ⟨e, h, rfl⟩
    exact ⟨e, (hmem e).2 h, Prod.ext rfl (key e _ h).symm⟩

include hg in
/-- **Long manifolds with lifts that are constant in time near the cuts** give families of strings
that come from long manifolds with structure. -/
theorem isMember_stringClass_liftString (hs : ∀ q, g (clampPoint hv q) = g q)
    (hcol : ∀ s₀, ∃ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ i, IsInvariantAt g ε s ((v s).1 i)) :
    (stringClass θ p).IsMember (liftString g) := by
  simp only [← funext (cutGraph_withLift hv g hg)]
  refine isMember_stringClass ⟨⟨⟨hv.1.1.1, hv.1.1.2.1, fun s ↦ ⟨(hv.1.1.2.2.1 s).1, fun i ↦ ?_⟩,
    isFamily_withLift hv g hg, fun s₀ R ↦ ?_⟩, fun s₀ ↦ ?_⟩, fun s e c h ↦ ?_⟩
  · have h := (hv.1.1.2.2.1 s).2 i
    intro e he heb
    rw [carrier_withLift] at he ⊢
    exact h e he heb
  · obtain ⟨C, hC⟩ := hv.1.1.2.2.2.2 s₀ R
    refine ⟨C, hC.mono fun s hs ↦ ?_⟩
    rwa [carrier_withLift]
  · obtain ⟨ε, hε, h⟩ := hcol s₀
    refine ⟨ε, hε, h.mono fun s hs i e c h₁ h₂ ↦ ?_⟩
    obtain ⟨h₃, h₄⟩ := hs i e c h₁ h₂
    by_cases h : (e, s) ∈ familyGraph fun s ↦ (v s).2
    · refine (withLift_apply g ⟨_, h₃.2 h⟩).trans (Eq.trans ?_ (withLift_apply g ⟨_, h⟩).symm)
      rw [h₄ h (h₃.2 h)]
    · exact (withLift_of_notMem g (h₃.not.2 h)).trans (withLift_of_notMem g h).symm
  · have key : ∀ e, (withLift g s).2 (timeMap (clampTime ((v s).1 0) ((v s).1 (Fin.last p))) e) =
        (withLift g s).2 e := fun e ↦ by
      have h₁ : (timeMap (clampTime ((v s).1 0) ((v s).1 (Fin.last p))) e, s) ∈
          (familyGraph fun s ↦ (v s).2) ↔ (e, s) ∈ familyGraph fun s ↦ (v s).2 :=
        mem_familyGraph_congr (v := fun s ↦ (v s).2) (v' := fun s ↦ (v s).2)
          (p := (timeMap (clampTime ((v s).1 0) ((v s).1 (Fin.last p))) e, s)) (p' := (e, s))
          (apply_timeMap_clampTime (hv.2 s) (hv.1.1.2.2.1 s).1 e)
      by_cases h : (e, s) ∈ familyGraph fun s ↦ (v s).2
      · refine (withLift_apply g ⟨_, h₁.2 h⟩).trans (Eq.trans ?_ (withLift_apply g ⟨_, h⟩).symm)
        exact congrArg (fun y ↦ some (frameValue θ (N + 1) y)) (hs ⟨(e, s), h⟩)
      · exact (withLift_of_notMem g (h₁.not.2 h)).trans (withLift_of_notMem g h).symm
    replace h : (e 0 ≤ (v s).1 0 ∧ e 0 + c ≤ (v s).1 0) ∨
      ((v s).1 (Fin.last p) ≤ e 0 ∧ (v s).1 (Fin.last p) ≤ e 0 + c) := h
    rw [← key e, ← key (e + _)]
    refine congrArg (withLift g s).2 ?_
    have h₀ : (v s).1 0 ≤ (v s).1 (Fin.last p) := (hv.1.1.2.2.1 s).1 (Fin.zero_le _)
    have hc : clampTime ((v s).1 0) ((v s).1 (Fin.last p)) (e 0 + c) =
        clampTime ((v s).1 0) ((v s).1 (Fin.last p)) (e 0) := by
      unfold clampTime
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [min_eq_right (h₂.trans h₀), min_eq_right (h₁.trans h₀), max_eq_left h₁, max_eq_left h₂]
      · rw [min_eq_left h₁, min_eq_left h₂]
    ext j
    by_cases hj : j = 0
    · simp [hj, timeMap, hc]
    · simp [hj, timeMap]

end Structures

/-! ### Free lifts -/

variable {Y : Type}

/-- Graphs in one euclidean space whose points over a set are closed there have this property in all
euclidean spaces. -/
theorem isClosed_of_stage {G : P → Set ((ℕ →₀ ℝ) × Y)} {M : ℕ}
    (hG : ∀ s, ∀ z ∈ G s, z.1 ∈ LinearMap.range (finiteCoordinates M)) {C : Set Y}
    (h : IsClosed {q : EuclideanSpace ℝ (Fin M) × P |
      ∃ y ∈ C, (finiteCoordinates M q.1, y) ∈ G q.2}) (N : ℕ) :
    IsClosed {q : EuclideanSpace ℝ (Fin N) × P |
      ∃ y ∈ C, (finiteCoordinates N q.1, y) ∈ G q.2} := by
  let W := (LinearMap.range (finiteCoordinates M)).comap (finiteCoordinates N)
  let f : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
    truncate M ∘ₗ Finsupp.lcoeFun ∘ₗ finiteCoordinates N
  have hf : Continuous f := LinearMap.continuous_of_finiteDimensional f
  convert (W.closed_of_finiteDimensional.preimage continuous_fst).inter
    (h.preimage ((hf.comp continuous_fst).prodMk continuous_snd)) using 1
  ext q
  have key : q.1 ∈ W → finiteCoordinates M (f q.1) = finiteCoordinates N q.1 := fun hq ↦
    finiteCoordinates_truncate hq
  constructor
  · rintro ⟨y, hy, hq⟩
    have hW : q.1 ∈ W := hG _ _ hq
    refine ⟨hW, y, hy, ?_⟩
    show (finiteCoordinates M (f q.1), y) ∈ G q.2
    rwa [key hW]
  · rintro ⟨hW, y, hy, hq⟩
    replace hq : (finiteCoordinates M (f q.1), y) ∈ G q.2 := hq
    exact ⟨y, hy, by rwa [key hW] at hq⟩

variable [TopologicalSpace Y] {η : C(Y, infiniteGrassmannian d)}

/-- **Long manifolds with continuous lifts** give families of strings with free lifts. -/
theorem isMember_freeClass (g : C(familyGraph fun s ↦ (v s).2, Y))
    (hg : ∀ q, η (g q) = frames θ₀ (familyFrame hv.1.1.2.2.2.1 q)) :
    (freeClass η p).IsMember (liftString g) := by
  refine ⟨?_, fun s ↦ ?_, fun N' C hC ↦ isClosed_of_stage
    (G := fun s ↦ (liftString g s).2) (M := N + 1) ?_ ?_ N'⟩
  · have h := isMember_stringClass_liftString (θ := ContinuousMap.id _) hv
      (((toFrames (ContinuousMap.id _)).comp η).comp g) hg
      (fun q ↦ congrArg (toFrames (ContinuousMap.id _)) ((hg _).trans ((congrArg (frames θ₀)
        (familyFrame_clampPoint hv q)).trans (hg q).symm))) fun s₀ ↦ by
          obtain ⟨ε, hε, h⟩ := hv.1.2 s₀
          refine ⟨ε, hε, h.mono fun s hs i e c h₁ h₂ ↦ ?_⟩
          obtain ⟨h₃, h₄⟩ := isInvariantAt_familyFrame hv.1.1.2.2.2.1 (hs i) e c h₁ h₂
          exact ⟨h₃, fun h h' ↦ congrArg (toFrames (ContinuousMap.id _)) ((hg _).trans
            ((congrArg (frames θ₀) (h₄ h h')).trans (hg _).symm))⟩
    convert h using 2 with s
    refine congrArg (Prod.mk (v s).1) ((restrict_mapGraph _ _ _ _).symm.trans
      (congrArg (GMTW.restrict · _ _) (Set.ext fun z ↦ ?_)))
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨_, ⟨e, he, rfl⟩, rfl⟩
  · rintro _ ⟨⟨e, he, rfl⟩, -⟩ _ ⟨⟨e', he', rfl⟩, -⟩ h
    obtain rfl : e = e' := finiteCoordinates_injective _ h
    rfl
  · rintro s _ ⟨⟨e, he, rfl⟩, -⟩
    exact ⟨e, rfl⟩
  · have hS : IsClosed (familyGraph fun s ↦ (v s).2) :=
      isClosed_of_closure_subset fun q hq ↦ hv.1.1.2.2.2.1.isClosed q hq trivial
    have ht : ∀ i, Continuous fun q : EuclideanSpace ℝ (Fin (N + 1)) × P ↦ (v q.2).1 i := fun i ↦
      (continuous_apply i).comp (hv.1.1.1.comp continuous_snd)
    have h₀ : Continuous fun q : EuclideanSpace ℝ (Fin (N + 1)) × P ↦ q.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_fst
    convert (hS.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage g.continuous)).inter
      ((isClosed_le (ht 0) h₀).inter (isClosed_le h₀ (ht (Fin.last p)))) using 1
    ext q
    constructor
    · rintro ⟨y, hy, ⟨e, he, h⟩, h'⟩
      obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h
      obtain rfl : q.1 = e := finiteCoordinates_injective _ h₁
      rw [mem_ofPred_eq, time_finiteCoordinates] at h'
      exact ⟨⟨_, hy, rfl⟩, h'⟩
    · rintro ⟨⟨q, hy, rfl⟩, h'⟩
      refine ⟨g q, hy, ⟨q.1.1, q.2, rfl⟩, ?_⟩
      rw [mem_ofPred_eq, time_finiteCoordinates]
      exact h'

/-- **The lift of a family of strings** is a continuous function on a long manifold. -/
theorem exists_lift {v : P → (Fin (p + 1) → ℝ) ×
      Member (kind (ContinuousMap.id (infiniteGrassmannian d)) (N + 1))}
    (hv : (straightClass (kind (ContinuousMap.id _) (N + 1)) d p).IsMember v)
    {x : P → (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × Y)} (hx : (freeClass η p).IsMember x)
    (hvx : ∀ s, cutGraph (ContinuousMap.id _) (v s) = ((x s).1, planeGraph η (x s).2)) :
    ∃ g : C(familyGraph fun s ↦ (v s).2, Y),
      (∀ q, η (g q) = frames (ContinuousMap.id _) (familyFrame hv.1.1.2.2.2.1 q)) ∧
      (∀ q, g (clampPoint hv q) = g q) ∧ liftString g = x := by
  have key : ∀ q : familyGraph fun s ↦ (v s).2, ∃ y,
      (finiteCoordinates (N + 1) (clampPoint hv q).1.1, y) ∈ (x q.1.2).2 ∧
        η y = frames (ContinuousMap.id _) (familyFrame hv.1.1.2.2.2.1 q) := fun q ↦ by
    have h : (finiteCoordinates (N + 1) (clampPoint hv q).1.1,
        familyFrame hv.1.1.2.2.2.1 (clampPoint hv q)) ∈
          (cutGraph (ContinuousMap.id _) (v q.1.2)).2 :=
      ⟨(mem_memberGraph_iff hv.1.1.2.2.2.1).2 ⟨_, (clampPoint hv q).2, rfl⟩, by
        rw [mem_ofPred_eq, time_finiteCoordinates]
        exact time_clampPoint hv q⟩
    rw [hvx, familyFrame_clampPoint] at h
    obtain ⟨⟨z, y⟩, hz, h⟩ := h
    obtain ⟨rfl, h₂⟩ := Prod.ext_iff.1 h
    exact ⟨y, hz, congrArg (frames (ContinuousMap.id _)) h₂⟩
  choose g hg hg' using key
  have huniq : ∀ (q : familyGraph fun s ↦ (v s).2) (y : Y),
      (finiteCoordinates (N + 1) (clampPoint hv q).1.1, y) ∈ (x q.1.2).2 → y = g q := fun q y hy ↦
    congrArg Prod.snd (hx.2.1 _ hy (hg q) rfl)
  have hgc : Continuous g := by
    refine continuous_iff_isClosed.2 fun C hC ↦ ?_
    have h := (hx.2.2 (N + 1) C hC).preimage
      (continuous_subtype_val.comp (continuous_clampPoint hv))
    convert h using 1
    ext q
    exact ⟨fun hq ↦ ⟨_, hq, hg q⟩, fun ⟨y, hy, hy'⟩ ↦ by rwa [mem_preimage, ← huniq q y hy']⟩
  refine ⟨⟨g, hgc⟩, hg', fun q ↦ ?_, funext fun s ↦ ?_⟩
  · refine huniq q _ ?_
    have h := hg (clampPoint hv q)
    rwa [clampPoint_of_mem hv (q := clampPoint hv q) (time_clampPoint hv q)] at h
  · have ht : (v s).1 = (x s).1 := congrArg Prod.fst (hvx s)
    refine Prod.ext ht (Set.ext fun z ↦ ⟨?_, fun hz ↦ ?_⟩)
    · rintro ⟨⟨e, he, rfl⟩, h⟩
      rw [mem_ofPred_eq, time_finiteCoordinates] at h
      have h' := hg ⟨(e, s), he⟩
      rwa [clampPoint_of_mem hv (q := ⟨(e, s), he⟩) h] at h'
    · have h : (z.1, toFrames (ContinuousMap.id _) (η z.2)) ∈
          (cutGraph (ContinuousMap.id _) (v s)).2 := by
        rw [hvx]
        exact ⟨z, hz, rfl⟩
      obtain ⟨h₁, h₂⟩ := h
      obtain ⟨e, he, h₃⟩ := (mem_memberGraph_iff hv.1.1.2.2.2.1).1 h₁
      have h₄ : z.1 = finiteCoordinates (N + 1) e := congrArg Prod.fst h₃
      refine ⟨⟨e, he, Prod.ext h₄ (huniq ⟨(e, s), he⟩ _ ?_)⟩, h₂⟩
      rw [mem_ofPred_eq, h₄, time_finiteCoordinates] at h₂
      rw [clampPoint_of_mem hv (q := ⟨(e, s), he⟩) h₂, ← h₄]
      exact hz

end ComparisonTheorems.StringFamilies

/-
Changes of mixed crossings in two diagrams of one link can be made in one diagram.
-/
import Canon.Lemmas.Checks.Splitting.GeneralPosition
import Canon.Lemmas.Checks.Splitting.TwoDiagrams
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Knot.Reparam

/-!
# A common diagram for two changes of crossings

Two plane diagrams of one link are given, with some crossings between different components in each
of them.  The link of the first diagram with its crossings changed and the link of the second
diagram with its crossings changed have diagrams that differ by changes of crossings between
different components, and these are at most as many as the given crossings.

## Main results

* `Checks.SplittingNumber.mixedCrossings`: the crossings between different components.
* `Checks.SplittingNumber.exists_twoDiagrams`: the two diagrams and their crossings, in general
  position.
* `Checks.SplittingNumber.exists_common_diagram`: the common diagram.
-/

open scoped Manifold ContDiff Topology
open Diagram Knot

namespace Checks.SplittingNumber

variable {n : ℕ}

/-- A diagram of a link with shifted parameters is a diagram of the link. -/
theorem isDiagramOf_shift {D : PlaneDiagram n} (c : Fin n → ℝ)
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf K) : (D.shift c).IsDiagramOf K := by
  obtain ⟨L, hKL, hL⟩ := h
  refine ⟨L.reparam (fun i t => t + c i) (fun i => contDiff_id.add contDiff_const) (fun i t => ?_)
    fun i t => by ring, hKL.trans (Link.isotopic_shift c fun i t => rfl),
    fun i t => hL.1 i (t + c i), fun i j s t hst hne =>
      hL.2 i j (s + c i) (t + c j) hst fun h' => hne ((PlaneDiagram.sameParam_add_iff c).1 h')⟩
  rw [((hasDerivAt_id' t).add_const (c i)).deriv]
  exact one_pos

/-- Changing crossings commutes with shifting the parameters. -/
theorem switch_shift (D : PlaneDiagram n) (c : Fin n → ℝ) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    (D.shift c).switch X = (D.switch X).shift c :=
  PlaneDiagram.ext (fun _ _ => rfl) fun i t => by
    rw [PlaneDiagram.switch_isOver_iff, D.crossings_shift]
    rfl

/-- The points of a plane diagram through which two different components pass. -/
def mixedCrossings (D : PlaneDiagram n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ i j s t, D i s = p ∧ D j t = p ∧ i ≠ j}

/-- They are crossings. -/
theorem mixedCrossings_subset (D : PlaneDiagram n) : mixedCrossings D ⊆ D.crossings := by
  rintro p ⟨i, j, s, t, h1, h2, h⟩
  exact ⟨i, j, s, t, h1, h2, fun h' => h h'.1⟩

/-- A component passes countably often through the crossings. -/
theorem countable_setOf_apply_mem (D : PlaneDiagram n) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P ⊆ D.crossings) (i : Fin n) : {t | D i t ∈ P}.Countable := by
  have h1 : {t | D i t ∈ P} = ⋃ p ∈ P, {t | D i t = p} := by
    ext t
    simp
  rw [h1]
  refine (D.finite_crossings.subset hP).countable.biUnion fun p hp => ?_
  obtain ⟨j, k, s, t, h2, h3, hne⟩ := hP hp
  refine ((Set.countable_range fun m : ℤ => s + m * (2 * Real.pi)).union
    (Set.countable_range fun m : ℤ => t + m * (2 * Real.pi))).mono fun u hu => ?_
  rcases D.sameParam_or_sameParam (h2.trans h3.symm) (hu.trans h2.symm) hne with
    ⟨-, m, hm⟩ | ⟨-, m, hm⟩
  · exact Or.inl ⟨m, by linarith⟩
  · exact Or.inr ⟨m, by linarith⟩

/-- After a suitable shift of the parameters, no component passes through chosen crossings of two
diagrams at the same parameter. -/
theorem exists_shift {D E : PlaneDiagram n} {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P ⊆ D.crossings) (hQ : Q ⊆ E.crossings) :
    ∃ θ : ℝ, ∀ i t, D i t ∈ P → E.shift (fun _ => θ) i t ∉ Q := by
  have h : (⋃ i : Fin n, Set.image2 (fun s t => t - s) {s | D i s ∈ P}
      {t | E i t ∈ Q}).Countable :=
    Set.countable_iUnion fun i =>
      (countable_setOf_apply_mem D hP i).image2 (countable_setOf_apply_mem E hQ i) _
  obtain ⟨θ, hθ⟩ := (h.dense_compl ℝ).nonempty
  refine ⟨θ, fun i t h1 h2 => hθ (Set.mem_iUnion.2 ⟨i, t, h1, t + θ, h2, by ring⟩)⟩

/-- The points of a finite set are apart from each other. -/
theorem eventually_le_dist {α : Type*} [MetricSpace α] {S : Set α} (hS : S.Finite) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ dist x y := by
  refine (Filter.eventually_all_finite hS).2 fun x _ => (Filter.eventually_all_finite hS).2
    fun y _ => ?_
  by_cases h : x = y
  · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
  · filter_upwards [Ioo_mem_nhdsGT (dist_pos.2 h)] with ε hε _
    exact hε.2.le

/-- If a map carries no point of bounded height over a finite set `P` over a finite set `Q`, then
this holds for small discs about the points of `P` and `Q`. -/
theorem eventually_lt_dist {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : Continuous Φ) {P Q : Set (EuclideanSpace ℝ (Fin 2))} (hP : P.Finite) (hQ : Q.Finite)
    {R : ℝ} (h : ∀ y : EuclideanSpace ℝ (Fin 3), |y 2| ≤ R → vertProj y ∈ P →
      vertProj (Φ y) ∉ Q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ q ∈ Q, ∀ y : EuclideanSpace ℝ (Fin 3), |y 2| ≤ R →
      dist (vertProj y) p ≤ ε → ε < dist (vertProj (Φ y)) q := by
  refine (Filter.eventually_all_finite hP).2 fun p hp => (Filter.eventually_all_finite hQ).2
    fun q hq => ?_
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) × ℝ => above x.1 x.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous.comp continuous_fst
    · exact continuous_snd
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 2) × ℝ =>
      max (dist x.1 p) (dist (vertProj (Φ (above x.1 x.2))) q) :=
    (continuous_fst.dist continuous_const).max
      ((vertProjL.continuous.comp (hΦ.comp h1)).dist continuous_const)
  obtain ⟨m, hm, hm'⟩ := ((isCompact_closedBall p 1).prod
    (isCompact_Icc (a := -R) (b := R))).exists_forall_le' h2.continuousOn (a := 0) fun x hx => by
      by_contra h3
      rw [not_lt, max_le_iff, dist_le_zero, dist_le_zero] at h3
      have h4 : vertProj (above x.1 x.2) = x.1 := by
        ext i
        fin_cases i <;> simp [above, vertProj]
      refine h (above x.1 x.2) (abs_le.2 ?_) (by rw [h4, h3.1]; exact hp) (by rw [h3.2]; exact hq)
      simpa [above] using hx.2
  filter_upwards [Ioo_mem_nhdsGT (lt_min hm one_pos)] with ε hε y hy hyp
  have h3 := hm' (vertProj y, y 2) ⟨hyp.trans (hε.2.le.trans (min_le_right _ _)), abs_le.1 hy⟩
  rw [above_vertProj] at h3
  rcases le_max_iff.1 h3 with h4 | h4
  · exact absurd (h4.trans hyp) (not_le.2 (hε.2.trans_le (min_le_left _ _)))
  · exact (hε.2.trans_le (min_le_left _ _)).trans_le h4

/-- **Two diagrams of one link.**  The mixed crossings of finitely many points in two diagrams of
one link can be chosen together, if no component passes through them at the same parameter. -/
theorem exists_twoDiagrams {D E : PlaneDiagram n}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsDiagramOf K) (hE : E.IsDiagramOf K) {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P ⊆ mixedCrossings D) (hQ : Q ⊆ mixedCrossings E)
    (hPQ : ∀ i t, D i t ∈ P → E i t ∉ Q) :
    ∃ T : TwoDiagrams n (P.ncard + Q.ncard), T.diagram = (fun b => cond b D E) ∧
      T.chosen true = P ∧ T.chosen false = Q ∧
        ∀ l, (T.branch l true).1 ≠ (T.branch l false).1 := by
  have hPc := hP.trans (mixedCrossings_subset D)
  have hQc := hQ.trans (mixedCrossings_subset E)
  have hPf := D.finite_crossings.subset hPc
  have hQf := E.finite_crossings.subset hQc
  obtain ⟨L, hKL, hL⟩ := hD
  obtain ⟨M, hKM, hM⟩ := hE
  obtain ⟨Φ₀, hΦ₀, rfl⟩ := (hKL.symm.trans hKM).exists_mapDiffeo
  -- the bound for the heights
  obtain ⟨B, hB⟩ := (isCompact_iUnion_range_of_periodic (fun i => (L.contDiff i).continuous)
    L.periodic).exists_bound_of_continuousOn
      (EuclideanSpace.proj (2 : Fin 3) : _ →L[ℝ] ℝ).continuous.continuousOn
  obtain ⟨Φ, hΦ, hΦL, hsep⟩ := exists_separating_diffeo hL Φ₀ hΦ₀ hM hPf hQf hPQ
    ((1 + 2 * ((P.ncard + Q.ncard : ℕ) : ℝ)) * B)
  have hΦc : Continuous Φ := Φ.continuous
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ⟨⟨hε, h1⟩, h2⟩, h3⟩ := (((hpos.and (eventually_le_dist D.finite_crossings)).and
    (eventually_le_dist E.finite_crossings)).and (eventually_lt_dist hΦc hPf hQf hsep)).exists
  have e1 : Fin P.ncard ≃ P := (hPf.to_subtype.equivFinOfCardEq (Nat.card_coe_set_eq P)).symm
  have e2 : Fin Q.ncard ≃ Q := (hQf.to_subtype.equivFinOfCardEq (Nat.card_coe_set_eq Q)).symm
  let e : Fin (P.ncard + Q.ncard) ≃ P ⊕ Q := finSumFinEquiv.symm.trans (Equiv.sumCongr e1 e2)
  have hbr : ∀ x : P ⊕ Q, ∃ b : Bool → Fin n × ℝ, (∀ s, (cond x.isLeft D E) (b s).1 (b s).2 =
      Sum.elim Subtype.val Subtype.val x) ∧ (b true).1 ≠ (b false).1 := by
    rintro (⟨p, hp⟩ | ⟨q, hq⟩)
    · obtain ⟨i, j, s, t, h4, h5, hij⟩ := hP hp
      exact ⟨fun b => cond b (i, s) (j, t), fun b => by cases b <;> assumption, hij⟩
    · obtain ⟨i, j, s, t, h4, h5, hij⟩ := hQ hq
      exact ⟨fun b => cond b (i, s) (j, t), fun b => by cases b <;> assumption, hij⟩
  choose br hbr1 hbr2 using hbr
  let T : TwoDiagrams n (P.ncard + Q.ncard) :=
    { diagram := fun b => cond b D E
      link := L
      diffeo := Φ
      det_pos := hΦ
      isProjectionOf_link := hL
      isProjectionOf_map := (Link.ext hΦL : L.mapDiffeo Φ = L.mapDiffeo Φ₀) ▸ hM
      side := fun l => (e l).isLeft
      point := fun l => Sum.elim Subtype.val Subtype.val (e l)
      branch := fun l => br (e l)
      branch_apply := fun l => hbr1 (e l)
      not_sameParam := fun l h => hbr2 (e l) h.1
      point_injective := fun l l' h h' => e.injective <| by
        rcases hl : e l with x | x <;> rcases hl' : e l' with y | y <;> rw [hl, hl'] at h h'
        · exact congrArg Sum.inl (Subtype.ext h')
        · exact absurd h (by simp)
        · exact absurd h (by simp)
        · exact congrArg Sum.inr (Subtype.ext h')
      radius := ε
      radius_pos := hε
      le_dist := fun l => by
        rcases e l with ⟨p, hp⟩ | ⟨q, hq⟩
        · exact fun c hc hcp => h1 c hc p (hPc hp) hcp
        · exact fun c hc hcq => h2 c hc q (hQc hq) hcq
      bound := (1 + 2 * ((P.ncard + Q.ncard : ℕ) : ℝ)) * B
      height_le := fun i t => mul_le_mul_of_nonneg_left
        (hB _ (Set.mem_iUnion.2 ⟨i, t, rfl⟩)) (by positivity)
      separated := fun l l' h h' => by
        rcases hl : e l with x | x <;> rcases hl' : e l' with y | y <;> rw [hl] at h <;>
          rw [hl'] at h'
        · exact absurd h' (by simp)
        · exact fun z hz hzx => h3 x.1 x.2 y.1 y.2 z hz hzx
        · exact absurd h (by simp)
        · exact absurd h (by simp) }
  have hT : ∀ l x, e l = x → T.side l = x.isLeft ∧
      T.point l = Sum.elim Subtype.val Subtype.val x := fun l x h => h ▸ ⟨rfl, rfl⟩
  refine ⟨T, rfl, Set.ext fun p => ⟨?_, fun hp => ⟨e.symm (Sum.inl ⟨p, hp⟩),
    hT _ _ (e.apply_symm_apply _)⟩⟩, Set.ext fun q => ⟨?_, fun hq => ⟨e.symm (Sum.inr ⟨q, hq⟩),
      hT _ _ (e.apply_symm_apply _)⟩⟩, fun l => hbr2 (e l)⟩
  · rintro ⟨l, h, rfl⟩
    rcases hl : e l with x | x
    · rw [(hT l _ hl).2]
      exact x.2
    · rw [(hT l _ hl).1] at h
      exact absurd h (by simp)
  · rintro ⟨l, h, rfl⟩
    rcases hl : e l with x | x
    · rw [(hT l _ hl).1] at h
      exact absurd h (by simp)
    · rw [(hT l _ hl).2]
      exact x.2

/-- **Changes of mixed crossings in two diagrams of one link can be made in one diagram.** -/
theorem exists_common_diagram {D E : PlaneDiagram n}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsDiagramOf K) (hE : E.IsDiagramOf K) {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P ⊆ mixedCrossings D) (hQ : Q ⊆ mixedCrossings E) :
    ∃ (F : PlaneDiagram n) (X : Set (EuclideanSpace ℝ (Fin 2))), X ⊆ mixedCrossings F ∧
      X.ncard ≤ P.ncard + Q.ncard ∧ (∀ L, (D.switch P).IsDiagramOf L → F.IsDiagramOf L) ∧
        ∀ L, (E.switch Q).IsDiagramOf L → (F.switch X).IsDiagramOf L := by
  obtain ⟨θ, hθ⟩ := exists_shift (hP.trans (mixedCrossings_subset D))
    (hQ.trans (mixedCrossings_subset E))
  have hQ' : Q ⊆ mixedCrossings (E.shift fun _ => θ) := fun q hq => by
    obtain ⟨i, j, s, t, h1, h2, hij⟩ := hQ hq
    refine ⟨i, j, s - θ, t - θ, ?_, ?_, hij⟩ <;> rwa [PlaneDiagram.shift_apply, sub_add_cancel]
  obtain ⟨T, hT, hTP, hTQ, hT'⟩ :=
    exists_twoDiagrams hD (isDiagramOf_shift (fun _ => θ) hE) hP hQ' hθ
  obtain ⟨F, X, h1, h2, h3⟩ := T.exists_switch
  rw [hT, hTP] at h1
  rw [hT, hTQ] at h2
  refine ⟨F, X, fun x hx => ?_, ?_, h1, fun L hL => h2 L ?_⟩
  · obtain ⟨l, hl, hl'⟩ := h3 x hx
    exact ⟨_, _, _, _, hl, hl', hT' l⟩
  · have h4 : X ⊆ (fun l => F (T.branch l true).1 (T.branch l true).2) '' Set.univ := fun x hx => by
      obtain ⟨l, hl, -⟩ := h3 x hx
      exact ⟨l, Set.mem_univ l, hl⟩
    refine (Set.ncard_le_ncard h4 (Set.toFinite _)).trans
      ((Set.ncard_image_le Set.finite_univ).trans ?_)
    rw [Set.ncard_univ, Nat.card_fin]
  · show ((E.shift fun _ => θ).switch Q).IsDiagramOf L
    rw [switch_shift]
    exact isDiagramOf_shift _ hL

end Checks.SplittingNumber

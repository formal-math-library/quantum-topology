/-
The crossing correspondence in stack coordinates.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.CapChart

/-!
# The crossing correspondence in stack coordinates

Let two chains lie in the chart of one word and agree in all members but that of index `a + 1`.
Then all their coordinates but that of the step `a` agree, and the chains so related to `L` are
given by the `u` with `(u - t) r = 0`, where `t` is the coordinate of `L` at `a` and `r` is the
equation of the cap at `a`: the diagonal together with the part over the locus of the cap.

## Main results

* `CautisKamnitzer.Chain.CrossRel.isStepCoord`: the other coordinates agree.
* `CautisKamnitzer.Chain.exists_crossRel_line_iff`: which lines give related chains.
* `CautisKamnitzer.Chain.exists_crossRel_iff`: the equation in the remaining coordinate.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule Matrix

variable {A : Type} [CommRing A] {N n a : ℕ} {w : ℕ → Fin 2}

/-- The next vector depends affinely on the coordinate. -/
theorem stepVector_eq_add (hn : n < N) (M : Matrix (Fin 2 × Fin N) (Fin n) A) (t u : A) :
    Chain.stepVector w hn M u = Chain.stepVector w hn M t +
      (u - t) • lift M (stack w hn.le) (height w n) (Pi.single (1 - w n) 1) := by
  rw [Chain.stepVector, Chain.stepVector, ← map_smul, ← map_add]
  congr 1
  funext c
  rcases eq_or_ne c (w n) with h | h
  · simp [Chain.stepValues, h, show w n ≠ 1 - w n by omega]
  · simp [Chain.stepValues, show c = 1 - w n by omega, show ¬ 1 - w n = w n by omega]

/-- An element of a member framed by the next stack is determined by its value on the new top
once it vanishes on the old stack. -/
theorem eq_smul_stepVector {hn : n < N} {S : Submodule A (Fin 2 × Fin N → A)}
    {M : Matrix (Fin 2 × Fin N) (Fin n) A} (hM : S.IsFrameMatrix (stack w hn.le) M) (t : A)
    {x : Fin 2 × Fin N → A} (hx : x ∈ S ⊔ span A {Chain.stepVector w hn M t})
    (h0 : x ∘ stack w hn.le = 0) :
    x = x (top (isStack_stack w hn) (w n)) • Chain.stepVector w hn M t := by
  have hv : Chain.stepVector w hn M t ∘ stack w hn.le = 0 := lift_comp (isStack_stack w hn) hM _
  obtain ⟨l, hl, y, hy, rfl⟩ := mem_sup.1 hx
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy
  have hl0 : l = 0 := hM.eq_zero_of_comp hl <| funext fun i => by
    have h1 := congrFun h0 i
    have h2 := congrFun hv i
    simp only [Function.comp_apply, Pi.zero_apply] at h1 h2
    simpa [h2] using h1
  subst hl0
  simp [Chain.stepVector, lift_top (isStack_stack w hn) hM, Chain.stepValues]

namespace Chain

/-- Chains related by a crossing in one stack chart have the same coordinates away from the step
that changes. -/
theorem CrossRel.isStepCoord {hn : n ≤ N} {L L' : Chain A N n} (h : CrossRel a L L')
    (hL' : L'.IsFramedBy (stackFrame w hn)) (ha : a + 2 ≤ n) {k : ℕ} (hk : k < n) (hka : k ≠ a)
    {t : A} (ht : IsStepCoord w (hk.trans_le hn) L t) :
    IsStepCoord w (hk.trans_le hn) L' t := by
  rcases eq_or_ne k (a + 1) with rfl | hk1
  · obtain ⟨t', M', hM', e'⟩ := exists_isStepCoord hL' hk
    obtain ⟨M, hM, e⟩ := ht
    refine ⟨M', hM', ?_⟩
    have hs := isStack_stack w (hk.trans_le hn)
    have hS : L.member (a + 1) ⊔ span A {stepVector w (hk.trans_le hn) M t} =
        L'.member (a + 1) ⊔ span A {stepVector w (hk.trans_le hn) M' t'} := by
      rw [← e, ← e', h (a + 2) ha (by omega)]
    have hv : stepVector w (hk.trans_le hn) M t = stepVector w (hk.trans_le hn) M' t' := by
      have hx := eq_smul_stepVector hM' t' (hS ▸ mem_sup_right (mem_span_singleton_self _))
        (lift_comp hs hM _)
      rwa [stepVector, lift_top hs hM, stepValues, if_pos rfl, one_smul] at hx
    have htt : t = t' := by
      have hp := congrFun hv (top hs (1 - w (a + 1)))
      simpa [stepVector, lift_top hs hM, lift_top hs hM', stepValues,
        show 1 - w (a + 1) ≠ w (a + 1) by omega] using hp
    rwa [htt]
  · obtain ⟨M, hM, e⟩ := ht
    refine ⟨M, h k hk.le (by omega) ▸ hM, ?_⟩
    rw [← h k hk.le (by omega), ← h (k + 1) hk (by omega)]
    exact e

/-- A chain related by a crossing to a framed chain is framed if its changed member is. -/
theorem CrossRel.isFramedBy {hn : n ≤ N} {L L' : Chain A N n} (h : CrossRel a L L')
    (hL : L.IsFramedBy (stackFrame w hn)) (ha : a + 1 ≤ n)
    (hP : (L'.member (a + 1)).IsFramed (stack w (ha.trans hn))) :
    L'.IsFramedBy (stackFrame w hn) :=
  isFramedBy_of_member fun k hk => (eq_or_ne k (a + 1)).elim (fun e => by subst e; exact hP)
    fun e => h k hk e ▸ hL.isFramed_member hk

/-- The vector `e` with `v_u = v_t + (u - t) e` lies in `L (a+2)` after multiplication by `δ` when
`δ` kills the equation of the cap. -/
theorem smul_lift_mem_member_iff {hn : n ≤ N} {L : Chain A N n}
    (hL : L.IsFramedBy (stackFrame w hn)) (ha : a + 2 ≤ n)
    {M₀ : Matrix (Fin 2 × Fin N) (Fin a) A}
    (hM₀ : (L.member a).IsFrameMatrix (stack w (show a ≤ N by omega)) M₀) {t₁ : A}
    (ht₁ : IsStepCoord w (show a + 1 < N by omega) L t₁) (δ : A) :
    δ • lift M₀ (stack w (show a ≤ N by omega)) (height w a) (Pi.single (1 - w a) 1) ∈
        L.member (a + 2) ↔ δ * capEquation w (show a < N by omega) M₀ t₁ = 0 := by
  obtain ⟨M₁, hM₁, e₁⟩ := ht₁
  have ha0 : a < N := by omega
  have ha1 : a + 1 < N := by omega
  let v₂ := stepVector w ha1 M₁ t₁
  let e := lift M₀ (stack w ha0.le) (height w a) (Pi.single (1 - w a) 1)
  have hs := isStack_stack w ha0
  have hs₁ := isStack_stack w ha1
  have hker := L.member_le_ker_shift_pow (k := a) (by omega)
  have hze : shift A N e ∈ L.member a := shift_lift_mem hM₀ hker ha0 _
  have he (c : Fin 2) : e (top hs c) = (Pi.single (1 - w a) 1 : Fin 2 → A) c :=
    lift_top hs hM₀ _ c
  have hv2p : v₂ (top hs (1 - w a)) = stepValues (w (a + 1)) t₁ (1 - w a) := by
    rw [show top hs (1 - w a) = top hs₁ (1 - w a) from Prod.ext rfl (Fin.ext (by
      show height w a (1 - w a) = height w (a + 1) (1 - w a)
      rw [height_succ, if_neg (by omega), add_zero]))]
    exact lift_top hs₁ hM₁ _ _
  have hsnoc : stack w ha1.le = Fin.snoc (stack w ha0.le) (top hs (w a)) := stack_succ w ha0
  constructor
  · intro hx
    have hx0 : (δ • e) ∘ stack w ha1.le = 0 := by
      rw [hsnoc]
      funext l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · simp [he, show w a ≠ 1 - w a by omega]
      · have := congrFun (lift_comp (α := (Pi.single (1 - w a) 1 : Fin 2 → A)) hs hM₀) i
        simp only [Function.comp_apply, Pi.zero_apply] at this
        simp [e, this]
    have hγ := eq_smul_stepVector hM₁ t₁ (e₁ ▸ hx) hx0
    set γ := (δ • e) (top hs₁ (w (a + 1)))
    have hδ : δ = γ * stepValues (w (a + 1)) t₁ (1 - w a) := by
      have h1 := congrFun hγ (top hs (1 - w a))
      rw [Pi.smul_apply, Pi.smul_apply, he, Pi.single_eq_same, smul_eq_mul, mul_one,
        smul_eq_mul] at h1
      exact h1.trans (congrArg (γ * ·) hv2p)
    have hγr := (smul_shift_stepVector_mem_iff hL ha hM₀ hM₁ γ t₁).1 (by
      rw [← map_smul, ← hγ, map_smul]
      exact smul_mem _ _ hze)
    rw [hδ, mul_right_comm, hγr, zero_mul]
  · intro hr
    have hz2 := (smul_shift_stepVector_mem_iff hL ha hM₀ hM₁ δ t₁).2 hr
    have hv20 : v₂ ∘ stack w ha1.le = 0 := lift_comp hs₁ hM₁ _
    rw [hsnoc] at hv20
    set μ := stepValues (w (a + 1)) t₁ (1 - w a) with hμ
    have hμe : (δ * μ) • e ∈ L.member (a + 2) := by
      have h1 : δ • v₂ = (δ * μ) • e := by
        have h0 : (δ • v₂) ∘ stack w ha0.le = 0 := funext fun l => by
          have h := congrFun hv20 l.castSucc
          simp only [Function.comp_apply, Fin.snoc_castSucc, Pi.zero_apply] at h
          simp [h]
        rw [eq_lift_of_shift_mem hs hM₀ hker ha0 (v := δ • v₂)
          (by rw [map_smul]; exact hz2) h0, ← map_smul]
        congr 1
        funext c
        rcases eq_or_ne c (w a) with rfl | hc
        · have h := congrFun hv20 (Fin.last a)
          simp only [Function.comp_apply, Fin.snoc_last, Pi.zero_apply] at h
          simp [h, show w a ≠ 1 - w a by omega]
        · simp [show c = 1 - w a by omega, hv2p]
      rw [← h1]
      exact smul_mem _ _ (e₁ ▸ mem_sup_right (mem_span_singleton_self _))
    rcases eq_or_ne (w (a + 1)) (w a) with hw | hw
    · rw [capEquation_of_eq hw] at hr
      rw [hμ, stepValues, if_neg (by omega)] at hμe
      rw [show δ = capEntry w ha0 M₀ * (δ * t₁) by linear_combination hr, ← smul_smul]
      exact smul_mem _ _ hμe
    · rwa [hμ, stepValues, if_pos (by omega), mul_one] at hμe

/-- **The chains related by a crossing.** A line of `z⁻¹ (L a) / L a` through `c v + δ e`, where `v`
spans `L (a+1)` and the vector has the value `1` somewhere off the stack of `L a`, is the member of
index `a + 1` of a chain related to `L` when `δ` kills the equation of the cap. -/
theorem exists_crossRel_line_iff {hn : n ≤ N} {L : Chain A N n}
    (hL : L.IsFramedBy (stackFrame w hn)) (ha : a + 2 ≤ n)
    {M₀ : Matrix (Fin 2 × Fin N) (Fin a) A}
    (hM₀ : (L.member a).IsFrameMatrix (stack w (show a ≤ N by omega)) M₀) {t t₁ : A}
    (ht : IsStepCoord w (show a < N by omega) L t)
    (ht₁ : IsStepCoord w (show a + 1 < N by omega) L t₁) (c δ : A) (p : Fin 2 × Fin N)
    {x : Fin 2 × Fin N → A}
    (hx : x = c • stepVector w (show a < N by omega) M₀ t +
      δ • lift M₀ (stack w (show a ≤ N by omega)) (height w a) (Pi.single (1 - w a) 1))
    (hp : x p = 1) :
    (∃ L' : Chain A N n, CrossRel a L L' ∧ L'.member (a + 1) = L.member a ⊔ span A {x}) ↔
      δ * capEquation w (show a < N by omega) M₀ t₁ = 0 := by
  rw [← smul_lift_mem_member_iff hL ha hM₀ ht₁ δ]
  obtain ⟨P₀, hP₀, e₀⟩ := ht
  obtain rfl := hP₀.unique hM₀
  obtain ⟨M₁, hM₁, e₁⟩ := id ht₁
  have ha0 : a < N := by omega
  have ha1 : a + 1 < N := by omega
  have hs := isStack_stack w ha0
  have hker := L.member_le_ker_shift_pow (k := a) (by omega)
  set v := stepVector w ha0 P₀ t with hv
  set e := lift P₀ (stack w ha0.le) (height w a) (Pi.single (1 - w a) 1)
  have hvmem : v ∈ L.member (a + 2) :=
    L.member_mono (Nat.le_succ (a + 1)) (e₀ ▸ mem_sup_right (mem_span_singleton_self _))
  have hx0 : x ∘ stack w ha0.le = 0 := funext fun i => by
    have h1 := congrFun (lift_comp hs hM₀ (stepValues (w a) t)) i
    have h2 := congrFun (lift_comp (α := (Pi.single (1 - w a) 1 : Fin 2 → A)) hs hM₀) i
    simp only [Function.comp_apply, Pi.zero_apply] at h1 h2
    simp [hx, hv, e, stepVector, h1, h2]
  constructor
  · rintro ⟨L', h, hP⟩
    have hxm : x ∈ L.member (a + 2) := by
      rw [h (a + 2) ha (by omega)]
      exact L'.member_mono (Nat.le_succ (a + 1)) (hP ▸ mem_sup_right (mem_span_singleton_self _))
    rw [← add_sub_cancel_left (c • v) (δ • e), ← hx]
    exact sub_mem hxm (smul_mem _ _ hvmem)
  · intro hδe
    have hr := (smul_lift_mem_member_iff hL ha hM₀ ht₁ δ).1 hδe
    have hz2 := (smul_shift_stepVector_mem_iff hL ha hM₀ hM₁ δ t₁).2 hr
    have hPframe := isFrameMatrix_extend hM₀ (p := p) hx0 hp
    have hPmem : IsMemberOfIndex (a + 1) (L.member a ⊔ span A {x}) :=
      ⟨IsFramed.projective_quotient ⟨_, hPframe⟩, fun q => by
        have := IsFramed.rankAtStalk_quotient ⟨_, hPframe⟩ q
        rwa [Fintype.card_fin, card_index] at this⟩
    have hzv2 : shift A N (stepVector w ha1 M₁ t₁) ∈ L.member (a + 1) :=
      L.map_shift_member (k := a + 1) (by omega)
        ⟨_, e₁ ▸ mem_sup_right (mem_span_singleton_self _), rfl⟩
    rw [e₀] at hzv2
    obtain ⟨l, hl, y, hy, hly⟩ := mem_sup.1 hzv2
    obtain ⟨b, rfl⟩ := mem_span_singleton.1 hy
    have hb : δ * b = 0 := by
      have h1 : (δ * b) • v ∈ L.member a := by
        have := sub_mem hz2 (smul_mem (L.member a) δ hl)
        rwa [← smul_sub, show shift A N (stepVector w ha1 M₁ t₁) - l = b • v by
          rw [← hly, add_sub_cancel_left], smul_smul] at this
      have h0 : ((δ * b) • v) ∘ stack w ha0.le = 0 := funext fun i => by
        simp [show v (stack w ha0.le i) = 0 from congrFun (lift_comp hs hM₀ _) i]
      have := congrFun (hM₀.eq_zero_of_comp h1 h0) (top hs (w a))
      simpa [hv, stepVector, lift_top hs hM₀, stepValues] using this
    obtain ⟨L', hL', hLk⟩ := L.exists_update ha hPmem le_sup_left
      (sup_le (L.member_mono (a.le_add_right 2)) ((span_singleton_le_iff_mem _ _).2
        (hx ▸ add_mem (smul_mem _ _ hvmem) hδe)))
      (by
        rw [Submodule.map_sup, map_span, Set.image_singleton]
        refine sup_le ?_ ((span_singleton_le_iff_mem _ _).2 ?_)
        · exact (map_mono (L.member_mono a.le_succ)).trans (L.map_shift_member (by omega))
        · rw [hx, map_add, map_smul, map_smul]
          exact add_mem (smul_mem _ _ (shift_lift_mem hM₀ hker ha0 _))
            (smul_mem _ _ (shift_lift_mem hM₀ hker ha0 _)))
      (by
        rw [show L.member (a + 2) = _ from e₁, Submodule.map_sup, map_span, Set.image_singleton]
        refine sup_le ((L.map_shift_member (by omega)).trans le_sup_left)
          ((span_singleton_le_iff_mem _ _).2 ?_)
        refine mem_sup.2 ⟨l, hl, (v p * b) • x, smul_mem _ _ (mem_span_singleton_self _), ?_⟩
        have hbp : b = b * (c * v p) := by
          have h1 : c * v p + δ * e p = 1 := by simpa [hx] using hp
          linear_combination (-b) * h1 + e p * hb
        rw [show (v p * b) • x = b • v by
          rw [hx, smul_add, smul_smul, smul_smul, show v p * b * δ = 0 by
            linear_combination v p * hb, zero_smul, add_zero,
            show v p * b * c = b by linear_combination -hbp]]
        exact hly)
    exact ⟨L', fun k hk hka => (hLk k hk hka).symm, hL'⟩

/-- **The equation of a crossing on a stack chart.** -/
theorem exists_crossRel_iff {hn : n ≤ N} {L : Chain A N n}
    (hL : L.IsFramedBy (stackFrame w hn)) (ha : a + 2 ≤ n)
    {M₀ : Matrix (Fin 2 × Fin N) (Fin a) A}
    (hM₀ : (L.member a).IsFrameMatrix (stack w (show a ≤ N by omega)) M₀) {t t₁ : A}
    (ht : IsStepCoord w (show a < N by omega) L t)
    (ht₁ : IsStepCoord w (show a + 1 < N by omega) L t₁) (u : A) :
    (∃ L' : Chain A N n, CrossRel a L L' ∧ IsStepCoord w (show a < N by omega) L' u) ↔
      (u - t) * capEquation w (show a < N by omega) M₀ t₁ = 0 := by
  have ha0 : a < N := by omega
  rw [← exists_crossRel_line_iff hL ha hM₀ ht ht₁ 1 (u - t) (top (isStack_stack w ha0) (w a))
    (x := stepVector w ha0 M₀ u) (by rw [one_smul]; exact stepVector_eq_add ha0 M₀ t u)
    (by rw [stepVector, lift_top (isStack_stack w ha0) hM₀, stepValues, if_pos rfl])]
  refine exists_congr fun L' => and_congr_right fun h => ?_
  rw [IsStepCoord, ← h a (by omega) (by omega)]
  exact ⟨fun ⟨Q, hQ, e⟩ => hQ.unique hM₀ ▸ e, fun e => ⟨M₀, hM₀, e⟩⟩

end Chain

end CautisKamnitzer

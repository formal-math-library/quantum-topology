import Canon.Bridge.Proofs.Knot.Movie.DiscChange
import Canon.Bridge.Proofs.Knot.Movie.MoveData
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.BigonDrawing

/-!
# Drawn Reidemeister moves between two times of a moving link

Two times of a moving link that differ over a disc, the windows holding a loop, a bigon or a
triangle, have drawings that differ by a Reidemeister move over a slightly larger disc.

## Main definitions

* `Canon.CurveFamily.HasMoveOver`.

## Main results

* `Canon.CurveFamily.IsChangedOver.hasMoveOver_one`,
  `Canon.CurveFamily.IsChangedOver.hasMoveOver_two`,
  `Canon.CurveFamily.IsChangedOver.hasMoveOver_three`.
-/

noncomputable section

open Set Function

namespace Canon

/-- Two differences of parameters taken from two intervals that no whole turn joins have the same
whole part. -/
theorem floor_sub_eq_of_forall_ne {a b a' b' u u' v v' : ℝ} (hu : u ∈ Icc a b)
    (hu' : u' ∈ Icc a b) (hv : v ∈ Icc a' b') (hv' : v' ∈ Icc a' b')
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a' b', ∀ k : ℤ, t ≠ s + k) : ⌊v - u⌋ = ⌊v' - u'⌋ := by
  have key : ∀ {x x' y y' : ℝ}, x ∈ Icc a b → x' ∈ Icc a b → y ∈ Icc a' b' → y' ∈ Icc a' b' →
      ∀ k : ℤ, (k : ℝ) ≤ y - x → (k : ℝ) ≤ y' - x' := by
    intro x x' y y' hx hx' hy hy' k hk
    by_contra! hlt
    set l := (y - x - k) / (y - x - (y' - x'))
    have hd : 0 < y - x - (y' - x') := by linarith
    have hl : l ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    have hmul : l * (y - x - (y' - x')) = y - x - k := div_mul_cancel₀ _ hd.ne'
    refine h ((1 - l) • x + l • x') ?_ ((1 - l) • y + l • y') ?_ k ?_
    · exact convex_Icc _ _ hx hx' (by linarith [hl.2]) hl.1 (by ring)
    · exact convex_Icc _ _ hy hy' (by linarith [hl.2]) hl.1 (by ring)
    · simp only [smul_eq_mul]
      linear_combination -hmul
  exact le_antisymm (Int.le_floor.2 (key hu hu' hv hv' _ (Int.floor_le _)))
    (Int.le_floor.2 (key hu' hu hv' hv _ (Int.floor_le _)))

/-- Two nonzero differences less than a turn and of one sign have the same whole part. -/
theorem floor_sub_eq_of_lt_iff {u u' v v' : ℝ} (h : |v - u| < 1) (h' : |v' - u'| < 1)
    (hlt : u < v ↔ u' < v') (hne : u ≠ v) (hne' : u' ≠ v') : ⌊v - u⌋ = ⌊v' - u'⌋ := by
  rw [abs_lt] at h h'
  have hz : ∀ {d : ℝ} (z : ℤ), (z : ℝ) ≤ d → d < z + 1 → ⌊d⌋ = z := fun z h₁ h₂ =>
    Int.floor_eq_iff.2 ⟨h₁, h₂⟩
  rcases lt_or_gt_of_ne hne with e | e
  · have e' := hlt.1 e
    rw [hz 0 (by push_cast; linarith) (by push_cast; linarith),
      hz 0 (by push_cast; linarith) (by push_cast; linarith)]
  · have e' : v' < u' := (lt_or_gt_of_ne hne').resolve_left fun e' => e.not_gt (hlt.2 e')
    rw [hz (-1) (by push_cast; linarith) (by push_cast; linarith),
      hz (-1) (by push_cast; linarith) (by push_cast; linarith)]

/-- The arcs of a triangle at its visits: the top one is above at the first two corners, the
bottom one below at the last two. -/
def triangleArc (x : Fin 3 × Bool) : Fin 3 :=
  (if x.2 then ![0, 0, 1] else ![1, 2, 2]) x.1

namespace CurveFamily

open LinkHomology

variable {F : CurveFamily} {σ τ : ℝ} {c : ℝ × ℝ} {r : ℝ} {ι : Type*}
  {A : ι → Fin F.numComponents × ℝ × ℝ}

/-- The two times have drawings that differ by a Reidemeister move over an open disc about the
closed one, off whose closure each component has a point, a third move pairing the places of its
crossings as `T` does. -/
def HasMoveOver (F : CurveFamily) {σ τ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (c : ℝ × ℝ) (r : ℝ) (T : Set ((ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  ∃ (r' : ℝ) (D D' : LinkDiagram) (V : D.Drawing (F.link hσ)) (V' : D'.Drawing (F.link hτ))
    (m : ReidemeisterMove D D'), roundDisc c r ⊆ openRoundDisc c r' ∧
      (∀ i, ∃ t, (F.link hσ).shadow i t ∉ closure (openRoundDisc c r') ∧
        (F.link hτ).shadow i t ∉ closure (openRoundDisc c r')) ∧
      m.IsDrawnOver V V' (openRoundDisc c r') ∧ m.PairsPlaces V V' T

/-- Without meetings in the windows the outer crossings are all crossings. -/
theorem IsOuterList.isCrossingList {C : Type*} {P : C × Bool → Fin F.numComponents × ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hP : F.IsOuterList σ A P)
    (hnone : ∀ p q, F.IsMeeting σ p q → ∀ m, ¬ OnWindow (A m) p) :
    (F.link hσ).IsCrossingList P :=
  CurveFamily.isCrossingList hσ hP.meet hP.height_lt hP.eq_of_sameParam fun p q hm hz =>
    hP.exists_of_meet p q (hnone p q hm) hm hz

namespace IsChangedOver

variable {hσ : σ ∈ Icc (0 : ℝ) 1} {hτ : τ ∈ Icc (0 : ℝ) 1} (hgσ : (F.link hσ).IsGeneric)
  (hgτ : (F.link hτ).IsGeneric) {C₀ : Type} [Finite C₀]
  {S : C₀ × Bool → Fin F.numComponents × ℝ} (hS : (F.link hσ).IsCrossingList S)
include hgσ hgτ hS

/-- A window without meetings that has one loop at the other time makes a first move. -/
theorem hasMoveOver_one {A : Unit → Fin F.numComponents × ℝ × ℝ}
    (h : F.IsChangedOver σ τ c r A) (hnone : ∀ p q, F.IsMeeting σ p q → ∀ m, ¬ OnWindow (A m) p)
    {R : Unit × Bool → Fin F.numComponents × ℝ}
    (hR : F.IsInnerList τ A (fun _ => ()) R) (T : Set ((ℝ × ℝ) × (ℝ × ℝ))) :
    F.HasMoveOver hσ hτ c r T := by
  obtain ⟨C, _, P, hP⟩ := h.exists_outerList hS
  obtain ⟨r', ε, hε, hKU, hPU, hend, hfree, himg, hout⟩ := h.exists_disc hσ hτ hP
  set U := openRoundDisc c r'
  let eq : Option C ≃ C ⊕ Unit := Equiv.optionEquivSumPUnit C
  have hQ₀ := h.symm.isCrossingList_sum hτ (h.outerList_right hP) hR
  have hQ : (F.link hτ).IsCrossingList (listSum P R ∘ Prod.map eq id) :=
    ⟨fun d => hQ₀.shadow_eq (eq d), fun d => hQ₀.height_lt (eq d),
      fun x y e => (eq.injective.prodMap injective_id) (hQ₀.eq_of_sameParam _ _ e),
      fun p q e e' => by
        obtain ⟨d, hd⟩ := hQ₀.exists_of_meet p q e e'
        obtain ⟨d, rfl⟩ := eq.surjective d
        exact ⟨d, hd⟩⟩
  obtain ⟨b, hb⟩ : ∃ b, (R ((), b)).2 < (R ((), !b)).2 := by
    rcases lt_or_gt_of_ne fun e => Bool.false_ne_true
      (congrArg Prod.snd (hR.eq_of_eq ((), false) ((), true) rfl e)) with e | e
    exacts [⟨false, e⟩, ⟨true, e⟩]
  have hi : (R ((), b)).1 = (A ()).1 := hR.comp _
  have hi' : (R ((), !b)).1 = (A ()).1 := hR.comp _
  have hu := hR.mem ((), b)
  have hv := hR.mem ((), !b)
  obtain ⟨hroom, -⟩ := hfree ()
  obtain ⟨D, D', V, V', M, hM⟩ := exists_isDrawnOver_one hσ hτ hgσ hgτ
    (U := U) (hP.isCrossingList hσ hnone) hQ (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun d => by
      show _ ↔ 0 < F.cross τ (P (d, true)) (P (d, false))
      rw [h.cross_eq (hP.off _) (hP.off _)])
    (fun d => ⟨h.plane_eq _ (hP.off (d, true)), hPU (d, true)⟩)
    (b := b) (i₀ := (A ()).1) (u := (R ((), b)).2) (v := (R ((), !b)).2)
    (Prod.ext hi rfl) (Prod.ext hi' rfl) hb (by linarith [hu.1, hv.2])
    (fun y hy => hR.circleGap_lt h hP.off (x := ((), b)) (y := ((), !b)) rfl
      (fun z _ => by
        rcases Bool.eq_or_eq_not z.2 b with e | e
        exacts [.inl (Prod.ext rfl e), .inr (Prod.ext rfl e)])
      hb (.inl y.1, y.2) (hy.trans hi.symm) (by simp))
    (fun t ht => hKU ((h.mem_right ((A ()).1, t)).2
      ⟨(), onWindow_of_mem ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩⟩))
    (w := (A ()).2.1 - ε) (w' := (A ()).2.2 + ε) (by linarith [hu.1]) (by linarith [hv.2])
    (by linarith [hv.2]) (by linarith [hu.1]) (hend () _ (.inl rfl)).2 (hend () _ (.inr rfl)).2
    himg fun i => by
      obtain ⟨t, h₁, h₂, h₃⟩ := hout i
      exact ⟨t, t, fun e => h₁ (subset_closure e), fun e => h₂ (subset_closure e), h₃⟩
  exact ⟨r', D, D', V, V', .one M, hKU,
    fun i => (hout i).imp fun t ht => ⟨ht.1, ht.2.1⟩, hM, trivial⟩

/-- Two windows without meetings whose strands meet twice at the other time, with opposite signs
and one above both times, make a second move. -/
theorem hasMoveOver_two {A : Bool → Fin F.numComponents × ℝ × ℝ}
    (h : F.IsChangedOver σ τ c r A) (hnone : ∀ p q, F.IsMeeting σ p q → ∀ m, ¬ OnWindow (A m) p)
    {R : Bool × Bool → Fin F.numComponents × ℝ} (hR : F.IsInnerList τ A Prod.snd R)
    (hlt : (R (false, true)).2 < (R (true, true)).2)
    (hopp : ¬ (0 < F.cross τ (R (false, true)) (R (false, false)) ↔
      0 < F.cross τ (R (true, true)) (R (true, false)))) (T : Set ((ℝ × ℝ) × (ℝ × ℝ))) :
    F.HasMoveOver hσ hτ c r T := by
  obtain ⟨C, _, P, hP⟩ := h.exists_outerList hS
  obtain ⟨r', ε, hε, hKU, hPU, hend, hfree, himg, hout⟩ := h.exists_disc hσ hτ hP
  set U := openRoundDisc c r'
  have hQ := h.symm.isCrossingList_sum hτ (h.outerList_right hP) hR
  have honly : ∀ (k β : Bool) (z : Bool × Bool), z.2 = β → z = (k, β) ∨ z = (!k, β) := by decide
  obtain ⟨D, D', V, V', M, hM⟩ := exists_two_isDrawnOver (U := U) hσ hτ hgσ hgτ
    (hP.isCrossingList hσ hnone) hQ (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun d => by
      show _ ↔ 0 < F.cross τ (P (d, true)) (P (d, false))
      rw [h.cross_eq (hP.off _) (hP.off _)])
    (fun d => ⟨h.plane_eq _ (hP.off (d, true)), hPU (d, true)⟩)
    (fun β => (hR.comp (true, β)).trans (hR.comp (false, β)).symm) (β := true) hlt hopp
    (fun k β hk y hy hne => hR.circleGap_lt h hP.off (x := (k, β)) (y := (!k, β)) rfl
      (honly k β) hk y hy hne)
    (fun β t ht => by
      refine hKU ((h.mem_right ((R (false, β)).1, t)).2 ⟨β, ?_⟩)
      rw [hR.comp (false, β)]
      exact onWindow_of_mem (uIcc_subset_Icc (hR.mem (false, β)) (hR.mem (true, β)) ht))
    (fun k β => by
      obtain ⟨w, hw, hwU, hwz⟩ := hR.exists_exit h hε (fun m t ht => (hend m t ht).2)
        (fun m => (hfree m).2) (x := (k, β)) (y := (!k, β)) rfl (honly k β) (by simp)
      refine ⟨w, fun e => by rw [← e] at hw; simp [listSum] at hw,
        ⟨fun e => ?_, fun e => ?_⟩, hwU, fun u hu y hy => ?_⟩
      · exact sub_pos.1 (pos_of_mul_pos_right hw (sub_pos.2 e).le)
      · exact sub_pos.1 (pos_of_mul_pos_left hw (sub_pos.2 e).le)
      · obtain ⟨d | z, β'⟩ := y
        · change SameParam (P (d, β')) _ at hy
          exact (plane_eq_of_sameParam (q := ((R (k, β)).1, u)) hy τ).trans
            (h.plane_eq _ (hP.off (d, β'))) ▸ hPU (d, β')
        · exact absurd hy (hwz (z, β') u hu))
    himg fun i => by
      obtain ⟨t, h₁, h₂, h₃⟩ := hout i
      exact ⟨t, t, fun e => h₁ (subset_closure e), fun e => h₂ (subset_closure e), h₃⟩
  exact ⟨r', D, D', V, V', .two M, hKU,
    fun i => (hout i).imp fun t ht => ⟨ht.1, ht.2.1⟩, hM, trivial⟩

/-- Three windows whose strands meet pairwise once at both times, along each in the opposite
orders, with the same signs, make a third move. -/
theorem hasMoveOver_three {A : Fin 3 → Fin F.numComponents × ℝ × ℝ}
    (h : F.IsChangedOver σ τ c r A) {R R' : Fin 3 × Bool → Fin F.numComponents × ℝ}
    (hR : F.IsInnerList σ A triangleArc R) (hR' : F.IsInnerList τ A triangleArc R')
    (hord : ∀ z, (R z).2 < (R (LinkDiagram.triangleVisits (0 : Fin 3) 1 2 z)).2 ↔
      (R' (LinkDiagram.triangleVisits (0 : Fin 3) 1 2 z)).2 < (R' z).2)
    {p : Fin 3 → Bool} (hp : ∀ k, decide (0 < F.cross σ (R (k, true)) (R (k, false))) = p k)
    (hp' : ∀ k, decide (0 < F.cross τ (R' (k, true)) (R' (k, false))) = p k)
    (hM : decide ((R (0, false)).2 < (R (2, true)).2) =
      ((decide ((R (0, true)).2 < (R (1, true)).2) == p 1) == p 2))
    (hB : decide ((R (1, false)).2 < (R (2, false)).2) =
      (decide ((R (0, true)).2 < (R (1, true)).2) == (p 0 == p 2)))
    {T : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hT : ∀ k, (F.plane (R (k, true)).1 (σ, (R (k, true)).2),
      F.plane (R' (k, true)).1 (τ, (R' (k, true)).2)) ∈ T) :
    F.HasMoveOver hσ hτ c r T := by
  classical
  obtain ⟨C, _, P, hP⟩ := h.exists_outerList hS
  obtain ⟨r', ε, hε, hKU, hPU, hend, hfree, himg, hout⟩ := h.exists_disc hσ hτ hP
  set U := openRoundDisc c r'
  set π₀ := LinkDiagram.triangleVisits (0 : Fin 3) 1 2 with hπ₀
  set π := LinkDiagram.triangleVisits (Sum.inr 0 : C ⊕ Fin 3) (.inr 1) (.inr 2) with hπ
  have harc : ∀ z, triangleArc (π₀ z) = triangleArc z := by decide
  have hmove : ∀ z, π₀ z ≠ z := by decide
  have honly : ∀ x z, triangleArc z = triangleArc x → z = x ∨ z = π₀ x := by decide
  have hinv : ∀ z, π₀ (π₀ z) = z := by decide
  have hinl : ∀ d β, π (Sum.inl d, β) = (Sum.inl d, β) := fun d β => by
    simp [hπ, LinkDiagram.triangleVisits, Equiv.swap_apply_of_ne_of_ne]
  have hinr : ∀ z : Fin 3 × Bool, π (Sum.inr z.1, z.2) = (Sum.inr (π₀ z).1, (π₀ z).2) := fun z => by
    obtain ⟨k, β⟩ := z
    fin_cases k <;> cases β <;>
      simp [hπ, hπ₀, LinkDiagram.triangleVisits, Equiv.swap_apply_of_ne_of_ne]
  have hcases : ∀ x, π x ≠ x → ∃ z : Fin 3 × Bool, x = (Sum.inr z.1, z.2) := by
    rintro ⟨d | k, β⟩ hx
    exacts [absurd (hinl d β) hx, ⟨(k, β), rfl⟩]
  have hQ := h.isCrossingList_sum hσ hP hR
  have hQ' := h.symm.isCrossingList_sum hτ (h.outerList_right hP) hR'
  let p' : C ⊕ Fin 3 → Bool := Sum.elim
    (fun d => decide (0 < F.cross σ (P (d, true)) (P (d, false)))) p
  obtain ⟨D, D', V, V', m, hm, hpairs⟩ := exists_isDrawnOver_three hσ hτ
      (c₁ := (Sum.inr 0 : C ⊕ Fin 3))
    (c₂ := .inr 1) (c₃ := .inr 2) (by simp) (by simp) (by simp) hQ hgσ hQ' hgτ
    (fun x => by
      obtain ⟨d | k, β⟩ := x
      exacts [rfl, (hR'.comp (k, β)).trans (hR.comp (k, β)).symm])
    (fun x => by
      obtain ⟨d | k, β⟩ := x
      · rw [← hπ, hinl]
      · rw [← hπ, hinr (k, β)]
        show (R (π₀ (k, β))).1 = (R (k, β)).1
        rw [hR.comp, hR.comp, harc])
    (p := p') (fun x => by cases x with | inl d => rfl | inr k => exact hp k)
    (fun x => by
      cases x with
      | inl d =>
        show decide (0 < F.cross τ (P (d, true)) (P (d, false))) = decide _
        rw [h.cross_eq (hP.off _) (hP.off _)]
      | inr k => exact hp' k)
    (fun x hx hlt => by
      obtain ⟨z, rfl⟩ := hcases x hx
      rw [← hπ, hinr] at hlt ⊢
      exact ⟨(hR.comp (π₀ z)).trans ((congrArg (fun m => (A m).1) (harc z)).trans
        (hR.comp z).symm), fun y hy hne => hR.circleGap_lt h hP.off (harc z) (honly z)
            hlt y hy hne⟩)
    hM hB
    (fun x y hxy hne => by
      obtain ⟨d | k, β⟩ := x <;> obtain ⟨d' | k', β'⟩ := y
      · rw [← hπ, hinl, hinl]
        rfl
      · rw [← hπ, hinl, hinr (k', β')]
        refine floor_sub_eq_of_forall_ne (left_mem_Icc.2 le_rfl) (left_mem_Icc.2 le_rfl)
          (hR.mem (k', β')) (harc (k', β') ▸ hR'.mem (π₀ (k', β'))) fun s hs t ht l hl => ?_
        obtain rfl : s = (P (d, β)).2 := le_antisymm hs.2 hs.1
        exact hP.off (d, β) (triangleArc (k', β'))
          ((onWindow_of_mem ht).congr ⟨(hR.comp (k', β')).symm.trans hxy.symm, -l, by
            push_cast; simp only [hl]; ring⟩)
      · rw [← hπ, hinl, hinr (k, β)]
        refine floor_sub_eq_of_forall_ne (hR.mem (k, β))
          (harc (k, β) ▸ hR'.mem (π₀ (k, β))) (left_mem_Icc.2 le_rfl) (left_mem_Icc.2 le_rfl)
          fun s hs t ht l hl => ?_
        obtain rfl : t = (P (d', β')).2 := le_antisymm ht.2 ht.1
        exact hP.off (d', β') (triangleArc (k, β))
          ((onWindow_of_mem hs).congr ⟨(hR.comp (k, β)).symm.trans hxy, l, hl⟩)
      · rw [← hπ, hinr (k, β), hinr (k', β')]
        show ⌊(R (k', β')).2 - (R (k, β)).2⌋ = ⌊(R' (π₀ (k', β'))).2 - (R' (π₀ (k, β))).2⌋
        set z := (k, β)
        set z' := (k', β')
        have hm₁ := hR.mem z
        have hm₂ := harc z ▸ hR'.mem (π₀ z)
        have hm₁' := hR.mem z'
        have hm₂' := harc z' ▸ hR'.mem (π₀ z')
        by_cases he : triangleArc z' = triangleArc z
        · have hz' : z' = π₀ z := (honly z z' he).resolve_left fun e => hne (by
            simp only [z, z'] at e
            cases e
            rfl)
          have hm₁'' : (R (π₀ z)).2 ∈ Icc (A (triangleArc z)).2.1 (A (triangleArc z)).2.2 :=
            harc z ▸ hR.mem _
          rw [hz', hinv]
          have hm₂'' := hR'.mem z
          have hlen := h.lt_add_one (triangleArc z)
          refine floor_sub_eq_of_lt_iff
            (abs_lt.2 ⟨by linarith [hm₁.2, hm₁''.1], by linarith [hm₁.1, hm₁''.2]⟩)
            (abs_lt.2 ⟨by linarith [hm₂.2, hm₂''.1], by linarith [hm₂.1, hm₂''.2]⟩)
            (hord z) (fun e => hmove z (hR.eq_of_eq _ _ (harc z).symm e).symm)
            fun e => hmove z (hR'.eq_of_eq _ _ (harc z) e)
        · refine floor_sub_eq_of_forall_ne hm₁ hm₂ hm₁' hm₂' fun s hs t ht l hl => he ?_
          exact h.eq_of_onWindow _ _ _ (onWindow_of_mem ht) ((onWindow_of_mem hs).congr
            ⟨(hR.comp z).symm.trans (hxy.trans (hR.comp z')), l, hl⟩))
    (B := U)
    (fun d hd => by
      obtain ⟨k, rfl⟩ : ∃ k, d = Sum.inr k := by
        rcases hd with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      exact ⟨hKU ((h.mem_left (R (k, true))).2 ⟨_, hR.onWindow _⟩),
        hKU ((h.mem_right (R' (k, true))).2 ⟨_, hR'.onWindow _⟩)⟩)
    (fun d hd => by
      cases d with
      | inl d => exact ⟨hPU (d, true), (h.plane_eq _ (hP.off (d, true))).symm⟩
      | inr k => exact absurd (by fin_cases k <;> simp) hd)
    (fun x hx u hu => by
      obtain ⟨z, rfl⟩ := hcases x hx
      rw [← hπ, hinr] at hu
      refine hKU ((h.mem_left ((R z).1, u)).2 ⟨triangleArc z, ?_⟩)
      rw [hR.comp]
      exact onWindow_of_mem (uIcc_subset_Icc (hR.mem z) (harc z ▸ hR.mem (π₀ z)) hu))
    (fun x hx u hu => by
      obtain ⟨z, rfl⟩ := hcases x hx
      rw [← hπ, hinr] at hu
      refine hKU ((h.mem_right ((R' z).1, u)).2 ⟨triangleArc z, ?_⟩)
      rw [hR'.comp]
      exact onWindow_of_mem (uIcc_subset_Icc (hR'.mem z) (harc z ▸ hR'.mem (π₀ z)) hu))
    (fun x hx => by
      obtain ⟨z, rfl⟩ := hcases x hx
      obtain ⟨w, hw, hwU, hwz⟩ := hR.exists_exit h hε (fun m t ht => (hend m t ht).1)
        (fun m => (hfree m).2) (harc z) (honly z) (hmove z).symm
      rw [← hπ, hinr]
      refine ⟨w, hw, hwU, fun y hy u hu hyu => ?_⟩
      obtain ⟨y, rfl⟩ := hcases y hy
      exact hwz y u hu hyu)
    (fun x hx => by
      obtain ⟨z, rfl⟩ := hcases x hx
      obtain ⟨w, hw, hwU, hwz⟩ := hR'.exists_exit h hε (fun m t ht => (hend m t ht).2)
        (fun m => (hfree m).2) (harc z) (honly z) (hmove z).symm
      rw [← hπ, hinr]
      refine ⟨w, hw, hwU, fun y hy u hu hyu => ?_⟩
      obtain ⟨y, rfl⟩ := hcases y hy
      exact hwz y u hu hyu)
    (fun i => by
      obtain ⟨t, h₁, -, h₃⟩ := hout i
      exact ⟨t, t, fun e => h₁ (subset_closure ((congrFun (link_shadow hσ i) t).symm ▸ e)), h₃⟩)
    himg
  refine ⟨r', D, D', V, V', m, hKU, fun i => (hout i).imp fun t ht => ⟨ht.1, ht.2.1⟩, hm, ?_⟩
  refine hpairs.mono fun q hq => ?_
  obtain ⟨d, hd, rfl⟩ := hq
  obtain ⟨k, rfl⟩ : ∃ k, d = Sum.inr k := by
    rcases hd with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  exact hT k

end IsChangedOver

end CurveFamily

end Canon

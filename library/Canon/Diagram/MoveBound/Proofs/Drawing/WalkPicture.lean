/-
The marking of a picture in the order of a sketched walk.
-/
import Canon.Lemmas.Diagram.SlotMarking
import Canon.Lemmas.LowDimensionalTopology.Drawing.Passage
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Pictured
import Canon.Lemmas.LowDimensionalTopology.Drawing.SketchWalk

/-!
# Pictures of walks and their marking

A picture of grid data in the order of the walk of a sketch passes the crossings at times that
grow with their numbers, and the code of the sketch marks it.

## Main definitions and results

* `LowDimensionalTopology.IsWalkPicture`: a picture in the order of the walk of a sketch.
* `LowDimensionalTopology.IsWalkPicture.exists_marking`: the marking.
-/

open Real Set Grid.RoundStair Diagram Diagram.PlaneDiagram Diagram.PD
open scoped Real

noncomputable section

namespace LowDimensionalTopology

open GridPicture

variable {P : PD} {o : P.Orientation} {s : Sketch P.numCrossings} {m N n : ℕ}
  {d : Fin m → P.Dart} {Z : ℤ → ℝ × ℝ} {C : ℤ → Prop} {j : ℤ → ℤ} {off : Fin m → ℤ}
  {A B : ℤ → ℝ} {K cc : ℝ} {D : PlaneDiagram 1}

/-- The picture `D` of the data `A`, `B` follows the walk of the sketch `s` along the traversal
`d`, every vertical part passing over. -/
structure IsWalkPicture (s : Sketch P.numCrossings) (d : Fin m → P.Dart) (N n : ℕ)
    (Z : ℤ → ℝ × ℝ) (C : ℤ → Prop) (j : ℤ → ℤ) (off : Fin m → ℤ) (A B : ℤ → ℝ) (K cc : ℝ)
    (D : PlaneDiagram 1) : Prop where
  /-- The corners are numbered. -/
  turns : IsTurns N n Z C j
  /-- The crossings are no corners. -/
  nonCorner : ∀ t, ¬ C (off t)
  /-- The crossings come in order. -/
  off_mono : StrictMono off
  /-- They lie in one period. -/
  off_mem : ∀ t, 0 ≤ off t ∧ off t < N
  /-- The walk passes the crossings in the directions of the darts. -/
  towards : ∀ t, Z (off t) = s.pos (d t).1 ∧
    Towards ((d t).2 - s.top (d t).1) (Z (off t)) (Z (off t + 1))
  /-- The segments cross only at the crossings. -/
  crosses : ∀ q p, Crosses (turnX Z j) (turnY Z j) q p →
    (turnX Z j q, turnY Z j (p + 1)) ∈ range s.pos
  /-- Different columns. -/
  fst_inj : ∀ q q', turnX Z j q = turnX Z j q' → (n : ℤ) ∣ q - q'
  /-- Different rows. -/
  snd_inj : ∀ q q', turnY Z j q = turnY Z j q' → (n : ℤ) ∣ q - q'
  /-- The data stand in the order of the walk. -/
  inOrder : InOrder Z j A B
  /-- The period is positive. -/
  pos : 0 < n
  /-- The data are loose. -/
  loose : IsLoose n K A B
  /-- The rounding is small. -/
  small : IsSmall K cc
  /-- The rounding is positive. -/
  rounding_pos : 0 < cc
  /-- The picture runs along the rounded curve. -/
  curve_eq : ∀ u, D 0 u = curve n A B cc u
  /-- The parts of the higher level pass over. -/
  over : ∀ q p τ σ, IsCrossingAt cc A B q p τ σ →
    ((D.IsOver 0 (τ * (π / n)) ↔ gridLevel (2 * p + 1) < gridLevel (2 * q)) ∧
      (D.IsOver 0 (σ * (π / n)) ↔ gridLevel (2 * q) < gridLevel (2 * p + 1)))

/-- The unit vector of a direction. -/
private def dirVel (r : ZMod 4) : EuclideanSpace ℝ (Fin 2) := !₂[(dirVec r).1, (dirVec r).2]

/-- Neighbouring directions. -/
private theorem planeDet_dirVel (r : ZMod 4) :
    planeDet (dirVel r) (dirVel (r + 1)) = 1 ∧ planeDet (dirVel r) (dirVel (r + 3)) = -1 := by
  have hr : ∀ r : ZMod 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide
  rcases hr r with rfl | rfl | rfl | rfl <;> simp +decide [dirVel, dirVec, planeDet]

/-- **The marking of a picture of a walk.**  The code marks the picture at times of the
passages. -/
theorem IsWalkPicture.exists_marking [NeZero m] (hW : IsWalkPicture s d N n Z C j off A B K cc D)
    (hloops : P.loops = 0) (hc : 0 < P.numCrossings)
    (hover_eq : ∀ c, P.oddOver c = decide (s.top c = 1 ∨ s.top c = 3))
    {slot : P.Dart → Fin m}
    (hx : ∀ x, x = d (slot x) ∧ o.out x = true ∨ x = P.opp (d (slot x)) ∧ o.out x = false)
    (hslot : ∀ t, slot (d t) = t ∧ slot (P.opp (d t)) = t)
    (hslot_opp : ∀ x, slot (P.opp x) = slot x) (hfst : ∀ x, (d (slot x)).1 = x.1)
    (hedge : ∀ t, P.edge (d t) = P.opp (d (t + 1))) :
    ∃ T : Fin m → ℝ, (∀ t, IsPassage Z j A B cc (off t) (T t)) ∧
      P.IsMarking o D (fun _ => 0) fun x => T (slot x) * (π / n) := by
  obtain ⟨hT, hnC, hoffm, hoffb, hoff, hX, hainj, hbinj, hO, hn, hl, hsmall, hcc, hcur, hover⟩ := hW
  have hoppopp : ∀ x, P.opp (P.opp x) = x := fun x => by
    simp [PD.opp, show (2 : ZMod 4) + 2 = 0 from rfl, add_assoc]
  have hfour : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 0 + 2 ∨ a = 1 + 2 := by decide
  -- the two passages through every crossing
  have hkind := fun t => hT.exists_part_of_towards (hnC t) (hoff t).2
  let vert : P.Dart → Prop := fun x =>
    x.2 - s.top x.1 = 0 ∨ x.2 - s.top x.1 = 2
  have hvert : ∀ x, vert (d (slot x)) ↔ vert x := by
    have h2 : ∀ a : ZMod 4, (a + 2 = 0 ∨ a + 2 = 2) ↔ (a = 0 ∨ a = 2) := by decide
    intro x
    rcases hx x with ⟨e, -⟩ | ⟨e, -⟩ <;> conv_rhs => rw [e]
    simp only [vert, PD.opp, add_sub_right_comm, h2]
  have hdiff : ∀ c, slot (c, 0) ≠ slot (c, 1) := by
    intro c he
    rcases hx (c, 0) with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hx (c, 1) with ⟨e', -⟩ | ⟨e', -⟩ <;>
      rw [← he] at e'
    · exact absurd (congrArg Prod.snd (e.trans e'.symm)) (by simp +decide)
    · exact absurd (congrArg Prod.snd (e'.trans (congrArg P.opp e.symm))) (by simp +decide [PD.opp])
    · exact absurd (congrArg Prod.snd (e.trans (congrArg P.opp e'.symm))) (by simp +decide [PD.opp])
    · exact absurd (congrArg Prod.snd (e.trans e'.symm)) (by simp +decide)
  have hZ : ∀ x, Z (off (slot x)) = s.pos x.1 := fun x => (hoff _).1.trans (congrArg s.pos (hfst x))
  have hpair : ∀ c, ∃ tv th q p τ σ, (tv = slot (c, 0) ∧ th = slot (c, 1) ∨
      th = slot (c, 0) ∧ tv = slot (c, 1)) ∧ IsCrossingAt cc A B q p τ σ ∧
      Z (off tv) = (turnX Z j q, turnY Z j (p + 1)) ∧
      IsPassage Z j A B cc (off tv) τ ∧ IsPassage Z j A B cc (off th) σ := by
    intro c
    have hpar : ∀ a : ZMod 4, (0 - a = 0 ∨ 0 - a = 2) ↔ ¬ (1 - a = 0 ∨ 1 - a = 2) := by decide
    have h01 : vert (c, 0) ↔ ¬ vert (c, 1) := hpar _
    have main : ∀ x y : P.Dart, x.1 = c → y.1 = c → vert x → ¬ vert y →
        ∃ q p τ σ, IsCrossingAt cc A B q p τ σ ∧
          Z (off (slot x)) = (turnX Z j q, turnY Z j (p + 1)) ∧
          IsPassage Z j A B cc (off (slot x)) τ ∧ IsPassage Z j A B cc (off (slot y)) σ := by
      intro x y hxc hyc hxv hyv
      obtain ⟨q, hq⟩ := ((hkind (slot x)).resolve_right fun g => g.1 ((hvert x).2 hxv)).2
      obtain ⟨p, hp⟩ := ((hkind (slot y)).resolve_left fun g => hyv ((hvert y).1 g.1)).2
      obtain ⟨τ, σ, h1, h2, h3⟩ := exists_isPassage hT hO hl hsmall hcc hq hp
        (by rw [hZ, hZ, hxc, hyc])
      refine ⟨q, p, τ, σ, h1, Prod.ext ((hT.strictly_of_part q).1 hq.1 hq.2).1 ?_, h2, h3⟩
      rw [hZ, hxc, ← hyc, ← hZ y]
      exact ((hT.strictly_of_part p).2 hp.1 hp.2).1
    by_cases h0 : vert (c, 0)
    · obtain ⟨q, p, τ, σ, h⟩ := main _ _ rfl rfl h0 (h01.1 h0)
      exact ⟨_, _, q, p, τ, σ, Or.inl ⟨rfl, rfl⟩, h⟩
    · obtain ⟨q, p, τ, σ, h⟩ := main (c, 1) (c, 0) rfl rfl (not_not.1 fun g => h0 (h01.2 g)) h0
      exact ⟨_, _, q, p, τ, σ, Or.inr ⟨rfl, rfl⟩, h⟩
  choose T hTt using fun t => show ∃ τ, IsPassage Z j A B cc (off t) τ by
    obtain ⟨tv, th, q, p, τ, σ, hw, -, -, h1, h2⟩ := hpair (d t).1
    have : t = tv ∨ t = th := by
      have ht : t = slot (d t) := (hslot t).1.symm
      generalize hz : d t = z at hw ht
      obtain ⟨c, a⟩ := z
      rcases (hfour a) with
        rfl | rfl | rfl | rfl
      on_goal 3 => rw [show ((c, 0 + 2) : P.Dart) = P.opp (c, 0) from rfl, hslot_opp] at ht
      on_goal 4 => rw [show ((c, 1 + 2) : P.Dart) = P.opp (c, 1) from rfl, hslot_opp] at ht
      all_goals rcases hw with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2, ht]
    rcases this with rfl | rfl
    exacts [⟨τ, h1⟩, ⟨σ, h2⟩]
  have hπn : (0 : ℝ) < π / n := div_pos pi_pos (Nat.cast_pos.2 hn)
  have h2π : 2 * (n : ℝ) * (π / n) = 2 * π := by field_simp
  set p₀ : Fin m → ℝ := fun t => T t * (π / n) with hp₀
  have hTlt : ∀ t t', t < t' → T t < T t' := fun t t' h =>
    (hTt t).lt (hTt t') hT hO hsmall hcc (hoffm h)
  have hTwin : ∀ t t', T t < T t' + 2 * n := fun t t' =>
    (hTt t).lt ((hTt t').add_period hT hl) hT hO hsmall hcc
      (by have := hoffb t; have := hoffb t'; omega)
  -- the direction of the picture at a passage
  have hvel : ∀ t, ∃ μ : ℝ, 0 < μ ∧
      deriv (D 0) (p₀ t) = μ • dirVel ((d t).2 - s.top (d t).1) := fun t => by
    rw [funext hcur]
    exact (hTt t).velocity hT hO hl hn hsmall hcc (hoff t).2
  have hone : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
  set par : P.Dart → ℝ := fun x => p₀ (slot x) with hpar
  have hm : P.IsMarking o D (fun _ => 0) par := by
    refine PD.isMarking_of_slots (p := p₀) (fun t t' h => mul_lt_mul_of_pos_right (hTlt t t' h) hπn)
      (fun t t' => ?_) (fun u v huv hne => ?_) (slot := slot) hslot_opp (fun c => ⟨?_, hdiff c⟩)
      (fun c => ?_) (fun c => ?_) (fun c c' h => ?_) (fun t => ?_) (fun x hxo => ?_) hloops hc
    · have := hTwin t t'
      simp only [hp₀]
      nlinarith
    · rw [hcur, hcur] at huv
      rcases sameParam_or_crossingAt hl hn hsmall hcc huv with hk | ⟨q, p, τ, σ, hcase, hx⟩
      · exact absurd ⟨rfl, hk⟩ hne
      obtain ⟨c, hc'⟩ := hX q p ((hO.crosses_iff q p).1 hx.crosses)
      obtain ⟨tv, th, q', p', τ', σ', hw, hx', hpt, h1, h2⟩ := hpair c
      have hv : Z (off tv) = s.pos c := by
        rcases hw with ⟨e, -⟩ | ⟨-, e⟩ <;> rw [e, hZ]
      rw [hpt, hc', Prod.mk.injEq] at hv
      obtain ⟨l, hl1⟩ := hainj _ _ hv.1.symm
      obtain ⟨l', hl2⟩ := hbinj _ _ hv.2.symm
      obtain rfl : q = q' + n * l := by omega
      obtain rfl : p = p' + n * l' := by omega
      obtain ⟨rfl, rfl⟩ := isCrossingAt_unique hl hsmall hx (isCrossingAt_shift hl hx' l l')
      have e1 : τ' = T tv := h1.unique (hTt tv) hT hO hl hsmall
      have e2 : σ' = T th := h2.unique (hTt th) hT hO hl hsmall
      have back : ∀ (w : ℝ) (t : Fin m) (l : ℤ), w / (π / n) = T t + 2 * ((n * l : ℤ) : ℝ) →
          SameParam (0 : Fin 1) 0 w (p₀ t) := fun w t l hw' => by
        refine ⟨rfl, l, ?_⟩
        rw [div_eq_iff hπn.ne'] at hw'
        simp only [hp₀]
        push_cast at hw'
        rw [hw', ← h2π]
        ring
      rcases hcase with ⟨g, -⟩ | ⟨-, g⟩
      · exact ⟨tv, back u tv l (by rw [g, e1])⟩
      · exact ⟨th, back u th l' (by rw [g, e2])⟩
    · rw [hcur, hcur]
      exact (hTt _).curve_eq (hTt _) hn hO (by rw [hZ, hZ])
    · rw [hover_eq c, decide_eq_true_eq]
      obtain ⟨q, p, σ, -, ⟨g1, g2, hx⟩ | ⟨g1, g2, hx⟩⟩ := hTt (slot (c, 1))
      · have hv : vert (c, 1) := (hvert _).1 ((hkind _).resolve_right fun g => by
          obtain ⟨p', g3, g4⟩ := g.2
          have := hT.strictMono.lt_iff_lt.1 (g1.trans g4)
          have := hT.strictMono.lt_iff_lt.1 (g3.trans g2)
          omega).1
        refine iff_of_true (?_) ((hover q p _ σ hx).1.2 (by
          simp [gridLevel_two_mul, gridLevel_two_mul_add_one]))
        have : ∀ a : ZMod 4, (1 - a = 0 ∨ 1 - a = 2) → a = 1 ∨ a = 3 := by decide
        exact this _ hv
      · have hv : ¬ vert (c, 1) := fun hv => ((hkind _).resolve_left fun g => by
          obtain ⟨q', g3, g4⟩ := g.2
          have := hT.strictMono.lt_iff_lt.1 (g1.trans g4)
          have := hT.strictMono.lt_iff_lt.1 (g3.trans g2)
          omega).1 ((hvert _).2 hv)
        refine iff_of_false (fun h => hv ?_) fun h => absurd ((hover q p σ _ hx).2.1 h)
          (by simp [gridLevel_two_mul, gridLevel_two_mul_add_one])
        have : ∀ a : ZMod 4, (a = 1 ∨ a = 3) → (1 - a = 0 ∨ 1 - a = 2) := by decide
        exact this _ h
    · obtain ⟨μ, hμ, e⟩ := hvel (slot (c, 0))
      obtain ⟨μ', hμ', e'⟩ := hvel (slot (c, 1))
      rw [e, e', show planeDet (μ • dirVel _) (μ' • dirVel _) = μ * μ' * planeDet _ _ by
        simp [planeDet]; ring, mul_pos_iff_of_pos_left (mul_pos hμ hμ'), hfst, hfst]
      have dd : ∀ a : ZMod 4, ∀ x, x = (c, a) → x.2 = a := fun a x h => by rw [h]
      rcases hx (c, 0) with ⟨f, g⟩ | ⟨f, g⟩ <;> rcases hx (c, 1) with ⟨f', g'⟩ | ⟨f', g'⟩ <;>
        rw [g, g']
      all_goals
        first
          | have k0 : (d (slot (c, 0))).2 = 0 := (dd 0 _ f.symm)
          | have k0 : (d (slot (c, 0))).2 = 2 := dd 2 _ (by
              rw [← hoppopp (d (slot (c, 0))), ← f]; rfl)
        first
          | have k1 : (d (slot (c, 1))).2 = 1 := (dd 1 _ f'.symm)
          | have k1 : (d (slot (c, 1))).2 = 3 := dd 3 _ (by
              rw [← hoppopp (d (slot (c, 1))), ← f']; rfl)
        simp only [k0, k1]
      · rw [show (1 : ZMod 4) - s.top c = 0 - s.top c + 1 by ring, (planeDet_dirVel _).1]
        simp
      · rw [show (3 : ZMod 4) - s.top c = 0 - s.top c + 3 by ring, (planeDet_dirVel _).2]
        simp
      · rw [show (1 : ZMod 4) - s.top c = 2 - s.top c + 3 by
          rw [sub_add_eq_add_sub, show (2 : ZMod 4) + 3 = 1 by decide], (planeDet_dirVel _).2]
        simp
      · rw [show (3 : ZMod 4) - s.top c = 2 - s.top c + 1 by ring, (planeDet_dirVel _).1]
        simp
    · rcases h with h | h
      · exact (hfst (c, 0)).symm.trans ((congrArg (fun t => (d t).1) h).trans (hfst (c', 0)))
      · exact (hfst (c, 0)).symm.trans ((congrArg (fun t => (d t).1) h).trans (hfst (c', 1)))
    · refine ⟨(d t).1, ?_⟩
      have ht := (hslot t).1
      generalize hz : d t = z at ht ⊢
      obtain ⟨c, a⟩ := z
      rcases (hfour a) with
        rfl | rfl | rfl | rfl
      · exact Or.inl ht
      · exact Or.inr ht
      · exact Or.inl ((hslot_opp (c, 0)).symm.trans ht)
      · exact Or.inr ((hslot_opp (c, 1)).symm.trans ht)
    · obtain ⟨e, -⟩ := (hx x).resolve_right fun g => by simp [g.2] at hxo
      rw [show slot (P.edge x) = slot x + 1 by
        conv_lhs => rw [e, hedge]
        exact (hslot _).2]
      rcases lt_or_eq_of_le (show (slot x).val + 1 ≤ m from (slot x).isLt) with g | g
      · left; rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt g]
      · right; exact ⟨g, by rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, g, Nat.mod_self]⟩
  exact ⟨T, hTt, hm⟩

end LowDimensionalTopology

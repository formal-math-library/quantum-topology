/-
Interlacing split and merge at good states of twins with two circles.
-/
import Canon.Lemmas.Diagram.TwinExtension.Good
import Canon.Lemmas.Diagram.TwinExtension.OneCircle
import Canon.Lemmas.Diagram.TwinExtension.TwoCircles
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Induction
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Vanishing

/-!
# The base case on the states of twins

A split followed by a merge between good states of twins with two circles is zero when the two
knobs interlace.  The knobs that the modes change forwards show the crossings of the diagram;
transfer moves the question along interlacing on a circle to a split that leaves three merges of
different pairs of circles.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Proposition 6.2.

## Main results

* `FloerAnalysis.Rigidity.IsNormal.comp_eq_zero_twins`: the composite vanishes.
* `FloerAnalysis.Rigidity.IsNormal.isMergeClosed_good`: the hypotheses of rigidity on good states.
* `FloerAnalysis.Rigidity.IsGradedCube.exists_isNormal_twins`: normal degrees.
-/

namespace FloerAnalysis.Rigidity

open Diagram Diagram.PD Diagram.PD.Twins Module

variable {D E : PD} {V : E.State → Type} [∀ s, AddCommGroup (V s)] [∀ s, Module (ZMod 2) (V s)]
  {part : ∀ s, ℤ → Submodule (ZMod 2) (V s)} {F : ∀ s t, V s →ₗ[ZMod 2] V t}

/-- The knob that a mode changes forwards at another crossing keeps doing so after a step. -/
private theorem isSelfMeet_toggle_knob_iff (T : Twins D E) (m : D.Crossing → Fin 5)
    {x y : D.Crossing} {k l : Fin 4} (hk : k.castSucc = m x)
    (hl : l.castSucc = Function.update m x k.succ y) :
    E.IsSelfMeet (toggle (T.state m) (T.knob x k)) (T.knob y l) ↔
      D.IsSelfMeet (toggle (modeSmoothings m) x) y := by
  obtain ⟨i, hi, hs, ⟨-, rfl⟩ | ⟨h, -⟩⟩ := T.exists_step m (Or.inl hk)
  · rw [← hi, T.isSelfMeet_knob_iff _ (Or.inl hl), hs]
  · exact absurd (hk.trans h.symm) ((by decide : ∀ k : Fin 4, k.castSucc ≠ k.succ) k)

/-- A split with two crossings between the circles that it keeps apart, followed by a merge that
it allows, is zero. -/
private theorem comp_eq_zero_of_split (T : Twins D E) (h : IsGradedCube part F)
    (hn : IsNormal part F) (m : D.Crossing → Fin 5) {x z y₁ y₂ : D.Crossing} {k l l₁ l₂ : Fin 4}
    (hk : k.castSucc = m x) (hl : l.castSucc = Function.update m x k.succ z)
    (hl₁ : l₁.castSucc = m y₁) (hl₂ : l₂.castSucc = m y₂)
    (hr : circles (T.state m) = 2) (hx : D.IsSelfMeet (modeSmoothings m) x)
    (hz : D.IsSelfMeet (modeSmoothings m) z)
    (hxz : ¬ D.IsSelfMeet (toggle (modeSmoothings m) x) z)
    (h₁ : ¬ D.IsSelfMeet (modeSmoothings m) y₁) (h₂ : ¬ D.IsSelfMeet (modeSmoothings m) y₂)
    (h12 : y₁ ≠ y₂) (d12 : ¬ D.IsSelfMeet (toggle (toggle (modeSmoothings m) x) y₁) y₂) :
    F (toggle (T.state m) (T.knob x k))
        (toggle (toggle (T.state m) (T.knob x k)) (T.knob z l)) ∘ₗ
      F (T.state m) (toggle (T.state m) (T.knob x k)) = 0 := by
  have ne : ∀ {a b : D.Crossing} (i j : Fin 4), a ≠ b → T.knob a i ≠ T.knob b j :=
    fun i j h e => h (congrArg Prod.fst (T.knob_bijective.1 (a₁ := (_, i)) (a₂ := (_, j)) e))
  have x₁ : y₁ ≠ x := fun e => h₁ (e ▸ hx)
  have x₂ : y₂ ≠ x := fun e => h₂ (e ▸ hx)
  have z₁ : y₁ ≠ z := fun e => h₁ (e ▸ hz)
  have z₂ : y₂ ≠ z := fun e => h₂ (e ▸ hz)
  have u₁ : l₁.castSucc = Function.update m x k.succ y₁ := by rwa [Function.update_of_ne x₁]
  have u₂ : l₂.castSucc = Function.update m x k.succ y₂ := by rwa [Function.update_of_ne x₂]
  obtain ⟨i, hi, hs, ⟨-, rfl⟩ | ⟨e, -⟩⟩ := T.exists_step m (Or.inl hk)
  swap
  · exact absurd (hk.trans e.symm) ((by decide : ∀ k : Fin 4, k.castSucc ≠ k.succ) k)
  refine hn.comp_eq_zero_of_witness h (r₁ := T.knob y₁ l₁) (r₂ := T.knob y₂ l₂) hr
    (by simp [T.state_knob, hk]) ((T.isSelfMeet_knob_iff m (Or.inl hk)).2 hx) ?_ ?_ ?_
    ((T.isSelfMeet_knob_iff m (Or.inl hl₁)).not.2 h₁)
    ((T.isSelfMeet_knob_iff m (Or.inl hl₂)).not.2 h₂)
    ((isSelfMeet_toggle_knob_iff T m hk hl).not.2 hxz)
    ((isSelfMeet_toggle_knob_iff T m hk u₁).not.2 (not_isSelfMeet_toggle_of_split hx h₁))
    ((isSelfMeet_toggle_knob_iff T m hk u₂).not.2 (not_isSelfMeet_toggle_of_split hx h₂))
    (ne _ _ h12) (ne _ _ z₁) (ne _ _ z₂) ?_ ?_ ?_
  all_goals rw [← hi]
  · simp [T.state_knob, hl]
  · simp [T.state_knob, u₁]
  · simp [T.state_knob, u₂]
  · rw [isSelfMeet_toggle_knob_iff T _ u₁ (by rw [Function.update_of_ne h12.symm, u₂]), hs]
    exact d12
  · rw [isSelfMeet_toggle_knob_iff T _ u₁ (by rw [Function.update_of_ne z₁.symm, hl]), hs]
    exact not_isSelfMeet_toggle_toggle hx hz hxz h₁
  · rw [isSelfMeet_toggle_knob_iff T _ u₂ (by rw [Function.update_of_ne z₂.symm, hl]), hs]
    exact not_isSelfMeet_toggle_toggle hx hz hxz h₂

/-- **Interlacing split and merge between good states of twins with two circles**: the composite
is zero. -/
theorem IsNormal.comp_eq_zero_twins (hn : IsNormal part F) (h : IsGradedCube part F)
    (T : Twins D E) (hloops : D.loops = 0) (hJ : ∀ a b, D.Joined a b)
    (hdep : ∀ a b, Relation.EqvGen D.Dependent a b) {r : E.State} {a b : E.Crossing}
    (hr : r ∈ T.good) (hra : toggle r a ∈ T.good) (hcirc : circles r = 2) (ha : r a = false)
    (hb : r b = false) (sa : E.IsSelfMeet r a) (sb : E.IsSelfMeet r b)
    (hab : Interlace r a b) :
    F (toggle r a) (toggle (toggle r a) b) ∘ₗ F r (toggle r a) = 0 := by
  classical
  obtain ⟨m, hm, rfl⟩ := hr
  obtain ⟨m', hm', e⟩ := hra
  obtain ⟨c, k, rfl⟩ := T.exists_knob a
  obtain ⟨g, j, rfl⟩ := T.exists_knob b
  have knobInj : ∀ {a b : D.Crossing} {i i' : Fin 4}, T.knob a i = T.knob b i' → a = b ∧ i = i' :=
    fun {a b i i'} e => Prod.ext_iff.1 (T.knob_bijective.1 (a₁ := (a, i)) (a₂ := (b, i')) e)
  have hbit : ∀ c' k', decide (k'.castSucc < m' c') =
      if c' = c ∧ k' = k then !decide (k.castSucc < m c) else decide (k'.castSucc < m c') := by
    intro c' k'
    rw [← T.state_knob m' c' k', e]
    split_ifs with hck
    · rw [hck.1, hck.2, toggle_self, T.state_knob]
    · rw [toggle_of_ne _ fun e => hck (knobInj e), T.state_knob]
  -- the split is a step forwards
  have one : k.castSucc = m c ∧ m' c = k.succ := by
    refine (by decide : ∀ (k : Fin 4) (i i' : Fin 5), decide (k.castSucc < i) = false →
      (∀ k' : Fin 4, decide (k'.castSucc < i') =
        if k' = k then !decide (k.castSucc < i) else decide (k'.castSucc < i)) →
      k.castSucc = i ∧ i' = k.succ) k (m c) (m' c) ((T.state_knob m c k).symm.trans ha)
      fun k' => ?_
    simpa using hbit c k'
  obtain ⟨hk, hk'⟩ := one
  have hm'eq : m' = Function.update m c k.succ := funext fun c' => by
    rcases eq_or_ne c' c with rfl | hc
    · rw [Function.update_self, hk']
    · rw [Function.update_of_ne hc]
      refine (by decide : ∀ i i' : Fin 5, (∀ k' : Fin 4,
        decide (k'.castSucc < i') = decide (k'.castSucc < i)) → i' = i) _ _ fun k' => ?_
      simpa [hc] using hbit c' k'
  set σ := modeSmoothings m with hσ
  have hs' : modeSmoothings m' = toggle σ c := by
    rw [hm'eq, modeSmoothings_update, (by decide : ∀ k : Fin 4,
      twinBit k.succ = !twinBit k.castSucc) k, hk]
    rfl
  have hcσ : D.IsSelfMeet σ c := (T.isSelfMeet_knob_iff m (Or.inl hk)).1 sa
  -- the merge is the next step of a crossing
  obtain ⟨hstep, hgσ⟩ := T.step_of_not_isSelfMeet hm' (e ▸ hab.2)
  rw [hs'] at hgσ
  have hj : j.castSucc = m' g := hstep.resolve_right fun hj => by
    have hb' : T.state m' (T.knob g j) = false := by rw [e, toggle_of_ne _ hab.1.symm, hb]
    rw [T.state_knob, ← hj] at hb'
    simp at hb'
  have hfw : ∀ x, ∃ i : Fin 4, i.castSucc = m x := fun x => Fin.exists_castSucc_eq.2 (hm x).1
  choose fw hfw using hfw
  let K : D.Crossing → E.Crossing := fun x => T.knob x (fw x)
  have hKc : K c = T.knob c k :=
    congrArg (T.knob c) (Fin.castSucc_injective _ ((hfw c).trans hk.symm))
  let P : E.Crossing → E.Crossing → Prop := fun α β =>
    F (toggle (T.state m) α) (toggle (toggle (T.state m) α) β) ∘ₗ
      F (T.state m) (toggle (T.state m) α) = 0
  have hbitK : ∀ x, T.state m (K x) = false := fun x => by simp [K, T.state_knob, hfw]
  have hmeetK : ∀ x, D.IsSelfMeet σ x → E.IsSelfMeet (T.state m) (K x) := fun x hx =>
    (T.isSelfMeet_knob_iff m (Or.inl (hfw x))).2 hx
  have htogK : ∀ {x y}, x ≠ y → (E.IsSelfMeet (toggle (T.state m) (K x)) (K y) ↔
      D.IsSelfMeet (toggle σ x) y) := fun {x y} hxy =>
    isSelfMeet_toggle_knob_iff T m (hfw x) (by rw [Function.update_of_ne hxy.symm, hfw])
  have hintK : ∀ {x y}, InterlaceOn σ x y → Interlace (T.state m) (K x) (K y) := fun {x y} hxy =>
    ⟨fun e => hxy.1 (knobInj e).1, (htogK hxy.1).not.2 hxy.2.2.2⟩
  have hσ2 : Fintype.card (D.Circle σ) = 2 := (T.sameCircles_state m).card_eq.symm.trans hcirc
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, ¬ D.IsSelfMeet σ m₀ := by
    by_contra hall
    push Not at hall
    have : Fintype.card (D.Circle σ) ≤ 1 := Fintype.card_le_one_iff.2 fun A B => by
      induction D.eqvGen_meetAlong_univ hloops hJ σ A B with
      | rel A B h =>
        obtain ⟨x, -, rfl, rfl⟩ := h
        exact hall x
      | refl A => rfl
      | symm A B _ ih => exact ih.symm
      | trans A B C _ _ ih ih' => exact ih.trans ih'
    omega
  have edge : ∀ x x', InterlaceOn σ x x' → P (K x) (K x') := by
    intro x x' hxx
    obtain ⟨w, y, hreach, hw, hy, hne, hwy⟩ := exists_witness hdep hσ2 hm₀ hxx.2.1
    suffices key : ∀ v, Relation.ReflTransGen (InterlaceOn σ) v w →
        ∀ v', InterlaceOn σ v v' → P (K v) (K v') from key x hreach x' hxx
    intro v hv
    induction hv using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact fun v' hv' => comp_eq_zero_of_split T h hn m (hfw w)
        (by rw [Function.update_of_ne hv'.1.symm, hfw]) (hfw m₀) (hfw y) hcirc hw hv'.2.2.1
        hv'.2.2.2 hm₀ hy hne hwy
    | @head v u hvu _ ih =>
      intro v' hv'
      have hvu' : P (K v) (K u) := (h.comp_eq_zero_swap (hbitK v) (hbitK u) (hintK hvu).1).2
        (ih v hvu.symm)
      rcases eq_or_ne u v' with rfl | huv
      · exact hvu'
      · exact (h.comp_eq_zero_iff (hbitK u) (hbitK v') (hmeetK v hvu.2.1) (hmeetK u hvu.2.2.1)
          (hintK hvu) (hintK hv') (fun e => huv (knobInj e).1)
          ((htogK huv).2 (hvu.isSelfMeet_toggle hv' huv))).1 hvu'
  show P (T.knob c k) (T.knob g j)
  rcases eq_or_ne g c with rfl | hgc
  swap
  · have hjm : j.castSucc = m g := by rw [hj, hm'eq, Function.update_of_ne hgc]
    rw [← hKc, ← show K g = T.knob g j from
      congrArg (T.knob g) (Fin.castSucc_injective _ ((hfw g).trans hjm.symm))]
    exact edge c g ⟨hgc.symm, hcσ, (T.isSelfMeet_knob_iff m (Or.inl hjm)).1 sb, hgσ⟩
  have hjk : j.castSucc = k.succ := hj.trans hk'
  by_cases hpart : ∃ x, InterlaceOn σ g x
  · obtain ⟨x, hx⟩ := hpart
    have hgx : Interlace (T.state m) (T.knob g k) (K x) := hKc ▸ hintK hx
    refine (h.comp_eq_zero_iff (hbitK x) hb sa (hmeetK x hx.2.2.1) hgx hab
      (fun e => hx.1.symm (knobInj e).1) ?_).1 (hKc ▸ edge g x hx)
    obtain ⟨i, hi, -, -⟩ := T.exists_step m (Or.inl (hfw x))
    rw [← hi]
    have hgm : Function.update m x i g = k.castSucc := by rw [Function.update_of_ne hx.1, hk]
    have key : ∀ k j : Fin 4, j.castSucc = k.succ →
        k.castSucc ≠ (4 : Fin 5) ∧ j.castSucc ≠ k.castSucc ∧ j.succ ≠ k.castSucc ∧
          (k.castSucc = 0 → j ≠ 2) := by decide
    obtain ⟨k4, k1, k2, k3⟩ := key k j hjk
    exact T.selfMeet _ _ (T.state_knob _) g j (by rw [hgm]; exact k4) (by rw [hgm]; exact k1)
      (by rw [hgm]; exact k2) fun h0 h2 => absurd h2 (k3 (hgm ▸ h0))
  · obtain ⟨w, y, hreach, hw, hy, hne, hwy⟩ := exists_witness hdep hσ2 hm₀ hcσ
    obtain rfl : w = g := by
      rcases hreach.cases_head with e | ⟨x, hx, -⟩
      exacts [e.symm, absurd ⟨x, hx⟩ hpart]
    exact comp_eq_zero_of_split T h hn m hk (by rw [Function.update_self, hjk]) (hfw m₀) (hfw y)
      hcirc hcσ hcσ ((isSelfMeet_toggle_self σ _).not.2 (not_not.2 hcσ)) hm₀ hy hne hwy

/-- **The good states of twins carry the induction of rigidity.** -/
theorem IsNormal.isMergeClosed_good (hn : IsNormal part F) (h : IsGradedCube part F)
    (T : Twins D E) (hloops : D.loops = 0) (hJ : ∀ a b, D.Joined a b)
    (hdep : ∀ a b, Relation.EqvGen D.Dependent a b) : IsMergeClosed F T.good where
  down _ hs _ hc := T.toggle_mem_good hs hc
  out _ hs := T.exists_forward hloops hJ hs
  into _ hs := T.exists_backward hloops hJ hs
  base _ _ _ hr hra hcirc ha hb sa sb hab :=
    hn.comp_eq_zero_twins h T hloops hJ hdep hr hra hcirc ha hb sa sb hab

/-- **Normal degrees on the cube of twins** of a diagram joined by dependence. -/
theorem IsGradedCube.exists_isNormal_twins (h : IsGradedCube part F) (T : Twins D E)
    (hknobs : ∀ a b, D.Dependent a b → E.Dependent (T.knob a 1) (T.knob b 1))
    (hknob : ∀ c k, Relation.EqvGen E.Dependent (T.knob c 1) (T.knob c k))
    (hloops : D.loops = 0) (hJ : ∀ a b, D.Joined a b)
    (hdep : ∀ a b, Relation.EqvGen D.Dependent a b) {c : D.Crossing} (hc : D.Varies c) :
    ∃ part', IsGradedCube part' F ∧ IsNormal part' F := by
  obtain ⟨σ, hσ⟩ := D.exists_card_circle_eq_one hloops hJ c.pos
  obtain ⟨g, hg⟩ := hc.exists_dependent
  have key : ∀ {R : D.Crossing → D.Crossing → Prop} {a b}, Relation.EqvGen R a b →
      a = b ∨ ∃ x y, R x y := fun {R a b} e => by
    induction e with
    | rel a b h => exact Or.inr ⟨a, b, h⟩
    | refl a => exact Or.inl rfl
    | symm a b _ ih => exact ih.imp Eq.symm id
    | trans a b c _ _ ih ih' =>
      rcases ih with rfl | ih
      exacts [ih', Or.inr ih]
  obtain ⟨x, y, hxy⟩ := (key (eqvGen_interlace hσ (hdep c g))).resolve_left hg.1
  have hT₀ : circles (T.state (faceModes σ)) = 1 :=
    ((T.sameCircles_state _).card_eq).trans (by rw [modeSmoothings_faceModes, hσ])
  obtain ⟨u, a, b, ha, hb, hu, hne, hab⟩ := T.exists_bottom hσ hxy.1 hxy.2
  exact h.exists_isNormal _ hT₀
    (fun a b => eqvGen_interlace hT₀ (T.eqvGen_dependent hknobs hknob hdep a b))
    ⟨u, a, b, ha, hb, hu, hne, hab⟩

end FloerAnalysis.Rigidity

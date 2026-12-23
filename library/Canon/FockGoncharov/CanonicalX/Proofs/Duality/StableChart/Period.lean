import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.OneLeg

/-!
# The period of the positive word of a chart with one leg

The positive words from a chart with one leg are the beginnings of one sequence of flips. Each
step only copies a value of an `A`-point with equal values at the leg and after it, so some
beginning gives back the graph and all these points. Where the flipped coordinates of an
`X`-point are not negative along it, this beginning adds a multiple of `legVector`.

## Main definitions

* `legWord`: the forced word.
* `legVector`: one at the leg, minus one at the edge after it.
* `FreeWord`: a word along which the flipped coordinates are not negative.

## Main statements

* `exists_period`.
* `exists_linear_of_freeWord`: along a free word the chart change is linear.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Function IXFlip

variable {E : Type*} [DecidableEq E]

/-- A graph, a leg, and for every edge the edge of the first chart that its value comes from. -/
abbrev LegState (E : Type*) : Type _ :=
  TrivalentRibbonGraph E × (E × Bool) × (E → E)

/-- The flip at the leg: the new leg, and the flipped edge takes the value of that leg. -/
def legStep (s : LegState E) : LegState E :=
  (s.1.flip s.2.1.1, otherEnd (s.1.rot s.2.1),
    update s.2.2 s.2.1.1 (s.2.2 (s.1.rot s.2.1).1))

/-- The edge after the leg at its other end. -/
def legBack (Γ : TrivalentRibbonGraph E) (u : E × Bool) : E :=
  (Γ.rot (otherEnd u)).1

/-- The first state: the leg takes the value of the edge after it. -/
def legStart (Γ : TrivalentRibbonGraph E) (u : E × Bool) : LegState E :=
  (Γ, u, update id u.1 (legBack Γ u))

/-- The forced word. -/
def legWord : LegState E → ℕ → List E
  | _, 0 => []
  | s, n + 1 => s.2.1.1 :: legWord (legStep s) n

/-- One at the leg and minus one at the edge after it. -/
def legVector (Γ : TrivalentRibbonGraph E) (u : E × Bool) : E → ℤ :=
  Pi.single u.1 1 - Pi.single (legBack Γ u) 1

/-- A word of flips at which the coordinate of the transported `X`-point is not negative. -/
def FreeWord (Γ : TrivalentRibbonGraph E) (v : E → ℤ) : List E → Prop
  | [] => True
  | k :: w => 0 ≤ v k ∧ FreeWord (Γ.flip k) (tropXFlip Γ k v) w

/-- A forced word in two parts. -/
theorem legWord_add (s : LegState E) (m n : ℕ) :
    legWord s (m + n) = legWord s m ++ legWord (legStep^[m] s) n := by
  induction m generalizing s with
  | zero => simp [legWord]
  | succ m ih =>
    rw [Nat.add_right_comm, legWord, ih, legWord, List.cons_append, iterate_succ_apply]

/-- The leg of the next state and the edge after it. -/
theorem legBack_legStep {Γ : TrivalentRibbonGraph E} {u : E × Bool} (h : ¬ Γ.IsLoop u.1) :
    legBack (Γ.flip u.1) (otherEnd (Γ.rot u)) = u.1 := by
  obtain ⟨-, -, -, f6⟩ := flip_vertices Γ u.1 rfl h
  rw [legBack, otherEnd_otherEnd_eq, f6]
  rfl

variable [Fintype E] {Γ : TrivalentRibbonGraph E} {a : E → ℤ} {u : E × Bool} {M : ℤ}

/-- Along the forced word the charts have one leg, and the word is positive. -/
theorem OneLeg.legWord_spec (n : ℕ) : ∀ {s : LegState E} {a : E → ℤ},
    OneLeg s.1 a s.2.1 M →
      PosWord s.1 a (legWord s n) ∧ flips s.1 (legWord s n) = (legStep^[n] s).1 ∧
      OneLeg (legStep^[n] s).1 (tropAChart s.1 a (legWord s n)) (legStep^[n] s).2.1 M := by
  induction n with
  | zero => exact fun h => ⟨trivial, rfl, h⟩
  | succ n ih =>
    intro s a h
    obtain ⟨h1, h2, h3⟩ := ih (s := legStep s) h.flip
    exact ⟨⟨h.not_isLoop, h.shear_self.symm ▸ h.pos, h1⟩, h2, h3⟩

/-- The positive words are the forced ones. -/
theorem OneLeg.eq_legWord (w : List E) : ∀ {s : LegState E} {a : E → ℤ},
    OneLeg s.1 a s.2.1 M → PosWord s.1 a w → w = legWord s w.length := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons k w ih =>
    intro s a h hw
    obtain ⟨-, hk, hw⟩ := hw
    obtain rfl := h.eq_of_shear_pos hk
    exact congrArg (List.cons _) (ih (s := legStep s) h.flip hw)

omit [Fintype E] in
/-- The shear in a chart with one leg. -/
theorem OneLeg.shear_eq_smul (h : OneLeg Γ a u M) : shear Γ a = M • legVector Γ u := by
  funext e
  rw [h.shear_eq]
  simp only [legVector, legBack, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
    mul_sub, mul_ite, mul_one, mul_zero]

/-- A point with pairing zero against the point with one leg has equal values at the leg and
after it. -/
theorem OneLeg.apply_eq (h : OneLeg Γ a u M) {b : E → ℤ} (hb : pairing b (shear Γ a) = 0) :
    b u.1 = b (legBack Γ u) := by
  rw [h.shear_eq_smul, pairing_smul_right, legVector, pairing_sub_right, pairing_single,
    pairing_single] at hb
  have := mul_left_cancel₀ h.pos.ne' (hb.trans (mul_zero M).symm)
  omega

omit [Fintype E] in
/-- The value of the flipped edge. -/
theorem legStep_values (s : LegState E) (hk : ¬ s.1.IsLoop s.2.1.1) :
    (legStep s).2.2 (legStep s).2.1.1 =
      (legStep s).2.2 (legBack (legStep s).1 (legStep s).2.1) := by
  obtain ⟨-, kp, -⟩ := IXFlip.ends_ne s.1 s.2.1.1 rfl hk
  show update s.2.2 s.2.1.1 _ (s.1.rot s.2.1).1 =
    update s.2.2 s.2.1.1 _ (legBack (s.1.flip s.2.1.1) (otherEnd (s.1.rot s.2.1)))
  rw [legBack_legStep hk, update_of_ne kp, update_self]

omit [Fintype E] in
/-- A state whose leg is not a loop is determined by the next one. -/
theorem legStep_injective {s t : LegState E} (hs : ¬ s.1.IsLoop s.2.1.1)
    (ht : ¬ t.1.IsLoop t.2.1.1) (hπs : s.2.2 s.2.1.1 = s.2.2 (legBack s.1 s.2.1))
    (hπt : t.2.2 t.2.1.1 = t.2.2 (legBack t.1 t.2.1)) (h : legStep s = legStep t) : s = t := by
  obtain ⟨Γ, u, π⟩ := s
  obtain ⟨Δ, v, ρ⟩ := t
  simp only [legStep, Prod.mk.injEq] at h
  obtain ⟨hg, hu, hπ⟩ := h
  simp only at hs ht hπs hπt
  have key : ∀ (Γ : TrivalentRibbonGraph E) (u : E × Bool), ¬ Γ.IsLoop u.1 →
      u = otherEnd ((Γ.flip u.1).rot (Γ.rot u)) := fun Γ u hk => by
    obtain ⟨-, -, -, f6⟩ := flip_vertices Γ u.1 rfl hk
    rw [f6, otherEnd_otherEnd_eq]
  obtain rfl : u = v := by
    rw [key Γ u hs, key Δ v ht, hg, otherEnd.injective hu]
  obtain rfl : Γ = Δ := by
    have h1 := flip_flip Γ u.1 hs
    rw [hg, flip_flip Δ u.1 ht] at h1
    have h2 := congrArg (fun G : TrivalentRibbonGraph E =>
      G.conj (Equiv.swap (u.1, false) (u.1, true))) h1
    refine (eq_of_rot_eq ?_).symm
    simpa [TrivalentRibbonGraph.conj, mul_assoc] using congrArg TrivalentRibbonGraph.rot h2
  obtain ⟨-, -, -, kr, -⟩ := IXFlip.ends_ne Γ u.1 rfl hs
  have hoff : ∀ e, e ≠ u.1 → π e = ρ e := fun e he => by
    simpa [update_of_ne he] using congrFun hπ e
  obtain rfl : π = ρ := by
    funext e
    by_cases he : e = u.1
    · rw [he, hπs, hπt]
      exact hoff _ kr
    · exact hoff e he
  rfl

/-- The values along the forced word keep their equality at the leg and after it. -/
theorem OneLeg.legWord_values (n : ℕ) : ∀ {s : LegState E} {a : E → ℤ},
    OneLeg s.1 a s.2.1 M → s.2.2 s.2.1.1 = s.2.2 (legBack s.1 s.2.1) →
      (legStep^[n] s).2.2 (legStep^[n] s).2.1.1 =
        (legStep^[n] s).2.2 (legBack (legStep^[n] s).1 (legStep^[n] s).2.1) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro s a h _
    exact ih (s := legStep s) h.flip (legStep_values s h.not_isLoop)

omit [Fintype E] in
/-- The flip of the `X`-space at the leg where the coordinate is not negative. -/
theorem tropXFlip_leg (h : ¬ Γ.IsLoop u.1) {v : E → ℤ} (hv : 0 ≤ v u.1) :
    tropXFlip Γ u.1 v = update v u.1 (-v u.1) +
      v u.1 • (Pi.single (Γ.rot u).1 1 + Pi.single (legBack Γ u) 1) := by
  obtain ⟨-, kp, -, kr, -⟩ := IXFlip.ends_ne Γ u.1 rfl h
  obtain ⟨k, b⟩ := u
  funext e
  by_cases he : e = k
  · subst he
    simp [tropXFlip_self Γ e h, legBack, Ne.symm kp, Ne.symm kr]
  rw [tropXFlip_apply Γ k h v e he, max_eq_right hv, max_eq_left (by simpa using hv)]
  cases b
  all_goals simp [legBack, otherEnd, he, Pi.single_apply, eq_comm (a := e)]
  all_goals ring

/-- Along the forced word the points with equal values at the leg and after it only exchange
their values, when the shears are not negative at the flipped edges. -/
theorem tropAChart_legWord (n : ℕ) : ∀ {s : LegState E} {a b : E → ℤ},
    OneLeg s.1 a s.2.1 M → s.2.2 s.2.1.1 = s.2.2 (legBack s.1 s.2.1) →
      FreeWord s.1 (shear s.1 (b ∘ s.2.2)) (legWord s n) →
      tropAChart s.1 (b ∘ s.2.2) (legWord s n) = b ∘ (legStep^[n] s).2.2 := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro s a b h hπ hfree
    obtain ⟨hk, hfree⟩ := hfree
    have hstep : tropAFlip s.1 s.2.1.1 (b ∘ s.2.2) = b ∘ (legStep s).2.2 := by
      funext e
      by_cases he : e = s.2.1.1
      · subst he
        obtain ⟨hA, -⟩ := tropAFlip_self_eq s.1 s.2.1.1 h.not_isLoop (b ∘ s.2.2)
        rw [hA, max_eq_left (by omega)]
        simp only [comp_apply, legStep, update_self]
        obtain ⟨Δ, ⟨k, c⟩, π⟩ := s
        have hπ' := congrArg b hπ
        cases c <;> simp [legBack, otherEnd] at hπ' ⊢ <;> omega
      · rw [tropAFlip_of_ne _ _ _ _ he]
        simp [legStep, update_of_ne he]
    rw [← shear_tropAFlip, hstep] at hfree
    show tropAChart (s.1.flip s.2.1.1) (tropAFlip s.1 s.2.1.1 _) _ = _
    rw [hstep]
    exact ih (s := legStep s) h.flip (legStep_values s h.not_isLoop) hfree

/-- The exchanged values keep their pairing with the transported point along a free word. -/
theorem pairing_legWord (n : ℕ) : ∀ {s : LegState E} {a b v : E → ℤ},
    OneLeg s.1 a s.2.1 M → s.2.2 s.2.1.1 = s.2.2 (legBack s.1 s.2.1) →
      FreeWord s.1 v (legWord s n) →
      pairing (b ∘ (legStep^[n] s).2.2) (tropXChart s.1 v (legWord s n)) =
        pairing (b ∘ s.2.2) v := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro s a b v h hπ hfree
    obtain ⟨hk, hfree⟩ := hfree
    show pairing (b ∘ (legStep^[n] (legStep s)).2.2)
      (tropXChart (s.1.flip s.2.1.1) (tropXFlip s.1 s.2.1.1 v) (legWord (legStep s) n)) = _
    refine (ih (s := legStep s) h.flip (legStep_values s h.not_isLoop) hfree).trans ?_
    obtain ⟨-, kp, -, kr, -⟩ := IXFlip.ends_ne s.1 s.2.1.1 rfl h.not_isLoop
    rw [tropXFlip_leg h.not_isLoop hk, pairing_add_right, pairing_smul_right, pairing_add_right,
      pairing_single, pairing_single]
    simp only [comp_apply, legStep, update_of_ne kp,
      update_of_ne (show legBack s.1 s.2.1 ≠ s.2.1.1 from kr), ← hπ, pairing]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s.2.1.1),
      ← Finset.add_sum_erase Finset.univ (fun e => b (s.2.2 e) * v e)
        (Finset.mem_univ s.2.1.1), update_self, update_self]
    rw [Finset.sum_congr rfl fun e he => by
      rw [update_of_ne (Finset.ne_of_mem_erase he), update_of_ne (Finset.ne_of_mem_erase he)]]
    ring

omit [DecidableEq E] [Fintype E] in
/-- There are finitely many graphs. -/
theorem finite_trivalentRibbonGraph [Finite E] : Finite (TrivalentRibbonGraph E) :=
  Finite.of_injective (fun G => G.rot) fun _ _ h => eq_of_rot_eq h

/-- Some forced word gives back the state. -/
theorem OneLeg.exists_iterate_eq (h : OneLeg Γ a u M) :
    ∃ P, 0 < P ∧ legStep^[P] (legStart Γ u) = legStart Γ u := by
  have := finite_trivalentRibbonGraph (E := E)
  have h0 : (legStart Γ u).2.2 u.1 = (legStart Γ u).2.2 (legBack Γ u) := by
    obtain ⟨-, -, -, kr, -⟩ := IXFlip.ends_ne Γ u.1 rfl h.not_isLoop
    simp [legStart, legBack, update_of_ne kr]
  have cancel : ∀ m n, legStep^[m] (legStart Γ u) = legStep^[m + n] (legStart Γ u) →
      legStep^[n] (legStart Γ u) = legStart Γ u := by
    intro m
    induction m with
    | zero => intro n e; simpa using e.symm
    | succ m ih =>
      intro n e
      refine ih n ?_
      rw [Nat.add_right_comm, iterate_succ_apply', iterate_succ_apply'] at e
      exact legStep_injective ((h.legWord_spec m (s := legStart Γ u)).2.2.not_isLoop)
        ((h.legWord_spec (m + n) (s := legStart Γ u)).2.2.not_isLoop)
        (h.legWord_values m (s := legStart Γ u) h0)
        (h.legWord_values (m + n) (s := legStart Γ u) h0) e
  obtain ⟨m, n, hne, e⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun n : ℕ => legStep^[n] (legStart Γ u)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨n - m, by omega, cancel m _ (by rwa [Nat.add_sub_cancel' hlt.le])⟩
  · exact ⟨m - n, by omega, cancel n _ (by rw [Nat.add_sub_cancel' hlt.le]; exact e.symm)⟩

/-- **The period of the forced word**: it gives back the graph, the leg and every point with
equal values at the leg and after it along which the shear is not negative, and it adds a
multiple of the leg vector to an `X`-point without a negative flipped coordinate. -/
theorem OneLeg.exists_period (h : OneLeg Γ a u M) :
    ∃ P, 0 < P ∧ legStep^[P] (legStart Γ u) = legStart Γ u ∧
      (∀ b : E → ℤ, b u.1 = b (legBack Γ u) →
        FreeWord Γ (shear Γ b) (legWord (legStart Γ u) P) →
        tropAChart Γ b (legWord (legStart Γ u) P) = b) ∧
      ∀ v, FreeWord Γ v (legWord (legStart Γ u) P) →
        tropXChart Γ v (legWord (legStart Γ u) P) =
          v + (tropXChart Γ v (legWord (legStart Γ u) P) u.1 - v u.1) • legVector Γ u := by
  obtain ⟨P, hP, hper⟩ := h.exists_iterate_eq
  obtain ⟨-, -, -, kr, -⟩ := IXFlip.ends_ne Γ u.1 rfl h.not_isLoop
  have h0 : (legStart Γ u).2.2 u.1 = (legStart Γ u).2.2 (legBack Γ u) := by
    simp [legStart, legBack, update_of_ne kr]
  have hb0 : ∀ b : E → ℤ, b u.1 = b (legBack Γ u) → b ∘ (legStart Γ u).2.2 = b := fun b hb => by
    funext e
    by_cases he : e = u.1
    · subst he
      simp [legStart, hb]
    · simp [legStart, update_of_ne he]
  refine ⟨P, hP, hper, fun b hb hfree => ?_, fun v hfree => ?_⟩
  · have := tropAChart_legWord P (s := legStart Γ u) (b := b) h h0 (by rwa [hb0 b hb])
    rwa [hper, hb0 b hb] at this
  set w := legWord (legStart Γ u) P with hw
  set d := tropXChart Γ v w - v with hd
  have hH : ∀ b : E → ℤ, b u.1 = b (legBack Γ u) → pairing b d = 0 := fun b hb => by
    have := pairing_legWord P (s := legStart Γ u) (b := b) h h0 hfree
    rw [hper, hb0 b hb] at this
    rw [hd, pairing_sub_right]
    exact sub_eq_zero.2 this
  have hsum := hH (Pi.single u.1 1 + Pi.single (legBack Γ u) 1)
    (by simp [legBack, Ne.symm kr, kr])
  rw [pairing_add_left, pairing_comm, pairing_single, pairing_comm, pairing_single] at hsum
  funext e
  have he' : tropXChart Γ v w e = v e + d e := by simp [hd]
  have hdk : tropXChart Γ v w u.1 - v u.1 = d u.1 := by simp [hd]
  rw [he', hdk]
  simp only [Pi.add_apply, Pi.smul_apply, legVector, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
  by_cases he : e = u.1
  · subst he
    simp [legBack, Ne.symm kr]
  by_cases hz : e = legBack Γ u
  · subst hz
    simp [he]
    omega
  · have := hH (Pi.single e 1) (by simp [Ne.symm he, Ne.symm hz])
    rw [pairing_comm, pairing_single] at this
    simp [he, hz]
    omega

omit [Fintype E] in
/-- Along a free word the chart change is linear, and being free is given by linear
inequalities, strict for the shear of a point whose word is positive. -/
theorem exists_linear_of_freeWord (w : List E) : ∀ Γ : TrivalentRibbonGraph E,
    ∃ (F : (E → ℤ) →+ E → ℤ) (fs : List ((E → ℤ) →+ ℤ)),
      (∀ v, FreeWord Γ v w ↔ ∀ f ∈ fs, 0 ≤ f v) ∧
      (∀ v, FreeWord Γ v w → tropXChart Γ v w = F v) ∧
      ∀ a, PosWord Γ a w → ∀ f ∈ fs, 0 < f (shear Γ a) := by
  induction w with
  | nil =>
    exact fun Γ => ⟨AddMonoidHom.id _, [], fun v => by simp [FreeWord], fun v _ => rfl,
      fun a _ => by simp⟩
  | cons k w ih =>
    intro Γ
    obtain ⟨F, fs, h1, h2, h3⟩ := ih (Γ.flip k)
    obtain ⟨L, hL⟩ : ∃ L : (E → ℤ) →+ E → ℤ, ∀ v, 0 ≤ v k → tropXFlip Γ k v = L v := by
      by_cases hl : Γ.IsLoop k
      · exact ⟨AddMonoidHom.id _, fun v _ => tropXFlip_of_isLoop Γ k hl v⟩
      refine ⟨AddMonoidHom.mk' (fun v e => if e = k then -v k else v e +
        ((if (Γ.rot (k, false)).1 = e then v k else 0) +
          if (Γ.rot (k, true)).1 = e then v k else 0)) fun v v' => ?_, fun v hv => ?_⟩
      · funext e
        simp only [Pi.add_apply]
        split_ifs <;> ring
      · funext e
        by_cases he : e = k
        · subst he
          simp [tropXFlip_self Γ e hl]
        · simp [tropXFlip_apply Γ k hl v e he, he, max_eq_right hv,
            max_eq_left (show -v k ≤ 0 by omega)]
    refine ⟨F.comp L, Pi.evalAddMonoidHom (fun _ : E => ℤ) k :: fs.map fun f => f.comp L,
      fun v => ?_, ?_, ?_⟩
    · simp only [FreeWord, List.forall_mem_cons, List.forall_mem_map, h1,
        Pi.evalAddMonoidHom_apply, AddMonoidHom.coe_comp, comp_apply]
      constructor <;> rintro ⟨hv, hf⟩ <;> refine ⟨hv, fun f hfm => ?_⟩
      · rw [← hL v hv]; exact hf f hfm
      · rw [hL v hv]; exact hf f hfm
    · rintro v ⟨hv, hfree⟩
      rw [AddMonoidHom.comp_apply, ← hL v hv]
      exact h2 _ hfree
    · rintro a ⟨-, hk, hw⟩
      simp only [List.forall_mem_cons, List.forall_mem_map, AddMonoidHom.coe_comp, comp_apply,
        Pi.evalAddMonoidHom_apply, ← hL _ hk.le]
      refine ⟨hk, fun f hf => ?_⟩
      have h4 := h3 (tropAFlip Γ k a) hw f hf
      rwa [shear_tropAFlip] at h4

end ConjectureProofs.FGDuality.StableChart

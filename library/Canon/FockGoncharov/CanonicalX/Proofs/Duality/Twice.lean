import Canon.FockGoncharov.CanonicalX
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Flips

/-!
# Flipping twice

A second flip at the same edge gives back the coordinates of either space, tropical or not, and
the graph with the two ends of that edge exchanged. Graphs that differ only by exchanging ends of
edges have the same flips and the same transition maps, so a sequence of flips is undone by the
reversed sequence.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section Reorient

variable {E : Type*}

/-- `Γ'` is `Γ` with the two ends of some edges exchanged. -/
def SameUpToEnds (Γ Γ' : TrivalentRibbonGraph E) : Prop :=
  ∃ σ : Equiv.Perm (E × Bool), (∀ d, (σ d).1 = d.1) ∧ Γ' = Γ.conj σ

/-- A renaming of the edge ends that keeps every edge commutes with the exchange of the ends. -/
theorem mul_otherEnd_of_fst {σ : Equiv.Perm (E × Bool)} (hσ : ∀ d, (σ d).1 = d.1) :
    σ * otherEnd = otherEnd * σ := by
  refine Equiv.ext fun d => ?_
  have h1 := hσ d
  have h2 := hσ (otherEnd d)
  have hne : σ (otherEnd d) ≠ σ d := fun h => otherEnd_ne d (σ.injective h)
  obtain ⟨e, b⟩ := d
  simp only [Equiv.Perm.mul_apply]
  generalize σ (e, b) = u at *
  generalize σ (otherEnd (e, b)) = v at *
  obtain ⟨e₁, b₁⟩ := u
  obtain ⟨e₂, b₂⟩ := v
  simp only [otherEnd, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq] at h1 h2
  subst h1 h2
  cases b₁ <;> cases b₂ <;> simp_all [otherEnd]

/-- The rotation of the renamed graph at a renamed end. -/
theorem conj_rot (Γ : TrivalentRibbonGraph E) (σ : Equiv.Perm (E × Bool)) (d : E × Bool) :
    (Γ.conj σ).rot (σ d) = σ (Γ.rot d) := by
  simp [TrivalentRibbonGraph.conj]

/-- A graph is itself up to the names of the ends. -/
theorem SameUpToEnds.refl (Γ : TrivalentRibbonGraph E) : SameUpToEnds Γ Γ :=
  ⟨1, fun _ => rfl, eq_of_rot_eq (by simp [TrivalentRibbonGraph.conj])⟩

/-- Being one graph up to the names of the ends is symmetric. -/
theorem SameUpToEnds.symm {Γ Γ' : TrivalentRibbonGraph E} (h : SameUpToEnds Γ Γ') :
    SameUpToEnds Γ' Γ := by
  obtain ⟨σ, hσ, rfl⟩ := h
  refine ⟨σ⁻¹, fun d => ?_, eq_of_rot_eq (by simp [TrivalentRibbonGraph.conj, mul_assoc])⟩
  have := hσ (σ⁻¹ d)
  simpa using this.symm

/-- Being one graph up to the names of the ends is transitive. -/
theorem SameUpToEnds.trans {Γ Γ' Γ'' : TrivalentRibbonGraph E} (h : SameUpToEnds Γ Γ')
    (h' : SameUpToEnds Γ' Γ'') : SameUpToEnds Γ Γ'' := by
  obtain ⟨σ, hσ, rfl⟩ := h
  obtain ⟨τ, hτ, rfl⟩ := h'
  exact ⟨τ * σ, fun d => (hτ (σ d)).trans (hσ d),
    eq_of_rot_eq (by simp [TrivalentRibbonGraph.conj, mul_assoc])⟩

variable [DecidableEq E]

omit [DecidableEq E] in
/-- The ends at the two vertices of an edge, up to the order of the two vertices. -/
theorem SameUpToEnds.ends {Γ Γ' : TrivalentRibbonGraph E} (h : SameUpToEnds Γ Γ') (k : E) :
    ((Γ'.rot (k, false)).1 = (Γ.rot (k, false)).1 ∧
      (Γ'.rot (Γ'.rot (k, false))).1 = (Γ.rot (Γ.rot (k, false))).1 ∧
      (Γ'.rot (k, true)).1 = (Γ.rot (k, true)).1 ∧
      (Γ'.rot (Γ'.rot (k, true))).1 = (Γ.rot (Γ.rot (k, true))).1) ∨
    ((Γ'.rot (k, false)).1 = (Γ.rot (k, true)).1 ∧
      (Γ'.rot (Γ'.rot (k, false))).1 = (Γ.rot (Γ.rot (k, true))).1 ∧
      (Γ'.rot (k, true)).1 = (Γ.rot (k, false)).1 ∧
      (Γ'.rot (Γ'.rot (k, true))).1 = (Γ.rot (Γ.rot (k, false))).1) := by
  obtain ⟨σ, hσ, rfl⟩ := h
  have hb : ∀ b : Bool, ((Γ.conj σ).rot (σ (k, b))).1 = (Γ.rot (k, b)).1 ∧
      ((Γ.conj σ).rot ((Γ.conj σ).rot (σ (k, b)))).1 = (Γ.rot (Γ.rot (k, b))).1 := fun b => by
    rw [conj_rot, conj_rot]; exact ⟨hσ _, hσ _⟩
  obtain ⟨h1, h2⟩ := hb false
  obtain ⟨h3, h4⟩ := hb true
  have hne : σ (k, false) ≠ σ (k, true) := fun e => by simpa using σ.injective e
  rcases hf : σ (k, false) with ⟨e₁, b₁⟩
  rcases ht : σ (k, true) with ⟨e₂, b₂⟩
  have he₁ : e₁ = k := by simpa [hf] using hσ (k, false)
  have he₂ : e₂ = k := by simpa [ht] using hσ (k, true)
  subst he₁ he₂
  rw [hf] at h1 h2
  rw [ht] at h3 h4
  rw [hf, ht] at hne
  cases b₁ <;> cases b₂
  · exact absurd rfl hne
  · exact Or.inl ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨h3, h4, h1, h2⟩
  · exact absurd rfl hne

omit [DecidableEq E] in
/-- A loop stays a loop when ends are exchanged. -/
theorem SameUpToEnds.isLoop_iff {Γ Γ' : TrivalentRibbonGraph E} (h : SameUpToEnds Γ Γ') (k : E) :
    Γ'.IsLoop k ↔ Γ.IsLoop k := by
  have key : ∀ (Δ : TrivalentRibbonGraph E),
      Δ.IsLoop k ↔ (Δ.rot (k, false)).1 = k ∨ (Δ.rot (k, true)).1 = k := by
    intro Δ
    refine ⟨?_, ?_⟩
    · rintro (e | e) <;> simp [e]
    · rintro (e | e)
      · rcases he : Δ.rot (k, false) with ⟨a, b⟩
        rw [he] at e
        obtain rfl : a = k := e
        cases b
        · exact absurd he (Δ.rot_ne _)
        · exact Or.inl he
      · rcases he : Δ.rot (k, true) with ⟨a, b⟩
        rw [he] at e
        obtain rfl : a = k := e
        cases b
        · exact Or.inr he
        · exact absurd he (Δ.rot_ne _)
  rw [key, key]
  rcases h.ends k with ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩
  · rw [h1, h3]
  · rw [h1, h3, or_comm]

/-- The flip commutes with exchanging ends. -/
theorem SameUpToEnds.flip {Γ Γ' : TrivalentRibbonGraph E} (h : SameUpToEnds Γ Γ') (k : E) :
    SameUpToEnds (Γ.flip k) (Γ'.flip k) := by
  by_cases hl : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k hl, flip_of_isLoop Γ' k ((h.isLoop_iff k).2 hl)]
    exact h
  have hl' : ¬ Γ'.IsLoop k := fun e => hl ((h.isLoop_iff k).1 e)
  obtain ⟨σ, hσ, rfl⟩ := h
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k hl
  obtain ⟨g, hg⟩ : ∃ g, g = Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
      Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
      Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true))) := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g', g' = Equiv.swap ((Γ.conj σ).rot (k, false))
    ((Γ.conj σ).rot ((Γ.conj σ).rot (k, false))) *
      Equiv.swap ((Γ.conj σ).rot ((Γ.conj σ).rot (k, false))) ((Γ.conj σ).rot (k, true)) *
      Equiv.swap ((Γ.conj σ).rot (k, true))
        ((Γ.conj σ).rot ((Γ.conj σ).rot (k, true))) := ⟨_, rfl⟩
  have hgg : g' = σ * g * σ⁻¹ := by
    rcases hf : σ (k, false) with ⟨e₁, b₁⟩
    have he₁ : e₁ = k := by simpa [hf] using hσ (k, false)
    subst he₁
    have ht : σ (e₁, true) = (e₁, !b₁) := by
      have := Equiv.congr_fun (mul_otherEnd_of_fst hσ) (e₁, false)
      simp [otherEnd] at this
      rw [this, hf]
      simp
    obtain ⟨gp, gq, gr, gs, gx⟩ := fourCycle_apply hpq hpr hps hqr hqs hrs
    rw [← hg] at gp gq gr gs gx
    rw [eq_mul_inv_iff_mul_eq]
    have a1 := conj_rot Γ σ (e₁, false)
    have a2 := conj_rot Γ σ (Γ.rot (e₁, false))
    have a3 := conj_rot Γ σ (e₁, true)
    have a4 := conj_rot Γ σ (Γ.rot (e₁, true))
    rw [hf] at a1
    rw [ht] at a3
    have inj : ∀ {x y}, x ≠ y → σ x ≠ σ y := fun h e => h (σ.injective e)
    refine Equiv.ext fun x => ?_
    cases b₁
    · simp only [Bool.not_false] at a3
      obtain ⟨g'p, g'q, g'r, g's, g'x⟩ :=
        fourCycle_apply (inj hpq) (inj hpr) (inj hps) (inj hqr) (inj hqs) (inj hrs)
      simp only [hg', a1, a2, a3, a4, Equiv.Perm.mul_apply] at *
      by_cases x1 : x = Γ.rot (e₁, false)
      · rw [x1, g'p, gp]
      by_cases x2 : x = Γ.rot (Γ.rot (e₁, false))
      · rw [x2, g'q, gq]
      by_cases x3 : x = Γ.rot (e₁, true)
      · rw [x3, g'r, gr]
      by_cases x4 : x = Γ.rot (Γ.rot (e₁, true))
      · rw [x4, g's, gs]
      rw [g'x _ (inj x1) (inj x2) (inj x3) (inj x4), gx _ x1 x2 x3 x4]
    · simp only [Bool.not_true] at a3
      obtain ⟨g'r, g's, g'p, g'q, g'x⟩ :=
        fourCycle_apply (inj hrs) (inj hpr.symm) (inj hqr.symm) (inj hps.symm) (inj hqs.symm)
          (inj hpq)
      simp only [hg', a1, a2, a3, a4, Equiv.Perm.mul_apply] at *
      by_cases x1 : x = Γ.rot (e₁, false)
      · rw [x1, g'p, gp]
      by_cases x2 : x = Γ.rot (Γ.rot (e₁, false))
      · rw [x2, g'q, gq]
      by_cases x3 : x = Γ.rot (e₁, true)
      · rw [x3, g'r, gr]
      by_cases x4 : x = Γ.rot (Γ.rot (e₁, true))
      · rw [x4, g's, gs]
      rw [g'x _ (inj x3) (inj x4) (inj x1) (inj x2), gx _ x1 x2 x3 x4]
  have e1 : Γ.flip k = Γ.conj g := by rw [hg]; exact if_neg hl
  have e2 : (Γ.conj σ).flip k = (Γ.conj σ).conj g' := by rw [hg']; exact if_neg hl'
  rw [e1, e2, hgg]
  exact eq_of_rot_eq (by simp [TrivalentRibbonGraph.conj, mul_assoc])

variable {K : Type*} [Field K]

/-- Exchanging ends does not change the flip of the `A`-coordinates. -/
theorem SameUpToEnds.aFlip_eq {Γ Γ' : TrivalentRibbonGraph E} (h : SameUpToEnds Γ Γ') (k : E)
    (a : E → K) : aFlip Γ' k a = aFlip Γ k a := by
  simp only [aFlip, h.isLoop_iff k]
  rcases h.ends k with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> simp only [h1, h2, h3, h4]
  split_ifs
  · rfl
  · congr 1
    ring_nf

/-- Exchanging ends does not change the tropical flip of the `X`-coordinates. -/
theorem SameUpToEnds.tropXFlip_eq {Γ Γ' : TrivalentRibbonGraph E} (h : SameUpToEnds Γ Γ') (k : E)
    (x : E → ℤ) : tropXFlip Γ' k x = tropXFlip Γ k x := by
  funext e
  simp only [tropXFlip, h.isLoop_iff k]
  split_ifs with hl
  · rfl
  · rcases h.ends k with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · simp only [h1, h2, h3, h4]
    · simp only [h1, h2, h3, h4]
      ring_nf

/-- Exchanging ends does not change the tropical flip of the `A`-coordinates. -/
theorem SameUpToEnds.tropAFlip_eq {Γ Γ' : TrivalentRibbonGraph E} (h : SameUpToEnds Γ Γ') (k : E)
    (a : E → ℤ) : tropAFlip Γ' k a = tropAFlip Γ k a := by
  simp only [tropAFlip, h.isLoop_iff k]
  rcases h.ends k with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> simp only [h1, h2, h3, h4]
  split_ifs
  · rfl
  · congr 1
    ring_nf

/-- A second flip at the same edge gives the graph back up to exchanging ends. -/
theorem sameUpToEnds_flip_flip (Γ : TrivalentRibbonGraph E) (k : E) :
    SameUpToEnds Γ ((Γ.flip k).flip k) := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h, flip_of_isLoop Γ k h]
    exact .refl Γ
  refine ⟨Equiv.swap (k, false) (k, true), fun d => ?_, flip_flip Γ k h⟩
  by_cases h1 : d = (k, false)
  · simp [h1]
  by_cases h2 : d = (k, true)
  · simp [h2]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- A sequence of flips is undone by the reversed sequence, up to exchanging ends. -/
theorem sameUpToEnds_flips_reverse (Γ : TrivalentRibbonGraph E) (w : List E) :
    SameUpToEnds Γ (flips Γ (w ++ w.reverse)) := by
  induction w generalizing Γ with
  | nil => exact .refl Γ
  | cons k w ih =>
    have h : flips Γ (k :: w ++ (k :: w).reverse) =
        (flips (Γ.flip k) (w ++ w.reverse)).flip k := by
      rw [List.reverse_cons, List.cons_append, flips_cons, ← List.append_assoc, flips_concat]
    rw [h]
    exact (sameUpToEnds_flip_flip Γ k).trans ((ih (Γ.flip k)).flip k)

end Reorient

section Twice

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- At a loop the coordinates of a tropical point do not change. -/
theorem tropXFlip_of_isLoop (h : Γ.IsLoop k) (x : E → ℤ) : tropXFlip Γ k x = x :=
  if_pos h

/-- The coordinate of the flipped edge changes its sign. -/
theorem tropXFlip_self (h : ¬ Γ.IsLoop k) (x : E → ℤ) : tropXFlip Γ k x k = - x k := by
  simp [tropXFlip, h]

/-- The coordinates after a flip at an edge that is not a loop, for the other edges. -/
theorem tropXFlip_apply (h : ¬ Γ.IsLoop k) (x : E → ℤ) (e : E) (he : e ≠ k) :
    tropXFlip Γ k x e = x e +
      ((if (Γ.rot (k, false)).1 = e then max 0 (x k) else 0) +
        (if (Γ.rot (k, true)).1 = e then max 0 (x k) else 0)) -
      ((if (Γ.rot (Γ.rot (k, false))).1 = e then max 0 (- x k) else 0) +
        (if (Γ.rot (Γ.rot (k, true))).1 = e then max 0 (- x k) else 0)) := by
  rw [tropXFlip, if_neg h]
  simp only [if_neg he]

/-- A second flip at the same edge gives the first coordinates back. -/
theorem tropXFlip_tropXFlip (x : E → ℤ) : tropXFlip (Γ.flip k) k (tropXFlip Γ k x) = x := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h, tropXFlip_of_isLoop Γ k h, tropXFlip_of_isLoop Γ k h]
  have h' := not_isLoop_flip Γ k h
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := flip_rot Γ k h
  funext e
  by_cases he : e = k
  · subst he
    rw [tropXFlip_self _ _ h', tropXFlip_self _ _ h, neg_neg]
  · rw [tropXFlip_apply _ _ h' _ _ he, tropXFlip_apply _ _ h _ _ he, tropXFlip_self _ _ h, r1,
      r2, r4, r5, neg_neg]
    split_ifs <;> ring

/-- At a loop the coordinates of a tropical point do not change. -/
theorem tropAFlip_of_isLoop (h : Γ.IsLoop k) (a : E → ℤ) : tropAFlip Γ k a = a :=
  if_pos h

/-- The formula (12.5) of the source: the new coordinate of the flipped edge is the greater of
the two sums of the coordinates of opposite edges around it, minus the old coordinate. -/
theorem tropAFlip_self (h : ¬ Γ.IsLoop k) (a : E → ℤ) :
    tropAFlip Γ k a k = max (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1)
      (a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1) - a k := by
  rw [tropAFlip, if_neg h, Function.update_self]

variable {Γ} in
/-- The tropical flip of an edge, read at either of its ends. -/
theorem tropAFlip_self_of_end {K : E × Bool} (hk : ¬ Γ.IsLoop K.1) (a : E → ℤ) :
    tropAFlip Γ K.1 a K.1 = max (a (Γ.rot K).1 + a (Γ.rot (otherEnd K)).1)
      (a (Γ.rot (Γ.rot K)).1 + a (Γ.rot (Γ.rot (otherEnd K))).1) - a K.1 := by
  obtain ⟨k, b⟩ := K
  rw [tropAFlip_self Γ k hk]
  cases b
  · rfl
  · show _ = max (a (Γ.rot (k, true)).1 + a (Γ.rot (k, false)).1)
      (a (Γ.rot (Γ.rot (k, true))).1 + a (Γ.rot (Γ.rot (k, false))).1) - a k
    rw [add_comm (a (Γ.rot (k, true)).1), add_comm (a (Γ.rot (Γ.rot (k, true))).1)]

/-- The coordinates of the other edges do not change. -/
theorem tropAFlip_of_ne (a : E → ℤ) (e : E) (he : e ≠ k) : tropAFlip Γ k a e = a e := by
  by_cases h : Γ.IsLoop k
  · rw [tropAFlip_of_isLoop Γ k h]
  · rw [tropAFlip, if_neg h, Function.update_of_ne he]

/-- A second flip at the same edge gives the first coordinates back. -/
theorem tropAFlip_tropAFlip (a : E → ℤ) : tropAFlip (Γ.flip k) k (tropAFlip Γ k a) = a := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h, tropAFlip_of_isLoop Γ k h, tropAFlip_of_isLoop Γ k h]
  have h' := not_isLoop_flip Γ k h
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := flip_rot Γ k h
  obtain ⟨hp, hq, hr, hs'⟩ := fst_ne_of_not_isLoop Γ k h
  funext e
  by_cases he : e = k
  · subst he
    rw [tropAFlip_self _ _ h', r1, r2, r4, r5, tropAFlip_of_ne Γ e a _ hp,
      tropAFlip_of_ne Γ e a _ hq, tropAFlip_of_ne Γ e a _ hr, tropAFlip_of_ne Γ e a _ hs',
      tropAFlip_self _ _ h]
    omega
  · rw [tropAFlip_of_ne _ _ _ _ he, tropAFlip_of_ne _ _ _ _ he]

variable {K : Type*} [Field K]

/-- At a loop the coordinates of the `X`-space do not change. -/
theorem xFlip_of_isLoop (h : Γ.IsLoop k) (x : E → K) : xFlip Γ k x = x :=
  if_pos h

/-- The coordinate of the flipped edge is inverted. -/
theorem xFlip_self (h : ¬ Γ.IsLoop k) (x : E → K) : xFlip Γ k x k = (x k)⁻¹ := by
  simp [xFlip, h]

/-- A second flip at the same edge gives the first coordinates back. -/
theorem xFlip_xFlip (x : E → K) (hx : 1 + x k ≠ 0) :
    xFlip (Γ.flip k) k (xFlip Γ k x) = x := by
  by_cases h : Γ.IsLoop k
  · simp [flip_of_isLoop Γ k h, xFlip, h]
  have h' := not_isLoop_flip Γ k h
  obtain ⟨r1, r2, -, r4, r5, -⟩ := flip_rot Γ k h
  funext e
  by_cases he : e = k
  · subst he
    simp [xFlip, h, h']
  · simp only [xFlip, if_neg h', if_neg h, if_neg he, if_pos, r1, r2, r4, r5, inv_inv]
    by_cases h0 : x k = 0
    · simp [h0]
    · have hx' : x k + 1 ≠ 0 := by rwa [add_comm]
      split_ifs <;> field_simp

/-- At a loop the coordinates of the `A`-space do not change. -/
theorem aFlip_of_isLoop (h : Γ.IsLoop k) (a : E → K) : aFlip Γ k a = a :=
  if_pos h

/-- The coordinates of the other edges do not change. -/
theorem aFlip_of_ne (a : E → K) (e : E) (he : e ≠ k) : aFlip Γ k a e = a e := by
  by_cases h : Γ.IsLoop k
  · rw [aFlip_of_isLoop Γ k h]
  · rw [aFlip, if_neg h, Function.update_of_ne he]

end Twice

end ConjectureProofs.FGDuality

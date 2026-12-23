/-
The labels of the system after a compression along a bigon on a lower side.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.UpperBall

/-!
# The labels after a compression

The edges of the two new discs are those of the old one in their old order.  With the slot of the
first edge of each put on the disc on its side of the face walk, the new system is labelled by
the walk composed with the transposition of the two slots of the bigon.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsLabelled.sameCycle_slot`: the slots of a disc form one cycle.
* `SkeinStructure.Guts.DiscSystem.IsSplitSystem.exists_edgeEquiv`: the edges of the new system.
* `SkeinStructure.Guts.DiscSystem.IsSplitSystem.exists_labels`: its labels.
-/

open Set Metric Topology Equiv Equiv.Perm Relation
open scoped Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {S V : Type*}

/-- The number of the following edge. -/
theorem val_finRotate {n : ℕ} (e : Fin n) : (finRotate n e : ℕ) = ((e : ℕ) + 1) % n := by
  have := e.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- Along a disc the face walk reaches every slot. -/
theorem IsLabelled.sameCycle_slot {D : DiscSystem P m} {slot : (Σ i, Fin (D.sides i)) ≃ S}
    {down : Fin m → Bool} {lo : S → V} {next : Perm S} {across : S → S} {up : S → S → Prop}
    (h : IsLabelled D slot down lo next across up) (i : Fin m) (a a' : Fin (D.sides i)) :
    next.SameCycle (slot ⟨i, a⟩) (slot ⟨i, a'⟩) := by
  have hstep : ∀ a, next.SameCycle (slot ⟨i, a⟩) (slot ⟨i, finRotate _ a⟩) := fun a => by
    rcases h.next_slot i with hn | hn
    · rw [← hn a]
      exact ⟨1, by simp⟩
    · refine SameCycle.symm ?_
      rw [← hn a]
      exact ⟨1, by simp⟩
  have hall : ∀ (n : ℕ) (e : Fin (D.sides i)), (e : ℕ) = ((a : ℕ) + n) % D.sides i →
      next.SameCycle (slot ⟨i, a⟩) (slot ⟨i, e⟩) := by
    intro n
    induction n with
    | zero =>
      intro e he
      obtain rfl : e = a := Fin.ext (by rw [he, add_zero, Nat.mod_eq_of_lt a.isLt])
      exact SameCycle.refl _ _
    | succ n ih =>
      intro e he
      obtain rfl : e = finRotate _ ⟨((a : ℕ) + n) % D.sides i, Nat.mod_lt _ a.pos⟩ :=
        Fin.ext (by rw [val_finRotate, he, Nat.mod_add_mod, ← add_assoc])
      exact (ih _ rfl).trans (hstep _)
  refine hall (D.sides i + (a' : ℕ) - a) a' ?_
  have := a.isLt
  rw [show (a : ℕ) + (D.sides i + (a' : ℕ) - a) = (a' : ℕ) + D.sides i by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt a'.isLt]

variable {D : DiscSystem P m} {i : Fin m} {b : Bool} {j j' : Fin (D.sides i)} {c ε : ℝ}
  {τ : ℂ → X} {s s' : closedBall (0 : ℂ) 1 × ℝ → X} {M O O' : Set X}
  {D' : DiscSystem P (m + 1)}

/-- The edges of the new system are those of the old one. -/
theorem IsSplitSystem.exists_edgeEquiv (hD : IsSplitSystem D i j j' s s' D') (hne : j ≠ j') :
    ∃ f : (Σ a, Fin (D'.sides a)) ≃ Σ l, Fin (D.sides l),
      (∀ e : Fin (D'.sides i.castSucc),
        f ⟨i.castSucc, e⟩ = ⟨i, ⟨((j : ℕ) + e) % D.sides i, Nat.mod_lt _ j.pos⟩⟩) ∧
      (∀ e : Fin (D'.sides (Fin.last m)),
        f ⟨Fin.last m, e⟩ = ⟨i, ⟨((j' : ℕ) + e) % D.sides i, Nat.mod_lt _ j.pos⟩⟩) ∧
      ∀ l, l ≠ i → ∀ (e : Fin (D'.sides l.castSucc)) (e' : Fin (D.sides l)), (e : ℕ) = e' →
        f ⟨l.castSucc, e⟩ = ⟨l, e'⟩ := by
  classical
  let g : ∀ a, Fin (D'.sides a) → Σ l, Fin (D.sides l) :=
    Fin.lastCases (fun e => ⟨i, ⟨((j' : ℕ) + e) % D.sides i, Nat.mod_lt _ j.pos⟩⟩) fun l =>
      if hl : l = i then fun e => ⟨i, ⟨((j : ℕ) + e) % D.sides i, Nat.mod_lt _ j.pos⟩⟩
      else fun e => ⟨l, Fin.cast (hD.sides_old l hl) e⟩
  have hlast : ∀ e, g (Fin.last m) e = ⟨i, ⟨((j' : ℕ) + e) % D.sides i, Nat.mod_lt _ j.pos⟩⟩ :=
    fun e => by simp [g]
  have hfst : ∀ e, g i.castSucc e = ⟨i, ⟨((j : ℕ) + e) % D.sides i, Nat.mod_lt _ j.pos⟩⟩ :=
    fun e => by simp [g]
  have hold : ∀ l, ∀ hl : l ≠ i, ∀ e, g l.castSucc e = ⟨l, Fin.cast (hD.sides_old l hl) e⟩ :=
    fun l hl e => by simp [g, hl]
  obtain ⟨hsum, hpos, hj'⟩ := edgeSteps_add hne
  have hmodj' : ∀ e : ℕ,
      ((j' : ℕ) + e) % D.sides i = ((j : ℕ) + (edgeSteps j j' + e)) % D.sides i := fun e => by
    rw [← hj', Nat.mod_add_mod, add_assoc]
  have hinjmod : ∀ e e' : ℕ, e < D.sides i → e' < D.sides i →
      ((j : ℕ) + e) % D.sides i = ((j : ℕ) + e') % D.sides i → e = e' := fun e e' he he' h =>
    Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' (j : ℕ) h) he he'
  have hbij : Function.Bijective fun p : Σ a, Fin (D'.sides a) => g p.1 p.2 := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, e⟩ ⟨a', e'⟩ heq
      dsimp only at heq
      rcases cases_disc i a with rfl | rfl | ⟨l, hl, rfl⟩ <;>
        rcases cases_disc i a' with rfl | rfl | ⟨l', hl', rfl⟩
      · rw [hlast, hlast] at heq
        have h := congrArg (fun p : Σ l, Fin (D.sides l) => (p.2 : ℕ)) heq
        simp only [hmodj'] at h
        have := hinjmod _ _ (by have := e.isLt.trans_eq hD.sides_snd; omega)
          (by have := e'.isLt.trans_eq hD.sides_snd; omega) h
        rw [Fin.ext (show (e : ℕ) = e' by omega)]
      · rw [hlast, hfst] at heq
        have h := congrArg (fun p : Σ l, Fin (D.sides l) => (p.2 : ℕ)) heq
        simp only [hmodj'] at h
        have := hinjmod _ _ (by have := e.isLt.trans_eq hD.sides_snd; omega)
          (by have := e'.isLt.trans_eq hD.sides_fst; omega) h
        have := e'.isLt.trans_eq hD.sides_fst
        omega
      · rw [hlast, hold _ hl'] at heq
        exact absurd (congrArg Sigma.fst heq).symm hl'
      · rw [hlast, hfst] at heq
        have h := congrArg (fun p : Σ l, Fin (D.sides l) => (p.2 : ℕ)) heq
        simp only [hmodj'] at h
        have := hinjmod _ _ (by have := e.isLt.trans_eq hD.sides_fst; omega)
          (by have := e'.isLt.trans_eq hD.sides_snd; omega) h
        have := e.isLt.trans_eq hD.sides_fst
        omega
      · rw [hfst, hfst] at heq
        have h := congrArg (fun p : Σ l, Fin (D.sides l) => (p.2 : ℕ)) heq
        have := hinjmod _ _ (by have := e.isLt.trans_eq hD.sides_fst; omega)
          (by have := e'.isLt.trans_eq hD.sides_fst; omega) h
        rw [Fin.ext this]
      · rw [hfst, hold _ hl'] at heq
        exact absurd (congrArg Sigma.fst heq).symm hl'
      · rw [hlast, hold _ hl] at heq
        exact absurd (congrArg Sigma.fst heq) hl
      · rw [hfst, hold _ hl] at heq
        exact absurd (congrArg Sigma.fst heq) hl
      · rw [hold _ hl, hold _ hl'] at heq
        obtain rfl : l = l' := congrArg Sigma.fst heq
        have := congrArg (fun p : Σ l, Fin (D.sides l) => (p.2 : ℕ)) heq
        rw [Fin.ext (show (e : ℕ) = e' from this)]
    · rintro ⟨l, e⟩
      rcases eq_or_ne l i with rfl | hl
      · have hej := j.isLt
        have hel := e.isLt
        set r := (D.sides l + (e : ℕ) - j) % D.sides l with hr
        have hrk : r < D.sides l := Nat.mod_lt _ j.pos
        have hre : ((j : ℕ) + r) % D.sides l = e := by
          rw [hr, Nat.add_mod_mod,
            show (j : ℕ) + (D.sides l + (e : ℕ) - j) = (e : ℕ) + D.sides l by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hel]
        by_cases hrd : r < edgeSteps j j'
        · exact ⟨⟨l.castSucc, ⟨r, hD.sides_fst ▸ hrd⟩⟩,
            (hfst _).trans (congrArg (Sigma.mk l) (Fin.ext hre))⟩
        · refine ⟨⟨Fin.last m, ⟨r - edgeSteps j j', by rw [hD.sides_snd]; omega⟩⟩,
            (hlast _).trans (congrArg (Sigma.mk l) (Fin.ext ?_))⟩
          show ((j' : ℕ) + (r - edgeSteps j j')) % D.sides l = e
          rw [hmodj', show edgeSteps j j' + (r - edgeSteps j j') = r by omega, hre]
      · exact ⟨⟨l.castSucc, ⟨e, (hD.sides_old l hl).symm ▸ e.isLt⟩⟩,
          (hold l hl _).trans (congrArg (Sigma.mk l) (Fin.ext rfl))⟩
  exact ⟨Equiv.ofBijective _ hbij, hfst, hlast, fun l hl e e' he =>
    (hold l hl e).trans (congrArg (Sigma.mk l) (Fin.ext he))⟩

/-- Beside a new disc the lower point of an edge is in the outer part with the face of the old
edge, and the upper one stands for the face beyond. -/
theorem IsBigonSplit.sides_fst_spec (hs : IsBigonSplit D i b j j' ε τ s s' M O O')
    (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j') (hX : IsPared P) {σ : Fin (m + 1)}
    (hσ : D'.slab σ = s) (hσn : D'.sides σ = edgeSteps j j') (e : Fin (D'.sides σ))
    (l' : Fin (D.sides i)) (hl : (l' : ℕ) = ((j : ℕ) + e) % D.sides i) :
    (D'.side σ b (D'.edgePoint σ e) ∈ P ∩ O ∧
      D.face (D'.side σ b (D'.edgePoint σ e)) = D.edgeFace i b l') ∧
    IsUpperAt D i b M (D'.side σ (!b) (D'.edgePoint σ e)) (D.edgeFace i (!b) l') := by
  have hpt : ∀ t, D'.slab σ (D'.edgePoint σ e, t) =
      s (rimPoint (π * (2 * ((e : ℕ) : ℝ) + 1 / 2) / edgeSteps j j'), t) := fun t => by
    rw [show D'.edgePoint σ e = rimPoint (π * (2 * ((e : ℕ) : ℝ) + 1 / 2) / D'.sides σ) from rfl,
      show (D'.sides σ : ℝ) = edgeSteps j j' by rw [hσn], hσ]
  have hP := (side_mem (D := D') b (edgePoint_mem_edges D' σ e)).1
  simp only [side, hpt] at hP ⊢
  exact ⟨⟨⟨hP, (hs.side_fst _).2⟩,
      hs.face_fst h hne e (e.2.trans_eq hσn) l' hl (by cases b <;> simp [height])⟩,
    Or.inl ⟨l', rfl, hs.fst_mem_component h hne hX e (e.2.trans_eq hσn) l' hl⟩⟩

/-- **The labels after a compression on a lower side.** -/
theorem IsSplitSystem.exists_labels [Finite S] [DecidableEq S]
    {slot : (Σ i, Fin (D.sides i)) ≃ S} {down : Fin m → Bool} {lo : S → V} {next : Perm S}
    {across : S → S} {up : S → S → Prop} (hX : IsPared P)
    (hD : IsSplitSystem D i j j' s s' D')
    (hs : IsBigonSplit D i (down i) j j' ε τ s s' M O O')
    (h : IsBigonDisc D i (down i) j j' c ε τ) (hne : j ≠ j')
    (hface : D.edgeFace i (down i) j = D.edgeFace i (down i) j')
    (hL : IsLabelled D slot down lo next across up)
    (hsides : ∀ l, 0 < D.sides l)
    (hsep : ∀ l l', connectedComponentIn D.cut (D.side l (down l) 0) ≠
      connectedComponentIn D.cut (D.side l' (!down l') 0)) :
    ∃ (slot' : (Σ a, Fin (D'.sides a)) ≃ S) (down' : Fin (m + 1) → Bool),
      IsLabelled D' slot' down' lo (Equiv.swap (slot ⟨i, j⟩) (slot ⟨i, j'⟩) * next) across
        (fun x y => up x y ∨ x = slot ⟨i, j⟩ ∧ y = slot ⟨i, j'⟩) ∧
      (∀ a a', connectedComponentIn D'.cut (D'.side a (down' a) 0) ≠
        connectedComponentIn D'.cut (D'.side a' (!down' a') 0)) ∧
      (∀ a, ∃ l, connectedComponentIn D'.cut (D'.side a (down' a) 0) ⊆
        connectedComponentIn D.cut (D.side l (down l) 0)) ∧
      ((∀ l l', connectedComponentIn D.cut (D.side l (!down l) 0) =
          connectedComponentIn D.cut (D.side l' (!down l') 0)) →
        ∀ a a', connectedComponentIn D'.cut (D'.side a (!down' a) 0) =
          connectedComponentIn D'.cut (D'.side a' (!down' a') 0)) ∧
      ∀ {C : Type} (Z : Set X) (col : S → C) (hue : X → C),
        col (slot ⟨i, j⟩) = col (slot ⟨i, j'⟩) → D.KeepsAbove slot down Z col hue →
        D'.KeepsAbove slot' down' Z col hue := by
  classical
  have := hX.t2Space
  have hM := hX.isManifold
  set b := down i with hb
  set p := slot ⟨i, j⟩ with hpdef
  set q := slot ⟨i, j'⟩ with hqdef
  have hsep0 : connectedComponentIn D.cut (D.side i b 0) ≠
      connectedComponentIn D.cut (D.side i (!b) 0) := hsep i i
  have h' := h.neg hne hface
  obtain ⟨hO, hO', hJ, hR⟩ := hs.connectedComponentIn_splitCut hM hsep0
  obtain ⟨ecut, -, hdO, hdJ⟩ := hs.splitCut_eq hM hsep0
  obtain ⟨f, hf1, hf2, hf3⟩ := hD.exists_edgeEquiv hne
  set down' : Fin (m + 1) → Bool := Fin.lastCases b down with hdown'
  have hd1 : down' (Fin.last m) = b := by simp [down']
  have hd2 : ∀ l : Fin m, down' l.castSucc = down l := fun l => by simp [down']
  set B := connectedComponentIn D.cut (D.side i b 0) with hBdef
  have hpq : next.SameCycle p q := hL.sameCycle_slot i j j'
  have hsf : ∀ (bb : Fin m → Bool) l e, D.slotFace slot bb (slot ⟨l, e⟩) =
      D.edgeFace l (bb l) e := fun bb l e => by
    rw [slotFace, symm_apply_apply]
  have hsl : D.slotFace slot down p = D.slotFace slot down q := by rw [hsf, hsf]; exact hface
  have hpne : p ≠ q := fun e => hne (eq_of_heq (Sigma.mk.inj_iff.1 (slot.injective e)).2)
  have hlo : lo p = lo q := ((hL.lowerFace_eq_iff p q).1 hsl).1
  -- the places of the points beside the discs
  have hpoints : ∀ (a : Fin (m + 1)) (e : Fin (D'.sides a)),
      (D'.side a (down' a) (D'.edgePoint a e) ∈ P ∩ (O ∪ O' ∪ otherBalls D i b) ∧
        D.face (D'.side a (down' a) (D'.edgePoint a e)) =
          D.slotFace slot down (slot (f ⟨a, e⟩))) ∧
      IsUpperAt D i b M (D'.side a (!down' a) (D'.edgePoint a e))
        (D.slotFace slot (fun l => !down l) (slot (f ⟨a, e⟩))) := by
    intro a e
    rcases cases_disc i a with rfl | rfl | ⟨l, hl, rfl⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hs.swap.sides_fst_spec h' hne.symm hX hD.slab_snd hD.sides_snd e
        ⟨((j' : ℕ) + e) % D.sides i, Nat.mod_lt _ j.pos⟩ rfl
      rw [hd1, hf2, hsf, hsf]
      exact ⟨⟨⟨h1.1, Or.inl (Or.inr h1.2)⟩, h2⟩, h3⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hs.sides_fst_spec h hne hX hD.slab_fst hD.sides_fst e
        ⟨((j : ℕ) + e) % D.sides i, Nat.mod_lt _ j.pos⟩ rfl
      rw [hd2, hf1, hsf, hsf]
      exact ⟨⟨⟨h1.1, Or.inl (Or.inl h1.2)⟩, h2⟩, h3⟩
    · have hpt := hD.edgePoint_old hl e ⟨e, hD.sides_old l hl ▸ e.isLt⟩ rfl
      rw [hd2, hf3 l hl e ⟨e, hD.sides_old l hl ▸ e.isLt⟩ rfl, hsf, hsf, hD.side_old hl,
        hD.side_old hl, hpt]
      set z := D.edgePoint l ⟨e, hD.sides_old l hl ▸ e.isLt⟩
      have hz := edgePoint_mem_edges D l ⟨e, hD.sides_old l hl ▸ e.isLt⟩
      have hlow : D.side l (down l) z ∉ connectedComponentIn D.cut (D.side i (!b) 0) := fun h0 =>
        hsep l i ((connectedComponentIn_side_eq l _ 0 z).trans (connectedComponentIn_eq h0).symm)
      refine ⟨⟨⟨(side_mem _ hz).1, ?_⟩, rfl⟩, Or.inr ⟨side_mem _ hz, fun h0 => ?_, rfl⟩⟩
      · by_cases hB : D.side l (down l) z ∈ B
        · have hn : D.side l (down l) z ∉
              s '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ∪ s' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
            have hsd : D.side l (down l) z ∈ ⋃ l, ⋃ c, range (D.side l c) :=
              mem_iUnion₂.2 ⟨l, down l, z, rfl⟩
            exact fun h0 => h0.elim (fun h => (hs.range_fst (image_subset_range _ _ h)).2 hsd)
              fun h => (hs.range_snd (image_subset_range _ _ h)).2 hsd
          rcases hs.split.subset ⟨hB, hn⟩ with (hm | hm) | hm
          · refine absurd hm (disjoint_left.1 ((hD.isCompression hs h hne hface hX hsep0
              ).disjoint_middle l (down l) ?_) ⟨z, rfl⟩)
            exact fun e => hl (congrArg Prod.fst e)
          · exact Or.inl (Or.inl hm)
          · exact Or.inl (Or.inr hm)
        · exact Or.inr ⟨range_side_subset_cut l _ ⟨z, rfl⟩, fun h0 => h0.elim hB hlow⟩
      · exact hsep i l ((connectedComponentIn_eq h0).trans
          (connectedComponentIn_side_eq l _ z 0))
  -- the ball of an upper point
  have hupball : ∀ {z G}, IsUpperAt D i b M z G →
      z ∈ splitCut D i s s' ∧ (z ∈ joinedBall D i b M ∨ z ∈ otherBalls D i b) := by
    intro z G hz
    have hin : z ∈ joinedBall D i b M ∨ z ∈ otherBalls D i b := by
      rcases hz with ⟨l, -, hz⟩ | ⟨hz, hzB, -⟩
      · exact Or.inl (Or.inl (Or.inl (connectedComponentIn_subset _ _ hz).2))
      · by_cases hzB' : z ∈ connectedComponentIn D.cut (D.side i (!b) 0)
        · exact Or.inl (Or.inr hzB')
        · exact Or.inr ⟨hz.2, fun h => h.elim hzB hzB'⟩
    exact ⟨ecut.symm.subset (hin.elim (fun h => Or.inr (Or.inl (Or.inr h)))
      fun h => Or.inr (Or.inr h)), hin⟩
  have hlowcut : ∀ {z}, z ∈ O ∪ O' ∪ otherBalls D i b → z ∈ splitCut D i s s' := fun hz =>
    ecut.symm.subset (hz.elim (fun h => h.elim Or.inl fun h => Or.inr (Or.inl (Or.inl h)))
      fun h => Or.inr (Or.inr h))
  -- a new ball below and one above are equal only as old balls
  have hballs : ∀ {u v G}, u ∈ O ∪ O' ∪ otherBalls D i b → IsUpperAt D i b M v G →
      connectedComponentIn (splitCut D i s s') u = connectedComponentIn (splitCut D i s s') v →
      u ∈ otherBalls D i b ∧ v ∈ otherBalls D i b ∧
        connectedComponentIn D.cut u = connectedComponentIn D.cut v := by
    intro u v G hu hv he
    obtain ⟨hvc, hv'⟩ := hupball hv
    have hvu : v ∈ connectedComponentIn (splitCut D i s s') u :=
      he ▸ mem_connectedComponentIn hvc
    rcases hu with (hu | hu) | hu
    · rw [hO u hu] at hvu
      rcases hv' with hv' | hv'
      · exact absurd hvu fun h0 => disjoint_left.1 hdJ hv' (Or.inl (Or.inl h0))
      · exact absurd hv' fun h0 => disjoint_left.1 hdO hvu (Or.inr h0)
    · rw [hO' u hu] at hvu
      rcases hv' with hv' | hv'
      · exact absurd hvu fun h0 => disjoint_left.1 hdJ hv' (Or.inl (Or.inr h0))
      · exact absurd (hs.subset_ball (Or.inr hvu)) fun h0 => hv'.2 (Or.inl h0)
    · rw [hR u hu] at hvu
      exact ⟨hu, (hs.mem_nhdsWithin_otherBalls hM hsep0 hu).1 hvu, connectedComponentIn_eq hvu⟩
  let fwd : Prop := ∀ e, next (slot ⟨i, e⟩) = slot ⟨i, finRotate _ e⟩
  let ρ : Perm S := if fwd then 1 else Equiv.swap p q
  set slot' : (Σ a, Fin (D'.sides a)) ≃ S := (f.trans slot).trans ρ with hslot'
  have hρ : ∀ z, ρ z = z ∨ z = p ∧ ρ z = q ∨ z = q ∧ ρ z = p := fun z => by
    by_cases hF : fwd
    · exact Or.inl (by simp [ρ, hF])
    · simp only [ρ, if_neg hF, swap_apply_def]
      split_ifs with h1 h2
      exacts [Or.inr (Or.inl ⟨h1, rfl⟩), Or.inr (Or.inr ⟨h2, rfl⟩), Or.inl rfl]
  have hρlow : ∀ z, D.slotFace slot down (ρ z) = D.slotFace slot down z := fun z => by
    rcases hρ z with e | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e]
    exacts [hsl.symm, hsl]
  -- lower and upper points of slots
  have hlowpt : ∀ x, ∃ u, u ∈ P ∩ (O ∪ O' ∪ otherBalls D i b) ∧
      D.face u = D.slotFace slot down x ∧
      D'.slotFace slot' down' x = D.face u ∩ connectedComponentIn (splitCut D i s s') u ∧
      D'.slotBall slot' down' x = connectedComponentIn (splitCut D i s s') u ∧
      (x = p ∨ x = q → (slot'.symm x).1 = i.castSucc ∧ u ∈ O ∨
        (slot'.symm x).1 = Fin.last m ∧ u ∈ O') := by
    intro x
    obtain ⟨⟨a, e⟩, rfl⟩ := slot'.surjective x
    obtain ⟨⟨hu, hf⟩, -⟩ := hpoints a e
    refine ⟨_, hu, hf.trans (hρlow _).symm, ?_, ?_, ?_⟩
    · rw [slotFace, symm_apply_apply, edgeFace, face, hD.cut_eq,
        hs.component_eq_inter h hne hX hface hsep0 hu]
    · rw [slotBall, symm_apply_apply, hD.cut_eq]
    · rw [symm_apply_apply]
      intro hx
      have hfi : (f ⟨a, e⟩).1 = i := by
        have hz : slot (f ⟨a, e⟩) = p ∨ slot (f ⟨a, e⟩) = q := by
          rcases hρ (slot (f ⟨a, e⟩)) with e' | ⟨e', -⟩ | ⟨e', -⟩
          exacts [e' ▸ hx, Or.inl e', Or.inr e']
        rcases hz with hz | hz <;> rw [slot.injective hz]
      rcases cases_disc i a with rfl | rfl | ⟨l, hl, rfl⟩
      · obtain ⟨⟨h1, -⟩, -⟩ := hs.swap.sides_fst_spec h' hne.symm hX hD.slab_snd hD.sides_snd e
          ⟨((j' : ℕ) + e) % D.sides i, Nat.mod_lt _ j.pos⟩ rfl
        exact Or.inr ⟨rfl, by rw [hd1]; exact h1.2⟩
      · obtain ⟨⟨h1, -⟩, -⟩ := hs.sides_fst_spec h hne hX hD.slab_fst hD.sides_fst e
          ⟨((j : ℕ) + e) % D.sides i, Nat.mod_lt _ j.pos⟩ rfl
        exact Or.inl ⟨rfl, by rw [hd2]; exact h1.2⟩
      · rw [hf3 l hl e ⟨e, hD.sides_old l hl ▸ e.isLt⟩ rfl] at hfi
        exact absurd hfi hl
  set R : S → S → Prop := fun u v => D.slotFace slot (fun i => !down i) u =
    D.slotFace slot (fun i => !down i) v ∨ u = p ∧ v = q with hRdef
  have huppt : ∀ x, ∃ v x₀, EqvGen R x x₀ ∧
      IsUpperAt D i b M v (D.slotFace slot (fun l => !down l) x₀) ∧
      D'.slotFace slot' (fun a => !down' a) x = connectedComponentIn (P ∩ splitCut D i s s') v := by
    intro x
    obtain ⟨⟨a, e⟩, rfl⟩ := slot'.surjective x
    refine ⟨_, slot (f ⟨a, e⟩), ?_, (hpoints a e).2, ?_⟩
    · show EqvGen R (ρ (slot (f ⟨a, e⟩))) _
      rcases hρ (slot (f ⟨a, e⟩)) with e' | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e']; exact EqvGen.refl _
      · rw [e2, e1]
        exact (EqvGen.rel p q (Or.inr ⟨rfl, rfl⟩)).symm _ _
      · rw [e2, e1]
        exact EqvGen.rel p q (Or.inr ⟨rfl, rfl⟩)
    · rw [slotFace, symm_apply_apply, edgeFace, face, hD.cut_eq]
  -- the first edges
  have he1 : 0 < D'.sides i.castSucc := hD.sides_fst ▸ (edgeSteps_add hne).2.1
  have he2 : 0 < D'.sides (Fin.last m) := hD.sides_snd ▸ (edgeSteps_add hne.symm).2.1
  have hs1 : slot' ⟨i.castSucc, ⟨0, he1⟩⟩ = ρ p := by
    show ρ (slot (f ⟨i.castSucc, ⟨0, he1⟩⟩)) = ρ p
    rw [hf1]
    congr 3
    simp [Nat.mod_eq_of_lt j.isLt]
  have hs2 : slot' ⟨Fin.last m, ⟨0, he2⟩⟩ = ρ q := by
    show ρ (slot (f ⟨Fin.last m, ⟨0, he2⟩⟩)) = ρ q
    rw [hf2]
    congr 3
    simp [Nat.mod_eq_of_lt j'.isLt]
  -- the face walk round the new discs
  have hnext : ∀ a, (∀ e, (Equiv.swap p q * next) (slot' ⟨a, e⟩) = slot' ⟨a, finRotate _ e⟩) ∨
      ∀ e, (Equiv.swap p q * next) (slot' ⟨a, finRotate _ e⟩) = slot' ⟨a, e⟩ := by
    have hsl' : ∀ l e, l ≠ i → ρ (slot ⟨l, e⟩) = slot ⟨l, e⟩ ∧
        Equiv.swap p q (slot ⟨l, e⟩) = slot ⟨l, e⟩ := by
      intro l e hl
      have h1 : slot ⟨l, e⟩ ≠ p := fun e' => hl (congrArg Sigma.fst (slot.injective e') :)
      have h2 : slot ⟨l, e⟩ ≠ q := fun e' => hl (congrArg Sigma.fst (slot.injective e') :)
      refine ⟨?_, swap_apply_of_ne_of_ne h1 h2⟩
      rcases hρ (slot ⟨l, e⟩) with e' | ⟨e', -⟩ | ⟨e', -⟩
      exacts [e', absurd e' h1, absurd e' h2]
    -- the walk on a new disc starting at the edge `k₀` and ending before `k₁`
    have key : ∀ (a : Fin (m + 1)) (k₀ k₁ : Fin (D.sides i)), k₀ ≠ k₁ →
        (k₀ = j ∧ k₁ = j' ∨ k₀ = j' ∧ k₁ = j) → D'.sides a = edgeSteps k₀ k₁ →
        (∀ e : Fin (D'.sides a),
          f ⟨a, e⟩ = ⟨i, ⟨((k₀ : ℕ) + e) % D.sides i, Nat.mod_lt _ j.pos⟩⟩) →
        (∀ e, (Equiv.swap p q * next) (slot' ⟨a, e⟩) = slot' ⟨a, finRotate _ e⟩) ∨
          ∀ e, (Equiv.swap p q * next) (slot' ⟨a, finRotate _ e⟩) = slot' ⟨a, e⟩ := by
      intro a k₀ k₁ hk hkk hsa hfa
      obtain ⟨hsum, hpos, hk₁⟩ := edgeSteps_add hk
      obtain ⟨-, hpos', -⟩ := edgeSteps_add hk.symm
      let E : ℕ → S := fun r => slot ⟨i, ⟨((k₀ : ℕ) + r) % D.sides i, Nat.mod_lt _ j.pos⟩⟩
      have hE : ∀ e : Fin (D'.sides a), slot' ⟨a, e⟩ = ρ (E e) := fun e => by
        show ρ (slot (f ⟨a, e⟩)) = _
        rw [hfa]
      have hE0 : E 0 = slot ⟨i, k₀⟩ :=
        congrArg slot (congrArg (Sigma.mk i) (Fin.ext (Nat.mod_eq_of_lt k₀.isLt)))
      have hEd : E (edgeSteps k₀ k₁) = slot ⟨i, k₁⟩ :=
        congrArg slot (congrArg (Sigma.mk i) (Fin.ext hk₁))
      have hk0 : slot ⟨i, k₀⟩ = p ∨ slot ⟨i, k₀⟩ = q :=
        hkk.imp (fun e => by rw [e.1]) fun e => by rw [e.1]
      have hsw : Equiv.swap p q (slot ⟨i, k₀⟩) = slot ⟨i, k₁⟩ ∧
          Equiv.swap p q (slot ⟨i, k₁⟩) = slot ⟨i, k₀⟩ := by
        rcases hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨swap_apply_left _ _, swap_apply_right _ _⟩,
          ⟨swap_apply_right _ _, swap_apply_left _ _⟩]
      have hEinj : ∀ r r', r < D.sides i → r' < D.sides i → E r = E r' → r = r' :=
        fun r r' hr hr' he => Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' (k₀ : ℕ)
          (congrArg (fun p : Σ l, Fin (D.sides l) => (p.2 : ℕ)) (slot.injective he) :)) hr hr'
      have hmid : ∀ r, 0 < r → r < edgeSteps k₀ k₁ → Equiv.swap p q (E r) = E r ∧
          ρ (E r) = E r := by
        intro r hr0 hr
        have h1 : E r ≠ slot ⟨i, k₀⟩ := fun e => hr0.ne'
          (hEinj r 0 (by omega) j.pos (e.trans hE0.symm))
        have h2 : E r ≠ slot ⟨i, k₁⟩ := fun e => hr.ne
          (hEinj r _ (by omega) (by omega) (e.trans hEd.symm))
        have hne_p : E r ≠ p ∧ E r ≠ q := by
          rcases hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [⟨h1, h2⟩, ⟨h2, h1⟩]
        refine ⟨swap_apply_of_ne_of_ne hne_p.1 hne_p.2, ?_⟩
        rcases hρ (E r) with e' | ⟨e', -⟩ | ⟨e', -⟩
        exacts [e', absurd e' hne_p.1, absurd e' hne_p.2]
      have hrot : ∀ e : Fin (D'.sides a), (e : ℕ) + 1 < edgeSteps k₀ k₁ ∧
          (finRotate _ e : ℕ) = (e : ℕ) + 1 ∨
          (e : ℕ) + 1 = edgeSteps k₀ k₁ ∧ (finRotate _ e : ℕ) = 0 := fun e => by
        have he := e.isLt.trans_eq hsa
        rw [val_finRotate, (congrArg (((e : ℕ) + 1) % ·) hsa :
          ((e : ℕ) + 1) % D'.sides a = ((e : ℕ) + 1) % edgeSteps k₀ k₁)]
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt he) with hlt | heq
        · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
        · exact Or.inr ⟨heq, by rw [show (e : ℕ) + 1 = edgeSteps k₀ k₁ from heq, Nat.mod_self]⟩
      have hEsucc : ∀ r, finRotate _ ⟨((k₀ : ℕ) + r) % D.sides i, Nat.mod_lt _ j.pos⟩ =
          (⟨((k₀ : ℕ) + (r + 1)) % D.sides i, Nat.mod_lt _ j.pos⟩ : Fin (D.sides i)) := fun r =>
        Fin.ext (by rw [val_finRotate]; simp only [Nat.mod_add_mod, add_assoc])
      by_cases hF : fwd
      · left
        have hρ1 : ∀ z, ρ z = z := fun z => by simp [ρ, hF]
        intro e
        rw [hE, hE, hρ1, hρ1, Perm.mul_apply, hF, hEsucc]
        show Equiv.swap p q (E ((e : ℕ) + 1)) = _
        rcases hrot e with ⟨hlt, he⟩ | ⟨heq, he⟩ <;> rw [he]
        · exact (hmid _ (Nat.succ_pos _) hlt).1
        · rw [heq, hEd, hE0, hsw.2]
      · right
        have hb' := (hL.next_slot i).resolve_left hF
        have hρ2 : ∀ z, ρ z = Equiv.swap p q z := fun z => by simp [ρ, hF]
        have hback : ∀ r, next (E (r + 1)) = E r := fun r => by
          show next (slot ⟨i, _⟩) = _
          rw [← hEsucc r]
          exact hb' _
        intro e
        rw [hE, hE, Perm.mul_apply]
        have hstep : ρ (E (finRotate _ e : ℕ)) = E ((e : ℕ) + 1) := by
          rcases hrot e with ⟨hlt, he⟩ | ⟨heq, he⟩ <;> rw [he]
          · exact (hmid _ (Nat.succ_pos _) hlt).2
          · rw [heq, hρ2, hE0, hsw.1, hEd]
        rw [hstep, hback, hρ2]
    intro a
    rcases cases_disc i a with rfl | rfl | ⟨l, hl, rfl⟩
    · exact key _ j' j hne.symm (Or.inr ⟨rfl, rfl⟩) hD.sides_snd hf2
    · exact key _ j j' hne (Or.inl ⟨rfl, rfl⟩) hD.sides_fst hf1
    · have hrot : ∀ e : Fin (D'.sides l.castSucc),
          finRotate _ (Fin.cast (hD.sides_old l hl) e) =
            Fin.cast (hD.sides_old l hl) (finRotate _ e) := fun e =>
        Fin.ext (by simp only [val_finRotate, Fin.val_cast, hD.sides_old l hl])
      have hE : ∀ e : Fin (D'.sides l.castSucc),
          slot' ⟨l.castSucc, e⟩ = slot ⟨l, Fin.cast (hD.sides_old l hl) e⟩ := fun e => by
        show ρ (slot (f ⟨l.castSucc, e⟩)) = _
        rw [hf3 l hl e (Fin.cast (hD.sides_old l hl) e) rfl]
        exact (hsl' l _ hl).1
      rcases hL.next_slot l with hn | hn
      · left
        intro e
        rw [hE, hE, Perm.mul_apply, hn, hrot]
        exact (hsl' l _ hl).2
      · right
        intro e
        rw [hE, hE, Perm.mul_apply, ← hrot, hn]
        exact (hsl' l _ hl).2
  have hOO' : ∀ {u v}, u ∈ O → v ∈ O' → connectedComponentIn (splitCut D i s s') u ≠
      connectedComponentIn (splitCut D i s s') v := fun {u v} hu hv e => by
    rw [hO u hu, hO' v hv] at e
    exact disjoint_left.1 hs.disjoint_outer hu (e ▸ hu)
  obtain ⟨u, hu, huf, hus, hub, hupl⟩ := hlowpt p
  obtain ⟨v, hv, hvf, hvs, hvb, hvpl⟩ := hlowpt q
  have hdisc : (slot'.symm p).1 ≠ (slot'.symm q).1 := by
    have e1 : (slot'.symm (ρ p)).1 = i.castSucc := by rw [← hs1, symm_apply_apply]
    have e2 : (slot'.symm (ρ q)).1 = Fin.last m := by rw [← hs2, symm_apply_apply]
    intro e
    refine (Fin.castSucc_lt_last i).ne (e1.symm.trans (Eq.trans ?_ e2))
    by_cases hF : fwd
    · simpa [ρ, hF] using e
    · simpa [ρ, hF] using e.symm
  -- the two slots lie in the two outer parts
  have hpqO : u ∈ O ∧ v ∈ O' ∨ u ∈ O' ∧ v ∈ O := by
    rcases hupl (Or.inl rfl) with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
      rcases hvpl (Or.inr rfl) with ⟨a2, b2⟩ | ⟨a2, b2⟩
    exacts [absurd (a1.trans a2.symm) hdisc, Or.inl ⟨b1, b2⟩, Or.inr ⟨b1, b2⟩,
      absurd (a1.trans a2.symm) hdisc]
  have hball : D'.slotBall slot' down' p ≠ D'.slotBall slot' down' q := by
    rw [hub, hvb]
    rcases hpqO with ⟨a, b⟩ | ⟨a, b⟩
    exacts [hOO' a b, (hOO' b a).symm]
  have hlower : ∀ x y, D'.slotFace slot' down' x = D'.slotFace slot' down' y →
      D.slotFace slot down x = D.slotFace slot down y := by
    intro x y he
    obtain ⟨u, hu, huf, hus, -⟩ := hlowpt x
    obtain ⟨v, hv, hvf, hvs, -⟩ := hlowpt y
    have hv' : v ∈ D'.slotFace slot' down' x := by
      rw [he, hvs]
      exact ⟨mem_connectedComponentIn ⟨hv.1, hs.subset_cut hv.2⟩,
        mem_connectedComponentIn (hlowcut hv.2)⟩
    rw [hus] at hv'
    rw [← huf, ← hvf]
    exact connectedComponentIn_eq hv'.1
  have hkeep : ∀ x y, D.slotFace slot down x = D.slotFace slot down y →
      D.slotFace slot down x ≠ D.slotFace slot down p →
      D'.slotFace slot' down' x = D'.slotFace slot' down' y := by
    intro x y he hxp
    obtain ⟨u, hu, huf, hus, -⟩ := hlowpt x
    obtain ⟨v, hv, hvf, hvs, -⟩ := hlowpt y
    rw [hus, hvs, huf, hvf, he]
    congr 1
    have hFu : v ∈ D.face u := by
      rw [huf, he, ← hvf]
      exact mem_connectedComponentIn ⟨hv.1, hs.subset_cut hv.2⟩
    have hball : v ∈ connectedComponentIn D.cut u :=
      connectedComponentIn_mono u inter_subset_right hFu
    have hF : D.face u ≠ D.edgeFace i b j := by
      rw [huf]
      rw [hsf down i j] at hxp
      exact hxp
    have hRiff : u ∈ otherBalls D i b → v ∈ otherBalls D i b := fun h0 =>
      (hs.mem_nhdsWithin_otherBalls hM hsep0 h0).1 hball
    have hRiff' : v ∈ otherBalls D i b → u ∈ otherBalls D i b := fun h0 =>
      (hs.mem_nhdsWithin_otherBalls hM hsep0 h0).1
        (connectedComponentIn_eq hball ▸ mem_connectedComponentIn (hs.subset_cut hu.2))
    by_cases hR0 : u ∈ otherBalls D i b
    · rw [hR u hR0, hR v (hRiff hR0)]
      exact connectedComponentIn_eq hball
    rcases hu.2.resolve_right hR0 with hu' | hu' <;>
      rcases hv.2.resolve_right (fun h0 => hR0 (hRiff' h0)) with hv' | hv'
    · rw [hO u hu', hO v hv']
    · exact absurd (hs.face_eq_of_mem_fst_snd h hne hX ⟨hu.1, hu'⟩ ⟨hv.1, hv'⟩
        (connectedComponentIn_eq hFu)) hF
    · have := hs.face_eq_of_mem_fst_snd h hne hX ⟨hv.1, hv'⟩ ⟨hu.1, hu'⟩
        (connectedComponentIn_eq hFu).symm
      exact absurd ((connectedComponentIn_eq hFu).trans this) hF
    · rw [hO' u hu', hO' v hv']
  have hsplit : ∀ x, D.slotFace slot down x = D.slotFace slot down p →
      D'.slotFace slot' down' x = D'.slotFace slot' down' p ∨
        D'.slotFace slot' down' x = D'.slotFace slot' down' q := by
    intro x he
    obtain ⟨w, hw, hwf, hws, -⟩ := hlowpt x
    have hwu : w ∈ D.face u := by
      rw [huf, ← he, ← hwf]
      exact mem_connectedComponentIn ⟨hw.1, hs.subset_cut hw.2⟩
    have huB : u ∈ B := hpqO.elim (fun h0 => hs.subset_ball (Or.inl (Or.inr h0.1)))
      fun h0 => hs.subset_ball (Or.inr h0.1)
    have hwB : w ∈ B := by
      rw [hBdef, connectedComponentIn_eq huB]
      exact connectedComponentIn_mono u inter_subset_right hwu
    have hwO : w ∈ O ∨ w ∈ O' := hw.2.resolve_right fun h0 => h0.2 (Or.inl hwB)
    rw [hws, hus, hvs, hwf, huf, hvf, ← hsl, he]
    rcases hpqO with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hwO with hw' | hw'
    · exact Or.inl (by rw [hO w hw', hO u a])
    · exact Or.inr (by rw [hO' w hw', hO' v b])
    · exact Or.inr (by rw [hO w hw', hO v b])
    · exact Or.inl (by rw [hO' w hw', hO' u a])
  have hupper : ∀ x y, D'.slotFace slot' (fun a => !down' a) x =
      D'.slotFace slot' (fun a => !down' a) y → EqvGen R x y := by
    intro x y he
    obtain ⟨v₁, x₀, hx₀, hv₁, hvs₁⟩ := huppt x
    obtain ⟨v₂, y₀, hy₀, hv₂, hvs₂⟩ := huppt y
    have hedge : ∀ z, D.slotFace slot (fun l => !down l) z = D.edgeFace i (!b) j ∨
        D.slotFace slot (fun l => !down l) z = D.edgeFace i (!b) j' → EqvGen R z p := by
      intro z hz
      rcases hz with hz | hz
      · exact EqvGen.rel _ _ (Or.inl (hz.trans (hsf (fun l => !down l) i j).symm))
      · exact (EqvGen.rel z q (Or.inl (hz.trans (hsf (fun l => !down l) i j').symm))).trans _ _ _
          ((EqvGen.rel p q (Or.inr ⟨rfl, rfl⟩)).symm _ _)
    refine hx₀.trans _ _ _ (EqvGen.trans _ y₀ _ ?_ (hy₀.symm _ _))
    rcases hs.eq_or_of_isUpperAt h hne hX hface hsep0 hv₁ hv₂
      (hvs₁.symm.trans (he.trans hvs₂)) with e | ⟨e1, e2⟩
    · exact EqvGen.rel _ _ (Or.inl e)
    · exact (hedge x₀ e1).trans _ _ _ ((hedge y₀ e2).symm _ _)
  have hne' : ∀ x y, D'.slotFace slot' down' x ≠ D'.slotFace slot' (fun a => !down' a) y := by
    intro x y he
    obtain ⟨⟨a, e⟩, rfl⟩ := slot'.surjective x
    obtain ⟨⟨a', e'⟩, rfl⟩ := slot'.surjective y
    obtain ⟨⟨hu, hf⟩, -⟩ := hpoints a e
    obtain ⟨-, hv⟩ := hpoints a' e'
    rw [slotFace, symm_apply_apply, slotFace, symm_apply_apply, edgeFace, edgeFace, face, face,
      hD.cut_eq] at he
    set u := D'.side a (down' a) (D'.edgePoint a e)
    set v := D'.side a' (!down' a') (D'.edgePoint a' e')
    have hvP : v ∈ P := (side_mem (!down' a') (edgePoint_mem_edges D' a' e')).1
    have hvmem : v ∈ connectedComponentIn (P ∩ splitCut D i s s') u :=
      he ▸ mem_connectedComponentIn ⟨hvP, (hupball hv).1⟩
    obtain ⟨huR, -, -⟩ := hballs hu.2 hv
      (connectedComponentIn_eq (connectedComponentIn_mono u inter_subset_right hvmem))
    rw [hs.component_eq_inter h hne hX hface hsep0 hu] at hvmem
    rcases hv with ⟨l, -, hvM⟩ | ⟨-, -, hG⟩
    · have hvB : v ∈ B :=
        hs.subset_ball (Or.inl (Or.inl (connectedComponentIn_subset _ _ hvM).2))
      have hv2 := hvmem.2
      rw [hR u huR] at hv2
      exact ((hs.mem_nhdsWithin_otherBalls hM hsep0 huR).1 hv2).2 (Or.inl hvB)
    · exact hL.slotFace_ne _ _ (hf.symm.trans ((connectedComponentIn_eq hvmem.1).trans hG.symm))
  have hk : ∀ a, 0 < D'.sides a := fun a => by
    rcases cases_disc i a with rfl | rfl | ⟨l, hl, rfl⟩
    exacts [he2, he1, (hD.sides_old l hl).symm ▸ hsides l]
  have hrest : ∀ a, ∃ l, connectedComponentIn D'.cut (D'.side a (down' a) 0) ⊆
      connectedComponentIn D.cut (D.side l (down l) 0) := by
    intro a
    rcases cases_disc i a with rfl | rfl | ⟨l, hl, rfl⟩
    · refine ⟨i, ?_⟩
      rw [hD.cut_eq, hd1, hD.side_snd, hO' _ (hs.side_snd 0).2]
      exact fun x hx => hs.subset_ball (Or.inr hx)
    · refine ⟨i, ?_⟩
      rw [hD.cut_eq, hd2, hD.side_fst, hO _ (hs.side_fst 0).2]
      exact fun x hx => hs.subset_ball (Or.inl (Or.inr hx))
    · obtain ⟨⟨hu, -⟩, -⟩ := hpoints l.castSucc ⟨0, hk _⟩
      rw [connectedComponentIn_side_eq l.castSucc _ 0 (D'.edgePoint l.castSucc ⟨0, hk _⟩),
        hD.cut_eq]
      rw [hd2, hD.side_old hl] at hu ⊢
      rcases hu.2 with (h0 | h0) | h0
      · exact ⟨i, by rw [hO _ h0]; exact fun x hx => hs.subset_ball (Or.inl (Or.inr hx))⟩
      · exact ⟨i, by rw [hO' _ h0]; exact fun x hx => hs.subset_ball (Or.inr hx)⟩
      · exact ⟨l, by rw [hR _ h0, connectedComponentIn_side_eq l _ 0]⟩
  refine ⟨slot', down', hL.swap hpne hpq hlo slot' down' hnext hball hlower hkeep hsplit hupper
    hne', ?_, hrest, ?_, fun Z col hue hc hK =>
      hD.keepsAbove hX hs h hne hface hsep hd1 hd2 hrest huppt hc hK⟩
  · intro a a' he
    obtain ⟨⟨hu, -⟩, -⟩ := hpoints a ⟨0, hk a⟩
    obtain ⟨-, hv⟩ := hpoints a' ⟨0, hk a'⟩
    rw [connectedComponentIn_side_eq a _ 0 (D'.edgePoint a ⟨0, hk a⟩),
      connectedComponentIn_side_eq a' _ 0 (D'.edgePoint a' ⟨0, hk a'⟩), hD.cut_eq] at he
    obtain ⟨huR, hvR, hc⟩ := hballs hu.2 hv he
    rcases cases_disc i a with rfl | rfl | ⟨l, hl, rfl⟩
    · rw [hd1, hD.side_snd] at huR
      exact huR.2 (Or.inl (hs.subset_ball (Or.inr (hs.side_snd _).2)))
    · rw [hd2, hD.side_fst] at huR
      exact huR.2 (Or.inl (hs.subset_ball (Or.inl (Or.inr (hs.side_fst _).2))))
    rcases cases_disc i a' with rfl | rfl | ⟨l', hl', rfl⟩
    · rw [hd1, hD.side_snd] at hvR
      exact hvR.2 (Or.inl (hs.subset_ball (Or.inl (Or.inl (hs.side_snd _).1))))
    · rw [hd2, hD.side_fst] at hvR
      exact hvR.2 (Or.inl (hs.subset_ball (Or.inl (Or.inl (hs.side_fst _).1))))
    rw [hd2, hd2, hD.side_old hl, hD.side_old hl'] at hc
    exact hsep l l' ((connectedComponentIn_side_eq l _ 0 _).trans
      (hc.trans (connectedComponentIn_side_eq l' _ _ 0)))
  · intro hone
    suffices hall : ∀ a, D'.side a (!down' a) 0 ∈ joinedBall D i b M by
      intro a a'
      rw [hD.cut_eq, hJ _ (hall a), hJ _ (hall a')]
    intro a
    rcases cases_disc i a with rfl | rfl | ⟨l, hl, rfl⟩
    · rw [hd1, hD.side_snd]
      exact Or.inl (Or.inl (hs.side_snd 0).1)
    · rw [hd2, hD.side_fst]
      exact Or.inl (Or.inl (hs.side_fst 0).1)
    · rw [hd2, hD.side_old hl]
      refine Or.inr ?_
      rw [hb, hone i l]
      exact mem_connectedComponentIn (range_side_subset_cut l _ ⟨0, rfl⟩)

end SkeinStructure.Guts.DiscSystem

end

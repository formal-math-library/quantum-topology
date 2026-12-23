/-
Taking a planar arc diagram apart from the outside, with its regions.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Sweep
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarEuler

/-!
# The sweep of a planar arc diagram

A planar wiring diagram is built up by a line that passes lowest points of arcs, and holes whose
arcs come from below. For the record of a planar arc diagram the line passes each hole in the region
that the record prescribes. Closed arcs are treated as holes with two marked points, which an arc
joins to each other.

## Main definitions

* `RefinedNotions.IsLabelledSwept`: the picture below a line can be built up with given regions.
* `RefinedNotions.openLoops`: closed arcs become holes.

## Main results

* `RefinedNotions.exists_isLabelledSwept`: every planar arc diagram can be built up with its regions.
-/

namespace RefinedNotions

open BarNatan ArcDiagram

variable {ι : Type} {ks : ι → ℕ} {k : ℕ}

section Sweep

/-- The pictures below a line which are built up by passing lowest points of arcs and holes whose
arcs come from below, with the regions `g x` next to the marked points `x`, the regions `b i` at the
holes without marked points, and the region `u` at both ends of the line. -/
inductive IsLabelledSwept (D : ArcDiagram ι ks k) (g : ArcEnd ι ks k → ℚ) (b : ι → ℚ) (u : ℚ)
    [DecidableEq ι] : Finset ι → List (ArcEnd ι ks k) → Prop
  | nil : IsLabelledSwept D g b u ∅ []
  | arc {C : Finset ι} {L₁ L₂ : List (ArcEnd ι ks k)} (x : ArcEnd ι ks k)
      (h : IsLabelledSwept D g b u C (L₁ ++ L₂)) :
      IsLabelledSwept D g b u C (L₁ ++ x :: D.pair x :: L₂)
  | hole {C : Finset ι} {L₁ M L₂ : List (ArcEnd ι ks k)} {i : ι} {v : ℚ} (hi : i ∉ C)
      (hM : M ~r holeEnds i) (h₁ : IsChained D g u L₁ v) (h₂ : IsChained D g v M v)
      (hb : ks i = 0 → b i = v) (h : IsLabelledSwept D g b u C (L₁ ++ (M ++ L₂))) :
      IsLabelledSwept D g b u (insert i C) (L₁ ++ L₂)

variable {D : ArcDiagram ι ks k} {C : Finset ι} {L L₁ L₂ M : List (ArcEnd ι ks k)}
  {g : ArcEnd ι ks k → ℚ} {b : ι → ℚ} {u : ℚ} [DecidableEq ι] {i : ι}

/-- A picture without holes can be built up. -/
theorem isLabelledSwept_empty (h : IsLine D ∅ L) (hp : HasPotentials D ∅ L) :
    IsLabelledSwept D g b u ∅ L := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    by_cases hL : L = []
    · exact hL ▸ .nil
    · obtain ⟨L₁, x, L₂, rfl⟩ := exists_arc h hp hL fun x hx =>
        (h.active_pair x (Or.inl hx)).resolve_right fun ⟨i, hi, _⟩ => Finset.notMem_empty i hi
      refine .arc x (ih _ ?_ h.arc (hp.arc h) rfl)
      rw [← hn]
      simp

omit [DecidableEq ι] in
/-- A chain is a chain for a function that differs by a constant. -/
theorem IsChained.add {g' : ArcEnd ι ks k → ℚ} {v c : ℚ} (h : IsChained D g u L v)
    (hg : ∀ x ∈ L, g' x = g x + c ∧ g' (D.pair x) = g (D.pair x) + c) :
    IsChained D g' (u + c) L (v + c) := by
  induction L generalizing u with
  | nil => exact congrArg (· + c) h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := hg x (by simp)
    refine ⟨h1.trans (congrArg (· + c) h.1), h2 ▸ ih h.2 fun y hy => hg y (by simp [hy])⟩

/-- Potentials survive when a hole is moved to a line whose arcs do not lead to the holes below. -/
theorem HasPotentials.hole (hp : HasPotentials D (insert i C) (L₁ ++ L₂))
    (h : IsLine D (insert i C) (L₁ ++ L₂)) (hL : ∀ x ∈ L₁ ++ L₂, D.pair x ∈ L₁ ++ L₂)
    (hM : M ~r holeEnds i) : HasPotentials D C (L₁ ++ (M ++ L₂)) := by
  intro z hz hs hC
  have hz' : ∀ x, IsActive (insert i C) (L₁ ++ L₂) x → z (D.pair x) = -z x := fun x hx =>
    hz x ((isActive_hole hM).2 hx)
  have hpL : ∀ x, D.pair x ∈ L₁ ++ L₂ ↔ x ∈ L₁ ++ L₂ := fun x =>
    ⟨fun hx => D.pair_pair x ▸ hL _ hx, hL x⟩
  have h1 : ((L₁ ++ L₂).map z).sum = 0 := by
    have h2 : ((L₁ ++ L₂).map D.pair).Perm (L₁ ++ L₂) :=
      (List.perm_ext_iff_of_nodup (h.nodup.map (Function.Involutive.injective D.pair_pair))
        h.nodup).2 fun x => by
        rw [List.mem_map]
        exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hL y hy, fun hx => ⟨_, hL x hx, D.pair_pair x⟩⟩
    have h3 := (h2.map z).sum_eq
    rw [List.map_map, List.map_congr_left (f := z ∘ D.pair) (g := Neg.neg ∘ z) fun x hx =>
      hz' x (Or.inl hx),
      ← List.map_map, ← List.sum_neg] at h3
    omega
  have h2 : (M.map z).sum = 0 := by
    simp only [List.map_append, List.sum_append] at h1 hs
    omega
  obtain ⟨g, ⟨u, hu⟩, hg, hgz⟩ := hp z hz' h1 fun j hj => by
    rcases Finset.mem_insert.1 hj with rfl | hj
    exacts [(hM.perm.map z).sum_eq ▸ h2, hC j hj]
  obtain ⟨w, hu, hw⟩ := isChained_append.1 hu
  obtain ⟨v, hv⟩ := exists_isChained_of_isRotated hM.symm (hg i (Finset.mem_insert_self i C))
  classical
  set g' : ArcEnd ι ks k → ℚ := fun x => if x ∈ L₁ ++ L₂ then g x + (v - w) else g x
  have h3 : ∀ x ∈ L₁ ++ L₂, g' x = g x + (v - w) ∧ g' (D.pair x) = g (D.pair x) + (v - w) :=
    fun x hx => ⟨if_pos hx, if_pos (hL x hx)⟩
  have h4 : ∀ j ∈ insert i C, ∀ x ∈ holeEnds j, g' x = g x + 0 ∧ g' (D.pair x) = g (D.pair x) + 0 :=
    fun j hj x hx => by
      have h5 : x ∉ L₁ ++ L₂ := fun h6 => h.circle_ne x h6 j hj (mem_holeEnds.1 hx)
      exact ⟨(if_neg h5).trans (add_zero _).symm,
        (if_neg (mt (hpL x).1 h5)).trans (add_zero _).symm⟩
  refine ⟨g', ⟨u + (v - w), isChained_append.2 ⟨v, ?_, isChained_append.2 ⟨v, ?_, ?_⟩⟩⟩,
    fun j hj => ?_, fun x hx => ?_⟩
  · simpa using hu.add fun x hx => h3 x (List.mem_append_left _ hx)
  · simpa using hv.add fun x hx => h4 i (Finset.mem_insert_self i C) x (hM.mem_iff.1 hx)
  · simpa using hw.add fun x hx => h3 x (List.mem_append_right _ hx)
  · obtain ⟨u, hu⟩ := hg j (Finset.mem_insert_of_mem hj)
    exact ⟨u, by simpa using hu.add (h4 j (Finset.mem_insert_of_mem hj))⟩
  · rw [hgz x ((isActive_hole hM).1 hx)]
    by_cases h5 : x ∈ L₁ ++ L₂
    · rw [(h3 x h5).1, (h3 x h5).2]
      ring
    · simp only [g', if_neg h5, if_neg (mt (hpL x).1 h5)]

omit [DecidableEq ι] in
/-- The first value of a chain is taken in it, or it is the last one. -/
theorem IsChained.eq_or {v : ℚ} (h : IsChained D g u L v) : u = v ∨ ∃ y ∈ L, g y = u := by
  cases L with
  | nil => exact Or.inl h
  | cons x l => exact Or.inr ⟨x, by simp, h.1⟩

/-- **The picture below a line can be built up** with given regions, if its flows have potentials
and the regions are connected to the line. -/
theorem isLabelledSwept_of_hasPotentials (hg : ∀ i, ∃ v, IsChained D g v (holeEnds i) v)
    (hc : ∀ S : Set ℚ, u ∈ S → (∀ x, g x ∈ S → g (D.pair x) ∈ S) →
      (∀ x, g x ∈ S) ∧ ∀ i, ks i = 0 → b i ∈ S)
    (h : IsLine D C L) (hp : HasPotentials D C L) (hu : IsChained D g u L u)
    (hL : ∀ x, (∀ i ∈ C, circle x ≠ some i) → g x = u ∨ ∃ y ∈ L, g y = g x) :
    IsLabelledSwept D g b u C L := by
  induction hn : C.card generalizing C L with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hn
    exact isLabelledSwept_empty h hp
  | succ n ih =>
    -- the marked points of a hole, beginning with a given one
    have hrot : ∀ x i, circle x = some i → ∃ M, (x :: M) ~r holeEnds i ∧
        IsChained D g (g (D.pair x)) M (g x) := fun x i hx => by
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (mem_holeEnds.2 hx)
      have hM : (x :: (l₂ ++ l₁)) ~r holeEnds i := by
        rw [hl]
        exact (List.isRotated_append (l := l₁) (l' := x :: l₂)).symm
      obtain ⟨v, rfl, hv⟩ := exists_isChained_of_isRotated hM.symm (hg i)
      exact ⟨_, hM, hv⟩
    by_cases hj : ∃ x ∈ L, ∃ i ∈ C, circle (D.pair x) = some i
    · -- the line passes a hole and an arc that leads to it
      obtain ⟨x, hx, i, hi, hxi⟩ := hj
      obtain ⟨M, hM, hMg⟩ := hrot _ i hxi
      rw [D.pair_pair] at hMg
      obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hx
      obtain ⟨w, h1, rfl, h2⟩ := isChained_append.1 hu
      rw [← Finset.insert_erase hi] at h hp ⊢
      have hi' := Finset.notMem_erase i C
      have e0 : L₁ ++ x :: L₂ = (L₁ ++ [x]) ++ L₂ := by simp
      have e1 : (L₁ ++ [x]) ++ ((D.pair x :: M) ++ L₂) = L₁ ++ x :: D.pair x :: (M ++ L₂) := by simp
      have hp' := hp.join hi' h hM
      rw [e0] at h ⊢
      have h' := h.hole hi' hM
      rw [e1] at h'
      have h3 : ∀ y, y ∈ L₁ ++ x :: L₂ ∨ y = D.pair x ∨ y ∈ M →
          g y = u ∨ ∃ t ∈ L₁ ++ (M ++ L₂), g t = g y := by
        have h4 : g (D.pair x) = u ∨ ∃ t ∈ L₁ ++ (M ++ L₂), g t = g (D.pair x) :=
          h2.eq_or.imp_right fun ⟨t, ht, htg⟩ => ⟨t, by simp [ht], htg⟩
        rintro y (hy | rfl | hy)
        · rcases List.mem_append.1 hy with hy | hy
          · exact Or.inr ⟨y, by simp [hy], rfl⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · rcases hMg.eq_or with h5 | ⟨t, ht, htg⟩
            · rwa [h5]
            · exact Or.inr ⟨t, by simp [ht], htg⟩
          · exact Or.inr ⟨y, by simp [hy], rfl⟩
        · exact h4
        · exact Or.inr ⟨y, by simp [hy], rfl⟩
      refine .hole hi' hM (v := g (D.pair x)) (isChained_append.2 ⟨_, h1, rfl, rfl⟩)
        ⟨rfl, by rwa [D.pair_pair]⟩ (fun h0 => ?_) ?_
      · have := mem_holeEnds.2 hxi
        simp [holeEnds, h0] at this
      rw [e1]
      refine .arc x (ih h'.arc hp' (isChained_append.2 ⟨_, h1, isChained_append.2 ⟨_, hMg, h2⟩⟩)
        (fun y hy => ?_) ?_)
      · by_cases hyi : circle y = some i
        · have := hM.mem_iff.2 (mem_holeEnds.2 hyi)
          exact h3 y (Or.inr (List.mem_cons.1 this))
        · rcases hL y fun j hj hyj => hy j (Finset.mem_erase.2
            ⟨fun h4 => hyi (h4 ▸ hyj), hj⟩) hyj with h4 | ⟨t, ht, htg⟩
          · exact Or.inl h4
          · exact htg ▸ h3 t (Or.inl ht)
      · rw [Finset.card_erase_of_mem hi, hn, Nat.add_sub_cancel]
    · -- the line passes a hole in a region that it meets
      have hpair : ∀ x ∈ L, D.pair x ∈ L := fun x hx =>
        (h.active_pair x (Or.inl hx)).resolve_right fun ⟨i, hi, hxi⟩ => hj ⟨x, hx, i, hi, hxi⟩
      obtain ⟨i, hi, v, M, hv, hM, hMv, hb⟩ : ∃ i ∈ C, ∃ v M, (v = u ∨ ∃ y ∈ L, g y = v) ∧
          M ~r holeEnds i ∧ IsChained D g v M v ∧ (ks i = 0 → b i = v) := by
        have key : ∀ x, ∀ i ∈ C, circle x = some i → (g x = u ∨ ∃ y ∈ L, g y = g x) →
            ∃ i ∈ C, ∃ v M, (v = u ∨ ∃ y ∈ L, g y = v) ∧ M ~r holeEnds i ∧ IsChained D g v M v ∧
              (ks i = 0 → b i = v) := fun x i hi hxi hx => by
          obtain ⟨M, hM, hMg⟩ := hrot x i hxi
          refine ⟨i, hi, _, _, hx, hM, ⟨rfl, hMg⟩, fun h0 => ?_⟩
          have := mem_holeEnds.2 hxi
          simp [holeEnds, h0] at this
        by_cases hS : ∀ x, (g x = u ∨ ∃ y ∈ L, g y = g x) →
            g (D.pair x) = u ∨ ∃ y ∈ L, g y = g (D.pair x)
        · obtain ⟨i, hi⟩ := Finset.card_pos.1 (hn.symm ▸ n.succ_pos : 0 < C.card)
          obtain ⟨h1, h2⟩ := hc {w | w = u ∨ ∃ y ∈ L, g y = w} (Or.inl rfl) hS
          rcases Nat.eq_zero_or_pos (ks i) with h0 | h0
          · refine ⟨i, hi, b i, [], h2 i h0, ?_, rfl, fun _ => rfl⟩
            rw [List.eq_nil_iff_length_eq_zero.2
              (show (holeEnds i).length = 0 by simp [holeEnds, h0])]
          · exact key (Sum.inr ⟨i, ⟨0, h0⟩⟩) i hi rfl (h1 _)
        · push Not at hS
          obtain ⟨x, hx, hx'⟩ := hS
          obtain ⟨j, hj, hxj⟩ : ∃ j ∈ C, circle (D.pair x) = some j := by
            by_contra! h1
            exact (hL _ h1).elim hx'.1 fun ⟨y, hy, h2⟩ => hx'.2 y hy h2
          have h1 := h.active_pair _ (Or.inr ⟨j, hj, hxj⟩)
          rw [D.pair_pair] at h1
          obtain ⟨i, hi, hxi⟩ := h1.resolve_left fun h2 => h.circle_ne _ (hpair x h2) j hj hxj
          exact key x i hi hxi hx
      obtain ⟨L₁, L₂, rfl, h1, h2⟩ : ∃ L₁ L₂, L = L₁ ++ L₂ ∧ IsChained D g u L₁ v ∧
          IsChained D g v L₂ u := by
        rcases hv with rfl | ⟨y, hy, rfl⟩
        · exact ⟨[], L, rfl, rfl, hu⟩
        · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hy
          obtain ⟨w, h1, rfl, h2⟩ := isChained_append.1 hu
          exact ⟨L₁, y :: L₂, rfl, h1, rfl, h2⟩
      rw [← Finset.insert_erase hi] at h hp ⊢
      have hi' := Finset.notMem_erase i C
      refine .hole hi' hM h1 hMv hb (ih (h.hole hi' hM) (hp.hole h hpair hM)
        (isChained_append.2 ⟨_, h1, isChained_append.2 ⟨_, hMv, h2⟩⟩) (fun y hy => ?_) ?_)
      · by_cases hyi : circle y = some i
        · exact Or.inr ⟨y, by simp [hM.mem_iff.2 (mem_holeEnds.2 hyi)], rfl⟩
        · refine (hL y fun j hj hyj => hy j (Finset.mem_erase.2 ⟨fun h4 => hyi (h4 ▸ hyj), hj⟩)
            hyj).imp_right fun ⟨t, ht, htg⟩ => ⟨t, ?_, htg⟩
          rw [List.mem_append] at ht
          simp only [List.mem_append]
          tauto
      · rw [Finset.card_erase_of_mem hi, hn, Nat.add_sub_cancel]

end Sweep

/-! ### Closed arcs -/

section OpenLoops

variable {κ : Type} {ms : κ → ℕ}

/-- The marked points of a diagram with further holes. -/
def liftEnd (ms : κ → ℕ) (x : ArcEnd ι ks k) : ArcEnd (ι ⊕ κ) (Sum.elim ks ms) k :=
  Sum.map id (fun y => ⟨Sum.inl y.1, y.2⟩) x

theorem liftEnd_injective : Function.Injective (liftEnd ms : ArcEnd ι ks k → _) := by
  rintro (q | ⟨i, j⟩) (q' | ⟨i', j'⟩) h
  · exact congrArg _ (Sum.inl_injective h)
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inr_injective h)
    obtain rfl := Sum.inl_injective h1
    exact congrArg _ (Sigma.ext rfl h2)

/-- The closed arcs become holes with two marked points, which an arc joins to each other. -/
def openLoops (D : ArcDiagram ι ks k) :
    ArcDiagram (ι ⊕ Fin D.loops) (Sum.elim ks fun _ => 2) k where
  pair
    | Sum.inl q => liftEnd _ (D.pair (Sum.inl q))
    | Sum.inr ⟨Sum.inl i, j⟩ => liftEnd _ (D.pair (Sum.inr ⟨i, j⟩))
    | Sum.inr ⟨Sum.inr l, j⟩ => Sum.inr ⟨Sum.inr l, Fin.rev (n := 2) j⟩
  pair_pair := by
    have key : ∀ x : ArcEnd ι ks k, (match liftEnd (fun _ => 2) x with
      | Sum.inl q => liftEnd _ (D.pair (Sum.inl q))
      | Sum.inr ⟨Sum.inl i, j⟩ => liftEnd _ (D.pair (Sum.inr ⟨i, j⟩))
      | Sum.inr ⟨Sum.inr l, j⟩ => Sum.inr ⟨Sum.inr l, Fin.rev (n := 2) j⟩ :
        ArcEnd (ι ⊕ Fin D.loops) (Sum.elim ks fun _ => 2) k) = liftEnd _ (D.pair x) := by
      rintro (q | ⟨i, j⟩) <;> rfl
    rintro (q | ⟨i | l, j⟩)
    · exact (key _).trans (by rw [D.pair_pair]; rfl)
    · exact (key _).trans (by rw [D.pair_pair]; rfl)
    · exact congrArg (fun t : Fin 2 => (Sum.inr ⟨Sum.inr l, t⟩ :
        ArcEnd (ι ⊕ Fin D.loops) (Sum.elim ks fun _ => 2) k)) (Fin.rev_rev (n := 2) j)
  pair_ne := by
    rintro (q | ⟨i | l, j⟩) h
    · exact D.pair_ne _ (liftEnd_injective h)
    · exact D.pair_ne _ (liftEnd_injective h)
    · exact (by decide : ∀ j : Fin 2, Fin.rev j ≠ j) j
        (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2)
  loops := 0

theorem openLoops_pair_liftEnd (D : ArcDiagram ι ks k) (x : ArcEnd ι ks k) :
    (openLoops D).pair (liftEnd _ x) = liftEnd _ (D.pair x) := by
  rcases x with q | ⟨i, j⟩ <;> rfl

/-- A function on the marked points and on the closed arcs is a function on the regions of the
diagram with opened closed arcs. -/
theorem exists_isChained_openLoops {D : ArcDiagram ι ks k}
    {g : ArcEnd (ι ⊕ Fin D.loops) (Sum.elim ks fun _ => 2) k → ℚ}
    (hg : ∀ x, g (liftEnd _ (rotPerm ι ks k x)) = g (liftEnd _ (D.pair x))) :
    (∃ u, IsChained (openLoops D) g u (outerEnds _ k) u) ∧
      ∀ i, ∃ u, IsChained (openLoops D) g u (holeEnds i) u := by
  refine exists_isChained_ends fun x => ?_
  rcases x with q | ⟨i | l, j⟩
  · exact hg (Sum.inl q)
  · exact hg (Sum.inr ⟨i, j⟩)
  · refine congrArg (fun t : Fin 2 => g (Sum.inr ⟨Sum.inr l, t⟩)) ?_
    exact (by decide : ∀ j : Fin 2, finRotate 2 j = Fin.rev j) j

/-- The last marked point is the first one clockwise. -/
theorem outerEnds_succ (ks : ι → ℕ) (k : ℕ) :
    outerEnds ks (k + 1) =
      Sum.inl (Fin.last k) :: (List.ofFn fun q => Sum.inl q.castSucc).reverse := by
  rw [outerEnds, List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  rfl

/-- A function on the old and on the new marked points. -/
theorem exists_apply_liftEnd (f : ArcEnd ι ks k → ℚ) (f' : κ → Fin 2 → ℚ) :
    ∃ g : ArcEnd (ι ⊕ κ) (Sum.elim ks fun _ => 2) k → ℚ, (∀ x, g (liftEnd _ x) = f x) ∧
      ∀ l (j : Fin 2), g (Sum.inr ⟨Sum.inr l, j⟩) = f' l j := by
  refine ⟨fun
    | Sum.inl q => f (Sum.inl q)
    | Sum.inr ⟨Sum.inl i, j⟩ => f (Sum.inr ⟨i, j⟩)
    | Sum.inr ⟨Sum.inr l, j⟩ => f' l j, ?_, fun _ _ => rfl⟩
  rintro (q | ⟨i, j⟩) <;> rfl

variable [Fintype ι] [DecidableEq ι]

/-- **Every planar arc diagram can be built up** with its regions. -/
theorem exists_isLabelledSwept (D : PlanarArcCode ι ks k) :
    ∃ g : ArcEnd (ι ⊕ Fin D.toArcDiagram.loops) (Sum.elim ks fun _ => 2) k → ℚ,
      (∀ x, g (liftEnd _ x) = (D.region x : ℕ)) ∧
      (∀ l, ∃ a b, D.sides l = s(a, b) ∧ g (Sum.inr ⟨Sum.inr l, (0 : Fin 2)⟩) = (a : ℕ) ∧
        g (Sum.inr ⟨Sum.inr l, (1 : Fin 2)⟩) = (b : ℕ)) ∧
      IsChained (openLoops D.toArcDiagram) g (D.base none : ℕ) (outerEnds _ k)
        (D.base none : ℕ) ∧
      IsLabelledSwept (openLoops D.toArcDiagram) g
        (Sum.elim (fun i => ((D.base (some i) : ℕ) : ℚ)) 0) (D.base none : ℕ) Finset.univ
        (outerEnds _ k) := by
  have hab : ∀ l, ∃ ab : Fin 2 → Fin D.regions, D.sides l = s(ab 0, ab 1) := fun l => by
    induction D.sides l with
    | _ a b => exact ⟨![a, b], rfl⟩
  choose ab hab using hab
  obtain ⟨g, hg, hgl⟩ := exists_apply_liftEnd (fun x => ((D.region x : ℕ) : ℚ))
    fun l j => ((ab l j : ℕ) : ℚ)
  have hch := exists_isChained_openLoops (D := D.toArcDiagram) (g := g) fun x => by
    have h1 := D.region_face (D.toArcDiagram.pair x)
    rw [D.toArcDiagram.pair_pair] at h1
    rw [hg, hg, h1]
  have hu : IsChained (openLoops D.toArcDiagram) g (D.base none : ℕ) (outerEnds _ k)
      (D.base none : ℕ) := by
    obtain ⟨u, hu⟩ := hch.1
    rcases k with - | n
    · rfl
    · rw [outerEnds_succ] at hu ⊢
      have h1 : g (Sum.inl (Fin.last n)) = (D.base none : ℕ) := by
        rw [← D.region_base.1 (Fin.last n) rfl]
        exact hg (Sum.inl (Fin.last n))
      rwa [← hu.1, h1] at hu
  refine ⟨g, hg, fun l => ⟨_, _, hab l, hgl l 0, hgl l 1⟩, hu, isLabelledSwept_of_hasPotentials
    hch.2 (fun S hS hSp => ?_) (isLine_univ _) (fun z hz hL hC => ?_) hu fun x hx => ?_⟩
  · have hp : ∀ x, g ((openLoops D.toArcDiagram).pair x) ∈ S ↔ g x ∈ S := fun x =>
      ⟨fun h => (openLoops D.toArcDiagram).pair_pair x ▸ hSp _ h, hSp x⟩
    have key : ∀ r : Fin D.regions, ((r : ℕ) : ℚ) ∈ S := fun r => by
      classical
      have h1 := D.connected (fun r => decide (((r : ℕ) : ℚ) ∈ S)) (fun x => ?_) (fun l => ?_) r
        (D.base none)
      · simpa [hS] using h1
      · have h2 := hp (liftEnd _ x)
        rw [openLoops_pair_liftEnd, hg, hg] at h2
        exact decide_eq_decide.2 h2
      · rw [hab l, Sym2.map_mk, Sym2.mk_isDiag_iff]
        have h2 := hp (Sum.inr ⟨Sum.inr l, (1 : Fin 2)⟩)
        rw [hgl l 1] at h2
        exact decide_eq_decide.2 ((hgl l 0).symm ▸ h2 :)
    refine ⟨?_, ?_⟩
    · rintro (q | ⟨i | l, j⟩)
      · exact Set.mem_of_eq_of_mem (hg (Sum.inl q)) (key _)
      · exact Set.mem_of_eq_of_mem (hg (Sum.inr ⟨i, j⟩)) (key _)
      · exact Set.mem_of_eq_of_mem (hgl l j) (key _)
    · rintro (i | l) hi
      · exact key _
      · exact absurd hi two_ne_zero
  · have hz (x) : z ((openLoops D.toArcDiagram).pair x) = -z x := hz x (isActive_univ x)
    obtain ⟨f, hf, hfz⟩ := D.planar.exists_potential (fun x => (z (liftEnd _ x) : ℚ))
      (fun x => by rw [← openLoops_pair_liftEnd, hz, Int.cast_neg])
      (by
        rw [outerEnds, List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn] at hL
        exact_mod_cast hL)
      (fun i => by
        have h1 := hC (Sum.inl i) (Finset.mem_univ _)
        rw [holeEnds, List.map_ofFn, List.sum_ofFn] at h1
        exact_mod_cast h1)
    obtain ⟨f', hf', hfl⟩ := exists_apply_liftEnd f fun l j =>
      if j = 0 then (z (Sum.inr ⟨Sum.inr l, (0 : Fin 2)⟩) : ℚ) else 0
    have hch' := exists_isChained_openLoops (D := D.toArcDiagram) (g := f') fun x => by
      have h1 := hf (D.toArcDiagram.pair x)
      rw [D.toArcDiagram.pair_pair] at h1
      rw [hf', hf', h1]
    refine ⟨f', hch'.1, fun i _ => hch'.2 i, ?_⟩
    rintro (q | ⟨i | l, j⟩) -
    · have h1 := hfz (Sum.inl q)
      rwa [← hf', ← hf' (D.toArcDiagram.pair _)] at h1
    · have h1 := hfz (Sum.inr ⟨i, j⟩)
      rwa [← hf', ← hf' (D.toArcDiagram.pair _)] at h1
    · have h0 : f' (Sum.inr ⟨Sum.inr l, (0 : Fin 2)⟩) = z (Sum.inr ⟨Sum.inr l, (0 : Fin 2)⟩) :=
        (hfl l 0).trans (if_pos rfl)
      have h1 : f' (Sum.inr ⟨Sum.inr l, (1 : Fin 2)⟩) = 0 := (hfl l 1).trans (if_neg one_ne_zero)
      have h2 : ∀ j : Fin 2, ((z (Sum.inr ⟨Sum.inr l, j⟩) : ℤ) : ℚ) =
          f' (Sum.inr ⟨Sum.inr l, j⟩) - f' (Sum.inr ⟨Sum.inr l, Fin.rev j⟩) := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · exact h0.symm.trans ((sub_zero _).symm.trans (congrArg (_ - ·) h1.symm))
        · refine ((congrArg Int.cast (hz (Sum.inr ⟨Sum.inr l, (0 : Fin 2)⟩))).trans ?_)
          rw [Int.cast_neg, ← h0, ← zero_sub]
          exact congrArg (· - _) h1.symm
      exact h2 j
  · rcases x with q | y
    · exact Or.inr ⟨_, List.mem_reverse.2 (List.mem_ofFn.2 ⟨q, rfl⟩), rfl⟩
    · exact (hx y.1 (Finset.mem_univ _) rfl).elim

end OpenLoops

end RefinedNotions

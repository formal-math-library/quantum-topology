import Canon.Lemmas.BarNatan.CircleIdentities

/-!
# Cubes of smoothings with one circle

The chain maps of the second and third Reidemeister moves contract a circle in the cube of a
diagram.  The identities behind them are stated in `Canon/Lemmas/BarNatan/ReductionCheck.lean` for a
cube of smoothings `BarNatan.CobCube`.  This file proves them for every cube with one circle
(`BarNatan.CobCube.HasCircle`): all cobordisms that occur are determined by their degrees and their
connections, so that only the signs have to be compared (`BarNatan.CobCube.SignCheck`).
-/

namespace BarNatan

open Finset

variable {k : ℕ}

section Terms

variable {O O' O'' : Smoothing k}

/-- The terms of a list are cobordisms of degree `d` without closed components. -/
def IsHomogeneousTerms (d : ℤ) (l : List (ℤ × Cobordism O O')) : Prop :=
  ∀ p ∈ l, p.2.closed = 0 ∧ p.2.degree = d

theorem IsHomogeneousTerms.append {d : ℤ} {l l' : List (ℤ × Cobordism O O')}
    (h : IsHomogeneousTerms d l) (h' : IsHomogeneousTerms d l') :
    IsHomogeneousTerms d (l ++ l') := fun p hp =>
  (List.mem_append.1 hp).elim (h p) (h' p)

theorem IsHomogeneousTerms.neg {d : ℤ} {l : List (ℤ × Cobordism O O')}
    (h : IsHomogeneousTerms d l) : IsHomogeneousTerms d (negTerms l) := fun p hp => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact h q hq

/-- The composites of homogeneous terms are homogeneous, provided that every loop of the middle
smoothing is joined to a port of the composite. -/
theorem IsHomogeneousTerms.comp {d d' : ℤ} {l : List (ℤ × Cobordism O O')}
    {l' : List (ℤ × Cobordism O' O'')} (h : IsHomogeneousTerms d l) (h' : IsHomogeneousTerms d' l')
    (hm : ∀ m : O'.Loop, (∀ p ∈ l, ∃ i, p.2.rel.r (Sum.inr (Sum.inr m)) (Sum.inl i)) ∨
      ∀ q ∈ l', ∃ i, q.2.rel.r (Sum.inr (Sum.inl m)) (Sum.inl i)) :
    IsHomogeneousTerms (d + d') (compTerms l l') := fun p hp => by
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hp
  change (q.2.compSearch q'.2).closed = 0 ∧ (q.2.compSearch q'.2).degree = d + d'
  rw [← Cobordism.comp_eq_compSearch]
  refine ⟨Cobordism.closed_comp_eq_zero _ _ (h q hq).1 (h' q' hq').1 fun m => ?_, ?_⟩
  · rcases hm m with hm | hm
    · obtain ⟨i, hi⟩ := hm q hq
      exact ⟨Sum.inl i, q.2.glue_lowPort _ hi⟩
    · obtain ⟨i, hi⟩ := hm q' hq'
      exact ⟨Sum.inl i, q.2.glue_upPort _ hi⟩
  · rw [Cobordism.degree_comp, (h q hq).2, (h' q' hq').2]

/-- Between smoothings without loops, lists of terms of degree `-1` without closed components are
equal as soon as their coefficients are. -/
theorem IsHomogeneousTerms.eq_of_map_fst [IsEmpty O.Loop] [IsEmpty O'.Loop] :
    ∀ {l l' : List (ℤ × Cobordism O O')}, IsHomogeneousTerms (-1) l → IsHomogeneousTerms (-1) l' →
      l.map Prod.fst = l'.map Prod.fst → l = l'
  | [], [], _, _, _ => rfl
  | [], q :: l', _, _, h => by simp at h
  | p :: l, [], _, _, h => by simp at h
  | p :: l, q :: l', hl, hl', h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    have hp := hl p List.mem_cons_self
    have hq := hl' q List.mem_cons_self
    rw [Prod.ext h.1 (Cobordism.eq_of_neg_one_le_degree _ _ hp.1 hq.1 hp.2.ge hq.2.ge),
      eq_of_map_fst (fun p h => hl p (List.mem_cons_of_mem _ h))
        (fun p h => hl' p (List.mem_cons_of_mem _ h)) h.2]

/-- The products of the coefficients of two lists of terms, in the order of `compTerms`. -/
def compSigns (l l' : List ℤ) : List ℤ :=
  l.flatMap fun a => l'.map fun b => a * b

theorem map_fst_compTerms (l : List (ℤ × Cobordism O O')) (l' : List (ℤ × Cobordism O' O'')) :
    (compTerms l l').map Prod.fst = compSigns (l.map Prod.fst) (l'.map Prod.fst) := by
  simp only [compTerms, compSigns, List.map_flatMap, List.flatMap_map, List.map_map]
  rfl

theorem map_fst_negTerms (l : List (ℤ × Cobordism O O')) :
    (negTerms l).map Prod.fst = (l.map Prod.fst).map Neg.neg := by
  simp only [negTerms, List.map_map]
  rfl

end Terms

namespace CobCube

variable {n n' : ℕ} (Q : CobCube k n) (Q' : CobCube k n') {bot circ top : Fin n → Bool}
  {c' : Option ((Fin n' → Bool) × (Fin n' → Bool) × (Fin n' → Bool))}
  {τ : (Fin n → Bool) → Fin n' → Bool} {ε : (Fin n → Bool) → ℤ} {δ : ℤ} {x y : Fin k}

/-- The coefficients of the terms of a signed edge map. -/
def edgeSigns (s s' : Fin n → Bool) : List ℤ :=
  if IsCubeEdge s s' then [cubeSign inferInstance s s'] else []

/-- The coefficients of the terms of the reduced differential. -/
def reducedSigns (bot circ top a a' : Fin n → Bool) : List ℤ :=
  edgeSigns a a' ++
    ((compSigns (edgeSigns a circ)
        (compSigns [cubeSign inferInstance bot circ] (edgeSigns bot a'))).map Neg.neg ++
      (compSigns (edgeSigns a top)
        (compSigns [cubeSign inferInstance circ top] (edgeSigns circ a'))).map Neg.neg)

/-- The coefficients of the terms of the reduced differential of a cube with or without a circle. -/
def optReducedSigns (c : Option ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)))
    (a a' : Fin n → Bool) : List ℤ :=
  match c with
  | none => edgeSigns a a'
  | some c => reducedSigns c.1 c.2.1 c.2.2 a a'

/-- **The signs behind the identities of the reduced differentials**: off the vertices of the
circles, the coefficients of the reduced differentials of the two sides agree, those of the
identification being taken into account. -/
def SignCheck (bot circ top : Fin n → Bool)
    (c' : Option ((Fin n' → Bool) × (Fin n' → Bool) × (Fin n' → Bool)))
    (τ : (Fin n → Bool) → Fin n' → Bool) (ε : (Fin n → Bool) → ℤ) : Prop :=
  ∀ a a', ¬ Contracted (some (bot, circ, top)) a → ¬ Contracted (some (bot, circ, top)) a' →
    compSigns (reducedSigns bot circ top a a') [ε a'] =
      compSigns [ε a] (optReducedSigns c' (τ a) (τ a'))

instance (bot circ top : Fin n → Bool)
    (c' : Option ((Fin n' → Bool) × (Fin n' → Bool) × (Fin n' → Bool)))
    (τ : (Fin n → Bool) → Fin n' → Bool) (ε : (Fin n → Bool) → ℤ) :
    Decidable (SignCheck bot circ top c' τ ε) :=
  inferInstanceAs (Decidable (∀ _ _, _ → _ → _))

theorem map_fst_edgeTerms (s s' : Fin n → Bool) :
    (Q.edgeTerms s s').map Prod.fst = edgeSigns s s' := by
  unfold edgeTerms edgeSigns
  split_ifs <;> rfl

theorem map_fst_optReducedTerms
    (c : Option ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))) (a a' : Fin n → Bool) :
    (Q.optReducedTerms c a a').map Prod.fst = optReducedSigns c a a' := by
  rcases c with _ | c
  · exact Q.map_fst_edgeTerms a a'
  · simp only [optReducedTerms, optReducedSigns, reducedTerms, reducedSigns, List.map_append,
      map_fst_negTerms, map_fst_compTerms, map_fst_edgeTerms]
    rfl

/-- The cobordisms along the edges of a cube are saddles: they have degree `-1` and no closed
components. -/
structure HasSaddles : Prop where
  /-- The cobordisms along the edges have no closed components. -/
  closed : ∀ s s', IsCubeEdge s s' → (Q.cob s s').closed = 0
  /-- The cobordisms along the edges have degree `-1`. -/
  degree : Q.EdgeDegCheck

/-- **A cube of smoothings with one circle.**  The edges of the cube are saddles, the smoothing at
`circ` has one loop, and the others have none.  The smoothings at `bot` and `top`, the two
neighbours of `circ` below and above it, have the arcs of that at `circ`, and the edges join its
loop to the different arcs through `y` and through `x`.  The loop is joined to an arc along every
other edge. -/
structure HasCircle (bot circ top : Fin n → Bool) (x y : Fin k) : Prop extends Q.HasSaddles where
  edge_bot : IsCubeEdge bot circ
  edge_top : IsCubeEdge circ top
  isEmpty : ∀ s, s ≠ circ → IsEmpty (Q.X s).Loop
  card_loop : Fintype.card (Q.X circ).Loop = 1
  pair_bot : ∀ q, (Q.X bot).pair q = (Q.X circ).pair q
  pair_top : ∀ q, (Q.X top).pair q = (Q.X circ).pair q
  joined_bot : ∀ l, (Q.cob bot circ).rel.r (Sum.inr (Sum.inr l)) (Sum.inl y)
  joined_top : ∀ l, (Q.cob circ top).rel.r (Sum.inr (Sum.inl l)) (Sum.inl x)
  ne_arc : ¬ (y = x ∨ y = (Q.X circ).pair x)
  joined_into : ∀ s, IsCubeEdge s circ → ∀ l, ∃ i,
    (Q.cob s circ).rel.r (Sum.inr (Sum.inr l)) (Sum.inl i)
  joined_out : ∀ s, IsCubeEdge circ s → ∀ l, ∃ i,
    (Q.cob circ s).rel.r (Sum.inr (Sum.inl l)) (Sum.inl i)

variable {Q Q'}

theorem HasSaddles.edgeTerms (h : Q.HasSaddles) (s s' : Fin n → Bool) :
    IsHomogeneousTerms (-1) (Q.edgeTerms s s') := fun p hp => by
  unfold CobCube.edgeTerms at hp
  split_ifs at hp with hs
  · rw [List.mem_singleton.1 hp]
    exact ⟨h.closed s s' hs, h.degree s s' hs⟩
  · exact absurd hp List.not_mem_nil

/-- **The identities of the side of a circle hold for every circle.** -/
theorem HasCircle.sideCheck (h : Q.HasCircle bot circ top x y) : Q.SideCheck bot circ top x y := by
  obtain ⟨l, hl⟩ := Fintype.card_eq_one_iff.1 h.card_loop
  have := h.isEmpty bot (ne_of_isCubeEdge h.edge_bot)
  have := h.isEmpty top (ne_of_isCubeEdge h.edge_top).symm
  exact ⟨h.edge_bot, h.edge_top, CircleIds.of_rel hl h.pair_bot h.pair_top
    (h.closed _ _ h.edge_bot) (h.closed _ _ h.edge_top) (h.degree _ _ h.edge_bot)
    (h.degree _ _ h.edge_top) (h.joined_bot l) (h.joined_top l) h.ne_arc⟩

/-- The cap and the cup of the circle have degree `1`. -/
theorem HasCircle.degree_disks_eq_one (h : Q.HasCircle bot circ top x y) :
    (Cobordism.disks (Q.X circ) (Q.X bot)).degree = 1 ∧
      (Cobordism.disks (Q.X top) (Q.X circ)).degree = 1 := by
  have := h.isEmpty bot (ne_of_isCubeEdge h.edge_bot)
  have := h.isEmpty top (ne_of_isCubeEdge h.edge_top).symm
  constructor
  · rw [Cobordism.degree_disks_of_pair_eq fun q => (h.pair_bot q).symm, h.card_loop,
      Fintype.card_eq_zero]
    rfl
  · rw [Cobordism.degree_disks_of_pair_eq h.pair_top, h.card_loop, Fintype.card_eq_zero]
    rfl

/-- The terms of the reduced differential of a cube with a circle have degree `-1`. -/
theorem HasCircle.reducedTerms (h : Q.HasCircle bot circ top x y) (a a' : Fin n → Bool) :
    IsHomogeneousTerms (-1) (Q.reducedTerms bot circ top a a') := by
  have hbot := h.isEmpty bot (ne_of_isCubeEdge h.edge_bot)
  have htop := h.isEmpty top (ne_of_isCubeEdge h.edge_top).symm
  have h1 : IsHomogeneousTerms 1 (Q.diskTerms circ bot) := fun p hp => by
    rw [List.mem_singleton.1 hp]
    exact ⟨rfl, h.degree_disks_eq_one.1⟩
  have h2 : IsHomogeneousTerms 1 (Q.diskTerms top circ) := fun p hp => by
    rw [List.mem_singleton.1 hp]
    exact ⟨rfl, h.degree_disks_eq_one.2⟩
  have hin : ∀ m : (Q.X circ).Loop, ∀ p ∈ Q.edgeTerms a circ,
      ∃ i, p.2.rel.r (Sum.inr (Sum.inr m)) (Sum.inl i) := fun m p hp => by
    unfold CobCube.edgeTerms at hp
    split_ifs at hp with hs
    · rw [List.mem_singleton.1 hp]
      exact h.joined_into a hs m
    · exact absurd hp List.not_mem_nil
  have hout : ∀ m : (Q.X circ).Loop, ∀ p ∈ Q.edgeTerms circ a',
      ∃ i, p.2.rel.r (Sum.inr (Sum.inl m)) (Sum.inl i) := fun m p hp => by
    unfold CobCube.edgeTerms at hp
    split_ifs at hp with hs
    · rw [List.mem_singleton.1 hp]
      exact h.joined_out a' hs m
    · exact absurd hp List.not_mem_nil
  refine (h.toHasSaddles.edgeTerms a a').append ((IsHomogeneousTerms.neg ?_).append
    (IsHomogeneousTerms.neg ?_))
  · exact (h.toHasSaddles.edgeTerms a circ).comp
      (h1.comp (h.toHasSaddles.edgeTerms bot a') fun m => isEmptyElim m) fun m => Or.inl (hin m)
  · exact (h.toHasSaddles.edgeTerms a top).comp
      (h2.comp (h.toHasSaddles.edgeTerms circ a') fun m => Or.inr (hout m)) fun m => isEmptyElim m

/-- The disks between two smoothings without loops and with the same arcs are product cobordisms. -/
theorem disks_compSearch_disks {O O' : Smoothing k} [IsEmpty O.Loop] [IsEmpty O'.Loop]
    (h : ∀ q, O.pair q = O'.pair q) :
    (Cobordism.disks O O').degree = 0 ∧
      (Cobordism.disks O O').compSearch (Cobordism.disks O' O) = Cobordism.id O := by
  have key : ∀ {O O' : Smoothing k} [IsEmpty O.Loop] [IsEmpty O'.Loop],
      (∀ q, O.pair q = O'.pair q) → (Cobordism.disks O O').degree = 0 := fun {O O'} _ _ h => by
    rw [Cobordism.degree_disks_of_pair_eq h, Fintype.card_eq_zero, Fintype.card_eq_zero]
    rfl
  refine ⟨key h, ?_⟩
  rw [← Cobordism.comp_eq_compSearch]
  refine Cobordism.eq_of_neg_one_le_degree _ _
    (Cobordism.closed_comp_eq_zero _ _ rfl rfl fun m => isEmptyElim m) rfl ?_ ?_
  · rw [Cobordism.degree_comp, key h, key fun q => (h q).symm]
    decide
  · rw [Cobordism.degree_id]
    decide

/-- **The identities of the identification** hold when the smoothings that it matches have the same
arcs and no loops. -/
theorem identCheck_of_pair
    (h1 : ∀ a a', ¬ Contracted (some (bot, circ, top)) a →
      ¬ Contracted (some (bot, circ, top)) a' → τ a = τ a' → a = a')
    (h2 : ∀ b, ¬ Contracted c' b → ∃ a, ¬ Contracted (some (bot, circ, top)) a ∧ τ a = b)
    (h3 : ∀ a, ¬ Contracted (some (bot, circ, top)) a →
      ¬ Contracted c' (τ a) ∧ (cubeHeight (τ a) : ℤ) = cubeHeight a + δ ∧ (ε a = 1 ∨ ε a = -1))
    (h4 : ∀ a, ¬ Contracted (some (bot, circ, top)) a → IsEmpty (Q.X a).Loop)
    (h5 : ∀ b, ¬ Contracted c' b → IsEmpty (Q'.X b).Loop)
    (h6 : ∀ a, ¬ Contracted (some (bot, circ, top)) a →
      ∀ q, (Q.X a).pair q = (Q'.X (τ a)).pair q) :
    Q.IdentCheck Q' bot circ top c' τ ε δ := by
  refine ⟨h1, h2, fun a ha => ?_⟩
  obtain ⟨h7, h8, h9⟩ := h3 a ha
  have := h4 a ha
  have := h5 _ h7
  obtain ⟨h10, h11⟩ := disks_compSearch_disks (h6 a ha)
  exact ⟨h7, h8, h9, h10, h11, (disks_compSearch_disks fun q => (h6 a ha q).symm).2⟩

/-- **The identities of the reduced differentials** hold as soon as their signs agree: the terms of
both sides are cobordisms of degree `-1` between smoothings without loops. -/
theorem commCheck_of_signCheck (h : Q.HasCircle bot circ top x y)
    (h' : ∀ b b', IsHomogeneousTerms (-1) (Q'.optReducedTerms c' b b'))
    (h5 : ∀ b, ¬ Contracted c' b → IsEmpty (Q'.X b).Loop)
    (h6 : ∀ a, ¬ Contracted (some (bot, circ, top)) a →
      ¬ Contracted c' (τ a) ∧ ∀ q, (Q.X a).pair q = (Q'.X (τ a)).pair q)
    (hs : SignCheck bot circ top c' τ ε) : Q.CommCheck Q' bot circ top c' τ ε := by
  intro a a' ha ha'
  have hd : ∀ b, ¬ Contracted (some (bot, circ, top)) b →
      IsHomogeneousTerms 0 [(ε b, Cobordism.disks (Q.X b) (Q'.X (τ b)))] := fun b hb p hp => by
    have := h.isEmpty b fun e => hb (Or.inr (Or.inl e))
    have := h5 _ (h6 b hb).1
    rw [List.mem_singleton.1 hp]
    exact ⟨rfl, (disks_compSearch_disks (h6 b hb).2).1⟩
  have := h.isEmpty a fun e => ha (Or.inr (Or.inl e))
  have := h.isEmpty a' fun e => ha' (Or.inr (Or.inl e))
  have := h5 _ (h6 a ha).1
  have := h5 _ (h6 a' ha').1
  refine IsHomogeneousTerms.eq_of_map_fst
    ((h.reducedTerms a a').comp (hd a' ha') fun m => isEmptyElim m)
    (by simpa using (hd a ha).comp (h' (τ a) (τ a')) fun m => isEmptyElim m) ?_
  rw [map_fst_compTerms, map_fst_compTerms, map_fst_optReducedTerms]
  exact (congrArg (compSigns · [ε a'])
    (Q.map_fst_optReducedTerms (some (bot, circ, top)) a a')).trans (hs a a' ha ha')

/-- **The identities of a matching.**  Let `τ` be an involution of the states off the circle that
keeps their heights and takes the arcs of one side to those of the other.  The identities of the
identification and of the reduced differentials hold as soon as the signs agree. -/
theorem HasCircle.checks_of_involution {Q Q' : CobCube k n} {τ : (Fin n → Bool) → Fin n → Bool}
    {x' y' : Fin k} (h : Q.HasCircle bot circ top x y) (h' : Q'.HasCircle bot circ top x' y')
    (hτ : ∀ a, ¬ Contracted (some (bot, circ, top)) a →
      ¬ Contracted (some (bot, circ, top)) (τ a) ∧ τ (τ a) = a ∧ cubeHeight (τ a) = cubeHeight a ∧
        (ε a = 1 ∨ ε a = -1) ∧ ∀ q, (Q.X a).pair q = (Q'.X (τ a)).pair q)
    (hs : SignCheck bot circ top (some (bot, circ, top)) τ ε) :
    Q.IdentCheck Q' bot circ top (some (bot, circ, top)) τ ε 0 ∧
      Q.CommCheck Q' bot circ top (some (bot, circ, top)) τ ε := by
  have hQ : ∀ a, ¬ Contracted (some (bot, circ, top)) a → IsEmpty (Q.X a).Loop :=
    fun a ha => h.isEmpty a fun e => ha (Or.inr (Or.inl e))
  have hQ' : ∀ a, ¬ Contracted (some (bot, circ, top)) a → IsEmpty (Q'.X a).Loop :=
    fun a ha => h'.isEmpty a fun e => ha (Or.inr (Or.inl e))
  refine ⟨identCheck_of_pair (fun a a' ha ha' e => ?_) (fun b hb => ⟨_, (hτ b hb).1, (hτ b hb).2.1⟩)
    (fun a ha => ⟨(hτ a ha).1, ?_, (hτ a ha).2.2.2.1⟩) hQ hQ' fun a ha => (hτ a ha).2.2.2.2,
    commCheck_of_signCheck h (fun b b' => h'.reducedTerms b b') hQ'
      (fun a ha => ⟨(hτ a ha).1, (hτ a ha).2.2.2.2⟩) hs⟩
  · rw [← (hτ a ha).2.1, e, (hτ a' ha').2.1]
  · rw [(hτ a ha).2.2.1, add_zero]

/-- The disks from a smoothing without loops below `top` to the one with the circle have degree `0`,
and so have the disks to any smoothing with the same arcs. -/
theorem HasCircle.degree_disks_into (h : Q.HasCircle bot circ top x y) {s : Fin n → Bool}
    (hs : IsCubeEdge s top) (hne : s ≠ circ) {O : Smoothing k} [IsEmpty O.Loop]
    (hO : ∀ q, O.pair q = (Q.X s).pair q) : (Cobordism.disks O (Q.X circ)).degree = 0 := by
  have := h.isEmpty top (ne_of_isCubeEdge h.edge_top).symm
  have := h.isEmpty s hne
  rw [Cobordism.degree_disks_of_saddle (h.closed _ _ hs) (h.degree _ _ hs) hO fun q =>
    (h.pair_top q).symm, h.card_loop, Fintype.card_eq_zero]
  rfl

/-- The disks from the smoothing with the circle to a smoothing without loops above `bot` have
degree `0`, and so have the disks to any smoothing with the same arcs. -/
theorem HasCircle.degree_disks_out (h : Q.HasCircle bot circ top x y) {s : Fin n → Bool}
    (hs : IsCubeEdge bot s) (hne : s ≠ circ) {O : Smoothing k} [IsEmpty O.Loop]
    (hO : ∀ q, O.pair q = (Q.X s).pair q) : (Cobordism.disks (Q.X circ) O).degree = 0 := by
  have := h.isEmpty bot (ne_of_isCubeEdge h.edge_bot)
  have := h.isEmpty s hne
  rw [Cobordism.degree_disks_of_saddle (h.closed _ _ hs) (h.degree _ _ hs) (fun q =>
    (h.pair_bot q).symm) hO, h.card_loop, Fintype.card_eq_zero]
  rfl

section Disks

variable (h : Q.HasCircle bot circ top x y) {s : Fin n → Bool} (hne : s ≠ circ)
include h hne

/-- The cap of the circle followed by a saddle between arcs is made of disks. -/
theorem HasCircle.cap_comp_edge (hs : IsCubeEdge bot s) :
    (Cobordism.disks (Q.X circ) (Q.X bot)).compSearch (Q.cob bot s) =
      Cobordism.disks (Q.X circ) (Q.X s) := by
  have := h.isEmpty bot (ne_of_isCubeEdge h.edge_bot)
  have := h.isEmpty s hne
  refine Cobordism.compSearch_eq_disks _ _ rfl (h.closed _ _ hs) ?_
  rw [h.degree_disks_out hs hne fun _ => rfl, h.degree _ _ hs, h.degree_disks_eq_one.1]
  decide

/-- A saddle between arcs followed by the cup of the circle is made of disks. -/
theorem HasCircle.edge_comp_cup (hs : IsCubeEdge s top) :
    (Q.cob s top).compSearch (Cobordism.disks (Q.X top) (Q.X circ)) =
      Cobordism.disks (Q.X s) (Q.X circ) := by
  have := h.isEmpty top (ne_of_isCubeEdge h.edge_top).symm
  have := h.isEmpty s hne
  refine Cobordism.compSearch_eq_disks _ _ (h.closed _ _ hs) rfl ?_
  rw [h.degree_disks_into hs hne fun _ => rfl, h.degree _ _ hs, h.degree_disks_eq_one.2]
  decide

variable {O : Smoothing k} [IsEmpty O.Loop] (hO : ∀ q, O.pair q = (Q.X s).pair q)
include hO

/-- Disks from the circle followed by a product cobordism are made of disks. -/
theorem HasCircle.disks_out_comp (hs : IsCubeEdge bot s) :
    (Cobordism.disks (Q.X circ) (Q.X s)).compSearch (Cobordism.disks (Q.X s) O) =
      Cobordism.disks (Q.X circ) O := by
  have := h.isEmpty s hne
  refine Cobordism.compSearch_eq_disks _ _ rfl rfl ?_
  rw [h.degree_disks_out hs hne hO, h.degree_disks_out hs hne fun _ => rfl,
    (disks_compSearch_disks fun q => (hO q).symm).1]
  decide

/-- A product cobordism followed by disks to the circle is made of disks. -/
theorem HasCircle.comp_disks_into (hs : IsCubeEdge s top) :
    (Cobordism.disks O (Q.X s)).compSearch (Cobordism.disks (Q.X s) (Q.X circ)) =
      Cobordism.disks O (Q.X circ) := by
  have := h.isEmpty s hne
  refine Cobordism.compSearch_eq_disks _ _ rfl rfl ?_
  rw [h.degree_disks_into hs hne hO, h.degree_disks_into hs hne fun _ => rfl,
    (disks_compSearch_disks hO).1]
  decide

end Disks

end CobCube

end BarNatan

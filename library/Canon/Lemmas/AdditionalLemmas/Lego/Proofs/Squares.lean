/-
Walks of moves inside disjoint pieces commute.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.InsideWalks
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.LocalWalks

/-!
# Moves in disjoint pieces

A model of a piece carries its markings into every marking which differs from the given one in a
disjoint piece only.  Walks of models of two disjoint pieces thus span a grid of squares, so they
commute up to homotopy.

## Main results

* `AdditionalLemmas.Lego.eq_of_agreeOutside`: markings which agree outside two disjoint pieces are equal.
* `AdditionalLemmas.Lego.exists_square`: walks inside disjoint pieces commute.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph BordismPresentation BordismPresentation.Markings
  BordismPresentation.FlagWalks

noncomputable section

namespace AdditionalLemmas.Lego

section Graph

variable {A B V : Type*} {K : SimpleGraph A} {K' : SimpleGraph B} {G : SimpleGraph V}
  {F : ∀ x, Set (G.Walk x x)}

/-- Two walks span a grid: if all its squares are null, they commute. -/
theorem grid_homotopic (f : A → B → V) (h₁ : ∀ b {a a'}, K.Adj a a' → Near G (f a b) (f a' b))
    (h₂ : ∀ a {b b'}, K'.Adj b b' → Near G (f a b) (f a b'))
    (hsq : ∀ {a a' b b'} (h : K.Adj a a') (h' : K'.Adj b b'),
      WalkHomotopic F ((stepWalk (h₁ b h)).append (stepWalk (h₂ a' h')))
        ((stepWalk (h₂ a h')).append (stepWalk (h₁ b' h))))
    {a a' : A} (α : K.Walk a a') {b b' : B} (β : K'.Walk b b') :
    WalkHomotopic F
      ((mapWalk (f · b) (fun _ _ h => stepWalk (h₁ b h)) α).append
        (mapWalk (f a') (fun _ _ h => stepWalk (h₂ a' h)) β))
      ((mapWalk (f a) (fun _ _ h => stepWalk (h₂ a h)) β).append
        (mapWalk (f · b') (fun _ _ h => stepWalk (h₁ b' h)) α)) := by
  induction α with
  | nil => exact .of_eq (by simp [mapWalk])
  | @cons a c a' h α ih =>
    have key : WalkHomotopic F
        ((stepWalk (h₁ b h)).append (mapWalk (f c) (fun _ _ h => stepWalk (h₂ c h)) β))
        ((mapWalk (f a) (fun _ _ h => stepWalk (h₂ a h)) β).append (stepWalk (h₁ b' h))) := by
      clear ih
      induction β with
      | nil => exact .of_eq (by simp [mapWalk])
      | @cons b d b' h' β ih =>
        simp only [mapWalk]
        rw [Walk.append_assoc]
        refine ((hsq h h').append (.refl _)).trans ?_
        rw [← Walk.append_assoc, ← Walk.append_assoc]
        exact (WalkHomotopic.refl _).append ih
    simp only [mapWalk]
    rw [← Walk.append_assoc]
    refine ((WalkHomotopic.refl _).append ih).trans ?_
    rw [Walk.append_assoc, Walk.append_assoc]
    exact key.append (.refl _)

/-- Renaming the corners of a square of walks keeps a homotopy. -/
theorem homotopic_copy {x y z t x' y' z' t' : V} {p : G.Walk x y} {q : G.Walk y z} {q' : G.Walk x t}
    {p' : G.Walk t z} (hx : x = x') (hy : y = y') (hz : z = z') (ht : t = t')
    (h : WalkHomotopic F (p.append q) (q'.append p')) :
    WalkHomotopic F ((p.copy hx hy).append (q.copy hy hz))
      ((q'.copy hx ht).append (p'.copy ht hz)) := by
  subst hx hy hz ht
  exact h

end Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {U V W : Set S} {g n : ℕ}

/-- **Markings which agree outside two disjoint pieces are equal.** -/
theorem eq_of_agreeOutside {M N : Marking X} (hS : IsOfType S g n 0) (hd : Disjoint V W)
    (h : Marking.AgreeOutside V M N) (h' : Marking.AgreeOutside W M N) : M = N := by
  obtain ⟨p, hp⟩ := exists_walk_inter hS h h'
  have hp0 : p.darts = [] := List.eq_nil_iff_forall_not_mem.2 fun d hd' => by
    obtain ⟨V', hV', -, hag⟩ := hp d hd'
    obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent (isCutComponent_outer hag.1)).nonempty
    exact disjoint_left.1 hd (hV' hx).1 (hV' hx).2
  exact congrArg Subtype.val (Walk.eq_of_length_eq_zero (p := p) (by rw [← Walk.length_darts, hp0]; rfl))

omit [FiniteDimensional ℝ E] in
/-- A disjoint piece stays adapted. -/
theorem isAdapted_of_disjoint {M N : Marking X} (h : Marking.AgreeOutside V M N) (hU : M.IsAdapted U)
    (hd : Disjoint U V) : N.IsAdapted U :=
  ⟨{c ∈ outer M U | ¬ c ⊆ V}, fun _ hc => (h.2.2.1.subset ⟨hc.1.1, hc.2⟩).1,
    isCutComponent_of_subset (M := M) (fun _ hc => hc.1) (fun _ hc => hc.1)
      (isCutComponent_outer hU) fun _ hc hc' =>
        (hd.symm.closure_right (isOpen_of_isAdapted h.1)).mono_left
          (not_not.1 fun hcV => hc' ⟨hc, hcV⟩)⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
  {Z : ESurface I' Y} {π : Y → S}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A model of a piece is one for every marking which differs in a disjoint piece only. -/
theorem isInnerModel_of_disjoint {M N : Marking X} (hπ : IsInnerModel Z M U π)
    (h : Marking.AgreeOutside V M N) (hd : Disjoint U V) : IsInnerModel Z N U π := by
  have hcl : Disjoint (closure U) V := hd.closure_left (isOpen_of_isAdapted h.1)
  refine isInnerModel_of_near hπ (isAdapted_of_disjoint h hπ.isAdapted hd) (fun c hc hcU => ?_)
    fun p hp hpU _ => (h.2.2.2.1.subset ⟨hp, disjoint_left.1 hcl hpU⟩).1
  refine (h.2.2.1.subset ⟨hc.1, fun hcV => ?_⟩).1
  obtain ⟨x, hx⟩ := curve_nonempty M hc.1
  exact disjoint_left.1 hcl (hcU hx) (hcV hx)

/-- A marking of the model carried into two markings which differ in a disjoint piece gives markings
which differ there. -/
theorem agreeOutside_push_push {M N : Marking X} (hπ : IsInnerModel Z M U π)
    (hπ' : IsInnerModel Z N U π) (h : Marking.AgreeOutside V M N) (hd : Disjoint U V)
    (R : Marking Z) : Marking.AgreeOutside V (hπ.push R) (hπ'.push R) := by
  refine ⟨isAdapted_of_disjoint (agreeOutside_self_push hπ R) h.1 hd.symm,
    isAdapted_of_disjoint (agreeOutside_self_push hπ' R) h.2.1 hd.symm, ?_, ?_, ?_⟩
  · ext c
    have e := Set.ext_iff.1 h.2.2.1 c
    simp only [mem_ofPred_eq] at e
    show (c ∈ {c ∈ M.curves | ¬ c ⊆ U} ∪ _ ∧ ¬ c ⊆ V) ↔ (c ∈ {c ∈ N.curves | ¬ c ⊆ U} ∪ _ ∧ ¬ c ⊆ V)
    simp only [mem_union, mem_ofPred_eq]
    tauto
  · ext x
    have e := Set.ext_iff.1 h.2.2.2.1 x
    simp only [mem_sdiff] at e
    show (x ∈ (M.points \ U) ∪ _ ∧ x ∉ V) ↔ (x ∈ (N.points \ U) ∪ _ ∧ x ∉ V)
    simp only [mem_union, mem_sdiff]
    tauto
  · ext A
    have e := Set.ext_iff.1 h.2.2.2.2 A
    simp only [mem_sdiff, seamsIn, mem_ofPred_eq] at e
    show (A ∈ (M.seams \ seamsIn M.seams U) ∪ (fun A => π '' A) '' R.seams ∧
        A ∉ seamsIn ((M.seams \ seamsIn M.seams U) ∪ (fun A => π '' A) '' R.seams) V) ↔
      (A ∈ (N.seams \ seamsIn N.seams U) ∪ (fun A => π '' A) '' R.seams ∧
        A ∉ seamsIn ((N.seams \ seamsIn N.seams U) ∪ (fun A => π '' A) '' R.seams) V)
    simp only [mem_union, mem_sdiff, seamsIn, mem_ofPred_eq]
    tauto

/-- The marking of the surface does not depend on the proof that the map is a model. -/
theorem push_congr {M N : Marking X}
    (hπ : IsInnerModel Z M U π) (hπ' : IsInnerModel Z N U π) (h : M = N) (R : Marking Z) :
    hπ.push R = hπ'.push R := by
  subst h
  rfl

variable [T2Space S]

/-- Short walks around a square of changes in disjoint pieces commute. -/
theorem homotopic_of_square_of_length {M M₁ M₁₂ M₂ : StandardMarking X} (hd : Disjoint U V)
    (h₁ : Marking.AgreeOutside U M.1 M₁.1) (h₁' : Marking.AgreeOutside U M₂.1 M₁₂.1)
    (h₂ : Marking.AgreeOutside V M.1 M₂.1) (h₂' : Marking.AgreeOutside V M₁.1 M₁₂.1)
    {p : (Surface.legoGraph X).Walk (cls M) (cls M₁)}
    {q : (Surface.legoGraph X).Walk (cls M₁) (cls M₁₂)}
    {q' : (Surface.legoGraph X).Walk (cls M) (cls M₂)}
    {p' : (Surface.legoGraph X).Walk (cls M₂) (cls M₁₂)} (hp : p.length ≤ 1) (hq : q.length ≤ 1)
    (hq' : q'.length ≤ 1) (hp' : p'.length ≤ 1) :
    WalkHomotopic (relatorCells X) (p.append q) (q'.append p') := by
  refine .of_append_reverse_nil (homotopic_of_square hd h₁ h₁' h₂ h₂' ?_)
  rw [Walk.reverse_append, ← Walk.append_assoc]
  refine .cons hp (.cons hq (.cons (by rwa [Walk.length_reverse]) ?_))
  simpa using RunsThrough.cons (q := .nil) (by rwa [Walk.length_reverse]) (.nil (cls M))

/-- **Squares.**  Standard markings which span a square of changes in two disjoint places of moves
are joined by walks inside these places which commute up to homotopy. -/
theorem exists_square (hS : IsOfType S g n 0) (hU : Marking.IsMovePiece U)
    (hV : Marking.IsMovePiece V) (hd : Disjoint U V) {M M₁ M₂ M₁₂ : StandardMarking X}
    (h₁ : Marking.AgreeOutside U M.1 M₁.1) (h₁' : Marking.AgreeOutside U M₂.1 M₁₂.1)
    (h₂ : Marking.AgreeOutside V M.1 M₂.1) (h₂' : Marking.AgreeOutside V M₁.1 M₁₂.1) :
    ∃ p, InsideWalk U M M₁ p ∧ ∃ q, InsideWalk V M₁ M₁₂ q ∧ ∃ q', InsideWalk V M M₂ q' ∧
      ∃ p', InsideWalk U M₂ M₁₂ p' ∧
        WalkHomotopic (relatorCells X) (p.append q) (q'.append p') := by
  -- models of the two pieces, with walks
  obtain ⟨Y, _, _, _, Z, π, hπ, hY⟩ := exists_isInnerModel hS h₁.1
  obtain ⟨Y', _, _, _, Z', π', hπ', hY'⟩ := exists_isInnerModel hS h₂.1
  have := Z.t2Space
  have := Z'.t2Space
  have htype : ∀ {W : Set S} {T : Type} [TopologicalSpace T], Marking.IsMovePiece W →
      (∀ h b, IsOfType W h 0 b → IsOfType T h b 0) → ∃ a b, IsOfType T a b 0 := fun hW hT => by
    rcases hW with hW | hW | hW <;> exact ⟨_, _, hT _ _ hW⟩
  obtain ⟨R, hR, hRM⟩ := hπ.exists_push_eq (agreeOutside_refl h₁.1) M.2
  obtain ⟨R₁, hR₁, hRM₁⟩ := hπ.exists_push_eq h₁ M₁.2
  obtain ⟨Q, hQ, hQM⟩ := hπ'.exists_push_eq (agreeOutside_refl h₂.1) M.2
  obtain ⟨Q₂, hQ₂, hQM₂⟩ := hπ'.exists_push_eq h₂ M₂.2
  obtain ⟨a, b, hab⟩ := htype hU hY
  obtain ⟨a', b', hab'⟩ := htype hV hY'
  obtain ⟨α⟩ : (Surface.legoGraph Z).Reachable (cls ⟨R, hR⟩) (cls ⟨R₁, hR₁⟩) :=
    reachable_legoGraph Z hab hR hR₁
  obtain ⟨β⟩ : (Surface.legoGraph Z').Reachable (cls ⟨Q, hQ⟩) (cls ⟨Q₂, hQ₂⟩) :=
    reachable_legoGraph Z' hab' hQ hQ₂
  -- markings of both models carried to the surface at once
  have hB : ∀ B : StandardMarking Z', IsInnerModel Z (hπ'.push B.1) U π := fun B =>
    isInnerModel_of_disjoint hπ (agreeOutside_self_push hπ' B.1) hd
  have hA : ∀ A : StandardMarking Z, IsInnerModel Z' (hπ.push A.1) V π' := fun A =>
    isInnerModel_of_disjoint hπ' (agreeOutside_self_push hπ A.1) hd.symm
  have hAB : ∀ A B, (hB B).push A.1 = (hA A).push B.1 := fun A B =>
    eq_of_agreeOutside hS hd
      (agreeOutside_trans (agreeOutside_symm (agreeOutside_self_push (hB B) A.1))
        (agreeOutside_push_push hπ' (hA A) (agreeOutside_self_push hπ A.1) hd.symm B.1))
      (agreeOutside_trans (agreeOutside_symm (agreeOutside_push_push hπ (hB B)
        (agreeOutside_self_push hπ' B.1) hd A.1)) (agreeOutside_self_push (hA A) B.1))
  let D : StandardMarking Z → StandardMarking Z' → StandardMarking X := fun A B =>
    pushStd (hB B) (pushStd hπ' M.2 B).2 A
  have hD : ∀ A B, D A B = pushStd (hA A) (pushStd hπ M.2 A).2 B := fun A B => Subtype.ext (hAB A B)
  -- their classes
  have hsurj : ∀ a : StandardMarkingClass Z, ∃ A, cls A = a := fun ⟨_, A, hA, hA'⟩ =>
    ⟨⟨A, hA'⟩, Subtype.ext hA⟩
  have hsurj' : ∀ a : StandardMarkingClass Z', ∃ A, cls A = a := fun ⟨_, A, hA, hA'⟩ =>
    ⟨⟨A, hA'⟩, Subtype.ext hA⟩
  choose r hr using hsurj
  choose r' hr' using hsurj'
  have hDcls : ∀ {A A' B B'}, cls A = cls A' → cls B = cls B' → cls (D A B) = cls (D A' B') := by
    intro A A' B B' hAA hBB
    refine (congrArg (pushClass (hB B) (pushStd hπ' M.2 B).2) hAA).trans ?_
    change cls (D A' B) = _
    rw [hD, hD]
    exact congrArg (pushClass (hA A') (pushStd hπ M.2 A').2) hBB
  let f : StandardMarkingClass Z → StandardMarkingClass Z' → StandardMarkingClass X := fun a b =>
    cls (D (r a) (r' b))
  have hf : ∀ A B, f (cls A) (cls B) = cls (D A B) := fun A B => hDcls (hr _) (hr' _)
  have n₁ : ∀ b {a a'}, (Surface.legoGraph Z).Adj a a' →
      Near (Surface.legoGraph X) (f a b) (f a' b) := fun b a a' h =>
    near_push (hB (r' b)) (pushStd hπ' M.2 (r' b)).2 (a := cls (r a)) (b := cls (r a'))
      (by rwa [hr, hr])
  have n₂ : ∀ a {b b'}, (Surface.legoGraph Z').Adj b b' →
      Near (Surface.legoGraph X) (f a b) (f a b') := fun a b b' h => by
    have := near_push (hA (r a)) (pushStd hπ M.2 (r a)).2 (a := cls (r' b)) (b := cls (r' b'))
      (by rwa [hr', hr'])
    simp only [f, hD]
    exact this
  have gU : ∀ A A' B, Marking.AgreeOutside U (D A B).1 (D A' B).1 := fun A A' B =>
    agreeOutside_trans (agreeOutside_symm (agreeOutside_self_push (hB B) A.1))
      (agreeOutside_self_push (hB B) A'.1)
  have gV : ∀ A B B', Marking.AgreeOutside V (D A B).1 (D A B').1 := fun A B B' => by
    rw [hD, hD]
    exact agreeOutside_trans (agreeOutside_symm (agreeOutside_self_push (hA A) B.1))
      (agreeOutside_self_push (hA A) B'.1)
  have key := grid_homotopic (F := relatorCells X) f n₁ n₂ (fun {a a' b b'} h h' =>
    homotopic_of_square_of_length hd (gU _ _ _) (gU _ _ _) (gV _ _ _) (gV _ _ _)
      (length_stepWalk_le _) (length_stepWalk_le _) (length_stepWalk_le _) (length_stepWalk_le _))
    α β
  -- the sides of the grid are inside the pieces
  have s₁ : ∀ B, InsideWalk U (D ⟨R, hR⟩ B) (D ⟨R₁, hR₁⟩ B)
      ((mapWalk (f · (cls B)) (fun _ _ h => stepWalk (n₁ (cls B) h)) α).copy (hf _ B) (hf _ B)) :=
    fun B => by
    refine .of_runsThrough Subset.rfl hU (hB B) (pushStd hπ' M.2 B).2 α rfl rfl ?_
    have h := ((runsThrough_support α).mapWalk (e := fun _ _ h => stepWalk (n₁ (cls B) h))
      fun _ _ _ => length_stepWalk_le _).copy (hf _ B) (hf _ B)
    have hl : α.support.map (fun a => f a (cls B)) =
        α.support.map (pushClass (hB B) (pushStd hπ' M.2 B).2) := List.map_congr_left fun a _ => by
      rw [← hr a]
      exact hf _ _
    rwa [hl] at h
  have s₂ : ∀ A, InsideWalk V (D A ⟨Q, hQ⟩) (D A ⟨Q₂, hQ₂⟩)
      ((mapWalk (f (cls A)) (fun _ _ h => stepWalk (n₂ (cls A) h)) β).copy (hf A _) (hf A _)) :=
    fun A => by
    refine .of_runsThrough Subset.rfl hV (hA A) (pushStd hπ M.2 A).2 β (hD _ _).symm (hD _ _).symm ?_
    have h := ((runsThrough_support β).mapWalk (e := fun _ _ h => stepWalk (n₂ (cls A) h))
      fun _ _ _ => length_stepWalk_le _).copy (hf A _) (hf A _)
    have hl : β.support.map (f (cls A)) =
        β.support.map (pushClass (hA A) (pushStd hπ M.2 A).2) := List.map_congr_left fun b _ => by
      rw [← hr' b]
      exact (hf _ _).trans (congrArg cls (hD _ _))
    rwa [hl] at h
  -- its corners are the given markings
  have c₀ : D ⟨R, hR⟩ ⟨Q, hQ⟩ = M := Subtype.ext ((push_congr (hB _) hπ hQM R).trans hRM)
  have c₁ : D ⟨R₁, hR₁⟩ ⟨Q, hQ⟩ = M₁ := Subtype.ext ((push_congr (hB _) hπ hQM R₁).trans hRM₁)
  have c₂ : D ⟨R, hR⟩ ⟨Q₂, hQ₂⟩ = M₂ :=
    (hD _ _).trans (Subtype.ext ((push_congr (hA _) hπ' hRM Q₂).trans hQM₂))
  have c₁₂ : D ⟨R₁, hR₁⟩ ⟨Q₂, hQ₂⟩ = M₁₂ := Subtype.ext (eq_of_agreeOutside hS hd
    (agreeOutside_trans (c₂ ▸ gU ⟨R₁, hR₁⟩ ⟨R, hR⟩ ⟨Q₂, hQ₂⟩) h₁')
    (agreeOutside_trans (c₁ ▸ gV ⟨R₁, hR₁⟩ ⟨Q₂, hQ₂⟩ ⟨Q, hQ⟩) h₂'))
  rw [← c₀, ← c₁, ← c₂, ← c₁₂]
  exact ⟨_, s₁ _, _, s₂ _, _, s₂ _, _, s₁ _, homotopic_copy _ _ _ _ key⟩

end AdditionalLemmas.Lego

import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram

/-!
# Diagrams with finite supports

Let a diagram be covered by subdiagrams indexed by the finite subsets of a type of colours, an
intersection of subsets cutting out the intersection of the subdiagrams. If for every finite set
the disjoint union of its singletons maps locally to its subdiagram, then the disjoint union of
all singletons maps locally to the diagram: the subdiagrams of bounded cardinality form a chain
whose steps attach the subdiagram of each set along that of its proper subsets.

## Main results

* `CobordismLow.Local.isLocal_desc_of_isPushout`: cobase change of a local map along a
  monomorphism.
* `CobordismLow.Local.isLocal_sigmaDesc_of_finiteSupport`: the disjoint union of the
  singletons maps locally to a diagram with finite supports.
-/

open CategoryTheory Limits Simplicial Opposite

namespace CobordismLow.Local

variable {N : ℕ}

/-- A local map pushed out along a monomorphism is local. -/
theorem isLocal_desc_of_isPushout {P R Q S : Diagram N} {f : P ⟶ R} {i : P ⟶ Q} {c : R ⟶ S}
    {g : Q ⟶ S} (sq : IsPushout f i c g) [Mono i] (h : IsLocal f) : IsLocal g :=
  IsLocal.pushout_map (IsPushout.of_horiz_isIso (f := 𝟙 P) (g := i) (inl := i) (inr := 𝟙 Q)
      ⟨by simp⟩) sq
    (p := 𝟙 P) (q := f) (r := 𝟙 Q) (s := g) rfl (by simp) sq.w.symm rfl
    (isLocal_of_isIso _) h (isLocal_of_isIso _)

/-- The fold map of copies of a diagram is local when the diagram is locally empty. -/
theorem isLocal_sigmaDesc_id {A : Diagram N} (ι : Type) (h : IsLocal (Sub.empty A).ι) :
    IsLocal (sigmaDesc fun _ : ι ↦ 𝟙 A) := by
  have hk : IsLocal (sigmaMap fun _ : ι ↦ (Sub.empty A).ι) := isLocal_sigmaMap _ fun _ ↦ h
  let e : sigmaDiagram (fun _ : ι ↦ (Sub.empty A).toDiagram) ⟶ (Sub.empty A).toDiagram :=
    sigmaDesc fun _ ↦ 𝟙 _
  have : IsIso e := Sub.isIso_of_isEmpty e (fun _ _ ↦ ⟨fun z ↦ z.2.2⟩) fun _ _ ↦ ⟨fun z ↦ z.2⟩
  refine hk.of_comp_left ?_
  have w : sigmaMap (fun _ : ι ↦ (Sub.empty A).ι) ≫ sigmaDesc (fun _ : ι ↦ 𝟙 A) =
      e ≫ (Sub.empty A).ι :=
    sigma_hom_ext fun _ ↦ rfl
  rw [w]
  exact (isLocal_of_isIso e).comp h

namespace Support

variable {F : Diagram N} {I : Type} (part : Finset I → Sub F)

/-- The simplices supported on a set of the given family with at most `n` colours. -/
def stage (𝒜 : Set (Finset I)) (n : ℕ) : Sub F :=
  Sub.iUnion fun U : {U : Finset I // U ∈ 𝒜 ∧ U.card ≤ n} ↦ part U.1

variable {part} {𝒜 : Set (Finset I)} {n : ℕ}

/-- The subdiagram of a set of the family with at most `n` colours is in the stage. -/
theorem part_le_stage {U : Finset I} (hU : U ∈ 𝒜) (hn : U.card ≤ n) :
    part U ≤ stage part 𝒜 n :=
  fun _ _ _ hz ↦ ⟨⟨U, hU, hn⟩, hz⟩

/-- The stages increase. -/
theorem stage_le_succ : stage part 𝒜 n ≤ stage part 𝒜 (n + 1) :=
  fun _ _ _ ⟨⟨U, hU, hn⟩, hz⟩ ↦ ⟨⟨U, hU, hn.trans n.le_succ⟩, hz⟩

/-- A larger stage contains a smaller one. -/
theorem stage_mono {m : ℕ} (h : m ≤ n) : stage part 𝒜 m ≤ stage part 𝒜 n :=
  fun _ _ _ ⟨⟨U, hU, hm⟩, hz⟩ ↦ ⟨⟨U, hU, hm.trans h⟩, hz⟩

variable (hmono : ∀ ⦃T T' : Finset I⦄, T ⊆ T' → part T ≤ part T')

include hmono in
/-- The stages of the subsets of a set lie in its subdiagram. -/
theorem stage_subsets_le (T : Finset I) : stage part {U | U ⊆ T} n ≤ part T :=
  fun _ _ z ⟨⟨_, hU, _⟩, hz⟩ ↦ hmono hU z hz

variable (hfin : ∀ T : Finset I, IsLocal (sigmaDesc fun i : {i // i ∈ T} ↦
  Sub.homOfLE (hmono (Finset.singleton_subset_iff.2 i.2))))

include hfin in
/-- The subdiagram of no colour is locally empty. -/
theorem isLocal_empty_part_empty : IsLocal (Sub.empty (part ∅).toDiagram).ι := by
  let e : sigmaDiagram (fun i : {i // i ∈ (∅ : Finset I)} ↦ (part {i.1}).toDiagram) ⟶
      (Sub.empty (part ∅).toDiagram).toDiagram :=
    sigmaDesc fun i ↦ (Finset.notMem_empty _ i.2).elim
  have : IsIso e := Sub.isIso_of_isEmpty e (fun _ _ ↦ ⟨fun z ↦ Finset.notMem_empty _ z.1.2⟩)
    fun _ _ ↦ ⟨fun z ↦ z.2⟩
  refine (isLocal_of_isIso e).of_comp_left ?_
  convert hfin ∅ using 1
  exact sigma_hom_ext fun i ↦ (Finset.notMem_empty _ i.2).elim

variable [DecidableEq I] (hinter : ∀ ⦃T T' : Finset I⦄ ⦃d : Index N⦄ ⦃l : SimplexCategoryᵒᵖ⦄
  (z : (F.obj d).obj l), (part T).Mem z → (part T').Mem z → (part (T ∩ T')).Mem z)

include hfin hinter in
/-- The disjoint union of the singletons maps locally to the stage of at most one colour. -/
theorem isLocal_sigmaDesc_stage_one {J : Type} (u : J → I) (hu : Function.Injective u)
    (h₁ : ∀ j, {u j} ∈ 𝒜) (h₀ : ∅ ∈ 𝒜)
    (hsurj : ∀ i, {i} ∈ 𝒜 → ∃ j, u j = i) :
    IsLocal (sigmaDesc fun j ↦
      Sub.homOfLE (part_le_stage (part := part) (h₁ j) (Finset.card_singleton (u j)).le)) := by
  let φ : sigmaDiagram (fun j ↦ (part {u j}).toDiagram) ⟶ F :=
    sigmaDesc fun j ↦ (part {u j}).ι
  let V := part ∅
  let W := stage part 𝒜 1
  have hVW : V ≤ W := part_le_stage h₀ (by simp)
  have hφ : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ}
      (z : ((sigmaDiagram fun j ↦ (part {u j}).toDiagram).obj d).obj l),
      W.Mem ((φ.app d).app l z) :=
    fun z ↦ part_le_stage (h₁ z.1) (Finset.card_singleton _).le z.2.1 z.2.2
  have sq := Sub.isPushout_attach φ hVW hφ (fun {d l} z ⟨⟨U, hU, hn⟩, hz⟩ ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with h | h
      · obtain rfl := Finset.card_eq_zero.1 h
        exact Or.inl hz
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
        obtain ⟨j, rfl⟩ := hsurj i hU
        exact Or.inr ⟨⟨j, z, hz⟩, rfl⟩)
    fun {d l} ⟨j, y⟩ ⟨j', y'⟩ hy _ e ↦ by
      have e' : y.1 = y'.1 := e
      by_cases hj : j = j'
      · subst hj
        exact congrArg (Sigma.mk j) (Subtype.ext e')
      · refine (hy ?_).elim
        have h := hinter y.1 y.2 (e' ▸ y'.2)
        rwa [Finset.singleton_inter_of_notMem (by simpa using hu.ne hj)] at h
  let k : sigmaDiagram (fun _ : J ↦ V.toDiagram) ⟶ (Sub.preimage φ V).toDiagram :=
    Sub.lift (sigmaMap fun j ↦ Sub.homOfLE (hmono (Finset.empty_subset {u j}))) _
      fun z ↦ z.2.2
  have : IsIso k := Sub.isIso_lift _ _ _
    (fun {d l} ⟨j, y⟩ ⟨j', y'⟩ e ↦ by
      obtain rfl : j = j' := congrArg (fun t ↦ t.1) e
      have e' : y.1 = y'.1 :=
        congrArg (fun t ↦ (t.2.1 : (F.obj d).obj l)) e
      exact congrArg (Sigma.mk j) (Subtype.ext e'))
    fun {d l} ⟨j, y⟩ hy ↦ ⟨⟨j, y.1, hy⟩, rfl⟩
  refine (isLocal_desc_of_isPushout sq ((isLocal_of_isIso k).of_comp_left ?_) :)
  exact isLocal_sigmaDesc_id J (isLocal_empty_part_empty hmono hfin)

include hfin hinter in
/-- The stage of at most one colour of the subsets of a set maps locally to its subdiagram. -/
theorem isLocal_stage_one_subsets (T : Finset I) :
    IsLocal (Sub.homOfLE (stage_subsets_le hmono (n := 1) T)) :=
  (isLocal_sigmaDesc_stage_one hmono hfin hinter (fun i : {i // i ∈ T} ↦ i.1)
    Subtype.val_injective (fun i ↦ Finset.singleton_subset_iff.2 i.2) (Finset.empty_subset T)
    fun i hi ↦ ⟨⟨i, Finset.singleton_subset_iff.1 hi⟩, rfl⟩).of_comp_left
    (by convert hfin T using 1; exact sigma_hom_ext fun _ ↦ rfl)

include hfin hinter in
/-- The stage of at most one colour maps locally to every stage. -/
theorem isLocal_stage (n : ℕ) : ∀ (𝒜 : Set (Finset I)),
    (∀ ⦃U U'⦄, U ⊆ U' → U' ∈ 𝒜 → U ∈ 𝒜) →
      IsLocal (Sub.homOfLE (stage_mono (part := part) (𝒜 := 𝒜)
        (Nat.succ_le_succ n.zero_le))) := by
  induction n with
  | zero =>
    intro 𝒜 _
    exact isLocal_of_isIso (𝟙 _)
  | succ n ih =>
    intro 𝒜 h𝒜
    rw [← Sub.homOfLE_comp (stage_mono (Nat.succ_le_succ n.zero_le)) stage_le_succ]
    refine (ih 𝒜 h𝒜).comp ?_
    let K := {U : Finset I // U ∈ 𝒜 ∧ U.card = n + 2}
    let φ : sigmaDiagram (fun U : K ↦ (part U.1).toDiagram) ⟶ F :=
      sigmaDesc fun U : K ↦ (part U.1).ι
    refine Sub.isLocal_of_attach φ _ (fun z ↦ part_le_stage z.1.2.1 z.1.2.2.le z.2.1 z.2.2)
      (fun {d l} z ⟨⟨U, hU, hn⟩, hz⟩ ↦ ?_) (fun {d l} ⟨U, y⟩ ⟨U', y'⟩ hy _ e ↦ ?_) ?_
    · rcases hn.lt_or_eq with h | h
      · exact Or.inl (part_le_stage hU (Nat.lt_succ_iff.1 h) z hz)
      · exact Or.inr ⟨⟨⟨U, hU, h⟩, z, hz⟩, rfl⟩
    · have e' : y.1 = y'.1 := e
      by_cases hUU : U.1 = U'.1
      · obtain rfl := Subtype.ext hUU
        exact congrArg (Sigma.mk U) (Subtype.ext e')
      · refine (hy (part_le_stage (U := U.1 ∩ U'.1) (h𝒜 Finset.inter_subset_left U.2.1) ?_ y.1
          (hinter y.1 y.2 (e' ▸ y'.2)))).elim
        refine Nat.lt_succ_iff.1 ((Finset.card_lt_card ⟨Finset.inter_subset_left, fun h ↦
          hUU (Finset.eq_of_subset_of_card_le (fun x hx ↦ (Finset.mem_inter.1 (h hx)).2) ?_)⟩
          ).trans_eq U.2.2)
        rw [U.2.2, U'.2.2]
    · let m (U : K) : (stage part {T | T ⊆ U.1} (n + 1)).toDiagram ⟶ (part U.1).toDiagram :=
        Sub.homOfLE (stage_subsets_le hmono U.1)
      have hm : ∀ U, IsLocal (m U) := fun U ↦
        (ih _ fun _ _ h h' ↦ h.trans h').of_comp_left (by
          rw [Sub.homOfLE_comp]
          exact isLocal_stage_one_subsets hmono hfin hinter U.1)
      let k : sigmaDiagram (fun U : K ↦ (stage part {T | T ⊆ U.1} (n + 1)).toDiagram) ⟶
          (Sub.preimage φ (stage part 𝒜 (n + 1))).toDiagram :=
        Sub.lift (sigmaMap m) _ fun ⟨U, z⟩ ↦
          let ⟨⟨T, hT, hn⟩, hz⟩ := z.2
          part_le_stage (h𝒜 hT U.2.1) hn z.1 hz
      have : IsIso k := Sub.isIso_lift _ _ _
        (fun {d l} ⟨U, y⟩ ⟨U', y'⟩ e ↦ by
          obtain rfl : U = U' := congrArg (fun t ↦ t.1) e
          have e' : y.1 = y'.1 :=
            congrArg (fun t ↦ (t.2.1 : (F.obj d).obj l)) e
          exact congrArg (Sigma.mk U) (Subtype.ext e'))
        fun {d l} ⟨U, y⟩ ⟨⟨T, _, hn⟩, hz⟩ ↦
          ⟨⟨U, y.1, part_le_stage (U := U.1 ∩ T) (Finset.inter_subset_left (s₂ := T))
            ((Finset.card_le_card Finset.inter_subset_right).trans hn) y.1
            (hinter y.1 y.2 hz)⟩, rfl⟩
      exact (isLocal_of_isIso k).of_comp_left (isLocal_sigmaMap m hm)

end Support

open Support in
/-- **Finite supports.** A diagram is covered by subdiagrams indexed by finite sets of colours,
intersections to intersections. If the disjoint union of the singletons of each finite set maps
locally to the subdiagram of that set, then the disjoint union of all singletons maps locally to
the diagram. -/
theorem isLocal_sigmaDesc_of_finiteSupport {F : Diagram N} {I : Type} [DecidableEq I]
    (part : Finset I → Sub F)
    (hmono : ∀ ⦃T T' : Finset I⦄, T ⊆ T' → part T ≤ part T')
    (hinter : ∀ ⦃T T' : Finset I⦄ ⦃d : Index N⦄ ⦃l : SimplexCategoryᵒᵖ⦄ (z : (F.obj d).obj l),
      (part T).Mem z → (part T').Mem z → (part (T ∩ T')).Mem z)
    (hcover : ∀ ⦃d : Index N⦄ ⦃l : SimplexCategoryᵒᵖ⦄ (z : (F.obj d).obj l),
      ∃ T, (part T).Mem z)
    (hfin : ∀ T : Finset I, IsLocal (sigmaDesc fun i : {i // i ∈ T} ↦
      Sub.homOfLE (hmono (Finset.singleton_subset_iff.2 i.2)))) :
    IsLocal (sigmaDesc fun i ↦ (part {i}).ι) := by
  let s : ℕ → Sub F := fun n ↦ stage part Set.univ (n + 1)
  have hstep : ∀ n, IsLocal (Sub.homOfLE (show s n ≤ s (n + 1) from stage_le_succ)) := fun n ↦
    (isLocal_stage hmono hfin hinter n (Set.univ : Set (Finset I))
      fun _ _ _ _ ↦ trivial).of_comp_left
      (isLocal_stage hmono hfin hinter (n + 1) (Set.univ : Set (Finset I))
        fun _ _ _ _ ↦ trivial :)
  have hunion : Sub.iUnion s = Sub.full F := Sub.ext fun z ↦ ⟨fun _ ↦ trivial, fun _ ↦
    let ⟨T, hT⟩ := hcover z
    ⟨T.card, part_le_stage (Set.mem_univ T) T.card.le_succ z hT⟩⟩
  have hι : IsLocal (stage part Set.univ 1).ι :=
    Sub.isLocal_ι_of_le (show s 0 ≤ Sub.iUnion s from fun _ _ _ hz ↦ ⟨0, hz⟩)
      (Sub.isLocal_of_chain s (fun _ ↦ stage_le_succ) hstep)
      (hunion.symm ▸ have := Sub.isIso_ι_full F; isLocal_of_isIso _)
  have h := (isLocal_sigmaDesc_stage_one hmono hfin hinter (fun i : I ↦ i) Function.injective_id
    (fun _ ↦ Set.mem_univ _) (Set.mem_univ _) fun i _ ↦ ⟨i, rfl⟩).comp hι
  convert h using 1
  exact sigma_hom_ext fun _ ↦ rfl

end CobordismLow.Local

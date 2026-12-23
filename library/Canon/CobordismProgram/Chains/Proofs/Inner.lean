import Canon.CobordismLow.DimensionOne.Proofs.Cells.Inner
import Canon.CobordismProgram.Chains.Proofs.Closure
import Canon.CobordismProgram.Chains.Proofs.Horn

/-!
# Inner stages of chains

In an inner stage the first turn of a parent is in a slab below the top one, its child is the face
at the level of that turn and every other face is earlier.  So the chains of one component of the
stage are added along inner horns in the direction of the levels, one for each parent, and
composites of them follow by the closure lemma.

## Main results

* `CobordismProgram.Chains.isLocal_inner_stage`: the inner stages are local.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow
open CobordismLow.DimensionOne.Lists
open CobordismLow.DimensionOne.Cells (Parent length_turns_of_inner)

namespace CobordismProgram.Chains

variable {k n c a : ℕ} {q : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- A component is the only component of a chain with one slot. -/
theorem exists_singleChain {l : List (Crossing k Unit)} (hl : IsList l) :
    ∃ z : Chain (op (multiIndex 1 k)), IsSlotwise z ∧ atoms z = [l] := by
  obtain ⟨⟨u, v, hu, hv, huv⟩, hs⟩ := hl
  have hend : ∀ {s}, IsEnd k s → ∃ w : Walks k, w.slab = s := fun {s} h ↦ by
    rcases h with rfl | rfl
    · exact ⟨⟨false⟩, rfl⟩
    · exact ⟨⟨true⟩, rfl⟩
  obtain ⟨b, rfl⟩ := hend hu
  obtain ⟨a, rfl⟩ := hend hv
  obtain ⟨z, -, -, hz, hslot⟩ := exists_slotwise 1 (⟨l, huv⟩ : a ⟶ b) (by
    change (split l).length = 1
    rw [hs]
    rfl)
  exact ⟨z, hslot, (congrArg split hz).trans hs⟩

/-- The lists of at most one component up to an inner stage, and those below it. -/
def innerClass (hn : 2 ≤ n) (ha : a ≤ c) : AtomClass where
  Mem A := (stageClass (LowerSet.Iio (mkStage n (c + 1) a))).Mem A ∨
    A.length ≤ 1 ∧ (stageClass (LowerSet.Iic (mkStage n (c + 1) a))).Mem A
  mem_infix h hB := hB.imp ((stageClass _).mem_infix h) fun hB ↦
    ⟨h.length_le.trans hB.1, (stageClass _).mem_infix h hB.2⟩
  mem_pieces θ A hA h := by
    rcases h with h | ⟨hlen, h⟩
    · exact Or.inl ((stageClass _).mem_pieces θ hA h)
    have h' := (stageClass _).mem_pieces θ hA h
    by_cases hb : ∀ x ∈ A.flatMap (pieces θ), stage x < mkStage n (c + 1) a
    · exact Or.inl fun x hx ↦ LowerSet.mem_Iio_iff.2 (hb x hx)
    push Not at hb
    obtain ⟨x, hx, hxs⟩ := hb
    obtain ⟨l, hl, hxl⟩ := List.mem_flatMap.1 hx
    obtain rfl : A = [l] := by
      rcases A with _ | ⟨y, _ | _⟩ <;> simp at hl hlen ⊢
      exact hl.symm
    have hlist := hA l hl
    have hxeq := le_antisymm (LowerSet.mem_Iic_iff.1 (h' x hx)) hxs
    have hleq := le_antisymm (LowerSet.mem_Iic_iff.1 (h l hl))
      (hxeq ▸ stage_pieces_le θ hlist hxl)
    obtain ⟨hone, -, -⟩ := pieces_eq_singleton θ hlist hxl (by
      rw [length_turns_of_inner hn ha (isList_of_mem_pieces hlist hxl) hxeq,
        length_turns_of_inner hn ha hlist hleq])
    exact Or.inr ⟨by simp [hone], h'⟩

variable (hn : 2 ≤ n) (ha : a ≤ c)

include hn ha

omit hn ha in
/-- An image of a chain with one slot is empty or keeps the slot. -/
theorem atoms_pull_single {l : List (Crossing k Unit)} {z : Chain (op (multiIndex 1 k))}
    (hz : atoms z = [l]) (g : op (multiIndex 1 k) ⟶ q) :
    ((g.unop 0).toOrderHom 0 = (g.unop 0).toOrderHom (Fin.last _) ∧ atoms (z.pull g) = []) ∨
      (((g.unop 0).toOrderHom 0).val = 0 ∧ ((g.unop 0).toOrderHom (Fin.last _)).val = 1 ∧
        atoms (z.pull g) = pieces (levels (g.unop 1)) l) := by
  have hφ := (g.unop 0).toOrderHom.monotone (Fin.zero_le (Fin.last (q.unop 0).len))
  rcases eq_or_lt_of_le hφ with e | e
  · refine Or.inl ⟨e, ?_⟩
    rw [atoms_pull, show homOfLE hφ = eqToHom e from Subsingleton.elim _ _, eqToHom_map]
    simp [split, cutAfter]
  · have h₁ : ((g.unop 0).toOrderHom (Fin.last _)).val < 2 :=
      ((g.unop 0).toOrderHom (Fin.last _)).isLt
    have := Fin.lt_def.1 e
    have h₀ : (g.unop 0).toOrderHom 0 = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have hlast : (g.unop 0).toOrderHom (Fin.last _) = Fin.last _ := Fin.ext (by
      change _ = 1
      omega)
    refine Or.inr ⟨by omega, by omega, ?_⟩
    have hseg : split (z.map (homOfLE hφ)).1 = atoms z := by
      have key : ∀ {i j : Fin ((multiIndex 1 k 0).len + 1)} (hij : i ≤ j), i = 0 → j = Fin.last _ →
          split (z.map (homOfLE hij)).1 = atoms z := fun hij hi hj ↦ by subst hi hj; rfl
      exact key hφ h₀ hlast
    rw [atoms_pull, hseg, hz]
    exact List.flatMap_singleton ..

/-- A piece of a parent of the stage is alone. -/
theorem pieces_parent (p : Parent n c a) (θ : Fin (k + 1) →o Fin (c + 1 + 1))
    {x : List (Crossing k Unit)} (hx : x ∈ pieces θ p.list)
    (hlt : ¬ stage x < mkStage n (c + 1) a) :
    pieces θ p.list = [x] ∧ (core x = (true, p.1) ∨ core x = p.child) ∧
      turns x = p.1.map (slabMap θ) := by
  obtain ⟨hlist, -, hturns⟩ := p.list_spec
  obtain ⟨hls, -, -, hcore⟩ := p.spec_of_shape (l := p.list) (shape_unit _)
  have hxs : stage x = mkStage n (c + 1) a :=
    (lt_or_eq_of_le (hls ▸ stage_pieces_le _ hlist hx)).resolve_left hlt
  obtain ⟨hone, -, ht⟩ := pieces_eq_singleton _ hlist hx (by
    rw [length_turns_of_inner hn ha (isList_of_mem_pieces hlist hx) hxs,
      length_turns_of_inner hn ha hlist hls])
  refine ⟨hone, ?_, by rw [ht, hturns]⟩
  rcases stage_pieces _ hlist hx with e | ⟨-, e | ⟨-, e, -⟩⟩
  · exact absurd (hxs ▸ hls ▸ e) (lt_irrefl _)
  · exact Or.inl (e.trans hcore)
  · exact Or.inr (by rw [e, hcore]; rfl)

omit hn in
/-- The pieces of a parent are earlier exactly when a level other than that of its first turn is
missed. -/
theorem pieces_below_iff (p : Parent n c a) (θ : Fin (k + 1) →o Fin (c + 1 + 1)) :
    (∀ x ∈ pieces θ p.list, stage x < mkStage n (c + 1) a) ↔
      ∃ j : Fin (c + 1 + 1), j ≠ ⟨a, by omega⟩ ∧ ∀ x, θ x ≠ j := by
  obtain ⟨hlist, hup, hturns⟩ := p.list_spec
  obtain ⟨hls, -, -, -⟩ := p.spec_of_shape (l := p.list) (shape_unit _)
  obtain ⟨r, hr, -, -, -⟩ := p.exists_cons
  constructor
  · intro h
    by_contra hall
    push Not at hall
    obtain ⟨k', s, x, hx, hxs⟩ : ∃ (k' : ℕ) (s : Fin (k' + 1) →o Fin (k + 1)),
        ∃ x ∈ pieces (θ.comp s) p.list, stage x = mkStage n (c + 1) a := by
      by_cases hmeet : ∃ x, θ x = (⟨a, by omega⟩ : Fin (c + 1 + 1))
      · obtain ⟨s, hs⟩ := exists_section_orderHom (θ := θ) fun j ↦
          if hj : j = ⟨a, by omega⟩ then hj ▸ hmeet else hall j hj
        exact ⟨_, s, p.list, by rw [hs, pieces_id hlist]; exact List.mem_singleton_self _, hls⟩
      · obtain ⟨θ', hθ'⟩ := exists_comp_faceMap θ fun x hx ↦ hmeet ⟨x, hx⟩
        obtain ⟨s, hs⟩ := exists_section_orderHom (θ := θ') fun j ↦ by
          obtain ⟨x, hx⟩ := hall _ (Fin.succAbove_ne (⟨a, by omega⟩ : Fin (c + 1 + 1)) j)
          exact ⟨x, Fin.succAbove_right_injective
            (show Fin.succAbove _ (θ' x) = Fin.succAbove _ j by rw [← hx, hθ']; rfl)⟩
        have hface := pieces_child_face hlist (by rw [hup, hturns]; exact p.2.1)
          (by rw [hup, hturns]; exact p.2.2.1) (hturns.trans hr) ⟨a, by omega⟩ rfl
        rw [if_pos (show a < c + 1 by omega), hup, hturns] at hface
        obtain ⟨x, hx, hxw⟩ := List.map_eq_singleton_iff.1 hface
        obtain ⟨hcore, -, -, -, hstage⟩ := childWord_spec p.2.1 p.2.2.1
        refine ⟨c, s, x, ?_, ?_⟩
        · rw [hθ', OrderHom.comp_assoc, hs, OrderHom.comp_id, hx]
          exact List.mem_singleton_self x
        · have hchild : (childWord (true, p.1)).1 = true := congrArg Prod.fst (p.child_of_le ha)
          rw [stage, ← startsUp_shape x, ← turns_shape x, hxw]
          have hw := hcore.1
          rw [hchild] at hw hstage
          rw [(word_spec hw).2.1, (word_spec hw).2.2, hstage]
          exact p.2.2.2
    rw [← flatMap_pieces _ s hlist, List.mem_flatMap] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact ((stage_pieces_le s (isList_of_mem_pieces hlist hy) hxy).trans_lt (h y hy)).ne hxs
  · rintro ⟨j, hj, hj'⟩ x hx
    obtain ⟨θ', hθ'⟩ := exists_comp_faceMap θ fun x hx ↦ hj' x hx
    rw [hθ', ← flatMap_pieces _ θ' hlist, List.mem_flatMap] at hx
    obtain ⟨w, hw, hxw⟩ := hx
    refine lt_of_le_of_lt (stage_pieces_le θ' (isList_of_mem_pieces hlist hw) hxw) (hls ▸ ?_)
    refine stage_face_lt hlist (by rw [hup, hturns]; exact p.2.1) j (fun y r' e hy' ↦ ?_) hw
    rw [hturns, hr, List.cons.injEq] at e
    exact hj (Fin.ext (show (j : ℕ) = a by omega))

/-- An image of a parent's chain which is not earlier keeps the only slot and has one piece of
the stage. -/
theorem exists_of_not_mem (p : Parent n c a) {z : Chain (op (multiIndex 1 (c + 1)))}
    (hz : atoms z = [p.list]) (g : op (multiIndex 1 (c + 1)) ⟶ q)
    (h : ¬ (stageClass (LowerSet.Iio (mkStage n (c + 1) a))).Mem (atoms (z.pull g))) :
    (g.unop 0).toOrderHom 0 = 0 ∧ ∃ x, pieces (levels (g.unop 1)) p.list = [x] ∧
      atoms (z.pull g) = [x] ∧
      (core x = (true, p.1) ∨ core x = p.child) ∧
      turns x = p.1.map (slabMap (levels (g.unop 1))) := by
  rcases atoms_pull_single hz g with ⟨-, e⟩ | ⟨h₀, -, e⟩
  · exact absurd (fun x hx ↦ by simp [e] at hx) h
  obtain ⟨x, hx, hlt⟩ : ∃ x ∈ atoms (z.pull g), ¬ stage x < mkStage n (c + 1) a := by
    by_contra hc
    push Not at hc
    exact h fun x hx ↦ LowerSet.mem_Iio_iff.2 (hc x hx)
  rw [e] at hx ⊢
  obtain ⟨hone, hcore, ht⟩ := pieces_parent hn ha p _ hx hlt
  exact ⟨Fin.ext h₀, x, hone, hone, hcore, ht⟩

/-- A component of an inner stage is the piece of a parent. -/
theorem exists_parent_pieces {l : List (Crossing k Unit)} (hl : IsList l)
    (hs : stage l = mkStage n (c + 1) a) :
    ∃ (p : Parent n c a) (θ : Fin (k + 1) →o Fin (c + 1 + 1)), pieces θ p.list = [l] := by
  obtain ⟨p, hp⟩ := Parent.exists_of_stage hn hl hs
  have hcard : (core l).2.toFinset.card = (turns l).toFinset.card :=
    card_toFinset_map_rank (turns l)
  refine ⟨p, ?_⟩
  rcases hp with hp | hp
  · obtain ⟨θ, hθ⟩ := exists_pieces_eq_shape hl (K := c + 1)
      (by rw [← hcard, hp]; exact p.2.1.card_eq)
    rw [hp, shape_unit] at hθ
    exact ⟨θ, hθ⟩
  · obtain ⟨r, hr, -, -, -⟩ := p.exists_cons
    obtain ⟨θ, hθ⟩ := exists_pieces_eq_shape hl (K := c) (by
      rw [← hcard, hp]
      exact (childWord_spec p.2.1 p.2.2.1).1.card_eq)
    rw [shape_unit] at hθ
    refine ⟨(CobordismLow.DimensionOne.Lists.faceMap (k := c) ⟨a, by omega⟩).comp θ, ?_⟩
    have hface := pieces_child_face p.list_spec.1
      (by rw [p.list_spec.2.1, p.list_spec.2.2]; exact p.2.1)
      (by rw [p.list_spec.2.1, p.list_spec.2.2]; exact p.2.2.1)
      (p.list_spec.2.2.trans hr) ⟨a, by omega⟩ rfl
    rw [if_pos (show a < c + 1 by omega), List.map_congr_left fun x _ ↦ shape_unit x,
      List.map_id', p.list_spec.2.1, p.list_spec.2.2] at hface
    rw [← flatMap_pieces _ θ p.list_spec.1, hface, List.flatMap_singleton, ← hθ, hp,
      show p.child.1 = true from congrArg Prod.fst (p.child_of_le ha)]
    rfl

omit hn in
/-- The maps seeing a parent's chain earlier are those missing an end of the slot, a level other
than that of the first turn, or the label. -/
theorem preimage_parentChain (p : Parent n c a) {z : Chain (op (multiIndex 1 (c + 1)))}
    (hz : atoms z = [p.list]) :
    Local.Sub.preimage (cellHom z) (stageClass (LowerSet.Iio (mkStage n (c + 1) a))).sub =
      Local.part (hornIn 1 (multiIndex 1 (c + 1)) 1 {(⟨a, by omega⟩ : Fin (c + 1 + 1)).rev}) := by
  refine Local.Sub.ext fun {d _} (u : Local.Index.mk 1 (multiIndex 1 (c + 1)) ⟶ d) ↦ ?_
  change (stageClass (LowerSet.Iio (mkStage n (c + 1) a))).HasMem (imageElement (d := d) z u) ↔
    Local.face (d := d) u ∈ hornIn 1 (multiIndex 1 (c + 1)) 1 _
  refine (hasMem_imageElement_iff _ z u).trans ?_
  let θ : Fin ((d.2.unop 1).len + 1) →o Fin (c + 1 + 1) := levels (u.2.unop 1)
  have hrange : ∀ j : Fin (c + 1 + 1), j.rev ∈ (Local.face (d := d) u).1 1 ↔ ∃ x, θ x = j :=
    fun j ↦ by
      constructor
      · intro h
        obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
        refine ⟨x.rev, ?_⟩
        change Fin.rev ((u.2.unop 1).toOrderHom x.rev.rev) = j
        rw [Fin.rev_rev]
        exact (congrArg Fin.rev hx).trans (Fin.rev_rev j)
      · rintro ⟨x, rfl⟩
        refine Finset.mem_image.2 ⟨x.rev, Finset.mem_univ _, ?_⟩
        exact (Fin.rev_rev _).symm
  constructor
  · rintro h ⟨h₁, h₀, h₂⟩
    have hmem := h (h₂.symm.subset (Finset.mem_univ _))
    rcases atoms_pull_single hz u.2 with ⟨e, -⟩ | ⟨-, -, e⟩
    · have hall : ∀ v, v ∈ (Local.face (d := d) u).1 0 → v = (u.2.unop 0).toOrderHom 0 :=
        fun v hv ↦ by
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
          exact le_antisymm (((u.2.unop 0).toOrderHom.monotone (Fin.le_last x)).trans e.ge)
            ((u.2.unop 0).toOrderHom.monotone (Fin.zero_le x))
      have h₀' := h₀ 0 (by decide)
      have := (hall (0 : Fin 2) (h₀' ▸ Finset.mem_univ _)).trans
        (hall (1 : Fin 2) (h₀' ▸ Finset.mem_univ _)).symm
      exact absurd (congrArg Fin.val this) (by decide)
    · rw [e] at hmem
      obtain ⟨j, hj, hj'⟩ := (pieces_below_iff ha p θ).1
        fun x hx ↦ LowerSet.mem_Iio_iff.1 (hmem x hx)
      obtain ⟨x, hx⟩ := (hrange j).1 (h₁ _ fun e ↦
        hj (Fin.rev_injective (Finset.mem_singleton.1 e)))
      exact hj' x hx
  · intro hG h0
    by_contra hnew
    rcases atoms_pull_single hz u.2 with ⟨-, e⟩ | ⟨hφ₀, hφ₁, e⟩
    · exact hnew fun x hx ↦ by simp [e] at hx
    refine hG ⟨fun j hj ↦ by_contra fun hj' ↦ hnew ?_, fun i hi ↦ ?_,
      Finset.eq_univ_of_forall fun β ↦ (Subsingleton.elim β 0) ▸ h0⟩
    · rw [e]
      refine fun x hx ↦ LowerSet.mem_Iio_iff.2 ((pieces_below_iff ha p θ).2
        ⟨Fin.rev j, fun e' ↦ hj (Finset.mem_singleton.2 ?_), fun y hy ↦ hj' ?_⟩ x hx)
      · rw [← e']
        exact (Fin.rev_rev _).symm
      · exact Fin.rev_rev j ▸ (hrange (Fin.rev j)).2 ⟨y, hy⟩
    · obtain rfl : i = 0 := (Fin.eq_zero_or_eq_succ i).elim id fun ⟨j, e⟩ ↦
        absurd (e.trans (congrArg Fin.succ (Subsingleton.elim j 0))) hi
      refine Finset.eq_univ_of_forall fun v ↦ Finset.mem_image.2 ?_
      have hv : v.val < 2 := v.isLt
      rcases Nat.eq_zero_or_pos v.val with h | h
      · exact ⟨0, Finset.mem_univ _, Fin.ext (hφ₀.trans h.symm)⟩
      · exact ⟨Fin.last _, Finset.mem_univ _, Fin.ext (hφ₁.trans (by omega))⟩

/-- **Inner stages.**  The chains below an inner stage are local in those up to it. -/
theorem isLocal_inner_stage :
    Local.IsLocal (Local.Sub.homOfLE (AtomClass.sub_mono (stageClass_mono
      (show LowerSet.Iio (mkStage n (c + 1) a) ≤ LowerSet.Iic (mkStage n (c + 1) a) from
        fun _ h ↦ LowerSet.mem_Iic_iff.2 (LowerSet.mem_Iio_iff.1 h).le)))) := by
  have hVM : stageClass (LowerSet.Iio (mkStage n (c + 1) a)) ≤ innerClass hn ha :=
    fun _ _ h ↦ Or.inl h
  have hMW : innerClass hn ha ≤ stageClass (LowerSet.Iic (mkStage n (c + 1) a)) :=
    fun _ A h ↦ h.elim (fun h l hl ↦ LowerSet.mem_Iic_iff.2 (LowerSet.mem_Iio_iff.1 (h l hl)).le)
      And.right
  choose z hslot hz using fun p : Parent n c a ↦ exists_singleChain p.list_spec.1
  have hcells : Local.IsLocal (Local.Sub.homOfLE (AtomClass.sub_mono hVM)) := by
    refine isLocal_homOfLE_of_cells (fun _ : Parent n c a ↦ multiIndex 1 (c + 1)) z hVM
      (fun p ↦ ?_) (fun {d} x hx hx' ↦ ?_) (fun {q} p p' g g' hg e ↦ ?_) fun p ↦ ?_
    · refine Or.inr ⟨by rw [hz]; rfl, fun l hl ↦ ?_⟩
      rw [hz] at hl
      exact List.eq_of_mem_singleton hl ▸ LowerSet.mem_Iic_iff.2 (p.spec_of_shape
          (shape_unit _)).1.le
    · obtain ⟨hlen, hup⟩ := hx.resolve_left hx'
      obtain ⟨l, hl⟩ : ∃ l, atoms x.2 = [l] := by
        rcases hA : atoms x.2 with _ | ⟨l, _ | ⟨m, A⟩⟩
        · exact absurd (fun l hl ↦ by simp [hA] at hl) hx'
        · exact ⟨l, rfl⟩
        · simp [hA] at hlen
      have hls : stage l = mkStage n (c + 1) a :=
        le_antisymm (LowerSet.mem_Iic_iff.1 (hup l (by simp [hl]))) (not_lt.1 fun hlt ↦
          hx' fun m hm ↦ by
            rw [hl, List.mem_singleton] at hm
            exact hm ▸ LowerSet.mem_Iio_iff.2 hlt)
      obtain ⟨p, θ, hθ⟩ := exists_parent_pieces hn ha
        (isList_of_mem_atoms (show l ∈ atoms x.2 by simp [hl])) hls
      have hflat : (atoms (z p)).flatMap (pieces θ) = atoms x.2 := by simp [hz p, hθ, hl]
      obtain ⟨g, -, hg⟩ := exists_pull_eq (hslot p) θ
        (top_eq_of_atoms θ (by simp [hl]) hflat)
        (fun m hm ↦ by
          rw [hz p] at hm
          exact ⟨l, List.eq_of_mem_singleton hm ▸ hθ⟩) hflat
      exact ⟨p, g, hg⟩
    · obtain ⟨h₀, x, hx, hatx, hxc, hxt⟩ := exists_of_not_mem hn ha p (hz p) g hg
      obtain ⟨h₀', y, hy, haty, hyc, hyt⟩ :=
        exists_of_not_mem hn ha p' (hz p') g' (e ▸ hg)
      obtain rfl : x = y := List.singleton_inj.1 (hatx.symm.trans ((by rw [e] :
        atoms ((z p).pull g) = atoms ((z p').pull g')).trans haty))
      obtain rfl : p = p' := Parent.eq_of_core (w := core x) hxc hyc
      refine ⟨rfl, (hom_ext_levels (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_)) ?_).trans
        (Category.id_comp _).symm⟩
      · rw [← length_split_pull (hslot p) g h₀ (fun m hm ↦ ⟨x, by
            rw [hz p] at hm; rw [List.eq_of_mem_singleton hm]; exact hx⟩) i,
          ← length_split_pull (hslot p) g' h₀' (fun m hm ↦ ⟨x, by
            rw [hz p] at hm; rw [List.eq_of_mem_singleton hm]; exact hy⟩) i, e]
      · exact orderHom_ext_slabMap fun s h₁ h₂ ↦
          List.map_inj_left.1 (hxt.symm.trans hyt) s (p.2.1.2 s h₁ h₂)
    · rw [preimage_parentChain ha p (hz p)]
      refine isLocal_hornIn 1 (multiIndex 1 (c + 1)) 1 (Finset.singleton_nonempty _) fun x hx ↦ ?_
      have := p.one_le_and_le.1
      rw [Finset.mem_singleton.1 hx]
      constructor <;> intro e
      · have e' := congrArg Fin.val e
        change c + 1 + 1 - (a + 1) = 0 at e'
        omega
      · have e' := congrArg Fin.val e
        change c + 1 + 1 - (a + 1) = c + 1 at e'
        omega
  have hall := hcells.comp (isLocal_closure hMW (fun _ ↦ Or.inl fun l hl ↦ by simp at hl)
    fun l hl ↦ Or.inr ⟨le_rfl, hl⟩)
  rw [Local.Sub.homOfLE_comp] at hall
  exact hall

end CobordismProgram.Chains

import Canon.CobordismLow.DimensionOne.Proofs.Cells.Classes
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Components
import Canon.CobordismLow.DimensionOne.Proofs.Cells.IndexHom
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Parents
import Canon.CobordismLow.DimensionOne.Proofs.Local.Corepresentable

/-!
# Inner stages

In an inner stage the first turn of a parent is in a slab below the top one.  Its child is the
face at the level above that turn, every other face is earlier, and so the families of one
component of the stage are added along inner horns, one for each parent.

## Main definitions

* `CobordismLow.DimensionOne.Cells.innerClass`: one component of the stage, or only earlier ones.

## Main results

* `CobordismLow.DimensionOne.Cells.isLocal_stageBelow_le_innerClass`: adding them is local.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Cells

open Local

open Lists

variable {α : Type*} {k m n c a : ℕ}

/-- A family which is not below a stage has a component which is not. -/
theorem exists_not_lt_of_not_mem {σ : Stage} {F : Family m k} (h : ¬ (stageBelow σ).Mem F) :
    ∃ β, ∃ x ∈ F.lists β, ¬ stage x < σ := by
  by_contra hne
  push Not at hne
  exact h fun β x hx ↦ LowerSet.mem_Iio_iff.2 (hne β x hx)

/-- The components of an inner stage all turn `n` times. -/
theorem length_turns_of_inner (hn : 2 ≤ n) (ha : a ≤ c) {l : List (Crossing k α)} (hl : IsList l)
    (hs : stage l = mkStage n (c + 1) a) : (turns l).length = n := by
  obtain ⟨p, hp⟩ := Parent.exists_of_stage hn hl hs
  obtain ⟨r, hr, -, -, hrn⟩ := p.exists_cons
  have hlen : (core l).2.length = (turns l).length := List.length_map _
  rw [p.child_of_le ha] at hp
  rcases hp with hp | hp <;> rw [← hlen, hp] <;> simp [hr, hrn]

/-- The families with at most one component, of stage up to an inner one, and those below it. -/
def innerClass (hn : 2 ≤ n) (ha : a ≤ c) : FamilyClass where
  Mem F := (stageBelow (mkStage n (c + 1) a)).Mem F ∨
    (F.size ≤ 1 ∧ (stageUpTo (mkStage n (c + 1) a)).Mem F)
  of_hom f h := h.imp ((stageBelow _).of_hom f) fun h ↦
    ⟨(Family.size_eq_of_hom f).symm.trans_le h.1, (stageUpTo _).of_hom f h.2⟩
  mem_pull φ θ F h := by
    rcases h with h | ⟨hsize, h⟩
    · exact Or.inl ((stageBelow _).mem_pull φ θ h)
    have h' := (stageUpTo (mkStage n (c + 1) a)).mem_pull φ θ h
    by_cases hb : (stageBelow (mkStage n (c + 1) a)).Mem (F.pull φ θ)
    · exact Or.inl hb
    obtain ⟨β', x, hx, hlt⟩ := exists_not_lt_of_not_mem hb
    obtain ⟨β, hβ, l, hl, hxl⟩ := Family.mem_lists_pull.1 hx
    have hle := h β l hl
    have hle' := stage_pieces_le θ (F.isList β l hl) hxl
    have hxs : stage x = mkStage n (c + 1) a :=
      (lt_or_eq_of_le (LowerSet.mem_Iic_iff.1 (h' β' x hx))).resolve_left
        hlt
    have hls : stage l = mkStage n (c + 1) a :=
      le_antisymm (LowerSet.mem_Iic_iff.1 hle) (hxs ▸ hle')
    obtain ⟨hone, -, -⟩ := pieces_eq_singleton θ (F.isList β l hl) hxl (by
      rw [length_turns_of_inner hn ha (isList_of_mem_pieces (F.isList β l hl) hxl) hxs,
        length_turns_of_inner hn ha (F.isList β l hl) hls])
    refine Or.inr ⟨Family.size_le_one_of_forall (β := β') (l := x) fun i y hy ↦ ?_, h'⟩
    obtain ⟨γ, hγ, l', hl', hy⟩ := Family.mem_lists_pull.1 hy
    obtain ⟨rfl, rfl⟩ := Family.size_le_one_iff.1 hsize γ l' hl' β l hl
    rw [hone, List.mem_singleton] at hy
    exact ⟨Option.some.inj (hγ.symm.trans hβ), hy⟩

/-- The earlier families lie in the class of an inner stage. -/
theorem stageBelow_le_innerClass (hn : 2 ≤ n) (ha : a ≤ c) :
    stageBelow (mkStage n (c + 1) a) ≤ innerClass hn ha :=
  fun _ _ _ h ↦ Or.inl h

/-- The class of an inner stage lies in the families up to it. -/
theorem innerClass_le_stageUpTo (hn : 2 ≤ n) (ha : a ≤ c) :
    innerClass hn ha ≤ stageUpTo (mkStage n (c + 1) a) :=
  fun _ _ F h ↦ h.elim (stageBelow_le_stageUpTo _ F) And.right

namespace Parent

variable (p : Parent n c a)

/-- The family of a parent. -/
noncomputable def family : Family 1 (c + 1) :=
  Family.ofShapes (fun _ ↦ [p.list]) fun _ _ hl ↦ (List.mem_singleton.1 hl).symm ▸ p.list_spec.1

/-- A component with the shape of a parent has its word and stage. -/
theorem spec_of_shape {β : Type} {l : List (Crossing (c + 1) β)} (h : shape l = p.list) :
    stage l = mkStage n (c + 1) a ∧ startsUp l = true ∧ turns l = p.1 ∧
      core l = (true, p.1) := by
  have hu : startsUp l = true := (startsUp_shape l).symm.trans (h.symm ▸ p.list_spec.2.1)
  have ht : turns l = p.1 := (turns_shape l).symm.trans (h.symm ▸ p.list_spec.2.2)
  exact ⟨by rw [stage, hu, ht]; exact p.2.2.2, hu, ht,
    by rw [core, hu, ht]; exact p.2.1.coreWord_eq⟩

/-- The family of a parent has one component, of its shape. -/
theorem exists_lists_family : ∃ l, p.family.lists 0 = {l} ∧ shape l = p.list := by
  obtain ⟨e, he⟩ := Family.exists_equiv_ofShapes (fun _ : Fin 1 ↦ [p.list])
    (fun _ _ hl ↦ (List.mem_singleton.1 hl).symm ▸ p.list_spec.1) 0
  refine ⟨(e 0).1, Finset.ext fun x ↦ ⟨fun hx ↦ Finset.mem_singleton.2 ?_, fun hx ↦ ?_⟩, he 0⟩
  · have h0 : e.symm ⟨x, hx⟩ = 0 := Fin.ext (Nat.lt_one_iff.1 (e.symm ⟨x, hx⟩).isLt)
    exact congrArg Subtype.val (e.symm_apply_eq.1 h0)
  · exact Finset.mem_singleton.1 hx ▸ (e 0).2

end Parent

variable {d : Index}

/-- An element of the inner cell whose image is not earlier has one piece, of the stage. -/
theorem exists_of_not_mem (hn : 2 ≤ n) (ha : a ≤ c) (p : Parent n c a)
    (u : Index.mk 1 (c + 1) ⟶ d)
    (h : ¬ (stageBelow (mkStage n (c + 1) a)).Mem ((listsCat.map u).toFunctor.obj p.family)) :
    ∃ β x, ((listsCat.map u).toFunctor.obj p.family).lists β = {x} ∧
      stage x = mkStage n (c + 1) a ∧ homLabels u 0 = some β ∧
      (core x = (true, p.1) ∨ core x = p.child) ∧ turns x = p.1.map (slabMap (homLevels u)) := by
  obtain ⟨l, hl, hshape⟩ := p.exists_lists_family
  obtain ⟨β, x, hx, hlt⟩ := exists_not_lt_of_not_mem h
  obtain ⟨γ, hγ, l', hl', hxl⟩ := Family.mem_lists_pull.1 hx
  obtain rfl : γ = 0 := Subsingleton.elim _ _
  obtain rfl : l' = l := Finset.mem_singleton.1 (hl ▸ hl')
  have hlist := p.family.isList 0 l' hl'
  obtain ⟨hls, -, hturns, hcore⟩ := p.spec_of_shape hshape
  have hxs : stage x = mkStage n (c + 1) a :=
    (lt_or_eq_of_le (hls ▸ stage_pieces_le _ hlist hxl)).resolve_left
      hlt
  obtain ⟨hone, -, ht⟩ := pieces_eq_singleton _ hlist hxl (by
    rw [length_turns_of_inner hn ha (isList_of_mem_pieces hlist hxl) hxs,
      length_turns_of_inner hn ha hlist hls])
  refine ⟨β, x, Finset.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ Finset.mem_singleton.1 hy ▸ hx⟩, hxs,
    hγ, ?_, ?_⟩
  · obtain ⟨γ', -, l'', hl'', hy⟩ := Family.mem_lists_pull.1 hy
    obtain rfl : γ' = 0 := Subsingleton.elim _ _
    obtain rfl : l'' = l' := Finset.mem_singleton.1 (hl ▸ hl'')
    rw [hone, List.mem_singleton] at hy
    exact Finset.mem_singleton.2 hy
  · rcases stage_pieces _ hlist hxl with e | ⟨-, e | ⟨-, e, -⟩⟩
    · exact absurd (hxs ▸ hls ▸ e) (lt_irrefl _)
    · exact Or.inl (e.trans hcore)
    · exact Or.inr (by rw [e, hcore]; rfl)
  · rw [ht, hturns]

/-- The inner cell: the parents of the stage. -/
noncomputable abbrev innerCell (n c a : ℕ) :
    corepElements (fun _ : Parent n c a ↦ Index.mk 1 (c + 1)) ⟶ listsCat ⋙ Cat.objects :=
  familyCell fun p ↦ p.family

/-- The inner cell adds the families of one component of the stage. -/
theorem isCellOf_innerCell (hn : 2 ≤ n) (ha : a ≤ c) :
    IsCellOf (innerCell n c a) (stageBelow (mkStage n (c + 1) a)) (innerClass hn ha) where
  le := stageBelow_le_innerClass hn ha
  mem := fun {d} ⟨p, u⟩ ↦ by
    obtain ⟨l, hl, hshape⟩ := p.exists_lists_family
    refine (innerClass hn ha).mem_pull _ _ (Or.inr ⟨?_, fun i x hx ↦ ?_⟩)
    · exact Family.size_le_one_of_forall (β := 0) (l := l) fun i x hx ↦
        ⟨Subsingleton.elim _ _, Finset.mem_singleton.1 (hl ▸ (Subsingleton.elim i 0 ▸ hx))⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : x = l := Finset.mem_singleton.1 (hl ▸ hx)
      exact LowerSet.mem_Iic_iff.2 (p.spec_of_shape hshape).1.le
  exists_hom := fun {d} F hF hF' ↦ by
    obtain ⟨hsize, hup⟩ := hF.resolve_left hF'
    obtain ⟨β, l, hl, hlt⟩ := exists_not_lt_of_not_mem hF'
    have hls : stage l = mkStage n (c + 1) a :=
      (lt_or_eq_of_le (LowerSet.mem_Iic_iff.1 (hup β l hl))).resolve_left
        hlt
    have hlist := F.isList β l hl
    obtain ⟨p, hp⟩ := Parent.exists_of_stage hn hlist hls
    have hcard : (core l).2.toFinset.card = (turns l).toFinset.card :=
      card_toFinset_map_rank (turns l)
    have key : ∃ θ, pieces θ p.list = [shape l] := by
      rcases hp with hp | hp
      · obtain ⟨θ, hθ⟩ := exists_pieces_eq_shape hlist (K := c + 1)
          (by rw [← hcard, hp]; exact p.2.1.card_eq)
        rw [hp] at hθ
        exact ⟨θ, hθ⟩
      · obtain ⟨r, hr, -, -, -⟩ := p.exists_cons
        obtain ⟨θ, hθ⟩ := exists_pieces_eq_shape hlist (K := c) (by
          rw [← hcard, hp]
          exact (childWord_spec p.2.1 p.2.2.1).1.card_eq)
        refine ⟨(Lists.faceMap (k := c) ⟨a, by omega⟩).comp θ, ?_⟩
        have hface := pieces_child_face p.list_spec.1
          (by rw [p.list_spec.2.1, p.list_spec.2.2]; exact p.2.1)
          (by rw [p.list_spec.2.1, p.list_spec.2.2]; exact p.2.2.1)
          (p.list_spec.2.2.trans hr) ⟨a, by omega⟩ rfl
        rw [if_pos (show a < c + 1 by omega), List.map_congr_left fun x _ ↦ shape_unit x,
          List.map_id', p.list_spec.2.1, p.list_spec.2.2] at hface
        rw [← flatMap_pieces _ θ p.list_spec.1, hface, List.flatMap_singleton, ← hθ, hp,
          show p.child.1 = true from congrArg Prod.fst (p.child_of_le ha)]
        rfl
    obtain ⟨θ, hθ⟩ := key
    obtain ⟨lG, hlG, hshape⟩ := p.exists_lists_family
    refine ⟨⟨p, indexHom (fun _ ↦ some β) θ⟩, ?_⟩
    obtain ⟨x, hx, hxl⟩ := List.map_eq_singleton_iff.1
      ((pieces_shape θ lG).symm.trans ((congrArg (pieces θ) hshape).trans hθ))
    change Nonempty (p.family.pull _ _ ⟶ F)
    rw [show Lists.labelMap (indexHom (d := d) (fun _ : Fin 1 ↦ some β) θ).1 = fun _ ↦ some β from
      homLabels_indexHom _ _]
    refine Family.nonempty_hom_of_single (β := β) (l := x) (c := l)
      (Family.size_le_one_of_forall (β := β) (l := x) fun i y hy ↦ ?_) hsize ?_ hl hxl.symm
    · obtain ⟨γ, hγ, l', hl', hy⟩ := Family.mem_lists_pull.1 hy
      obtain rfl : γ = 0 := Subsingleton.elim _ _
      obtain rfl : l' = lG := Finset.mem_singleton.1 (hlG ▸ hl')
      change y ∈ pieces θ l' at hy
      rw [hx, List.mem_singleton] at hy
      exact ⟨(Option.some.inj hγ).symm, hy⟩
    · exact Family.mem_lists_pull.2 ⟨0, rfl, lG, hlG ▸ Finset.mem_singleton_self _,
        show x ∈ pieces θ lG by rw [hx]; exact List.mem_singleton_self _⟩
  eq_of_hom := fun {d} ⟨p, u⟩ ⟨q, v⟩ hx g ↦ by
    obtain ⟨β, x, hlx, -, hβ, hxc, hxt⟩ := exists_of_not_mem hn ha p u hx
    have hy : ¬ (stageBelow (mkStage n (c + 1) a)).Mem ((listsCat.map v).toFunctor.obj q.family) :=
      fun h ↦ hx (((stageBelow _).mem_iff_of_hom g).2 h)
    obtain ⟨γ, y, hly, -, hγ, hyc, hyt⟩ := exists_of_not_mem hn ha q v hy
    have hmem := Family.Hom.map_mem g (β := β) (l := x) (hlx ▸ Finset.mem_singleton_self x)
    obtain rfl : γ = β := by
      by_contra hne
      obtain ⟨γ', hγ', -⟩ := Family.mem_lists_pull.1 hmem
      exact hne (Option.some.inj (hγ.symm.trans (Subsingleton.elim γ' 0 ▸ hγ')))
    have hxy : shape x = shape y := by
      rw [← Finset.mem_singleton.1 (hly ▸ hmem : _ ∈ ({y} : Finset _)), Family.Hom.shape_map g x]
    obtain rfl : p = q := Parent.eq_of_core (w := core x) hxc (core_eq_of_shape hxy ▸ hyc)
    have ht : p.1.map (slabMap (homLevels u)) = p.1.map (slabMap (homLevels v)) := by
      rw [← hxt, ← hyt, ← turns_shape x, hxy, turns_shape]
    refine congrArg (Sigma.mk p) (index_hom_ext ?_ ?_)
    · exact funext fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [hβ, hγ]
    · exact orderHom_ext_slabMap fun s h₁ h₂ ↦ List.map_inj_left.1 ht s (p.2.1.2 s h₁ h₂)
  subsingleton := fun ⟨p, u⟩ hx ↦ by
    obtain ⟨β, x, hlx, -, -, -, -⟩ := exists_of_not_mem hn ha p u hx
    refine Family.subsingleton_end (Family.size_le_one_of_forall (β := β) (l := x) fun i y hy ↦ ?_)
    obtain ⟨γ, hγ, -⟩ := Family.mem_lists_pull.1 hy
    obtain ⟨γ', hγ', -⟩ := Family.mem_lists_pull.1
      (show x ∈ _ from hlx ▸ Finset.mem_singleton_self x)
    obtain rfl : i = β :=
      Option.some.inj (hγ.symm.trans (Subsingleton.elim γ' γ ▸ hγ'))
    exact ⟨rfl, Finset.mem_singleton.1 (hlx ▸ hy)⟩

/-- An element of a summand of the inner cell is old exactly on the inner horn and without
labels. -/
theorem preimage_innerCell (ha : a ≤ c) (p : Parent n c a)
    (a' : Fin (c + 1 + 1)) (ha' : (a' : ℕ) = a) :
    Sub.preimage (sigmaι p ≫ (corepElementsIso fun _ : Parent n c a ↦ Index.mk 1 (c + 1)).hom ≫
        elementMap (innerCell n c a)) (stageBelow (mkStage n (c + 1) a)).sub =
      part (horn 1 {a'} ⊔ noLabels 1 (c + 1)) := by
  obtain ⟨l, hl, hshape⟩ := p.exists_lists_family
  have hlist := p.family.isList 0 l (hl ▸ Finset.mem_singleton_self l)
  obtain ⟨hls, hup, hturns, -⟩ := p.spec_of_shape hshape
  have hword : startsUp l = true ∧ turns l = p.1 := ⟨hup, hturns⟩
  obtain ⟨r, hr, -, -, -⟩ := p.exists_cons
  refine Sub.ext fun {d _} u ↦ ?_
  change (stageBelow (mkStage n (c + 1) a)).Mem (p.family.pull (homLabels u) (homLevels u)) ↔
    face (d := d) u ∈ horn 1 {a'} ⊔ noLabels 1 (c + 1)
  constructor
  · intro h
    by_contra hG
    rw [LowerSet.mem_sup_iff, mem_horn] at hG
    obtain ⟨hhorn, hlab⟩ := not_or.1 hG
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hlab
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 (mem_labels_iff.1 hi)
    have hrange : ∀ j, j ≠ a' → j ∈ Set.range (homLevels u) := fun j hj ↦ mem_face_fst.1
      (by_contra fun hj' ↦ hhorn ⟨j, fun e ↦ hj (Finset.mem_singleton.1 e), hj'⟩)
    -- pulling back along a section gives the parent or its child, which are not earlier
    suffices ∃ (k' : ℕ) (s : Fin (k' + 1) →o Fin ((d.2.unop 0).len + 1)),
        ∃ x ∈ pieces ((homLevels u).comp s) l, stage x = mkStage n (c + 1) a by
      obtain ⟨k', s, x, hx, hxs⟩ := this
      have hmem := (stageBelow (mkStage n (c + 1) a)).mem_pull (fun _ ↦ some (0 : Fin 1)) s h
      refine lt_irrefl (mkStage n (c + 1) a) (LowerSet.mem_Iio_iff.1 (hxs ▸ hmem 0 x ?_))
      change x ∈ ((p.family.pull _ _).pull _ _).lists 0
      rw [Family.pull_pull]
      exact Family.mem_lists_pull.2 ⟨0, by rw [hβ]; rfl,
        l, hl ▸ Finset.mem_singleton_self l, hx⟩
    by_cases hmeet : a' ∈ Set.range (homLevels u)
    · obtain ⟨s, hs⟩ := exists_section_orderHom (θ := homLevels u) fun j ↦
        if hj : j = a' then hj ▸ hmeet else hrange j hj
      exact ⟨_, s, l, by rw [hs, pieces_id hlist]; exact List.mem_singleton_self l, hls⟩
    · obtain ⟨θ', hθ'⟩ := exists_comp_faceMap (homLevels u) fun x hx ↦ hmeet ⟨x, hx⟩
      obtain ⟨s, hs⟩ := exists_section_orderHom (θ := θ') fun j ↦ by
        obtain ⟨x, hx⟩ := hrange (a'.succAbove j) (Fin.succAbove_ne a' j)
        exact ⟨x, Fin.succAbove_right_injective (show a'.succAbove (θ' x) = a'.succAbove j by
          rw [← hx, hθ']; rfl)⟩
      have hface := pieces_child_face hlist
        (by rw [hword.1, hword.2]; exact p.2.1) (by rw [hword.1, hword.2]; exact p.2.2.1)
        (hword.2.trans hr) a' ha'
      rw [if_pos (show a < c + 1 by omega), hword.1, hword.2] at hface
      obtain ⟨x, hx, hxw⟩ := List.map_eq_singleton_iff.1 hface
      obtain ⟨hcore, -, -, -, hstage⟩ := childWord_spec p.2.1 p.2.2.1
      refine ⟨c, s, x, ?_, ?_⟩
      · rw [hθ', OrderHom.comp_assoc, hs, OrderHom.comp_id, hx]
        exact List.mem_singleton_self x
      · have hchild : (childWord (true, p.1)).1 = true := congrArg Prod.fst (p.child_of_le ha)
        rw [stage, ← startsUp_shape x, ← turns_shape x, hxw]
        have hz := hcore.1
        rw [hchild] at hz hstage
        rw [(word_spec hz).2.1, (word_spec hz).2.2, hstage]
        exact p.2.2.2
  · intro hG i x hx
    obtain ⟨γ, hγ, l', hl', hxl⟩ := Family.mem_lists_pull.1 hx
    obtain rfl : γ = 0 := Subsingleton.elim _ _
    obtain rfl : l' = l := Finset.mem_singleton.1 (hl ▸ hl')
    rw [LowerSet.mem_sup_iff, mem_horn] at hG
    rcases hG with ⟨j, hj, hj'⟩ | hG
    · obtain ⟨θ', hθ'⟩ := exists_comp_faceMap (homLevels u) fun x hx ↦
        hj' (mem_face_fst.2 ⟨x, hx⟩)
      change x ∈ pieces (homLevels u) l' at hxl
      rw [hθ', ← flatMap_pieces _ θ' hlist, List.mem_flatMap] at hxl
      obtain ⟨y, hy, hxy⟩ := hxl
      refine LowerSet.mem_Iio_iff.2 (lt_of_le_of_lt
        (stage_pieces_le θ' (isList_of_mem_pieces hlist hy) hxy) (hls ▸ ?_))
      refine stage_face_lt hlist (by rw [hword.1, hword.2]; exact p.2.1) j (fun y r' e hy' ↦ ?_) hy
      rw [hword.2, hr, List.cons.injEq] at e
      exact hj (Finset.mem_singleton.2 (Fin.ext (by omega)))
    · exact absurd (mem_labels_iff.2 (by rw [hγ]; simp)) (Finset.eq_empty_iff_forall_notMem.1 hG 0)

/-- Adding the families of one component of an inner stage is local. -/
theorem isLocal_stageBelow_le_innerClass (hn : 2 ≤ n) (ha : a ≤ c) :
    IsLocal (Sub.homOfLE (FamilyClass.sub_mono (stageBelow_le_innerClass (n := n) hn ha))) := by
  refine isLocal_homOfLE_of_isCellOf (isCellOf_innerCell hn ha)
    (isLocal_preimage_elementMap _ _ fun p ↦ ?_)
  have ha₁ := p.one_le_and_le.1
  rw [preimage_innerCell ha p ⟨a, by omega⟩ rfl]
  refine isLocal_horn_sup_noLabels 1 (Finset.singleton_nonempty _) fun i hi ↦ ?_
  rw [Finset.mem_singleton.1 hi]
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  omega

end CobordismLow.DimensionOne.Cells

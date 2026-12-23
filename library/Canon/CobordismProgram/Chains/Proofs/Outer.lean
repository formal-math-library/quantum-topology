import Canon.CobordismLow.DimensionOne.Proofs.Cells.Classes
import Canon.CobordismProgram.Chains.Proofs.OuterImages

/-!
# The cells of an outer stage

The parents of an outer stage, read at their cuts on the region of an outer cell, add to the
earlier chains those of one component up to the stage and those of a straight strand and a
component of the stage starting downwards.  They do so freely: over the old faces they are
earlier, and the others give each new chain once.

## Main definitions

* `CobordismProgram.Chains.outerClass n c`: the earlier lists and the new ones.
* `CobordismProgram.Chains.outerCell p`: the cell of a parent.
* `CobordismProgram.Chains.outerOldMap p`, `outerCoreMap p`: its old part and its first grade.

## Main results

* `CobordismProgram.Chains.isPushout_outerCells`: the cells add the new chains.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow
open CobordismLow.DimensionOne.Lists
open CobordismLow.DimensionOne.Cells (Parent)
open CobordismProgram.Walls (outerIndex outerRegion outerOld outerOld_le outerFaces mem_outerFaces)

noncomputable section

namespace CobordismProgram.Chains

variable {n c k : ℕ}

/-- The stage of outer parents with `n` turns over `c + 2` levels. -/
abbrev outerStage (n c : ℕ) : Stage :=
  mkStage n (c + 1) (c + 1)

/-- The lists below an outer stage, those of one component up to it, and those of a strand and a
component starting downwards up to it. -/
def outerClass (n c : ℕ) : AtomClass where
  Mem {k} A := (stageClass (LowerSet.Iio (outerStage n c))).Mem A ∨
    (stageClass (LowerSet.Iic (outerStage n c))).Mem A ∧
      (A.length ≤ 1 ∨ ∃ x, A = [word k true [], x] ∧ startsUp x = false)
  mem_infix {k A B} h hB := hB.imp ((stageClass _).mem_infix h) fun ⟨hW, hB⟩ ↦ by
    refine ⟨(stageClass _).mem_infix h hW, ?_⟩
    rcases hB with hB | ⟨x, rfl, hx⟩
    · exact Or.inl (h.length_le.trans hB)
    · rcases infix_pair_cases h with rfl | rfl | rfl | rfl
      exacts [Or.inl (Nat.zero_le _), Or.inl le_rfl, Or.inl le_rfl, Or.inr ⟨x, rfl, hx⟩]
  mem_pieces {k k'} θ A hA h := by
    rcases h with h | ⟨hW, h⟩
    · exact Or.inl ((stageClass _).mem_pieces θ hA h)
    have hW' := (stageClass _).mem_pieces θ hA hW
    have hcases : ∀ x ∈ A, (∃ y, pieces θ x = [y] ∧ startsUp y = startsUp x) ∨
        (startsUp x = true ∧ ∃ y, pieces θ x = [word k' true [], y] ∧ startsUp y = false) ∨
        ∀ y ∈ pieces θ x, stage y < outerStage n c := fun x hx ↦ by
      rcases pieces_cases (hA x hx) θ with ⟨-, y, hy, hup, -⟩ |
          ⟨hup, _, _, -, -, -, c₁, y, hy, hc₁, hc₁', hyup, -⟩ | hsmall
      · exact Or.inl ⟨y, hy, hup⟩
      · refine Or.inr (Or.inl ⟨hup, y, ?_, hyup⟩)
        have hc := (shape_eq_word (isList_of_mem_pieces (hA x hx)
          (show c₁ ∈ pieces θ x by simp [hy]))).2
        rw [shape_unit, hc₁, hc₁'] at hc
        rw [hy, hc]
      · exact Or.inr (Or.inr fun y hy ↦
          (stage_lt_of_turns_lt (hsmall y hy).1 (hsmall y hy).2).trans_le
            (LowerSet.mem_Iic_iff.1 (hW x hx)))
    rcases h with hlen | ⟨x, rfl, hx⟩
    · rcases A with _ | ⟨l, _ | _⟩
      · exact Or.inl fun y hy ↦ by simp at hy
      · rcases hcases l (by simp) with ⟨y, hy, -⟩ | ⟨-, y, hy, hyup⟩ | hlt
        · exact Or.inr ⟨hW', Or.inl (by simp [hy])⟩
        · exact Or.inr ⟨hW', Or.inr ⟨y, by simp [hy], hyup⟩⟩
        · exact Or.inl fun y hy ↦ LowerSet.mem_Iio_iff.2
            (hlt y (by simpa [List.flatMap_singleton] using hy))
      · simp at hlen
    · have hflat : [word k true [], x].flatMap (pieces θ) = word k' true [] :: pieces θ x := by
        simp [pieces_word_nil]
      rcases hcases x (by simp) with ⟨y, hy, hyup⟩ | ⟨hup, -⟩ | hlt
      · exact Or.inr ⟨hW', Or.inr ⟨y, by rw [hflat, hy], hyup.trans hx⟩⟩
      · exact absurd (hup.symm.trans hx) (by simp)
      · refine Or.inl fun y hy ↦ LowerSet.mem_Iio_iff.2 ?_
        rw [hflat, List.mem_cons] at hy
        rcases hy with rfl | hy
        · rw [stage_eq_of_turns_eq_nil (word_spec (t := []) trivial).2.2]
          exact mkStage_zero_lt
        · exact hlt y hy

/-- The earlier lists are in the class. -/
theorem below_le_outerClass (n c : ℕ) :
    stageClass (LowerSet.Iio (outerStage n c)) ≤ outerClass n c :=
  fun _ _ h ↦ Or.inl h

/-- The class is among the lists up to the stage. -/
theorem outerClass_le (n c : ℕ) : outerClass n c ≤ stageClass (LowerSet.Iic (outerStage n c)) :=
  fun _ _ h ↦ h.elim (fun h l hl ↦ LowerSet.mem_Iic_iff.2 (LowerSet.mem_Iio_iff.1 (h l hl)).le)
    And.left

variable (p : Parent n c (c + 1))

/-- The cell of an outer parent. -/
def outerCell : (Local.part (outerRegion c)).toDiagram ⟶ chainsDiagram :=
  cutHom (q := outerIndex c) (parentCuts p) (outerRegion_le_validFaces p)

variable {d : Local.Index 2} {u : Local.Index.mk 1 (outerIndex c) ⟶ d}
  (hu : Local.face (d := d) u ∈ outerRegion c)

include hu

/-- The value of a cell lies in a class when, with a label, the components of its image do. -/
theorem hasMem_outerCell_iff (V : AtomClass) :
    V.HasMem (cutElement (q := outerIndex c) (parentCuts p) u) ↔
      (0 ∈ Local.labels u → V.Mem (outerImage p u)) := by
  refine (hasMem_cutElement_iff (q := outerIndex c) V (parentCuts p) u
    (outerRegion_le_validFaces p hu)).trans (forall_congr' fun hl ↦ ?_)
  unfold outerImage
  exact iff_of_eq (congrArg V.Mem (atoms_cutImage (q := outerIndex c) (parentCuts p) u.2 _))

/-- The image is earlier exactly on the old faces. -/
theorem hasMem_below_iff (hc : 1 ≤ c) :
    (stageClass (LowerSet.Iio (outerStage n c))).HasMem
        (cutElement (q := outerIndex c) (parentCuts p) u) ↔
      Local.face (d := d) u ∈ outerOld c := by
  rw [hasMem_outerCell_iff p hu]
  refine ⟨fun h ↦ by_contra fun hn ↦ ?_, fun hold hl x hx ↦
    LowerSet.mem_Iio_iff.2 (stage_lt_of_old p hu hl hc hold hx)⟩
  obtain ⟨hl, -⟩ := covers_of_new hu hn
  obtain ⟨x, hs, hx⟩ := outerImage_cases p hc hu hn
  have hmem : x ∈ outerImage p u := by
    rcases hx with ⟨-, -, -, e⟩ | ⟨-, -, -, -, e | e⟩ <;> rw [e] <;> simp
  exact (LowerSet.mem_Iio_iff.1 (h hl x hmem)).ne hs

/-- The images lie in the class. -/
theorem hasMem_outerClass (hc : 1 ≤ c) :
    (outerClass n c).HasMem (cutElement (q := outerIndex c) (parentCuts p) u) := by
  rw [hasMem_outerCell_iff p hu]
  intro hl
  by_cases hold : Local.face (d := d) u ∈ outerOld c
  · exact Or.inl fun x hx ↦ LowerSet.mem_Iio_iff.2 (stage_lt_of_old p hu hl hc hold hx)
  refine Or.inr ⟨fun x hx ↦ LowerSet.mem_Iic_iff.2 ?_, ?_⟩
  · exact (stage_pieces_le _ p.list_spec.1 ((outerImage_infix p hu hl).subset hx)).trans
      (stage_list p).le
  · obtain ⟨x, -, hx⟩ := outerImage_cases p hc hu hold
    rcases hx with ⟨-, -, -, e⟩ | ⟨hup, -, -, -, e | e⟩ <;> rw [e]
    exacts [Or.inl le_rfl, Or.inl le_rfl, Or.inr ⟨x, rfl, hup⟩]

/-- **New images determine the parent and the map.** -/
theorem eq_of_cutElement_eq (hc : 1 ≤ c) (hn : Local.face (d := d) u ∉ outerOld c)
    {q : Parent n c (c + 1)} {v : Local.Index.mk 1 (outerIndex c) ⟶ d}
    (hv : Local.face (d := d) v ∈ outerRegion c) (hn' : Local.face (d := d) v ∉ outerOld c)
    (e : cutElement (q := outerIndex c) (parentCuts p) u =
      cutElement (q := outerIndex c) (parentCuts q) v) : p = q ∧ u = v := by
  obtain ⟨hl, hcov, h0, -⟩ := covers_of_new hu hn
  obtain ⟨hl', hcov', h0', -⟩ := covers_of_new hv hn'
  obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 ((mem_labels_iff u).1 hl)
  obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 ((mem_labels_iff v).1 hl')
  have hou := isOuterAt_parentCuts p hu hl
  have hov := isOuterAt_parentCuts q hv hl'
  rw [cutElement_eq_some (q := outerIndex c) (parentCuts p) hβ hou,
    cutElement_eq_some (q := outerIndex c) (parentCuts q) hγ hov] at e
  obtain ⟨rfl, hz⟩ := Prod.mk.inj (Option.some.inj e)
  have hat : outerImage p u = outerImage q v := congrArg atoms hz
  obtain ⟨x, -, hx⟩ := outerImage_cases p hc hu hn
  obtain ⟨y, -, hy⟩ := outerImage_cases q hc hv hn'
  obtain ⟨rfl, hθ⟩ : p = q ∧ outerLevels u = outerLevels v := by
    rcases hx with ⟨hxu, hxc, hxt, hxe⟩ | ⟨hxu, hxc, hxt, hxs, hxe⟩ <;>
      rcases hy with ⟨hyu, hyc, hyt, hye⟩ | ⟨hyu, hyc, hyt, hys, hye⟩
    · obtain rfl : x = y := List.singleton_inj.1 (hxe.symm.trans (hat.trans hye))
      obtain rfl : p = q := Parent.eq_of_core (w := core x) (Or.inl hxc) (Or.inl hyc)
      exact ⟨rfl, orderHom_ext_slabMap fun s h₁ h₂ ↦
        List.map_inj_left.1 (hxt.symm.trans hyt) s (p.2.1.2 s h₁ h₂)⟩
    · rw [hxe] at hat
      rcases hye with hye | hye <;> rw [hye] at hat
      · rw [List.singleton_inj.1 hat, hyu] at hxu
        exact absurd hxu (by simp)
      · simp at hat
    · rw [hye] at hat
      rcases hxe with hxe | hxe <;> rw [hxe] at hat
      · rw [List.singleton_inj.1 hat, hyu] at hxu
        exact absurd hxu (by simp)
      · simp at hat
    · obtain rfl : x = y := by
        rcases hxe with hxe | hxe <;> rcases hye with hye | hye <;> rw [hxe, hye] at hat <;>
          simp_all
      obtain rfl : p = q := Parent.eq_of_core (w := core x) (Or.inr hxc) (Or.inr hyc)
      refine ⟨rfl, orderHom_ext_slabMap fun s h₁ h₂ ↦ ?_⟩
      rcases eq_or_lt_of_le h₂ with rfl | hs
      · exact hxs.trans hys.symm
      · have hmem : s ∈ p.1 := p.2.1.2 s h₁ h₂
        rw [(tail_spec p).1] at hmem
        exact List.map_inj_left.1 (hxt.symm.trans hyt) s
          ((List.mem_cons.1 hmem).resolve_left hs.ne)
  have hlen : ∀ (w : Local.Index.mk 1 (outerIndex c) ⟶ d) (θ : _) (hθw : outerLevels w = θ)
      (hw : IsOuterAt (q := outerIndex c) (parentCuts p) w.2) (hw₀ : outerCuts w 0 = 0) (i),
      (split ((cutImage (q := outerIndex c) (parentCuts p) w.2 hw).map
        (homOfLE (Fin.zero_le i))).1).length = (prefixPieces p θ (outerCuts w i)).length := by
    rintro w _ rfl hw hw₀ i
    have key : ∀ (a b : Fin 4) (hab : a ≤ b), a = 0 →
        pieces (outerLevels w) ((parentCuts p).map (homOfLE hab)).1 =
          prefixPieces p (outerLevels w) b := by
      rintro a b hab rfl
      rfl
    exact congrArg List.length (key _ _ ((outerCuts w).monotone (Fin.zero_le i)) hw₀)
  refine ⟨rfl, hom_ext_of_some hβ hγ (hom_ext_levels (OrderHom.ext _ _ (funext fun i ↦ ?_)) hθ)⟩
  refine eq_of_length_prefixPieces p hcov (cuts_ne_one hu hl hc hcov i)
    (cuts_ne_one hv hl' hc hcov' i) (fun z hz ↦ cuts_ne_two hu hl hcov hz i)
    (fun z hz ↦ cuts_ne_two hv hl' hcov' (x := z) (hθ ▸ hz) i) ?_
  exact (hlen u _ rfl hou h0 i).symm.trans
    ((congrArg (fun t : Chain d.2 ↦ (split (t.map (homOfLE (Fin.zero_le i))).1).length) hz).trans
      (hlen v _ hθ.symm hov h0' i))

omit hu

/-- A chain with the pieces of the parent up to chosen cuts is an image. -/
theorem exists_cutElement_eq (x : Fin d.1 × Chain d.2)
    (θ : Fin ((d.2.unop 1).len + 1) →o Fin (c + 1 + 1)) (f : ℕ → Fin 4) (hf : Monotone f)
    (hf₀ : f 0 = 0) (hne : atoms x.2 ≠ [])
    (hcount : ∀ m ≤ (atoms x.2).length, (prefixPieces p θ (f m)).length = m)
    (hlast : prefixPieces p θ (f (atoms x.2).length) = atoms x.2)
    (h1 : ∀ m, f m ≠ 1)
    (h2 : ∀ m ≤ (atoms x.2).length, f m = 2 → ∀ y, θ y ≠ Fin.last (c + 1)) :
    ∃ u : Local.Index.mk 1 (outerIndex c) ⟶ d, Local.face (d := d) u ∈ outerRegion c ∧
      cutElement (q := outerIndex c) (parentCuts p) u = some x := by
  obtain ⟨β, z⟩ := x
  let cnt : Fin ((d.2.unop 0).len + 1) → ℕ := fun i ↦
    (split (z.map (homOfLE (Fin.zero_le i))).1).length
  have hcnt : ∀ i, cnt i ≤ (atoms z).length := fun i ↦
    (split_infix z (Fin.zero_le i) le_rfl (Fin.le_last i)).length_le
  let φ : Fin ((d.2.unop 0).len + 1) →o Fin 4 := ⟨fun i ↦ f (cnt i), fun i j hij ↦ hf (by
    change (split _).length ≤ (split _).length
    rw [split_map_trans z (Fin.zero_le i) hij, List.length_append]
    omega)⟩
  let g : op (outerIndex c) ⟶ d.2 := Quiver.Hom.op fun i ↦
    match i with
    | 0 => SimplexCategory.Hom.mk φ
    | 1 => SimplexCategory.rev.map (SimplexCategory.Hom.mk θ)
  let u : Local.Index.mk 1 (outerIndex c) ⟶ d :=
    (SegalGamma.ofFun fun _ ↦ (finSuccEquiv d.1).symm (some β), g)
  have hθ : outerLevels u = θ := OrderHom.ext _ _ (funext fun y ↦ by
    change Fin.rev (Fin.rev (θ (Fin.rev (Fin.rev y)))) = θ y
    rw [Fin.rev_rev, Fin.rev_rev])
  have hβ : labelMap u.1 (0 : Fin 1) = some β := (finSuccEquiv d.1).apply_symm_apply _
  have hl : (0 : Fin 1) ∈ Local.labels u := (mem_labels_iff u).2 (by rw [hβ]; simp)
  have hu : Local.face (d := d) u ∈ outerRegion c := fun _ ↦ by
    refine ⟨fun hcut hlev ↦ ?_, fun hcut ↦ ?_⟩
    · obtain ⟨i, hi⟩ := (mem_cuts_face u).1 hcut
      obtain ⟨y, hy⟩ := (mem_levels_face u).1 hlev
      rw [hθ, Fin.rev_zero] at hy
      exact absurd hy (h2 _ (hcnt i) hi y)
    · obtain ⟨i, hi⟩ := (mem_cuts_face u).1 hcut
      exact absurd hi (h1 _)
  refine ⟨u, hu, ?_⟩
  have hou := isOuterAt_parentCuts p hu hl
  rw [cutElement_eq_some (q := outerIndex c) (parentCuts p) hβ hou]
  refine congrArg (fun t ↦ some (β, t)) ?_
  have hφ₀ : φ 0 = 0 := by
    change f (split _).length = 0
    rw [show homOfLE (Fin.zero_le (0 : Fin ((d.2.unop 0).len + 1))) = 𝟙 _ from
      Subsingleton.elim _ _, z.map_id]
    exact hf₀
  have key : ∀ (i) (θ' : _) (a b : Fin 4) (hab : a ≤ b), a = 0 → θ' = θ → b = φ i →
      pieces θ' ((parentCuts p).map (homOfLE hab)).1 = prefixPieces p θ (f (cnt i)) := by
    rintro i θ' a b hab rfl rfl rfl
    rfl
  have hmap : ∀ i, split ((cutImage (q := outerIndex c) (parentCuts p) u.2 hou).map
      (homOfLE (Fin.zero_le i))).1 = prefixPieces p θ (f (cnt i)) := fun i ↦
    key i (outerLevels u) _ _ ((outerCuts u).monotone (Fin.zero_le i)) hφ₀ hθ rfl
  have hat : atoms (cutImage (q := outerIndex c) (parentCuts p) u.2 hou) = atoms z :=
    (hmap (Fin.last _)).trans hlast
  refine Chain.ext_of_atoms ?_ hat fun i ↦ ?_
  · refine top_eq_of_atoms OrderHom.id hne ?_
    rw [hat, List.flatMap_congr fun l hl ↦ pieces_id (isList_of_mem_atoms hl)]
    exact List.flatMap_singleton' _
  · rw [hmap i]
    exact hcount _ (hcnt i)

/-- **The cells reach every new chain.** -/
theorem exists_outerCell_eq (hn : 2 ≤ n) (x : Fin d.1 × Chain d.2)
    (hx : (outerClass n c).Mem (atoms x.2))
    (hx' : ¬ (stageClass (LowerSet.Iio (outerStage n c))).Mem (atoms x.2)) :
    ∃ (p : Parent n c (c + 1)) (u : Local.Index.mk 1 (outerIndex c) ⟶ d),
      Local.face (d := d) u ∈ outerRegion c ∧
      cutElement (q := outerIndex c) (parentCuts p) u = some x := by
  obtain ⟨hW, hform⟩ := hx.resolve_left hx'
  obtain ⟨l, hl, hls⟩ : ∃ l ∈ atoms x.2, stage l = outerStage n c := by
    by_contra hc'
    push Not at hc'
    exact hx' fun l hl ↦ LowerSet.mem_Iio_iff.2
      (lt_of_le_of_ne (LowerSet.mem_Iic_iff.1 (hW l hl)) (hc' l hl))
  have hlist := isList_of_mem_atoms hl
  have hcard : (core l).2.toFinset.card = (turns l).toFinset.card :=
    card_toFinset_map_rank (turns l)
  have hne : atoms x.2 ≠ [] := fun e ↦ by simp [e] at hl
  have hcov : ∀ (p : Parent n c (c + 1)) (θ : Fin ((d.2.unop 1).len + 1) →o Fin (c + 1 + 1)),
      l ∈ pieces θ p.list → Covers θ := fun p θ hmem j hj ↦ by
    by_contra hmiss
    exact (stage_lt_of_missing p θ hj (not_exists.1 hmiss) hmem).ne hls
  obtain ⟨p, hp⟩ := Parent.exists_of_stage hn hlist hls
  rcases hp with hp | hp
  · have hup : startsUp l = true := congrArg Prod.fst hp
    have hsingle : atoms x.2 = [l] := by
      rcases hform with hlen | ⟨y, hy, hyu⟩
      · rcases hA : atoms x.2 with _ | ⟨m, _ | _⟩ <;> simp [hA] at hl hlen ⊢
        exact hl.symm
      · rw [hy, List.mem_cons, List.mem_singleton] at hl
        rcases hl with rfl | rfl
        · rw [outerStage, stage_eq_of_turns_eq_nil (word_spec (t := []) trivial).2.2] at hls
          exact absurd hls mkStage_zero_lt.ne
        · rw [hup] at hyu
          exact absurd hyu (by simp)
    obtain ⟨θ, hθ⟩ := exists_pieces_eq_shape hlist (K := c + 1)
      (by rw [← hcard, hp]; exact p.2.1.card_eq)
    rw [hp, shape_unit] at hθ
    have hθ' : pieces θ p.list = [l] := hθ
    refine ⟨p, exists_cutElement_eq p x θ (fun m ↦ if m = 0 then 0 else 3) ?_ (if_pos rfl) hne
      ?_ ?_ ?_ ?_⟩
    · intro a b hab
      dsimp only
      split_ifs <;> simp_all
    · intro m hm
      rw [hsingle, List.length_singleton] at hm
      interval_cases m <;> simp [prefixPieces_zero, prefixPieces_three, hθ']
    · simp [hsingle, prefixPieces_three, hθ']
    · intro m
      split_ifs <;> decide
    · intro m _ h
      split_ifs at h <;> exact absurd h (by decide)
  · obtain ⟨-, hchild, -, -⟩ := tail_spec p
    have hup : startsUp l = false := (congrArg Prod.fst hp).trans (congrArg Prod.fst hchild)
    obtain ⟨θ', hθ'⟩ := exists_pieces_eq_shape hlist (K := c) (by
      rw [← hcard, hp]
      exact (childWord_spec p.2.1 p.2.2.1).1.card_eq)
    rw [hp, hchild, shape_unit] at hθ'
    let θ := (CobordismLow.DimensionOne.Lists.faceMap (Fin.last (c + 1))).comp θ'
    have hmiss : ∀ y, θ y ≠ Fin.last (c + 1) := fun y ↦ Fin.succAbove_ne _ _
    have hpieces : pieces θ p.list = [word (d.2.unop 1).len true [], l] := by
      rw [← flatMap_pieces _ θ' p.list_spec.1, pieces_list_face]
      simp [pieces_word_nil, show pieces θ' (childList p) = [l] from hθ']
    have hcov' := hcov p θ (by simp [hpieces])
    have htwo := prefixPieces_two p hmiss hpieces
    have hA : atoms x.2 = [l] ∨ atoms x.2 = [word (d.2.unop 1).len true [], l] := by
      rcases hform with hlen | ⟨y, hy, hyu⟩
      · rcases hA : atoms x.2 with _ | ⟨m, _ | _⟩ <;> simp [hA] at hl hlen ⊢
        exact hl.symm
      · rw [hy, List.mem_cons, List.mem_singleton] at hl
        rcases hl with rfl | rfl
        · rw [outerStage, stage_eq_of_turns_eq_nil (word_spec (t := []) trivial).2.2] at hls
          exact absurd hls mkStage_zero_lt.ne
        · exact Or.inr hy
    rcases hA with hA | hA
    · refine ⟨p, exists_cutElement_eq p x θ (fun m ↦ if m = 0 then 0 else 2) ?_ (if_pos rfl) hne
        ?_ ?_ ?_ fun m _ _ ↦ hmiss⟩
      · intro a b hab
        dsimp only
        split_ifs <;> simp_all
      · intro m hm
        rw [hA, List.length_singleton] at hm
        interval_cases m <;> simp [prefixPieces_zero, htwo]
      · simp [hA, htwo]
      · intro m
        split_ifs <;> decide
    · refine ⟨p, exists_cutElement_eq p x θ
        (fun m ↦ if m = 0 then 0 else if m = 1 then 2 else 3) ?_ (if_pos rfl) hne ?_ ?_ ?_
        fun m _ _ ↦ hmiss⟩
      · intro a b hab
        dsimp only
        split_ifs <;> omega
      · intro m hm
        rw [hA] at hm
        simp only [List.length_cons, List.length_nil] at hm
        interval_cases m <;> simp [prefixPieces_zero, prefixPieces_three, htwo, hpieces]
      · simp [hA, prefixPieces_three, hpieces]
      · intro m
        split_ifs <;> decide

/-! ### The pushout -/

/-- The old part of a cell, in the earlier chains. -/
def outerOldMap (hc : 1 ≤ c) (p : Parent n c (c + 1)) : (Local.part (outerOld c)).toDiagram ⟶
    (stageClass (LowerSet.Iio (outerStage n c))).sub.toDiagram :=
  Local.Sub.lift (Local.Sub.homOfLE (Local.part_mono (outerOld_le (c := c))) ≫ outerCell p) _
    fun {d _} z ↦ (hasMem_below_iff p (d := d) (u := z.1) (outerOld_le z.2) hc).2 z.2

/-- The first grade of a cell, in the straight walks and caps. -/
def outerCoreMap (p : Parent n c (c + 1)) : (Walls.outerSub c (LowerSet.Iic {0})).toDiagram ⟶
    (stageClass capStages).sub.toDiagram :=
  Local.Sub.lift (Local.Sub.homOfLE (Local.part_mono
      (fun _ h ↦ h.1 : outerFaces c (LowerSet.Iic {0}) ≤ outerRegion c)) ≫ outerCell p) _
    fun {d _} z ↦ (hasMem_outerCell_iff p (d := d) (u := z.1) z.2.1 _).2 fun hl _ hx ↦
      stage_mem_capStages_of_apex p (d := d) (u := z.1) z.2 hl hx

/-- **The cells of an outer stage add its new chains freely.** -/
theorem isPushout_outerCells (hn : 2 ≤ n) (hc : 1 ≤ c) :
    ∃ b, IsPushout (Local.sigmaDesc fun p : Parent n c (c + 1) ↦ outerOldMap hc p)
      (Local.sigmaMap fun _ : Parent n c (c + 1) ↦
        Local.Sub.homOfLE (Local.part_mono (outerOld_le (c := c))))
      (Local.Sub.homOfLE (AtomClass.sub_mono (below_le_outerClass n c))) b := by
  let φ : Local.sigmaDiagram (fun _ : Parent n c (c + 1) ↦ (Local.part (outerRegion c)).toDiagram) ⟶
      chainsDiagram := Local.sigmaDesc fun p ↦ outerCell p
  let V := (stageClass (LowerSet.Iio (outerStage n c))).sub
  have hM : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (z : ((Local.sigmaDiagram
      fun _ : Parent n c (c + 1) ↦ (Local.part (outerRegion c)).toDiagram).obj d).obj l),
      (outerClass n c).sub.Mem ((φ.app d).app l z) := fun {d _} z ↦
    hasMem_outerClass z.1 (d := d) (u := z.2.1) z.2.2 hc
  have sq := Local.Sub.isPushout_attach φ (AtomClass.sub_mono (below_le_outerClass n c)) hM
    (fun {d _} z hz ↦ ?_) fun {d _} y y' hy hy' e ↦ ?_
  · let κ : Local.sigmaDiagram (fun _ : Parent n c (c + 1) ↦ (Local.part (outerOld c)).toDiagram) ⟶
        (Local.Sub.preimage φ V).toDiagram :=
      Local.sigmaDesc fun p ↦ Local.Sub.lift (Local.Sub.homOfLE
        (Local.part_mono (outerOld_le (c := c))) ≫ Local.sigmaι (X := fun _ : Parent n c (c + 1) ↦
          (Local.part (outerRegion c)).toDiagram) p) _ fun {d _} z ↦
        (hasMem_below_iff p (d := d) (u := z.1) (outerOld_le z.2) hc).2 z.2
    have : IsIso κ := Local.isIso_of_bijective κ fun d l ↦
      ⟨fun ⟨p, z⟩ ⟨q, w⟩ he ↦ by
        obtain ⟨rfl, hzw⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val he)
        exact congrArg (Sigma.mk p) (Subtype.ext
          (congrArg Subtype.val (eq_of_heq hzw) :)),
      fun ⟨⟨p, z⟩, hz⟩ ↦
        ⟨⟨p, z.1, (hasMem_below_iff p (d := d) (u := z.1) z.2 hc).1 hz⟩, rfl⟩⟩
    refine ⟨_, sq.of_iso (asIso κ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])⟩
    all_goals
      rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, asIso_inv, IsIso.eq_inv_comp]
      rfl
  · rcases (show Element d from z).eq_none_or_eq_some with h | ⟨x, h⟩
    · exact Or.inl fun y hy ↦ (Option.some_ne_none y (hy.symm.trans h)).elim
    · by_cases hV : (stageClass (LowerSet.Iio (outerStage n c))).Mem (atoms x.2)
      · exact Or.inl fun y hy ↦ Option.some.inj (h.symm.trans hy) ▸ hV
      · obtain ⟨p, u, hu, he⟩ := exists_outerCell_eq hn x (hz x h) hV
        exact Or.inr ⟨⟨p, u, hu⟩, he.trans h.symm⟩
  · obtain ⟨p, u, hu⟩ := y
    obtain ⟨q, v, hv⟩ := y'
    obtain ⟨rfl, rfl⟩ := eq_of_cutElement_eq p hu hc
      (fun h ↦ hy ((hasMem_below_iff p (d := d) (u := u) hu hc).2 h)) hv
      (fun h ↦ hy' ((hasMem_below_iff q (d := d) (u := v) hv hc).2 h)) e
    rfl

end CobordismProgram.Chains

end

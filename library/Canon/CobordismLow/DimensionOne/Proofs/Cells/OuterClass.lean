import Canon.CobordismLow.DimensionOne.Proofs.Cells.Inner
import Canon.CobordismLow.DimensionOne.Proofs.Cells.OuterParent
import Canon.CobordismLow.DimensionOne.Proofs.Cells.RangeClass
import Canon.CobordismLow.DimensionOne.Proofs.Lists.BaseShapes

/-!
# The families of an outer stage

In an outer stage the first turn of a parent is alone in the top slab.  Its face opposite to the
top level is a strand next to the child.  The outer cells, one for each parent, add the images of
parents, of children and of children next to a strand.

## Main definitions

* `CobordismLow.DimensionOne.Cells.outerCellMap`: the outer cells of a stage.
* `CobordismLow.DimensionOne.Cells.outerClass`: the earlier families and the images.

## Main results

* `CobordismLow.DimensionOne.Cells.isCellOf_outerCellMap`: the cells add the images.
* `CobordismLow.DimensionOne.Cells.mem_outerClass_of_size_le_one`,
  `mem_outerClass_of_shapes`, `shapes_of_mem_outerClass`: the families added.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Cells

open Lists

variable {α : Type} {k m n c : ℕ} {d : Index}

/-- The outer cells of a stage, a cell for each parent. -/
noncomputable def outerCellMap (n c : ℕ) :
    sigmaElements (fun _ : Parent n c (c + 1) ↦ outerElements c) ⟶ listsCat ⋙ Cat.objects where
  app _ := ↾fun x ↦ outerFamily x.1.outerTop x.1.outerBottom x.2.1
  naturality _ _ a := ConcreteCategory.hom_ext _ _ fun x ↦
    outerFamily_comp x.1.outerTop_face x.2.2 a

/-- The families below an outer stage and the images of its cells. -/
noncomputable def outerClass (n c : ℕ) : FamilyClass :=
  (stageBelow (mkStage n (c + 1) (c + 1))).union (rangeClass (outerCellMap n c))

/-- The earlier families lie in the class of an outer stage. -/
theorem stageBelow_le_outerClass (n c : ℕ) :
    stageBelow (mkStage n (c + 1) (c + 1)) ≤ outerClass n c :=
  fun _ _ _ h ↦ Or.inl h

namespace Parent

variable (p : Parent n c (c + 1))

/-- A component with the shape of a child has its word and the stage. -/
theorem spec_child {l : List (Crossing c α)} (h : shape l = word c p.child.1 p.child.2) :
    stage l = mkStage n (c + 1) (c + 1) ∧ startsUp l = false ∧ turns l = p.child.2 ∧
      core l = p.child := by
  obtain ⟨r, -, hr⟩ := p.child_of_lt (Nat.lt_succ_self c)
  obtain ⟨hcore, -, -, -, hst⟩ := childWord_spec p.2.1 p.2.2.1
  obtain ⟨-, hu, ht⟩ := word_spec hcore.1
  have hu' : startsUp l = false := by
    rw [← startsUp_shape, h]
    exact hu.trans (congrArg Prod.fst hr)
  have ht' : turns l = p.child.2 := by
    rw [← turns_shape, h]
    exact ht
  have hchild : (false, p.child.2) = p.child := Prod.ext (congrArg Prod.fst hr).symm rfl
  refine ⟨?_, hu', ht', ?_⟩
  · rw [stage, hu', ht', ← p.2.2.2, ← hst]
    exact congrArg (fun b ↦ wordStage b p.child.2) (congrArg Prod.fst hchild)
  · rw [core, hu', ht']
    exact (congrArg (fun b ↦ coreWord b p.child.2) (congrArg Prod.fst hchild)).trans
      hcore.coreWord_eq

end Parent

/-- A straight component is seen straight by new levels. -/
theorem exists_piece_straight {k' : ℕ} (θ : Fin (k' + 1) →o Fin (k + 1)) {up : Bool}
    {l : List (Crossing k α)} (h : shape l = word k up []) :
    ∃ x, pieces θ l = [x] ∧ shape x = word k' up [] :=
  List.map_eq_singleton_iff.1 (by rw [← pieces_shape, h, pieces_word_nil])

/-- An image at the apex which is not earlier has one component, the parent seen by the levels. -/
structure IsTopImage (p : Parent n c (c + 1)) (u : Index.mk 2 (c + 1) ⟶ d)
    (F : Family d.1 ((d.2.unop 0).len)) (β : Fin d.1) (x : List (Pt (d.2.unop 0).len)) : Prop where
  label : homLabels u 0 = some β
  mem : x ∈ F.lists β
  stage_eq : stage x = mkStage n (c + 1) (c + 1)
  startsUp_eq : startsUp x = true
  core_eq : core x = (true, p.1)
  turns_eq : turns x = p.1.map (slabMap (homLevels u))
  unique : ∀ i, ∀ y ∈ F.lists i, i = β ∧ y = x

/-- An image away from the apex which is not earlier has the child seen by the levels, next to
the strand when it has a label. -/
structure IsBottomImage (p : Parent n c (c + 1)) (u : Index.mk 2 (c + 1) ⟶ d)
    (θ : Fin ((d.2.unop 0).len + 1) →o Fin (c + 1))
    (F : Family d.1 ((d.2.unop 0).len)) (γ : Fin d.1) (x s : List (Pt (d.2.unop 0).len)) :
    Prop where
  levels : homLevels u = (Lists.faceMap (Fin.last (c + 1))).comp θ
  label : homLabels u 1 = some γ
  mem : x ∈ F.lists γ
  stage_eq : stage x = mkStage n (c + 1) (c + 1)
  startsUp_eq : startsUp x = false
  core_eq : core x = p.child
  turns_eq : turns x = p.child.2.map (slabMap θ)
  shape_strand : shape s = word (d.2.unop 0).len true []
  strand : ∀ β, homLabels u 0 = some β → s ∈ F.lists β
  cases : ∀ i, ∀ y ∈ F.lists i, (i = γ ∧ y = x) ∨ (homLabels u 0 = some i ∧ y = s)

/-- An image which is not earlier is of one of the two kinds. -/
theorem outer_cases (p : Parent n c (c + 1)) (u : Index.mk 2 (c + 1) ⟶ d)
    (h : ¬ (stageBelow (mkStage n (c + 1) (c + 1))).Mem
      (outerFamily p.outerTop p.outerBottom u)) :
    ((∃ x, homLevels u x = Fin.last (c + 1)) ∧
        ∃ β x, IsTopImage p u (outerFamily p.outerTop p.outerBottom u) β x) ∨
      ∃ θ γ x s, IsBottomImage p u θ (outerFamily p.outerTop p.outerBottom u) γ x s := by
  have hn := p.two_le
  by_cases hmeet : ∃ x, homLevels u x = Fin.last (c + 1)
  · refine Or.inl ⟨hmeet, ?_⟩
    rw [outerFamily_of_meets hmeet] at h ⊢
    obtain ⟨l, hl, hshape⟩ := p.exists_lists_outerTop
    obtain ⟨hls, -, hturns, hcore⟩ := p.spec_of_shape hshape
    have hlist := p.outerTop.isList 0 l (hl ▸ Finset.mem_singleton_self l)
    obtain ⟨β, x, hx, hlt⟩ := exists_not_lt_of_not_mem h
    obtain ⟨γ, hγ, l', hl', hxl⟩ := Family.mem_lists_pull.1 hx
    obtain rfl : γ = 0 := Subsingleton.elim _ _
    obtain rfl : l' = l := Finset.mem_singleton.1 (hl ▸ hl')
    have hxs : stage x = mkStage n (c + 1) (c + 1) :=
      (lt_or_eq_of_le (hls ▸ stage_pieces_le _ hlist hxl)).resolve_left hlt
    have hcorex : core x = (true, p.1) := by
      rcases stage_pieces _ hlist hxl with e | ⟨-, e | ⟨-, -, hcol⟩⟩
      · exact absurd (hls ▸ e) hlt
      · exact e.trans hcore
      · exfalso
        obtain ⟨r, hr, hxr, -, -⟩ := p.exists_cons
        obtain ⟨j, hj⟩ := hmeet
        rw [hturns, hr] at hcol
        rcases hcol with e | ⟨y, hy, hy', -⟩
        · have hle : slabMap (homLevels u) (c + 1) ≤ j := by
            by_contra hlt'
            have := (lt_slabMap_iff _ (c + 1) j).1 (not_le.1 hlt')
            rw [hj, Fin.val_last] at this
            omega
          have := j.isLt
          omega
        · have := (p.2.1.1.mem_bounds (s := y) (by simp [hr, hy])).2
          omega
    obtain ⟨hone, hup', ht⟩ := pieces_eq_singleton _ hlist hxl (by
      have h₁ : (core x).2.length = (turns x).length := List.length_map _
      rw [← h₁, hcorex, hturns])
    refine ⟨β, x, hγ, hx, hxs, ?_, hcorex, by rw [ht, hturns], fun i y hy ↦ ?_⟩
    · exact (congrArg Prod.fst hcorex :)
    · obtain ⟨γ', hγ', l'', hl'', hy⟩ := Family.mem_lists_pull.1 hy
      obtain rfl : γ' = 0 := Subsingleton.elim _ _
      obtain rfl : l'' = l' := Finset.mem_singleton.1 (hl ▸ hl'')
      rw [hone, List.mem_singleton] at hy
      exact ⟨Option.some.inj (hγ'.symm.trans hγ), hy⟩
  · obtain ⟨θ, hθ⟩ := exists_comp_faceMap (homLevels u) fun x hx ↦ hmeet ⟨x, hx⟩
    refine Or.inr ⟨θ, ?_⟩
    rw [outerFamily_of_eq hθ] at h ⊢
    obtain ⟨s, x₀, hs, hx₀, hshs, hshx⟩ := p.exists_lists_outerBottom
    obtain ⟨hls, -, hturns, hcore⟩ := p.spec_child hshx
    have hlist := p.outerBottom.isList 1 x₀ (hx₀ ▸ Finset.mem_singleton_self x₀)
    obtain ⟨s', hs', hshs'⟩ := exists_piece_straight θ hshs
    obtain ⟨γ, x, hx, hlt⟩ := exists_not_lt_of_not_mem h
    obtain ⟨j, hj, l', hl', hxl⟩ := Family.mem_lists_pull.1 hx
    fin_cases j
    · exfalso
      obtain rfl : l' = s := Finset.mem_singleton.1 (hs ▸ hl')
      rw [hs', List.mem_singleton] at hxl
      subst hxl
      refine hlt (lt_of_eq_of_lt (stage_eq_of_turns_eq_nil ?_) ?_)
      · rw [← turns_shape, hshs', (word_spec (t := []) trivial).2.2]
      · rw [mkStage_lt_iff]
        omega
    · obtain rfl : l' = x₀ := Finset.mem_singleton.1 (hx₀ ▸ hl')
      have hxs : stage x = mkStage n (c + 1) (c + 1) :=
        (lt_or_eq_of_le (hls ▸ stage_pieces_le _ hlist hxl)).resolve_left hlt
      have hcorex : core x = p.child := by
        rcases stage_pieces _ hlist hxl with e | ⟨-, e | ⟨e, -⟩⟩
        · exact absurd (hls ▸ e) hlt
        · exact e.trans hcore
        · exact absurd (hcore ▸ e) p.not_isParentWord_child
      obtain ⟨hone, hup', ht⟩ := pieces_eq_singleton _ hlist hxl (by
        have h₁ : (core x).2.length = (turns x).length := List.length_map _
        rw [← h₁, hcorex, hturns])
      refine ⟨γ, x, s', hθ, hj, hx, hxs, ?_, hcorex, by rw [ht, hturns], hshs',
        fun β hβ ↦ Family.mem_lists_pull.2 ⟨0, hβ, s, hs ▸ Finset.mem_singleton_self s,
          hs' ▸ List.mem_singleton_self s'⟩, fun i y hy ↦ ?_⟩
      · obtain ⟨r, -, hr⟩ := p.child_of_lt (Nat.lt_succ_self c)
        exact (congrArg Prod.fst hcorex).trans (congrArg Prod.fst hr)
      · obtain ⟨j', hj', l'', hl'', hy⟩ := Family.mem_lists_pull.1 hy
        fin_cases j'
        · obtain rfl : l'' = s := Finset.mem_singleton.1 (hs ▸ hl'')
          rw [hs', List.mem_singleton] at hy
          exact Or.inr ⟨hj', hy⟩
        · obtain rfl : l'' = l' := Finset.mem_singleton.1 (hx₀ ▸ hl'')
          rw [hone, List.mem_singleton] at hy
          exact Or.inl ⟨Option.some.inj (hj'.symm.trans hj), hy⟩

/-- An image which is not earlier has no two components of one shape and label. -/
theorem shapeInjective_outerFamily (p : Parent n c (c + 1)) (u : Index.mk 2 (c + 1) ⟶ d)
    (h : ¬ (stageBelow (mkStage n (c + 1) (c + 1))).Mem
      (outerFamily p.outerTop p.outerBottom u)) :
    (outerFamily p.outerTop p.outerBottom u).ShapeInjective := by
  intro i l hl l' hl' e
  rcases outer_cases p u h with ⟨-, β, x, hT⟩ | ⟨θ, γ, x, s, hB⟩
  · rw [(hT.unique i l hl).2, (hT.unique i l' hl').2]
  · have hne : shape x ≠ shape s := fun e' ↦ by
      have hu := congrArg startsUp e'
      rw [startsUp_shape, hB.startsUp_eq, hB.shape_strand, (word_spec (t := []) trivial).2.1] at hu
      exact Bool.false_ne_true hu
    rcases hB.cases i l hl with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      rcases hB.cases i l' hl' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rfl
    · exact absurd e hne
    · exact absurd e.symm hne
    · rfl

/-- The outer cells add the images to the earlier families. -/
theorem isCellOf_outerCellMap (n c : ℕ) :
    IsCellOf (outerCellMap n c) (stageBelow (mkStage n (c + 1) (c + 1))) (outerClass n c) := by
  refine isCellOf_union_rangeClass _ (fun {d} ⟨p, u, hu⟩ ⟨q, v, hv⟩ hx g ↦ ?_)
    fun {d} ⟨p, u, hu⟩ hx ↦ Family.subsingleton_hom (shapeInjective_outerFamily p u hx)
  have hn := p.two_le
  have hy : ¬ (stageBelow (mkStage n (c + 1) (c + 1))).Mem
      (outerFamily q.outerTop q.outerBottom v) :=
    fun h ↦ hx (((stageBelow _).mem_iff_of_hom g).2 h)
  have hzero : ∀ {y : List (Pt (d.2.unop 0).len)},
      shape y = word (d.2.unop 0).len true [] → stage y ≠ mkStage n (c + 1) (c + 1) := fun hy e ↦ by
    rw [stage_eq_of_turns_eq_nil (by rw [← turns_shape, hy, (word_spec (t := []) trivial).2.2]),
      mkStage_inj] at e
    omega
  have hg : ∀ {i : Fin d.1} {l : List (Pt (d.2.unop 0).len)},
      l ∈ (outerFamily p.outerTop p.outerBottom u).lists i →
        ∃ l' ∈ (outerFamily q.outerTop q.outerBottom v).lists i, shape l' = shape l :=
    fun {i l} hl ↦ (Family.hasShape_iff_of_hom g).1 ⟨l, hl, rfl⟩
  rcases outer_cases p u hx with ⟨⟨j, hj⟩, β, x, hT⟩ | ⟨θ, γ, x, s, hB⟩ <;>
    rcases outer_cases q v hy with ⟨⟨j', hj'⟩, β', y, hT'⟩ | ⟨θ', γ', y, t, hB'⟩
  · obtain ⟨l, hl, e⟩ := hg hT.mem
    obtain ⟨rfl, rfl⟩ := hT'.unique β l hl
    obtain rfl : p = q := Parent.eq_of_core (w := core x) (Or.inl hT.core_eq)
      (Or.inl ((core_eq_of_shape e.symm).trans hT'.core_eq))
    refine congrArg (Sigma.mk p) (Subtype.ext (index_hom_ext (funext fun i ↦ ?_) ?_))
    · have h₀ : homLabels u 0 = homLabels v 0 := hT.label.trans hT'.label.symm
      fin_cases i
      · exact h₀
      · exact (hu j hj).symm.trans (h₀.trans (hv j' hj'))
    · refine orderHom_ext_slabMap fun s h₁ h₂ ↦ List.map_inj_left.1 ?_ s (p.2.1.2 s h₁ h₂)
      rw [← hT.turns_eq, ← hT'.turns_eq, ← turns_shape x, ← e, turns_shape]
  · obtain ⟨l, hl, e⟩ := hg hT.mem
    rcases hB'.cases β l hl with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have hup := congrArg startsUp e
      rw [startsUp_shape, startsUp_shape, hB'.startsUp_eq, hT.startsUp_eq] at hup
      exact absurd hup Bool.false_ne_true
    · exact absurd ((stage_eq_of_shape e).trans hT.stage_eq) (hzero hB'.shape_strand)
  · obtain ⟨l, hl, e⟩ := hg hB.mem
    obtain ⟨-, rfl⟩ := hT'.unique γ l hl
    have hup := congrArg startsUp e
    rw [startsUp_shape, startsUp_shape, hB.startsUp_eq, hT'.startsUp_eq] at hup
    exact absurd hup.symm Bool.false_ne_true
  · obtain ⟨l, hl, e⟩ := hg hB.mem
    obtain ⟨rfl, rfl⟩ : γ = γ' ∧ l = y := (hB'.cases γ l hl).resolve_right fun h ↦
      hzero hB'.shape_strand (h.2 ▸ (stage_eq_of_shape e).trans hB.stage_eq)
    obtain rfl : p = q := Parent.eq_of_core (w := core x) (Or.inr hB.core_eq)
      (Or.inr ((core_eq_of_shape e.symm).trans hB'.core_eq))
    refine congrArg (Sigma.mk p) (Subtype.ext (index_hom_ext (funext fun i ↦ ?_) ?_))
    · fin_cases i
      · change homLabels u 0 = homLabels v 0
        cases hβ : homLabels u 0 with
        | none =>
          cases hβ' : homLabels v 0 with
          | none => rfl
          | some b =>
            exfalso
            obtain ⟨c', hc', e'⟩ := (Family.hasShape_iff_of_hom g).2 ⟨t, hB'.strand b hβ', rfl⟩
            rcases hB.cases b c' hc' with ⟨-, rfl⟩ | ⟨hb, -⟩
            · exact hzero hB'.shape_strand ((stage_eq_of_shape e').symm.trans hB.stage_eq)
            · exact Option.some_ne_none b (hb.symm.trans hβ)
        | some b =>
          obtain ⟨c', hc', e'⟩ := hg (hB.strand b hβ)
          rcases hB'.cases b c' hc' with ⟨-, rfl⟩ | ⟨hb, -⟩
          · exact absurd ((stage_eq_of_shape e').symm.trans hB'.stage_eq) (hzero hB.shape_strand)
          · exact hb.symm
      · exact hB.label.trans hB'.label.symm
    · have hcore := (childWord_spec p.2.1 p.2.2.1).1
      obtain rfl : θ = θ' := orderHom_ext_slabMap fun s h₁ h₂ ↦ by
        refine List.map_inj_left.1 ?_ s (hcore.2 s h₁ h₂)
        change p.child.2.map (slabMap θ) = p.child.2.map (slabMap θ')
        rw [← hB.turns_eq, ← hB'.turns_eq, ← turns_shape x, ← e, turns_shape]
      exact hB.levels.trans hB'.levels.symm

/-- The class of an outer stage lies in the families up to it. -/
theorem outerClass_le_stageUpTo (n c : ℕ) :
    outerClass n c ≤ stageUpTo (mkStage n (c + 1) (c + 1)) := by
  rintro m k F (h | ⟨⟨p, u, hu⟩, ⟨g⟩⟩)
  · exact stageBelow_le_stageUpTo _ F h
  refine (stageUpTo _).of_hom g (mem_outerFamily (fun i l hl ↦ ?_) fun i l hl ↦ ?_)
  · obtain ⟨l₀, hl₀, hshape⟩ := p.exists_lists_outerTop
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : l = l₀ := Finset.mem_singleton.1 (hl₀ ▸ hl)
    exact LowerSet.mem_Iic_iff.2 (p.spec_of_shape hshape).1.le
  · obtain ⟨s, x, hs, hx, hshs, hshx⟩ := p.exists_lists_outerBottom
    fin_cases i
    · obtain rfl : l = s := Finset.mem_singleton.1 (hs ▸ hl)
      refine LowerSet.mem_Iic_iff.2 ((stage_eq_of_turns_eq_nil ?_).trans_le (mkStage_zero_le _))
      rw [← turns_shape, hshs, (word_spec (t := []) trivial).2.2]
    · obtain rfl : l = x := Finset.mem_singleton.1 (hx ▸ hl)
      exact LowerSet.mem_Iic_iff.2 (p.spec_child hshx).1.le

/-- A family with the shapes of an image is in the class. -/
theorem mem_outerClass_of_hasShape (p : Parent n c (c + 1))
    {u : Index.mk 2 (c + 1) ⟶ Index.mk m k} (hu : IsOuterHom u) {F : Family m k}
    (hF : F.ShapeInjective)
    (h : ∀ i w, (outerFamily p.outerTop p.outerBottom u).HasShape i w ↔ F.HasShape i w) :
    (outerClass n c).Mem F := by
  by_cases hb : (stageBelow (mkStage n (c + 1) (c + 1))).Mem F
  · exact Or.inl hb
  refine Or.inr ⟨⟨p, u, hu⟩, Family.nonempty_hom_of_hasShape
    (shapeInjective_outerFamily p u fun hu' ↦ hb ?_) hF h⟩
  exact mem_stageClass_of_shapes (fun j c hc ↦ ⟨j, (h j _).2 ⟨c, hc, rfl⟩⟩) hu'

/-- The families of one component up to an outer stage are in its class. -/
theorem mem_outerClass_of_size_le_one (hn : 2 ≤ n) {F : Family m k} (h : F.size ≤ 1)
    (hF : (stageUpTo (mkStage n (c + 1) (c + 1))).Mem F) : (outerClass n c).Mem F := by
  by_cases hb : (stageBelow (mkStage n (c + 1) (c + 1))).Mem F
  · exact Or.inl hb
  obtain ⟨β, l, hl, hlt⟩ := exists_not_lt_of_not_mem hb
  have hls : stage l = mkStage n (c + 1) (c + 1) :=
    (lt_or_eq_of_le (LowerSet.mem_Iic_iff.1 (hF β l hl))).resolve_left hlt
  have hlist := F.isList β l hl
  have hinj : F.ShapeInjective := fun i x hx y hy _ ↦
    (Family.size_le_one_iff.1 h i x hx i y hy).2
  have hw : ∀ i w, F.HasShape i w ↔ i = β ∧ w = shape l := fun i w ↦ by
    refine ⟨fun ⟨x, hx, hxw⟩ ↦ ?_, fun ⟨hi, hw⟩ ↦ ⟨l, hi ▸ hl, hw.symm⟩⟩
    obtain ⟨rfl, rfl⟩ := Family.size_le_one_iff.1 h i x hx β l hl
    exact ⟨rfl, hxw.symm⟩
  obtain ⟨p, hp⟩ := Parent.exists_of_stage hn hlist hls
  have hcard : (core l).2.toFinset.card = (turns l).toFinset.card :=
    card_toFinset_map_rank (turns l)
  rcases hp with hp | hp
  · have key : ∀ K, (turns l).toFinset.card = K → ∃ θ : Fin (k + 1) →o Fin (K + 1),
        Function.Surjective θ ∧ pieces θ (word K (core l).1 (core l).2) = [shape l] := by
      rintro _ rfl
      exact ⟨_, usedMap_turns_surjective hlist, pieces_usedMap hlist⟩
    obtain ⟨θ, hθ, hpieces⟩ := key (c + 1) (by rw [← hcard, hp]; exact p.2.1.card_eq)
    let u : Index.mk 2 (c + 1) ⟶ Index.mk m k := indexHom (fun _ ↦ some β) θ
    have hlab : homLabels u = fun _ ↦ some β :=
      homLabels_indexHom (d := Index.mk m k) _ θ
    refine mem_outerClass_of_hasShape p (u := u) (fun _ _ ↦ by rw [hlab]) hinj fun i w ↦ ?_
    obtain ⟨l₀, hl₀, hshape⟩ := p.exists_lists_outerTop
    rw [outerFamily_of_meets (hθ (Fin.last (c + 1))), Family.hasShape_pull, hw, hlab]
    rw [hp] at hpieces
    simp only [Fin.exists_fin_one, hl₀, Finset.mem_singleton, exists_eq_left, hshape,
      Option.some.injEq, eq_comm (a := β)]
    rw [show pieces (homLevels u) p.list = [shape l] from hpieces, List.mem_singleton]
  · obtain ⟨θ, hpieces⟩ := exists_pieces_eq_shape hlist (K := c) (by
      rw [← hcard, hp]
      exact (childWord_spec p.2.1 p.2.2.1).1.card_eq)
    rw [hp] at hpieces
    let u : Index.mk 2 (c + 1) ⟶ Index.mk m k :=
      indexHom ![none, some β] ((Lists.faceMap (Fin.last (c + 1))).comp θ)
    have hlab : homLabels u = ![none, some β] := homLabels_indexHom (d := Index.mk m k) _ _
    refine mem_outerClass_of_hasShape p (u := u)
      (fun x hx ↦ absurd hx (Fin.succAbove_ne (Fin.last (c + 1)) (θ x))) hinj fun i w ↦ ?_
    obtain ⟨s, x, hs, hx, -, hshx⟩ := p.exists_lists_outerBottom
    rw [outerFamily_of_eq (θ := θ) rfl, Family.hasShape_pull, hw, hlab]
    simp [Fin.exists_fin_two, hx, hshx, hpieces, eq_comm (a := β)]

/-- Two components, a rising strand and one of the stage starting downwards, are in the class. -/
theorem mem_outerClass_of_shapes (hn : 2 ≤ n) {F : Family m k} (h : F.size = 2)
    (hs : ∃ i, ∃ l ∈ F.lists i, shape l = word k true [])
    (hx : ∃ j, ∃ l ∈ F.lists j, stage l = mkStage n (c + 1) (c + 1) ∧ startsUp l = false) :
    (outerClass n c).Mem F := by
  classical
  obtain ⟨i, s, hs, hshs⟩ := hs
  obtain ⟨j, x, hx, hxs, hxu⟩ := hx
  have hne : shape s ≠ shape x := fun e ↦ by
    have hu := congrArg startsUp e
    rw [hshs, startsUp_shape, hxu, (word_spec (t := []) trivial).2.1] at hu
    exact Bool.false_ne_true hu.symm
  have hall : ∀ q, ∀ y ∈ F.lists q, (q = i ∧ y = s) ∨ (q = j ∧ y = x) := fun q y hy ↦ by
    have hT : ({⟨i, s⟩, ⟨j, x⟩} : Finset (Σ _ : Fin m, List (Pt k))) =
        Finset.univ.sigma F.lists := by
      refine Finset.eq_of_subset_of_card_le (by simp [Finset.subset_iff, hs, hx]) ?_
      rw [Finset.card_sigma, Finset.card_pair fun e ↦ hne (congrArg (fun z ↦ shape z.2) e)]
      exact h.le
    have hy' : (⟨q, y⟩ : Σ _ : Fin m, List (Pt k)) ∈ Finset.univ.sigma F.lists :=
      Finset.mem_sigma.2 ⟨Finset.mem_univ q, hy⟩
    rw [← hT] at hy'
    simpa using hy'
  have hinj : F.ShapeInjective := fun q y hy z hz e ↦ by
    rcases hall q y hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hall q z hz with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rfl
    · exact absurd e hne
    · exact absurd e.symm hne
    · rfl
  have hw : ∀ q w, F.HasShape q w ↔ q = i ∧ w = shape s ∨ q = j ∧ w = shape x := fun q w ↦ by
    refine ⟨fun ⟨y, hy, hyw⟩ ↦ ?_, ?_⟩
    · rcases hall q y hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hyw]
    · rintro (⟨hq, hw⟩ | ⟨hq, hw⟩)
      exacts [⟨s, hq ▸ hs, hw.symm⟩, ⟨x, hq ▸ hx, hw.symm⟩]
  have hlist := F.isList j x hx
  obtain ⟨p, hp | hp⟩ := Parent.exists_of_stage hn hlist hxs
  · exact absurd (hxu.symm.trans (congrArg Prod.fst hp)) Bool.false_ne_true
  have hcard : (core x).2.toFinset.card = (turns x).toFinset.card :=
    card_toFinset_map_rank (turns x)
  obtain ⟨θ, hpieces⟩ := exists_pieces_eq_shape hlist (K := c) (by
    rw [← hcard, hp]
    exact (childWord_spec p.2.1 p.2.2.1).1.card_eq)
  rw [hp] at hpieces
  let u : Index.mk 2 (c + 1) ⟶ Index.mk m k :=
    indexHom ![some i, some j] ((Lists.faceMap (Fin.last (c + 1))).comp θ)
  have hlab : homLabels u = ![some i, some j] := homLabels_indexHom (d := Index.mk m k) _ _
  refine mem_outerClass_of_hasShape p (u := u)
    (fun y hy ↦ absurd hy (Fin.succAbove_ne (Fin.last (c + 1)) (θ y))) hinj fun q w ↦ ?_
  obtain ⟨s', x', hs', hx', hshs', hshx'⟩ := p.exists_lists_outerBottom
  rw [outerFamily_of_eq (θ := θ) rfl, Family.hasShape_pull, hw, hlab]
  simp [Fin.exists_fin_two, hs', hx', hshs', hshx', hpieces, pieces_word_nil, hshs,
    eq_comm (a := i), eq_comm (a := j)]

/-- Several components in the class and not earlier are a rising strand and one component of the
stage starting downwards. -/
theorem shapes_of_mem_outerClass {F : Family m k} (hF : (outerClass n c).Mem F)
    (hb : ¬ (stageBelow (mkStage n (c + 1) (c + 1))).Mem F) (h : 2 ≤ F.size) :
    F.size = 2 ∧ (∃ i, ∃ l ∈ F.lists i, shape l = word k true []) ∧
      ∃ j, ∃ l ∈ F.lists j, stage l = mkStage n (c + 1) (c + 1) ∧ startsUp l = false := by
  classical
  obtain ⟨⟨p, u, hu⟩, ⟨g⟩⟩ := hF.resolve_left hb
  rw [← Family.size_eq_of_hom g] at h ⊢
  change 2 ≤ (outerFamily p.outerTop p.outerBottom u).size at h
  change (outerFamily p.outerTop p.outerBottom u).size = 2 ∧ _
  have hne : ¬ (stageBelow (mkStage n (c + 1) (c + 1))).Mem
      (outerFamily p.outerTop p.outerBottom u) := fun h' ↦ hb ((stageBelow _).of_hom g h')
  rcases outer_cases p u hne with ⟨-, β, x, hT⟩ | ⟨θ, γ, x, s, hB⟩
  · have : Family.size (outerFamily p.outerTop p.outerBottom u) ≤ 1 :=
      Family.size_le_one_of_forall hT.unique
    exact absurd h (by omega)
  · obtain ⟨β, hβ⟩ : ∃ β, homLabels u 0 = some β := by
      by_contra hnone
      have : Family.size (outerFamily p.outerTop p.outerBottom u) ≤ 1 :=
        Family.size_le_one_of_forall fun i y hy ↦
          (hB.cases i y hy).resolve_right fun e ↦ hnone ⟨i, e.1⟩
      omega
    refine ⟨le_antisymm ?_ h, ?_, ?_⟩
    · rw [Family.size, ← Finset.card_sigma]
      refine (Finset.card_le_card (t := {⟨γ, x⟩, ⟨β, s⟩}) fun ⟨i, y⟩ hy ↦ ?_).trans
        Finset.card_le_two
      rcases hB.cases i y (Finset.mem_sigma.1 hy).2 with ⟨rfl, rfl⟩ | ⟨e, rfl⟩
      · simp
      · obtain rfl := Option.some.inj (e.symm.trans hβ)
        simp
    · obtain ⟨l, hl, e⟩ := (Family.hasShape_iff_of_hom g).1 ⟨s, hB.strand β hβ, rfl⟩
      exact ⟨β, l, hl, e.trans hB.shape_strand⟩
    · obtain ⟨l, hl, e⟩ := (Family.hasShape_iff_of_hom g).1 ⟨x, hB.mem, rfl⟩
      refine ⟨γ, l, hl, (stage_eq_of_shape e).trans hB.stage_eq, ?_⟩
      rw [← startsUp_shape, e, startsUp_shape, hB.startsUp_eq]

end CobordismLow.DimensionOne.Cells

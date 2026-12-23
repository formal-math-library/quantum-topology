import Canon.CobordismProgram.Submanifolds.Proofs.Space

/-!
# Simplices with empty levels of a height

Fix a linear height `u` on the ambient space.  A member is empty at a level `a` when it has no
point of height `a`; then its part above `a` is again closed.  For a class of families closed
under taking these parts there are three simplicial spaces with marks in degree `p` a chain
`a₀ ≤ ⋯ ≤ aₚ` of levels: the families empty at every level of the chain, those which are also
empty below `a₀`, where an operator deletes what lies below the new first level, and the former
in a smaller class.

## Main definitions

* `CobordismProgram.Delooping.cutAbove`: the part of a member above a level.
* `CobordismProgram.Delooping.levels`: the families with chains of empty levels.
* `CobordismProgram.Delooping.upperLevels`: those with nothing below the first level.
* `CobordismProgram.Delooping.toUpperLevels`: deleting what lies below the first level.

## Main results

* `CobordismProgram.Submanifolds.IsFamily.cutAbove`: the parts above an empty level form a family.
-/

open CategoryTheory Simplicial Opposite Set Filter
open Canon (TopologicalSimplex)
open CobordismProgram.Submanifolds
open scoped Topology

noncomputable section

namespace CobordismProgram.Delooping

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : FieldKind E}

/-- The member has no point at height `a`. -/
def EmptyAt (u : E →L[ℝ] ℝ) (a : ℝ) (μ : Member D) : Prop := ∀ e ∈ carrier μ, u e ≠ a

/-- The member has no point at height at most `a`. -/
def EmptyUpTo (u : E →L[ℝ] ℝ) (a : ℝ) (μ : Member D) : Prop := ∀ e ∈ carrier μ, a < u e

/-- The part of a member above height `a`. -/
def cutAbove (u : E →L[ℝ] ℝ) (a : ℝ) : Member D → Member D :=
  Submanifolds.restrict {e | a < u e}

variable {u : E →L[ℝ] ℝ} {a b : ℝ} {μ : Member D}

/-- The points of a member cut above a level. -/
theorem carrier_cutAbove : carrier (cutAbove u a μ) = carrier μ ∩ {e | a < u e} :=
  carrier_restrict _ _

/-- A member cut above a level is empty up to it. -/
theorem emptyUpTo_cutAbove : EmptyUpTo u a (cutAbove u a μ) := fun e he => by
  rw [carrier_cutAbove] at he
  exact he.2

/-- Cutting above keeps emptiness at a level. -/
theorem EmptyAt.cutAbove (h : EmptyAt u a μ) : EmptyAt u a (cutAbove u b μ) := fun e he => by
  rw [carrier_cutAbove] at he
  exact h e he.1

/-- Cutting above twice is cutting above the higher level. -/
theorem cutAbove_cutAbove (h : b ≤ a) : cutAbove u a (cutAbove u b μ) = cutAbove u a μ := by
  simp only [Delooping.cutAbove]
  rw [restrict_restrict,
    show {e | a < u e} ∩ {e | b < u e} = {e | a < u e} from
      inter_eq_left.2 fun e (he : a < u e) => h.trans_lt he]

/-- A member empty up to a level is its own cut above it. -/
theorem cutAbove_of_emptyUpTo (h : EmptyUpTo u a μ) : cutAbove u a μ = μ := by
  funext e
  by_cases he : a < u e
  · exact restrict_of_mem μ he
  · rw [cutAbove, restrict_of_notMem μ he, eq_none_of_notMem fun hμ => he (h e hμ)]

end CobordismProgram.Delooping

namespace CobordismProgram.Submanifolds.IsFamily

open Delooping

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ} {P : Type*} [TopologicalSpace P] {v : P → Member D}
  {u : E →L[ℝ] ℝ} {a : ℝ}

/-- The parts above a level at which a family is empty form a family. -/
theorem cutAbove (hv : IsFamily D d univ v) (ha : ∀ s, EmptyAt u a (v s)) :
    IsFamily D d univ fun s => Delooping.cutAbove u a (v s) := by
  refine .of_local (fun _ => subset_univ _) fun e _ s => ?_
  rcases lt_trichotomy (u e) a with h | h | h
  · exact ⟨{q | u q.1 < a}, fun _ => emptyMember D, univ,
      isOpen_lt (u.continuous.comp continuous_fst) continuous_const, h, .empty, trivial,
      fun q hq => restrict_of_notMem _ (show ¬a < u q.1 from hq.le.not_gt)⟩
  · refine ⟨(closure (familyGraph v))ᶜ, fun _ => emptyMember D, univ,
      isClosed_closure.isOpen_compl, fun hcl => ha s e (hv.isClosed _ hcl trivial) h, .empty,
      trivial, fun q hq => ?_⟩
    have hq' : q.1 ∉ carrier (v q.2) := fun hc => hq (subset_closure hc)
    exact eq_none_of_notMem fun hc => hq' (carrier_cutAbove.le hc).1
  · exact ⟨{q | a < u q.1}, v, univ, isOpen_lt continuous_const (u.continuous.comp continuous_fst),
      h, hv, trivial, fun q hq => restrict_of_mem _ hq⟩

end CobordismProgram.Submanifolds.IsFamily

namespace CobordismProgram.Delooping

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : FieldKind E}
  (G : FamilyClass (Member D)) (u : E →L[ℝ] ℝ)

/-- The class is closed under taking the part above an empty level. -/
def IsCuttable : Prop :=
  ∀ {P : Type} [TopologicalSpace P] (v : P → Member D) (a : ℝ), G.IsMember v →
    (∀ s, EmptyAt u a (v s)) → G.IsMember fun s => cutAbove u a (v s)

variable (C : ℝ → Member D → Prop)

/-- The families of the class with members satisfying a condition at each level of a chain. -/
def levelClass {p : ℕ} (a : Fin (p + 1) →o ℝ) : FamilyClass (Member D) :=
  G.sub fun μ => ∀ i, C (a i) μ

/-- The families of the class empty at each level of a chain and below its first one. -/
def upperClass {p : ℕ} (a : Fin (p + 1) →o ℝ) : FamilyClass (Member D) :=
  G.sub fun μ => EmptyUpTo u (a 0) μ ∧ ∀ i, EmptyAt u (a i) μ

variable {ι : Type} {M : Type}

/-- The disjoint union of the spaces of some classes of families. -/
def sigmaSpace (F : ι → FamilyClass M) : SSet.{0} where
  obj L := Σ i, (F i).space.obj L
  map α := ↾fun x => ⟨x.1, (F x.1).space.map α x.2⟩
  map_id L := ConcreteCategory.hom_ext _ _ fun ⟨i, v⟩ =>
    congrArg (Sigma.mk i) (ConcreteCategory.congr_hom ((F i).space.map_id L) v)
  map_comp α β := ConcreteCategory.hom_ext _ _ fun ⟨i, v⟩ =>
    congrArg (Sigma.mk i) (ConcreteCategory.congr_hom ((F i).space.map_comp α β) v)

/-- Two simplices of such a union are equal when their indices and their families are. -/
theorem sigmaSpace_ext {F : ι → FamilyClass M} {L : SimplexCategoryᵒᵖ}
    {x y : Σ i, (F i).space.obj L} (h : x.1 = y.1) (h' : x.2.1 = y.2.1) :
    (x : (sigmaSpace F).obj L) = y := by
  obtain ⟨i, v, hv⟩ := x
  obtain ⟨j, w, hw⟩ := y
  obtain rfl : i = j := h
  obtain rfl : v = w := h'
  rfl

/-- The simplicial space of families with chains of levels at which a condition holds: operators
select levels. -/
def levels : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj p := sigmaSpace (levelClass G C (p := p.unop.len))
  map f :=
    { app := fun _ => ↾fun x : Σ _, _ => (⟨x.1.comp f.unop.toOrderHom, x.2.1, x.2.2.1, fun s _ =>
      x.2.2.2 s _⟩ : Σ _, _)
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {G} in
/-- A smaller class gives families with levels among those of a larger one. -/
def levelsIncl {G' : FamilyClass (Member D)}
    (h : ∀ {P : Type} [TopologicalSpace P] (v : P → Member D), G.IsMember v → G'.IsMember v) :
    levels G C ⟶ levels G' C where
  app _ :=
    { app := fun _ => ↾fun x : Σ _, _ => (⟨x.1, x.2.1, h _ x.2.2.1, x.2.2.2⟩ : Σ _, _)
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

variable {G u} (hG : IsCuttable G u)

include hG in
/-- The simplicial space of families with chains of empty levels and nothing below: operators
select levels and delete what lies below the new first one. -/
def upperLevels : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj p := sigmaSpace (upperClass G u (p := p.unop.len))
  map f :=
    { app := fun _ => ↾fun x : Σ _, _ => (⟨x.1.comp f.unop.toOrderHom,
        fun s => cutAbove u (x.1 (f.unop.toOrderHom 0)) (x.2.1 s),
        hG _ _ x.2.2.1 (fun s => (x.2.2.2 s).2 _),
        fun _ => ⟨emptyUpTo_cutAbove, fun i => ((x.2.2.2 _).2 _).cutAbove⟩⟩ : Σ _, _)
      naturality := fun _ _ _ => rfl }
  map_id p := by
    refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact sigmaSpace_ext rfl (funext fun s => cutAbove_of_emptyUpTo (x.2.2.2 s).1)
  map_comp f g := by
    refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine sigmaSpace_ext rfl (funext fun s => ?_)
    exact (cutAbove_cutAbove (x.1.monotone (f.unop.toOrderHom.monotone (Fin.zero_le _)))).symm

/-- Deleting what lies below the first level. -/
def toUpperLevels : levels G (EmptyAt u) ⟶ upperLevels hG where
  app p :=
    { app := fun _ => ↾fun x : Σ _, _ => (⟨x.1, fun s => cutAbove u (x.1 0) (x.2.1 s),
        hG _ _ x.2.2.1 (fun s => x.2.2.2 s 0),
        fun _ => ⟨emptyUpTo_cutAbove, fun i => (x.2.2.2 _ i).cutAbove⟩⟩ : Σ _, _)
      naturality := fun _ _ _ => rfl }
  naturality p q f := by
    refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine sigmaSpace_ext rfl (funext fun s => ?_)
    exact (cutAbove_cutAbove (x.1.monotone (Fin.zero_le _))).symm

end CobordismProgram.Delooping

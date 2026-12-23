import Canon.Lemmas.ComplementaryLemmas.OmegaCat.Hom

/-!
# The suspension of a strict ω-category

The suspension `S(A)` has two objects, with `A` the morphisms from the first to the second. Strict
ω-functors `S(A) ⟶ X` that send the objects to `x` and `y` are the same as strict ω-functors
`A ⟶ Mor(x, y)`.

## Main definitions

* `ComplementaryLemmas.OmegaCat.susp`: the suspension.
* `ComplementaryLemmas.OmegaCat.suspDesc`, `ComplementaryLemmas.OmegaCat.suspLift`: the two directions of the
  correspondence, inverse to each other.
-/

universe u

open CategoryTheory

namespace ComplementaryLemmas.OmegaCat

/-- The cells of the suspension of a strict ω-category `A`: two poles and the cells of `A`. -/
abbrev SuspCell (A : Type u) : Type u := Bool ⊕ A

/-- The poles, the only objects of the suspension. -/
@[match_pattern]
abbrev SuspCell.pole {A : Type u} (i : Bool) : SuspCell A := Sum.inl i

/-- A cell of `A`, a morphism from the first pole to the second. -/
@[match_pattern]
abbrev SuspCell.cell {A : Type u} (a : A) : SuspCell A := Sum.inr a

variable {A : Type u} (S : OmegaStructure A)

/-- A pole is not a cell of `A`. -/
theorem SuspCell.pole_ne_cell (i : Bool) (a : A) : SuspCell.pole i ≠ .cell a := nofun

/-- Sources in the suspension. -/
def suspSrc : ℕ → SuspCell A → SuspCell A
  | _, .pole i => .pole i
  | 0, .cell _ => .pole false
  | j + 1, .cell a => .cell (S.src j a)

/-- Targets in the suspension. -/
def suspTgt : ℕ → SuspCell A → SuspCell A
  | _, .pole i => .pole i
  | 0, .cell _ => .pole true
  | j + 1, .cell a => .cell (S.tgt j a)

/-- Composites in the suspension: a cell of `A` is composed with a pole as with an identity. -/
def suspComp : ℕ → SuspCell A → SuspCell A → SuspCell A
  | 0, .pole _, b => b
  | 0, .cell a, _ => .cell a
  | _ + 1, .pole i, _ => .pole i
  | j + 1, .cell a, .cell b => .cell (S.comp j a b)
  | _ + 1, .cell a, .pole _ => .cell a

/-- The laws of a strict ω-category for the suspension. -/
theorem omegaLaws_susp : OmegaLaws (suspSrc S) (suspTgt S) (suspComp S) :=
  (OmegaStructure.of
    (src := suspSrc S)
    (tgt := suspTgt S)
    (comp := suspComp S)
    (exists_dim := by
      rintro (i | a)
      · exact ⟨0, rfl⟩
      · obtain ⟨j, hj⟩ := S.exists_dim a
        exact ⟨j + 1, congrArg SuspCell.cell hj⟩)
    (bdry_low := fun i j a h => by
      obtain _ | j := j
      · exact absurd h (Nat.not_lt_zero i)
      obtain i' | a := a
      · cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩
      obtain _ | i := i
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := S.bdry_low i j a (Nat.lt_of_succ_lt_succ h)
        exact ⟨congrArg SuspCell.cell h₁, congrArg SuspCell.cell h₂, congrArg SuspCell.cell h₃,
          congrArg SuspCell.cell h₄⟩)
    (bdry_high := fun i j a h => by
      obtain i' | a := a
      · cases i <;> cases j <;> exact ⟨rfl, rfl, rfl, rfl⟩
      obtain _ | i := i
      · cases j <;> exact ⟨rfl, rfl, rfl, rfl⟩
      obtain _ | j := j
      · exact absurd h (Nat.not_succ_le_zero i)
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := S.bdry_high i j a (Nat.le_of_succ_le_succ h)
        exact ⟨congrArg SuspCell.cell h₁, congrArg SuspCell.cell h₂, congrArg SuspCell.cell h₃,
          congrArg SuspCell.cell h₄⟩)
    (bdry_comp := fun j a b h => by
      obtain _ | j := j <;> obtain i | a := a <;> obtain i' | b := b <;>
        simp only [suspTgt, suspSrc, suspComp, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
          at h ⊢ <;> try simp only [h, and_self]
      exact S.bdry_comp j a b h)
    (bdry_comp_high := fun i j a b hij h => by
      obtain _ | i := i
      · exact absurd hij (Nat.not_lt_zero j)
      obtain _ | j := j <;> obtain i | a := a <;> obtain i' | b := b <;>
        simp only [suspTgt, suspSrc, suspComp, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          and_self] at h ⊢
      exact S.bdry_comp_high _ j a b (Nat.lt_of_succ_lt_succ hij) h)
    (id_comp := fun j a => by
      obtain i | a := a
      · cases j <;> rfl
      obtain _ | j := j
      · rfl
      · exact congrArg SuspCell.cell (S.id_comp j a))
    (comp_id := fun j a => by
      obtain i | a := a
      · cases j <;> rfl
      obtain _ | j := j
      · rfl
      · exact congrArg SuspCell.cell (S.comp_id j a))
    (assoc := fun j a b c h h' => by
      obtain _ | j := j <;> obtain i | a := a <;> obtain i' | b := b <;> obtain i'' | c := c <;>
        simp only [suspTgt, suspSrc, suspComp, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
          at h h' ⊢
      exact S.assoc j a b c h h')
    (interchange := fun i j a b c d hij h h' h'' => by
      obtain _ | j := j
      · exact absurd hij (Nat.not_lt_zero i)
      obtain _ | i := i <;> obtain i' | a := a <;> obtain i' | b := b <;> obtain i' | c := c <;>
        obtain i' | d := d <;>
        simp only [suspTgt, suspSrc, suspComp, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
          at h h' h'' ⊢
      exact S.interchange i j a b c d (Nat.lt_of_succ_lt_succ hij) h h' h'')).2

/-- The structure of the suspension of a strict ω-category. -/
def suspStructure : OmegaStructure (SuspCell A) :=
  ⟨(suspSrc S, suspTgt S, suspComp S), omegaLaws_susp S⟩

/-- The suspension `S(A)` of a strict ω-category: two objects, with `A` the morphisms from the first
to the second and no other morphisms but the identities. -/
def susp (A : OmegaCat.{u}) : OmegaCat.{u} := ⟨SuspCell A.carrier, suspStructure A.str⟩

/-- The poles of the suspension, its two objects. -/
def pole (A : OmegaCat.{u}) (i : Bool) : (susp A).Obj := ⟨.pole i, rfl⟩

variable {A B X Y : OmegaCat.{u}} {x y : X.Obj}

/-- The strict ω-functor `S(A) ⟶ X` of a strict ω-functor `A ⟶ Mor(x, y)`. -/
noncomputable def suspDesc (h : A ⟶ mor x y) : susp A ⟶ X :=
  Hom.of
    (toFun := fun
      | .pole i => (cond i y x).1
      | .cell a => (h.toFun a).1)
    (map_src := fun j a => by
      obtain i | a := a
      · exact (src_obj (cond i y x) j).symm
      obtain _ | j := j
      · exact (h.toFun a).2.1.symm
      · exact congrArg Subtype.val (h.map_src j a))
    (map_tgt := fun j a => by
      obtain i | a := a
      · exact (tgt_obj (cond i y x) j).symm
      obtain _ | j := j
      · exact (h.toFun a).2.2.symm
      · exact congrArg Subtype.val (h.map_tgt j a))
    (map_comp := fun j a b hab => by
      obtain _ | j := j
      · obtain i | a := a <;> obtain i' | b := b
        · obtain rfl : i = i' := Sum.inl.inj hab
          exact (comp_obj (cond i y x) 0).symm
        · obtain rfl : i = false := Sum.inl.inj hab
          have e := X.str.id_comp 0 (h.toFun b).1
          rw [(h.toFun b).2.1] at e
          exact e.symm
        · obtain rfl : true = i' := Sum.inl.inj hab
          have e := X.str.comp_id 0 (h.toFun a).1
          rw [(h.toFun a).2.2] at e
          exact e.symm
        · exact absurd (Sum.inl.inj hab) Bool.true_eq_false.mp
      · obtain i | a := a <;> obtain i' | b := b
        · obtain rfl : i = i' := Sum.inl.inj hab
          exact (comp_obj (cond i y x) (j + 1)).symm
        · exact absurd hab (SuspCell.pole_ne_cell i (A.str.src j b))
        · exact absurd hab (SuspCell.pole_ne_cell i' (A.str.tgt j a)).symm
        · have hab' : A.str.tgt j a = A.str.src j b := Sum.inr.inj hab
          exact (congrArg Subtype.val (h.map_comp j a b hab')).trans (morComp_val_of_eq
            (congrArg Subtype.val ((h.map_tgt j a).symm.trans
              ((congrArg h.toFun hab').trans (h.map_src j b))))))

/-- The functor of `suspDesc` on the poles. -/
theorem suspDesc_pole (h : A ⟶ mor x y) (i : Bool) :
    (suspDesc h).toFun (.pole i) = (cond i y x).1 := rfl

/-- The functor of `suspDesc` on the cells of `A`. -/
theorem suspDesc_cell (h : A ⟶ mor x y) (a : A.carrier) :
    (suspDesc h).toFun (.cell a) = (h.toFun a).1 := rfl

/-- The strict ω-functor `A ⟶ Mor(x, y)` of a strict ω-functor `S(A) ⟶ X` that sends the poles to
`x` and `y`. -/
noncomputable def suspLift (g : susp A ⟶ X) (hx : mapObj g (pole A false) = x)
    (hy : mapObj g (pole A true) = y) : A ⟶ mor x y :=
  Hom.of
    (toFun := fun a => ⟨g.toFun (.cell a),
      (g.map_src 0 (.cell a)).symm.trans (congrArg Subtype.val hx),
      (g.map_tgt 0 (.cell a)).symm.trans (congrArg Subtype.val hy)⟩)
    (map_src := fun j a => Subtype.ext (g.map_src (j + 1) (.cell a)))
    (map_tgt := fun j a => Subtype.ext (g.map_tgt (j + 1) (.cell a)))
    (map_comp := fun j a b h => by
      have h' : (suspStructure A.str).tgt (j + 1) (.cell a) =
        (suspStructure A.str).src (j + 1) (.cell b) := congrArg SuspCell.cell h
      refine Subtype.ext (Eq.trans ?_ (morComp_val_of_eq ?_).symm)
      · exact g.map_comp (j + 1) (.cell a) (.cell b) h'
      · exact (g.map_tgt (j + 1) (.cell a)).symm.trans
          ((congrArg g.toFun h').trans (g.map_src (j + 1) (.cell b))))

/-- The functor of `suspLift` on cells. -/
theorem suspLift_toFun (g : susp A ⟶ X) (hx : mapObj g (pole A false) = x)
    (hy : mapObj g (pole A true) = y) (a : A.carrier) :
    ((suspLift g hx hy).toFun a).1 = g.toFun (.cell a) := rfl

/-- Equal functors from a suspension give equal functors to the morphisms. -/
theorem suspLift_congr {g g' : susp A ⟶ X} (e : g = g') (hx : mapObj g (pole A false) = x)
    (hy : mapObj g (pole A true) = y) (hx' : mapObj g' (pole A false) = x)
    (hy' : mapObj g' (pole A true) = y) : suspLift g hx hy = suspLift g' hx' hy' := by
  subst e
  rfl

/-- From `A ⟶ Mor(x, y)` to `S(A) ⟶ X` and back. -/
theorem suspLift_suspDesc (h : A ⟶ mor x y) : suspLift (suspDesc h) rfl rfl = h :=
  hom_ext fun _ => rfl

/-- From `S(A) ⟶ X` to `A ⟶ Mor(x, y)` and back. -/
theorem suspDesc_suspLift (g : susp A ⟶ X) (hx : mapObj g (pole A false) = x)
    (hy : mapObj g (pole A true) = y) : suspDesc (suspLift g hx hy) = g := by
  refine hom_ext fun a => ?_
  obtain (_ | _) | a := a
  · exact (congrArg Subtype.val hx).symm
  · exact (congrArg Subtype.val hy).symm
  · rfl

end ComplementaryLemmas.OmegaCat

import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.Data.Set.Lattice

/-!
# Categories with at most one map between objects, as modules over the truth values

Truth values form a monoidal category under conjunction. A category whose homs have at most one
element and which has suprema is a cocomplete module over it: `p · a` is `a` if `p` holds and the
initial object if not. These are the simplest module categories, and the functors to truth values
which respect suprema are their functionals.

## Main definitions

* `ComplementaryLemmas.Thin.action`: the action of truth values by copowers.
* `ComplementaryLemmas.Thin.HasSups`: every family has a supremum.
-/

universe v u

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

namespace ComplementaryLemmas.Thin

/-- The tensor product of truth values is the conjunction. -/
abbrev conjunction : MonoidalCategory Prop where
  tensorObj p q := p ∧ q
  whiskerLeft _ _ _ f := homOfLE fun h ↦ ⟨h.1, leOfHom f h.2⟩
  whiskerRight f _ := homOfLE fun h ↦ ⟨leOfHom f h.1, h.2⟩
  tensorUnit := True
  associator _ _ _ := eqToIso (propext and_assoc)
  leftUnitor _ := eqToIso (true_and _)
  rightUnitor _ := eqToIso (and_true _)

attribute [local instance] conjunction

/-- A functor to truth values is linear if it respects the copowers. -/
theorem nonempty_leftLinear {C : Type u} [Category.{v} C] [MonoidalLeftAction Prop C] (F : C ⥤ Prop)
    (h : ∀ (p : Prop) (a : C), F.obj (p ⊙ₗ a) ↔ p ∧ F.obj a) : Nonempty (F.LeftLinear Prop) :=
  ⟨{ μₗ := fun p a ↦ homOfLE (h p a).2
     μₗ_naturality_left := fun _ _ ↦ Subsingleton.elim _ _
     μₗ_naturality_right := fun _ _ _ _ ↦ Subsingleton.elim _ _
     μₗ_associativity := fun _ _ _ ↦ Subsingleton.elim _ _
     μₗ_unitality := fun _ ↦ Subsingleton.elim _ _
     δₗ := fun p a ↦ homOfLE (h p a).1
     δₗ_naturality_left := fun _ _ ↦ Subsingleton.elim _ _
     δₗ_naturality_right := fun _ _ _ _ ↦ Subsingleton.elim _ _
     δₗ_associativity := fun _ _ _ ↦ Subsingleton.elim _ _
     δₗ_unitality_inv := fun _ ↦ Subsingleton.elim _ _
     μₗ_comp_δₗ := fun _ _ ↦ Subsingleton.elim _ _
     δₗ_comp_μₗ := fun _ _ ↦ Subsingleton.elim _ _ }⟩

/-- A functor to truth values respects copowers if it respects suprema. -/
theorem action_iff {C : Type u} [Category.{v} C] [MonoidalLeftAction Prop C]
    (hpow : ∀ (p : Prop) (a b : C), Nonempty (p ⊙ₗ a ⟶ b) ↔ (p → Nonempty (a ⟶ b)))
    (F : C ⥤ Prop) (hF : ∀ ⦃ι : Type v⦄ (a : ι → C), ∃ s,
      (∀ i, Nonempty (a i ⟶ s)) ∧ (F.obj s → ∃ i, F.obj (a i))) (p : Prop) (a : C) :
    F.obj (p ⊙ₗ a) ↔ p ∧ F.obj a := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ ((hpow p a _).1 ⟨𝟙 _⟩ hc.1).elim fun f ↦ leOfHom (F.map f) hc.2⟩
  obtain ⟨s, hs, h⟩ := hF (fun _ : ULift (PLift p) ↦ a)
  obtain ⟨f⟩ := (hpow p a s).2 fun hp ↦ hs ⟨⟨hp⟩⟩
  obtain ⟨i, hi⟩ := h (leOfHom (F.map f) hc)
  exact ⟨i.down.down, hi⟩

variable {C : Type u} [Category.{v} C] [Quiver.IsThin C]

/-- The action of truth values on a category whose homs have at most one element, by copowers. -/
abbrev action (pow : Prop → C → C)
    (h : ∀ p a b, Nonempty (pow p a ⟶ b) ↔ (p → Nonempty (a ⟶ b))) : MonoidalLeftAction Prop C :=
  have h₁ : ∀ p a, p → Nonempty (a ⟶ pow p a) := fun p a hp ↦ (h p a _).1 ⟨𝟙 _⟩ hp
  { actionObj := pow
    actionHomLeft := fun f _ ↦ ((h _ _ _).2 fun hp ↦ h₁ _ _ (leOfHom f hp)).some
    actionHomRight := fun _ _ _ f ↦ ((h _ _ _).2 fun hp ↦ (h₁ _ _ hp).map (f ≫ ·)).some
    actionHom := fun f g ↦ ((h _ _ _).2 fun hp ↦ (h₁ _ _ (leOfHom f hp)).map (g ≫ ·)).some
    actionAssocIso := fun p q a ↦
      ⟨((h _ _ _).2 fun hp ↦ (h₁ q a hp.2).elim fun f ↦ (h₁ p _ hp.1).map (f ≫ ·)).some,
        ((h _ _ _).2 fun hp ↦ (h _ _ _).2 fun hq ↦ h₁ _ _ ⟨hp, hq⟩).some,
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    actionUnitIso := fun a ↦ ⟨((h _ _ _).2 fun _ ↦ ⟨𝟙 a⟩).some, (h₁ _ _ trivial).some,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    actionHom_def := fun _ _ ↦ Subsingleton.elim _ _
    actionHomRight_id := fun _ _ ↦ Subsingleton.elim _ _
    id_actionHomLeft := fun _ _ ↦ Subsingleton.elim _ _
    actionHom_comp := fun _ _ _ _ ↦ Subsingleton.elim _ _
    actionAssocIso_hom_naturality := fun _ _ _ ↦ Subsingleton.elim _ _
    actionUnitIso_hom_naturality := fun _ ↦ Subsingleton.elim _ _
    whiskerLeft_actionHomLeft := fun _ _ _ _ _ ↦ Subsingleton.elim _ _
    whiskerRight_actionHomLeft := fun _ _ _ ↦ Subsingleton.elim _ _
    associator_actionHom := fun _ _ _ _ ↦ Subsingleton.elim _ _
    leftUnitor_actionHom := fun _ _ ↦ Subsingleton.elim _ _
    rightUnitor_actionHom := fun _ _ ↦ Subsingleton.elim _ _ }

/-- Every family of objects has a supremum: a coproduct, if homs have at most one element. -/
def HasSups (C : Type u) [Category.{v} C] : Prop :=
  ∀ ⦃ι : Type v⦄ (a : ι → C), ∃ s, ∀ b, Nonempty (s ⟶ b) ↔ ∀ i, Nonempty (a i ⟶ b)

/-- A category whose homs have at most one element has colimits if families have suprema. -/
theorem HasSups.hasColimits (h : HasSups C) : HasColimits C where
  has_colimits_of_shape J _ := ⟨fun K ↦ by
    obtain ⟨s, hs⟩ := h K.obj
    exact ⟨⟨{ pt := s, ι := ⟨fun j ↦ ((hs s).1 ⟨𝟙 s⟩ j).some, fun _ _ _ ↦ Subsingleton.elim _ _⟩ },
      { desc := fun t ↦ ((hs _).2 fun j ↦ ⟨t.ι.app j⟩).some
        fac := fun _ _ ↦ Subsingleton.elim _ _
        uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩⟩⟩

/-- A functor to truth values preserves colimits if its value at a bound of a family holds only if
its value at a member holds. -/
theorem preservesColimits (F : C ⥤ Prop) (h : ∀ ⦃ι : Type v⦄ (a : ι → C), ∃ s,
    (∀ i, Nonempty (a i ⟶ s)) ∧ (F.obj s → ∃ i, F.obj (a i))) :
    PreservesColimitsOfSize.{v, v} F where
  preservesColimitsOfShape {J} _ := ⟨fun {K} ↦ ⟨fun {c} hc ↦ by
    obtain ⟨s, hs, hF⟩ := h K.obj
    let t : Cocone K := { pt := s, ι := ⟨fun j ↦ (hs j).some, fun _ _ _ ↦ Subsingleton.elim _ _⟩ }
    exact ⟨{ desc := fun r ↦ homOfLE fun hr ↦ (hF (leOfHom (F.map (hc.desc t)) hr)).elim
                fun j hj ↦ leOfHom (r.ι.app j) hj
             fac := fun _ _ ↦ Subsingleton.elim _ _
             uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩⟩⟩

/-- In a complete lattice the copower of `a` by `p` is the supremum of `a` over the proofs of
`p`. -/
theorem nonempty_iSup_hom {L : Type u} [CompleteLattice L] (p : Prop) (a b : L) :
    Nonempty ((⨆ _ : p, a) ⟶ b) ↔ (p → Nonempty (a ⟶ b)) :=
  ⟨fun ⟨f⟩ hp ↦ ⟨homOfLE (iSup_le_iff.1 (leOfHom f) hp)⟩,
    fun h ↦ ⟨homOfLE (iSup_le fun hp ↦ leOfHom (h hp).some)⟩⟩

/-- The action of truth values on the subsets of `X`. -/
abbrev setAction (X : Type u) : MonoidalLeftAction Prop (Set X) :=
  action (fun p a ↦ ⨆ _ : p, a) nonempty_iSup_hom

/-- The pairing `⟨M, N⟩` of subsets of `X` which says that `r x y` for some `x ∈ M`, `y ∈ N`. -/
def relPairing {X : Type u} (r : X → X → Prop) : Set X ⥤ Set X ⥤ Prop where
  obj M := Monotone.functor (f := fun N ↦ ∃ x ∈ M, ∃ y ∈ N, r x y)
    fun _ _ h ⟨x, hx, y, hy, hr⟩ ↦ ⟨x, hx, y, h hy, hr⟩
  map f :=
    { app := fun _ ↦ homOfLE fun ⟨x, hx, h⟩ ↦ ⟨x, leOfHom f hx, h⟩
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  map_id _ := NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)

/-- `⟨M, -⟩` respects suprema. -/
theorem exists_relPairing_left {X : Type u} (r : X → X → Prop) (M : Set X) ⦃ι : Type u⦄
    (a : ι → Set X) : ∃ s, (∀ i, Nonempty (a i ⟶ s)) ∧
      (((relPairing r).obj M).obj s → ∃ i, ((relPairing r).obj M).obj (a i)) :=
  ⟨⋃ i, a i, fun i ↦ ⟨homOfLE (Set.subset_iUnion a i)⟩, fun ⟨x, hx, y, hy, hr⟩ ↦
    (Set.mem_iUnion.1 hy).imp fun _ hi ↦ ⟨x, hx, y, hi, hr⟩⟩

/-- `⟨-, N⟩` respects suprema. -/
theorem exists_relPairing_right {X : Type u} (r : X → X → Prop) (N : Set X) ⦃ι : Type u⦄
    (a : ι → Set X) : ∃ s, (∀ i, Nonempty (a i ⟶ s)) ∧
      (((relPairing r).obj s).obj N → ∃ i, ((relPairing r).obj (a i)).obj N) :=
  ⟨⋃ i, a i, fun i ↦ ⟨homOfLE (Set.subset_iUnion a i)⟩, fun ⟨x, hx, h⟩ ↦
    (Set.mem_iUnion.1 hx).imp fun _ hi ↦ ⟨x, hi, h⟩⟩

/-- A set `c` is the union of the sets `{f j}` for the `j` with `p j`, if `p j` says `f j ∈ c` and
`f` is surjective. -/
theorem nonempty_hom_iff {X : Type u} {ι : Type*} (f : ι → X) (hf : Function.Surjective f)
    (c b : Set X) (p : ι → Prop) (hp : ∀ j, p j ↔ f j ∈ c) :
    Nonempty (c ⟶ b) ↔ ∀ j, p j → Nonempty (({f j} : Set X) ⟶ b) :=
  ⟨fun ⟨g⟩ x hx ↦ ⟨homOfLE (Set.singleton_subset_iff.2 (leOfHom g ((hp x).1 hx)))⟩,
    fun h ↦ ⟨homOfLE fun y hy ↦ by
      obtain ⟨x, rfl⟩ := hf y
      exact leOfHom (h x ((hp x).2 hy)).some rfl⟩⟩

end ComplementaryLemmas.Thin

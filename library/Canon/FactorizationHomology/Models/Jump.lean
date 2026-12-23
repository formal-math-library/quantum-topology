import Canon.FactorizationHomology.DiskOperad.Sanity
import Canon.Lemmas.InfinityCat.TypeFamiliesFibre
import Canon.Lemmas.FactorizationHomology.Invariant
import Canon.Lemmas.InfinityCat.CylinderNerve

/-!
# The jumps of a property of manifolds

Let `P` be a property of finitary manifolds inherited along embeddings: if `M` embeds in `N`
and `M` has the property, so has `N`.  The *functor of jumps* of `P` sends every manifold to
the set of truth values, and an embedding of `M` in `N` to the identity of that set, unless `N`
has the property and `M` does not; then it sends the embedding to the constant map at `True`.
On finite families of manifolds it gives a map from `MfldOp n` to the nerve of the category of
finite families of types that commutes with the projections to `N(Fin_*)`.  This map does not
take disjoint unions to disjoint unions: it serves as a functor on manifolds with values in
sets whose restriction to disks is constant, and whose maps can be changed without changing
its values.

## Main definitions and results

* `FactorizationHomology.jumpMap P M N`: the jump of `P` from `M` to `N`, a map from truth
  values to truth values.
* `FactorizationHomology.Mfld.jump P hP`: the functor of jumps, from manifolds and embeddings
  to types.
* `FactorizationHomology.MfldOp.Fam.jumpFunctor P hP`: the functor of jumps on finite families.
* `FactorizationHomology.MfldOp.jump P hP`: the map of jumps, `MfldOp n ⟶ nerve TypeFam`.
* `FactorizationHomology.MfldOp.jump_app_ofNerve_app_mk₁`: the map of jumps sends the edge of
  an embedding to the edge of its jump.
* `FactorizationHomology.MfldOp.ι_comp_jump_eq`: if no finite disjoint union of Euclidean
  spaces has the property, the map of jumps is on `DiskOp n` the map of jumps of the property
  that never holds.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace FactorizationHomology

variable {n : ℕ} (P : Mfld.{0} n → Prop)
  (hP : ∀ ⦃M N : Mfld.{0} n⦄, (M ⟶ N) → P M → P N)

/-- The jump of a property `P` of manifolds from `M` to `N`: the map from truth values to
truth values that is the identity, unless `N` has the property and `M` does not; then it is
the constant map at `True`. -/
def jumpMap (M N : Mfld.{0} n) (s : Prop) : Prop :=
  s ∨ (P N ∧ ¬ P M)

/-- The jump of a property from a manifold to itself is the identity. -/
theorem jumpMap_self (M : Mfld.{0} n) (s : Prop) : jumpMap P M M s = s :=
  propext ⟨fun h => h.elim id fun h => absurd h.1 h.2, Or.inl⟩

include hP in
/-- For a property inherited along embeddings, the jump from `M` to `N` followed by the jump
from `N` to `L` is the jump from `M` to `L`, when `M` embeds in `N` and `N` in `L`. -/
theorem jumpMap_jumpMap {M N L : Mfld.{0} n} (f : M ⟶ N) (g : N ⟶ L) (s : Prop) :
    jumpMap P N L (jumpMap P M N s) = jumpMap P M L s := by
  refine propext ⟨?_, ?_⟩
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr ⟨hP g h.1, h.2⟩
    · exact Or.inr ⟨h.1, fun hM => h.2 (hP f hM)⟩
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · by_cases hN : P N
      · exact Or.inl (Or.inr ⟨hN, h.2⟩)
      · exact Or.inr ⟨h.1, hN⟩

include hP in
/-- The functor of jumps of a property `P` inherited along embeddings, from manifolds and
embeddings to types: every manifold goes to the type of truth values, and an embedding of `M`
in `N` to the jump of `P` from `M` to `N`. -/
def Mfld.jump : Mfld.{0} n ⥤ Type where
  obj _ := Prop
  map {M N} _ := ↾jumpMap P M N
  map_id M := ConcreteCategory.hom_ext _ _ fun s => jumpMap_self P M s
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s => (jumpMap_jumpMap P hP f g s).symm

namespace MfldOp.Fam

/-- The functor of jumps of a property `P` inherited along embeddings, from finite families of
manifolds to finite families of types: a family of manifolds goes to the family of copies of
the type of truth values with the same index set, and a morphism of families to its partial
map of index sets with, from the member `i` to the member `j` that it goes to, the jump of `P`
from the `i`-th manifold to the `j`-th. -/
def jumpFunctor : MfldOp.Fam.{0} n ⥤ TypeFam where
  obj X := ⟨X.1, fun _ => Prop⟩
  map {X Y} f := ⟨(f.1.1, fun x => (f.1.1 x.1).map fun j =>
      (⟨j, jumpMap P (X.2 x.1) (Y.2 j) x.2⟩ : (TypeFam.mk Y.1 fun _ => Prop).total)),
    fun x => by
      change ((f.1.1 x.1).map _).map Sigma.fst = f.1.1 x.1
      cases f.1.1 x.1 <;> rfl⟩
  map_id X := TypeFam.hom_ext rfl (funext fun x => by
    obtain ⟨i, s⟩ := x
    change some (⟨i, jumpMap P (X.2 i) (X.2 i) s⟩ : (TypeFam.mk X.1 fun _ => Prop).total) =
      some ⟨i, s⟩
    rw [jumpMap_self])
  map_comp {X Y Z} f g := TypeFam.hom_ext rfl (funext fun x => by
    obtain ⟨i, s⟩ := x
    change ((f.1.1 i).bind g.1.1).map (fun l =>
        (⟨l, jumpMap P (X.2 i) (Z.2 l) s⟩ : (TypeFam.mk Z.1 fun _ => Prop).total)) =
      ((f.1.1 i).map fun j =>
        (⟨j, jumpMap P (X.2 i) (Y.2 j) s⟩ : (TypeFam.mk Y.1 fun _ => Prop).total)).bind
        fun y => (g.1.1 y.1).map fun l =>
          (⟨l, jumpMap P (Y.2 y.1) (Z.2 l) y.2⟩ : (TypeFam.mk Z.1 fun _ => Prop).total)
    cases hj : f.1.1 i with
    | none => rfl
    | some j =>
      change (g.1.1 j).map (fun l =>
          (⟨l, jumpMap P (X.2 i) (Z.2 l) s⟩ : (TypeFam.mk Z.1 fun _ => Prop).total)) =
        (g.1.1 j).map fun l =>
          (⟨l, jumpMap P (Y.2 j) (Z.2 l) (jumpMap P (X.2 i) (Y.2 j) s)⟩ :
            (TypeFam.mk Z.1 fun _ => Prop).total)
      cases hl : g.1.1 j with
      | none => rfl
      | some l =>
        obtain ⟨φ⟩ := nonempty_hom_of_index f hj
        obtain ⟨ψ⟩ := nonempty_hom_of_index g hl
        exact congrArg (fun t : Prop =>
          some (⟨l, t⟩ : (TypeFam.mk Z.1 fun _ => Prop).total))
            (jumpMap_jumpMap P hP φ ψ s).symm)

/-- The functor of jumps on families does not see the topology of the spaces of morphisms: it
takes the same value on two morphisms of families joined by a path. -/
theorem isConstantOnEdges_jumpFunctor :
    CoherentNerve.IsConstantOnEdges (jumpFunctor P hP) := by
  intro X Y e
  have hidx := isConstantOnEdges_indexFunctor n e
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq] at hidx ⊢
  refine TypeFam.hom_ext hidx (funext fun x => ?_)
  exact congrArg (fun α : Fin X.1 → Option (Fin Y.1) => (α x.1).map fun j =>
    (⟨j, jumpMap P (X.2 x.1) (Y.2 j) x.2⟩ : (TypeFam.mk Y.1 fun _ => Prop).total)) hidx

/-- On one-member families the functor of jumps on families is the functor of jumps on
manifolds. -/
theorem single_comp_jumpFunctor :
    MfldOp.Fam.single n ⋙ jumpFunctor P hP = Mfld.jump P hP ⋙ TypeFam.single :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun M N g => heq_of_eq
    (TypeFam.hom_ext rfl (funext fun c => by
      obtain ⟨i, c⟩ := c
      rfl))

end MfldOp.Fam

namespace MfldOp

/-- The map of jumps of a property `P` of manifolds inherited along embeddings, from
`MfldOp n` to the nerve of the category of finite families of types: the map that the functor
of jumps on families gives. -/
noncomputable def jump : MfldOp.{0} n ⟶ nerve TypeFam :=
  MfldOp.toNerve (MfldOp.Fam.isConstantOnEdges_jumpFunctor P hP)

/-- The map of jumps commutes with the projections to `N(Fin_*)`. -/
theorem jump_comp_proj : jump P hP ≫ TypeFam.proj = MfldOp.proj n :=
  rfl

/-- On a chain of embeddings of manifolds, the map of jumps is the chain of one-member
families of the jumps. -/
theorem jump_app_ofNerve (d : SimplexCategoryᵒᵖ) (x : (nerve (Mfld.{0} n)).obj d) :
    (jump P hP).app d ((MfldOp.ofNerve n).app d x) = x ⋙ Mfld.jump P hP ⋙ TypeFam.single := by
  change CoherentNerve.toNerveApp (MfldOp.Fam.isConstantOnEdges_jumpFunctor P hP) d.unop.len
    (CoherentNerve.ofOrderFunctor (CoherentNerve.down _ ⋙ (x ⋙ MfldOp.Fam.single n))) = _
  rw [CoherentNerve.toNerveApp_ofOrderFunctor]
  exact congrArg (fun G => (show ComposableArrows (Mfld.{0} n) d.unop.len from x) ⋙ G)
    (MfldOp.Fam.single_comp_jumpFunctor P hP)

/-- The map of jumps sends every manifold to the one-member family of the type of truth
values. -/
theorem jump_app_pt (M : Mfld.{0} n) :
    (jump P hP).app _ (MfldOp.pt M) = nerveEquiv.symm (TypeFam.single.obj Prop) :=
  (jump_app_ofNerve P hP _ _).trans (ComposableArrows.ext₀ rfl)

/-- The map of jumps sends the edge of an embedding of `D` in `M` to the edge of the jump of
the property from `D` to `M`, viewed between one-member families. -/
theorem jump_app_ofNerve_app_mk₁ {D M : Mfld.{0} n} (φ : D ⟶ M) :
    (jump P hP).app (op ⦋1⦌) ((MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) =
      (nerveMap TypeFam.single).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((Mfld.jump P hP).map φ)) :=
  (jump_app_ofNerve P hP _ _).trans
    ((CoherentNerve.mk₁_comp φ (Mfld.jump P hP ⋙ TypeFam.single)).trans
      (nerveMap_app_mk₁ TypeFam.single ((Mfld.jump P hP).map φ)).symm)

/-- The map of jumps sends the edge of a morphism of families to the edge of its image under
the functor of jumps on families. -/
theorem jump_app_edge {X Y : MfldOp.Fam.{0} n} (f : X ⟶ Y) :
    (jump P hP).app (op ⦋1⦌) ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((MfldOp.Fam.jumpFunctor P hP).map f) :=
  (CoherentNerve.toNerveApp_ofOrderFunctor (MfldOp.Fam.isConstantOnEdges_jumpFunctor P hP) 1
    _).trans (CoherentNerve.mk₁_comp f (MfldOp.Fam.jumpFunctor P hP))

/-- On disks the map of jumps does not depend on the property, as long as no finite disjoint
union of Euclidean spaces has it: its restriction to `DiskOp n` is the restriction of the map
of jumps of the property that never holds. -/
theorem ι_comp_jump_eq
    (hdisk : ∀ D : Mfld.{0} n, MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌) → ¬ P D) :
    (DiskOp.{0} n).ι ≫ jump P hP =
      (DiskOp.{0} n).ι ≫ jump (fun _ : Mfld.{0} n => False) (fun _ _ _ h => h) := by
  refine hom_ext_of_app_one fun e => ?_
  obtain ⟨e, he⟩ := e
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : MfldOp.Fam.{0} n) (f : X ⟶ Y), e =
      (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩
  have hY : ∀ j, ¬ P (Y.2 j) := by
    intro j
    have h0 : (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌) (nerveEquiv.symm Y) ∈
        (DiskOp.{0} n).obj (op ⦋0⦌) :=
      (MfldOp.δ_zero_ofNerve_app_mk₁ f) ▸ (mem_diskOp_iff_forall_vertex _).1 he
        (SimplexCategory.δ 0)
    exact hdisk (Y.2 j) ((pt_mem_diskOp_iff _).2 ((mem_diskOp_vertex_iff _).1 h0 j))
  refine (jump_app_edge P hP f).trans (Eq.trans ?_ (jump_app_edge _ _ f).symm)
  refine congrArg ComposableArrows.mk₁ (TypeFam.hom_ext rfl (funext fun x => ?_))
  obtain ⟨i, s⟩ := x
  change (f.1.1 i).map (fun j =>
      (⟨j, jumpMap P (X.2 i) (Y.2 j) s⟩ : (TypeFam.mk Y.1 fun _ => Prop).total)) =
    (f.1.1 i).map fun j =>
      (⟨j, jumpMap (fun _ => False) (X.2 i) (Y.2 j) s⟩ : (TypeFam.mk Y.1 fun _ => Prop).total)
  refine congrArg (fun g => (f.1.1 i).map g) (funext fun j => ?_)
  exact congrArg (fun t : Prop => (⟨j, t⟩ : (TypeFam.mk Y.1 fun _ => Prop).total))
    (propext ⟨fun h => h.elim Or.inl fun h => absurd h.1 (hY j),
      fun h => h.elim Or.inl fun h => h.1.elim⟩)

end MfldOp

end FactorizationHomology

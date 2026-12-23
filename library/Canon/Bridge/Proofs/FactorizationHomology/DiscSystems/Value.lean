/-
Values on systems of families of discs, their operations and the laws of a cocone.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Basic
import Canon.Other.Proofs.FactorizationHomology.Balanced

/-!
# Values on systems of discs

For a system of families of discs, functors of as many variables as there are discs, functorial
in paths of families, with isomorphisms for renumbering, splitting and forgetting the first disc.
The laws are those of `Canon.DiscCocone`, with the system in place of the embedded discs.

## Main definitions

* `DiscSystem.Value`: functors of `r` variables on the families of `r` discs.
* `DiscSystem.Ops`: the three operations.
* `DiscSystem.Ops.LawsOn`: the laws at given families; `DiscSystem.Ops.Laws`: at all families.
-/

open CategoryTheory Limits MonoidalCategory Canon DiscConfiguration
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

universe uY uA vA uE vE

variable {S : DiscSystem.{uY}} {A : Type uA} [Category.{vA} A] {E : Type uE} [Category.{vE} E]

/-- The smaller discs inside families, on paths of families. -/
abbrev preFunctor (S : DiscSystem.{uY}) {s r : ℕ} (c : DiscConfiguration s r) :
    FundamentalGroupoid (S.Y r) ⥤ FundamentalGroupoid (S.Y s) :=
  FundamentalGroupoid.map (S.pre c)

variable (S A E) in
/-- A functor of `r` variables on the families of `r` discs, functorial in their paths. -/
abbrev Value :=
  ∀ r, FundamentalGroupoid (S.Y r) ⥤ (Fin r → A) ⥤ E

namespace Value

variable {r : ℕ}

/-- The value at a family and objects in it. -/
abbrev obj (V : Value S A E) (e : S.Y r) (X : Fin r → A) : E :=
  ((V r).obj ⟨e⟩).obj X

/-- Values at equal families and objects. -/
def cast (V : Value S A E) {e e' : S.Y r} {X X' : Fin r → A} (he : e = e') (hX : X = X') :
    V.obj e X ≅ V.obj e' X' :=
  eqToIso (by rw [he, hX])

/-- Transport along a class of paths. -/
def transport (V : Value S A E) {e e' : S.Y r} (p : Path e e') (X : Fin r → A) :
    V.obj e X ≅ V.obj e' X :=
  ((V r).mapIso (asIso (X := FundamentalGroupoid.mk e) (Y := ⟨e'⟩)
    (Path.Homotopic.Quotient.mk p))).app X

/-- Isomorphic objects at the same family. -/
def mapIso (V : Value S A E) (e : S.Y r) {X X' : Fin r → A} (f : X ≅ X') :
    V.obj e X ≅ V.obj e X' :=
  ((V r).obj ⟨e⟩).mapIso f

/-- Transport along a motion of smaller discs. -/
def transportMotion (V : Value S A E) {s : ℕ} (m : DiscMotion s r) (e : S.Y r) {x y : S.Y s}
    (hx : S.pre (m.config 0) e = x) (hy : S.pre (m.config 1) e = y) (X : Fin s → A) :
    V.obj x X ≅ V.obj y X :=
  V.transport (S.motionPath m e hx hy) X

end Value

variable [MonoidalCategory A]

/-- Renumbering, splitting and forgetting for values on a system. -/
structure Ops (V : Value S A E) where
  /-- The discs renumbered. -/
  relabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)),
    S.preFunctor (DiscConfiguration.relabel τ) ⋙ V r ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ) ≅ V r
  /-- Two discs in the first one take the tensor product. -/
  fuse : ∀ r, S.preFunctor (DiscConfiguration.pair r) ⋙ V (r + 2) ≅
    V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r)
  /-- An empty first disc takes the unit. -/
  unit : ∀ r, S.preFunctor (DiscConfiguration.drop r) ⋙ V r ≅
    V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r)

namespace Ops

variable {V : Value S A E}

/-- Renumbering at one family of discs. -/
def relabelAt (O : Ops V) {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : S.Y r) (X : Fin r → A) :
    V.obj (S.pre (DiscConfiguration.relabel τ) e) (X ∘ τ) ≅ V.obj e X :=
  ((O.relabel τ).app ⟨e⟩).app X

/-- Splitting at one family of discs. -/
def fuseAt (O : Ops V) {r : ℕ} (e : S.Y (r + 1)) (X : Fin (r + 2) → A) :
    V.obj (S.pre (pair r) e) X ≅ V.obj e ((DiscTuple.merge A r).obj X) :=
  ((O.fuse r).app ⟨e⟩).app X

/-- Forgetting at one family of discs. -/
def unitAt (O : Ops V) {r : ℕ} (e : S.Y (r + 1)) (X : Fin r → A) :
    V.obj (S.pre (drop r) e) X ≅ V.obj e (Fin.cons (𝟙_ A) X) :=
  ((O.unit r).app ⟨e⟩).app X

variable [BraidedCategory A] [BalancedBraided A]

/-- The laws of a cocone at given families of discs: renumberings compose and commute with the
operations, operations in two discs commute, and the standard motions act as the structure of the
balanced braided category. -/
structure LawsOn (O : Ops V) (P : ∀ r, Set (S.Y r)) : Prop where
  relabel_one : ∀ {r : ℕ} (e : S.Y r), e ∈ P r → ∀ X : Fin r → A,
    O.relabelAt 1 e X = V.cast (S.pre_one e) rfl
  relabel_mul : ∀ {r : ℕ} (τ τ' : Equiv.Perm (Fin r)) (e : S.Y r), e ∈ P r → ∀ X : Fin r → A,
    O.relabelAt (τ * τ') e X =
      V.cast (S.relabel_mul τ τ' e) rfl ≪≫
        O.relabelAt τ' _ (X ∘ τ) ≪≫ O.relabelAt τ e X
  fuse_relabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : S.Y (r + 1)), e ∈ P _ →
    ∀ X : Fin (r + 2) → A,
    O.relabelAt (fixFirst (fixFirst τ)) _ X ≪≫ O.fuseAt e X =
      V.cast (S.pair_relabel τ e) rfl ≪≫
        O.fuseAt _ _ ≪≫
        V.cast rfl (DiscTuple.merge_fixFirst τ X) ≪≫
        O.relabelAt (fixFirst τ) e _
  unit_relabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : S.Y (r + 1)), e ∈ P _ →
    ∀ X : Fin r → A,
    O.relabelAt τ _ X ≪≫ O.unitAt e X =
      V.cast (S.drop_relabel τ e) rfl ≪≫
        O.unitAt _ _ ≪≫
        V.cast rfl (DiscTuple.addUnit_fixFirst τ X) ≪≫
        O.relabelAt (fixFirst τ) e _
  fuse_fuse : ∀ {r : ℕ} (e : S.Y (r + 2)), e ∈ P _ → ∀ (a b c d : A) (T : Fin r → A),
    O.fuseAt _ (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T)))) ≪≫
      V.cast rfl (X' := Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T)) ∘ swapOuter r)
        (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
      O.relabelAt (swapOuter r) _ _ ≪≫
      O.fuseAt e (Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T))) =
      V.cast (S.pair_pair e)
        (X' := Fin.cons d (Fin.cons c (Fin.cons b (Fin.cons a T))) ∘ reverseFour r)
        (DiscTuple.cons_reverseFour _ _ _ _ _) ≪≫
      O.relabelAt (reverseFour r) _ _ ≪≫
      O.fuseAt _ _ ≪≫
      V.cast rfl (X' := Fin.cons a (Fin.cons b (Fin.cons (d ⊗ c) T)) ∘ swapOuter r)
        (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
      O.relabelAt (swapOuter r) _ _ ≪≫
      O.fuseAt _ _ ≪≫
      V.cast rfl (X' := Fin.cons (d ⊗ c) (Fin.cons (a ⊗ b) T) ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _) ≪≫
      O.relabelAt (swapFirst r) e _
  unit_unit : ∀ {r : ℕ} (e : S.Y (r + 2)), e ∈ P _ → ∀ T : Fin r → A,
    O.unitAt _ T ≪≫ O.unitAt e _ =
      V.cast (S.drop_drop e) rfl ≪≫
        O.unitAt _ T ≪≫ O.unitAt _ _ ≪≫
        V.cast rfl
          (X' := Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        O.relabelAt (swapFirst r) e _
  fuse_unit : ∀ {r : ℕ} (e : S.Y (r + 2)), e ∈ P _ → ∀ (a b : A) (T : Fin r → A),
    O.fuseAt _ (Fin.cons a (Fin.cons b T)) ≪≫ O.unitAt _ _ ≪≫
        V.cast rfl
          (X' := Fin.cons (a ⊗ b) (Fin.cons (𝟙_ A) T) ∘ swapFirst r)
            (DiscTuple.cons_swapFirst _ _ _) ≪≫
        O.relabelAt (swapFirst r) e _ =
      V.cast (S.pair_drop e)
          (X' := Fin.cons b (Fin.cons a T) ∘ swapFirst r) (DiscTuple.cons_swapFirst _ _ _) ≪≫
        O.relabelAt (swapFirst r) _ _ ≪≫ O.unitAt _ _ ≪≫
        V.cast rfl
          (X' := Fin.cons a (Fin.cons b (Fin.cons (𝟙_ A) T)) ∘ swapOuter r)
            (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
        O.relabelAt (swapOuter r) _ _ ≪≫
        O.fuseAt e (Fin.cons a (Fin.cons b (Fin.cons (𝟙_ A) T)))
  fuse_assoc : ∀ {r : ℕ} (e : S.Y (r + 1)), e ∈ P _ → ∀ (a b c : A) (T : Fin r → A),
    O.fuseAt _ (Fin.cons a (Fin.cons b (Fin.cons c T))) ≪≫
        O.fuseAt e (Fin.cons (a ⊗ b) (Fin.cons c T)) ≪≫
        V.mapIso e (DiscTuple.consIso (α_ a b c) T) =
      V.transportMotion (DiscMotion.assoc r) e (S.assoc_zero e) (S.assoc_one e) _ ≪≫
        V.cast rfl
          (X' := Fin.cons b (Fin.cons c (Fin.cons a T)) ∘ rotateThree r)
            (DiscTuple.cons_rotateThree _ _ _ _) ≪≫
        O.relabelAt (rotateThree r) _ _ ≪≫
        O.fuseAt _ _ ≪≫
        V.cast rfl (X' := Fin.cons a (Fin.cons (b ⊗ c) T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        O.relabelAt (swapFirst r) _ _ ≪≫
        O.fuseAt e (Fin.cons a (Fin.cons (b ⊗ c) T))
  fuse_unit_left : ∀ {r : ℕ} (e : S.Y (r + 1)), e ∈ P _ → ∀ (a : A) (T : Fin r → A),
    O.unitAt _ (Fin.cons a T) ≪≫
        O.fuseAt e (Fin.cons (𝟙_ A) (Fin.cons a T)) ≪≫
        V.mapIso e (DiscTuple.consIso (λ_ a) T) =
      V.transportMotion (DiscMotion.grow r 1 norm_one) e
        (S.grow_one_zero e) (S.grow_one 1 norm_one e) _
  fuse_unit_right : ∀ {r : ℕ} (e : S.Y (r + 1)), e ∈ P _ → ∀ (a : A) (T : Fin r → A),
    O.unitAt _ (Fin.cons a T) ≪≫
        V.cast rfl
          (X' := Fin.cons a (Fin.cons (𝟙_ A) T) ∘ swapFirst r) (DiscTuple.cons_swapFirst _ _ _) ≪≫
        O.relabelAt (swapFirst r) _ _ ≪≫
        O.fuseAt e (Fin.cons a (Fin.cons (𝟙_ A) T)) ≪≫
        V.mapIso e (DiscTuple.consIso (ρ_ a) T) =
      V.transportMotion (DiscMotion.grow r (-1) (by simp)) e
        (S.grow_neg_one_zero e) (S.grow_one (-1) (by simp) e) _
  fuse_braiding : ∀ {r : ℕ} (e : S.Y (r + 1)), e ∈ P _ → ∀ (a b : A) (T : Fin r → A),
    O.fuseAt e (Fin.cons a (Fin.cons b T)) ≪≫
        V.mapIso e (DiscTuple.consIso (β_ a b) T) =
      V.transportMotion (DiscMotion.halfTurn r) e (S.halfTurn_zero e) (S.halfTurn_one e) _ ≪≫
        V.cast rfl (X' := Fin.cons b (Fin.cons a T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        O.relabelAt (swapFirst r) _ _ ≪≫
        O.fuseAt e (Fin.cons b (Fin.cons a T))
  turn_twist : ∀ {r : ℕ} (e : S.Y (r + 1)), e ∈ P _ → ∀ (a : A) (T : Fin r → A),
    V.transportMotion (DiscMotion.fullTurn r) e (S.fullTurn_zero e) (S.fullTurn_one e)
        (Fin.cons a T) =
      V.mapIso e (DiscTuple.consIso (BalancedBraided.twist a) T)

/-- The laws of a cocone at all families of discs. -/
abbrev Laws (O : Ops V) : Prop :=
  O.LawsOn fun _ => Set.univ

variable {O : Ops V}

/-- The laws at given families hold at fewer families. -/
theorem LawsOn.mono {P Q : ∀ r, Set (S.Y r)} (h : O.LawsOn P) (hPQ : ∀ r, Q r ⊆ P r) :
    O.LawsOn Q where
  relabel_one e he := h.relabel_one e (hPQ _ he)
  relabel_mul τ τ' e he := h.relabel_mul τ τ' e (hPQ _ he)
  fuse_relabel τ e he := h.fuse_relabel τ e (hPQ _ he)
  unit_relabel τ e he := h.unit_relabel τ e (hPQ _ he)
  fuse_fuse e he := h.fuse_fuse e (hPQ _ he)
  unit_unit e he := h.unit_unit e (hPQ _ he)
  fuse_unit e he := h.fuse_unit e (hPQ _ he)
  fuse_assoc e he := h.fuse_assoc e (hPQ _ he)
  fuse_unit_left e he := h.fuse_unit_left e (hPQ _ he)
  fuse_unit_right e he := h.fuse_unit_right e (hPQ _ he)
  fuse_braiding e he := h.fuse_braiding e (hPQ _ he)
  turn_twist e he := h.turn_twist e (hPQ _ he)

/-- The laws hold everywhere as soon as each family lies in a set where they hold. -/
theorem laws_of_forall_exists
    (h : ∀ (r : ℕ) (e : S.Y r), ∃ P : ∀ r, Set (S.Y r), e ∈ P r ∧ O.LawsOn P) : O.Laws where
  relabel_one e _ := let ⟨_, he, l⟩ := h _ e; l.relabel_one e he
  relabel_mul τ τ' e _ := let ⟨_, he, l⟩ := h _ e; l.relabel_mul τ τ' e he
  fuse_relabel τ e _ := let ⟨_, he, l⟩ := h _ e; l.fuse_relabel τ e he
  unit_relabel τ e _ := let ⟨_, he, l⟩ := h _ e; l.unit_relabel τ e he
  fuse_fuse e _ := let ⟨_, he, l⟩ := h _ e; l.fuse_fuse e he
  unit_unit e _ := let ⟨_, he, l⟩ := h _ e; l.unit_unit e he
  fuse_unit e _ := let ⟨_, he, l⟩ := h _ e; l.fuse_unit e he
  fuse_assoc e _ := let ⟨_, he, l⟩ := h _ e; l.fuse_assoc e he
  fuse_unit_left e _ := let ⟨_, he, l⟩ := h _ e; l.fuse_unit_left e he
  fuse_unit_right e _ := let ⟨_, he, l⟩ := h _ e; l.fuse_unit_right e he
  fuse_braiding e _ := let ⟨_, he, l⟩ := h _ e; l.fuse_braiding e he
  turn_twist e _ := let ⟨_, he, l⟩ := h _ e; l.turn_twist e he

end Ops

end FactorizationHomology.Bridge.DiscSystem

end

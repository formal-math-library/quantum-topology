/-
The oriented bordism group: cobordism classes, the class map and its universal property.
-/
import Canon.Bordism.Bend
import Canon.Bordism.BordismGroup
import Canon.Bordism.Cylinder
import Canon.Bordism.Glue
import Canon.Bordism.Reverse
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The oriented bordism group and the cobordism classes

The relation of being cobordant is an equivalence relation on the closed oriented manifolds of
dimension `d`, and its classes form an abelian group under disjoint union.  The oriented bordism
group, presented by the classes of manifolds, is this group: every element is the class of a
manifold, and two manifolds have the same class exactly when they are cobordant.

## Main definitions

* `BordismB.cobordismSetoid d`, `BordismB.CobordismClass d`: the relation of being cobordant and
  the abelian group of its classes.
* `BordismB.BordismGroup.lift`: the homomorphism out of the oriented bordism group given by a
  cobordism invariant that is additive for disjoint unions.
* `BordismB.BordismGroup.toCobordismClass`: the isomorphism onto the group of classes.

## Main results

* `BordismB.BordismGroup.mk_eq_mk_iff`: two manifolds have the same class exactly when they are
  cobordant.
* `BordismB.BordismGroup.mk_sum`, `mk_empty`, `mk_reverse`: the class of a disjoint union, of the
  empty manifold and of the manifold with the opposite orientation.
* `BordismB.BordismGroup.exists_eq_mk`: every element is the class of a manifold.
-/

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {d : ℕ}

/-- Every closed oriented manifold is cobordant to itself, by its cylinder. -/
theorem nonempty_bordism_refl (M : ClosedOrientedManifold d) : Nonempty (BordismB M M) :=
  ⟨cylinder M⟩

/-- Being cobordant is symmetric: a bordism with the opposite orientation is a bordism in the
other direction. -/
theorem nonempty_bordism_symm {M N : ClosedOrientedManifold d} (h : Nonempty (BordismB M N)) :
    Nonempty (BordismB N M) :=
  h.map BordismB.reverse

/-- Being cobordant is transitive: two bordisms with a common end can be glued. -/
theorem nonempty_bordism_trans {M N P : ClosedOrientedManifold d} (h : Nonempty (BordismB M N))
    (h' : Nonempty (BordismB N P)) : Nonempty (BordismB M P) :=
  h.elim fun W => h'.map fun W' => glue W W'

/-- The relation of being cobordant on the closed oriented manifolds of dimension `d`. -/
def cobordismSetoid (d : ℕ) : Setoid (ClosedOrientedManifold d) where
  r M N := Nonempty (BordismB M N)
  iseqv := ⟨nonempty_bordism_refl, nonempty_bordism_symm, nonempty_bordism_trans⟩

/-- The set of classes of closed oriented manifolds of dimension `d` under the relation of being
cobordant. -/
abbrev CobordismClass (d : ℕ) : Type 1 :=
  Quotient (cobordismSetoid d)

namespace CobordismClass

/-- The sum of two classes: the class of the disjoint union. -/
instance : Add (CobordismClass d) :=
  ⟨Quotient.map₂ ClosedOrientedManifold.sum
    fun _ _ h _ _ h' => h.elim fun W => h'.map fun W' => W.sum W'⟩

/-- The zero class: the class of the empty manifold. -/
instance : Zero (CobordismClass d) :=
  ⟨Quotient.mk _ (ClosedOrientedManifold.empty d)⟩

/-- The opposite of a class: the class of the manifold with the opposite orientation. -/
instance : Neg (CobordismClass d) :=
  ⟨Quotient.map ClosedOrientedManifold.reverse fun _ _ h => h.map fun W => W.mate.reverse⟩

/-- The classes of closed oriented manifolds under the relation of being cobordant form an
abelian group: the sum is induced by the disjoint union, the zero is the class of the empty
manifold and the opposite is induced by the reversal of the orientation. -/
instance addCommGroup : AddCommGroup (CobordismClass d) :=
  { AddGroup.ofLeftAxioms
      (fun a b c => Quotient.inductionOn₃ a b c fun M N P =>
        Quotient.sound ⟨ofDiffeo (sumAssoc M N P) (preserves_sumAssoc M N P)⟩)
      (fun a => Quotient.inductionOn a fun M =>
        Quotient.sound ⟨ofDiffeo (emptySum M) (preserves_emptySum M)⟩)
      (fun a => Quotient.inductionOn a fun M =>
        Quotient.sound ⟨(cylinder M).bendOut⟩) with
    add_comm := fun a b => Quotient.inductionOn₂ a b fun M N =>
      Quotient.sound ⟨ofDiffeo (sumComm M N) (preserves_sumComm M N)⟩ }

/-- The class of a closed oriented manifold under the relation of being cobordant. -/
def mk (M : ClosedOrientedManifold d) : CobordismClass d :=
  Quotient.mk (cobordismSetoid d) M

/-- Two manifolds have the same class exactly when they are cobordant. -/
theorem mk_eq_mk_iff {M N : ClosedOrientedManifold d} :
    mk M = mk N ↔ Nonempty (BordismB M N) :=
  Quotient.eq (r := cobordismSetoid d)

/-- The sum of the classes of two manifolds is the class of their disjoint union. -/
theorem mk_add_mk (M N : ClosedOrientedManifold d) : mk M + mk N = mk (M.sum N) :=
  rfl

/-- The class of the empty manifold is zero. -/
theorem mk_empty (d : ℕ) : mk (ClosedOrientedManifold.empty d) = 0 :=
  rfl

/-- The opposite of the class of a manifold is the class of the manifold with the opposite
orientation. -/
theorem neg_mk (M : ClosedOrientedManifold d) : -mk M = mk M.reverse :=
  rfl

end CobordismClass

namespace BordismGroup

/-- Cobordant manifolds have the same class in the oriented bordism group. -/
theorem mk_eq_mk {M N : ClosedOrientedManifold d} (h : Nonempty (BordismB M N)) :
    mk M = mk N :=
  (QuotientAddGroup.eq_iff_sub_mem).2
    (AddSubgroup.subset_closure (Or.inl ⟨M, N, h, rfl⟩))

/-- The class of a disjoint union is the sum of the classes. -/
theorem mk_sum (M N : ClosedOrientedManifold d) : mk (M.sum N) = mk M + mk N :=
  (QuotientAddGroup.eq_iff_sub_mem).2
    (AddSubgroup.subset_closure (Or.inr ⟨M, N, rfl⟩))

/-- The class of the empty manifold is zero. -/
theorem mk_empty (d : ℕ) : mk (ClosedOrientedManifold.empty d) = 0 := by
  have h : mk ((ClosedOrientedManifold.empty d).sum (ClosedOrientedManifold.empty d)) =
      mk (ClosedOrientedManifold.empty d) :=
    mk_eq_mk ⟨ofDiffeo (emptySum _) (preserves_emptySum _)⟩
  rw [mk_sum] at h
  exact add_eq_left.1 h

/-- The class of a manifold with the opposite orientation is the opposite of its class. -/
theorem mk_reverse (M : ClosedOrientedManifold d) : mk M.reverse = -mk M := by
  have h : mk (M.reverse.sum M) = mk (ClosedOrientedManifold.empty d) :=
    mk_eq_mk ⟨(cylinder M).bendOut⟩
  rw [mk_sum, mk_empty] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Every element of the oriented bordism group is the class of a closed oriented manifold. -/
theorem exists_eq_mk (x : BordismGroup d) : ∃ M : ClosedOrientedManifold d, x = mk M := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    induction y using FreeAbelianGroup.induction_on with
    | zero => exact ⟨ClosedOrientedManifold.empty d, (mk_empty d).symm⟩
    | of M => exact ⟨M, rfl⟩
    | neg M => exact ⟨M.reverse, (mk_reverse M).symm⟩
    | add y z hy hz =>
      obtain ⟨M, hM⟩ := hy
      obtain ⟨N, hN⟩ := hz
      refine ⟨M.sum N, ?_⟩
      rw [mk_sum, ← hM, ← hN]
      rfl

section Lift

variable {A : Type*} [AddCommGroup A] (f : ClosedOrientedManifold d → A)
  (hf : ∀ M N : ClosedOrientedManifold d, Nonempty (BordismB M N) → f M = f N)
  (hsum : ∀ M N : ClosedOrientedManifold d, f (M.sum N) = f M + f N)

/-- The homomorphism from the oriented bordism group to an abelian group given by a function of
closed oriented manifolds which takes the same value on cobordant manifolds and is additive for
disjoint unions. -/
def lift : BordismGroup d →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) <| (AddSubgroup.closure_le _).2 <| by
    rintro _ (⟨M, N, h, rfl⟩ | ⟨M, N, rfl⟩)
    · show FreeAbelianGroup.lift f (FreeAbelianGroup.of M - FreeAbelianGroup.of N) = 0
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, hf M N h,
        sub_self]
    · show FreeAbelianGroup.lift f (FreeAbelianGroup.of (M.sum N) -
        (FreeAbelianGroup.of M + FreeAbelianGroup.of N)) = 0
      rw [map_sub, map_add, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, hsum, sub_self]

/-- The homomorphism given by a cobordism invariant sends the class of a manifold to the value
of the invariant. -/
theorem lift_mk (M : ClosedOrientedManifold d) : lift f hf hsum (mk M) = f M :=
  FreeAbelianGroup.lift_apply_of f M

end Lift

/-- The homomorphism from the oriented bordism group to the group of classes of manifolds under
the relation of being cobordant, which sends the class of a manifold to its class. -/
def toCobordismClassHom (d : ℕ) : BordismGroup d →+ CobordismClass d :=
  lift CobordismClass.mk (fun _ _ h => CobordismClass.mk_eq_mk_iff.2 h)
    fun M N => (CobordismClass.mk_add_mk M N).symm

/-- The homomorphism to the group of classes sends the class of a manifold to its class. -/
theorem toCobordismClassHom_mk (M : ClosedOrientedManifold d) :
    toCobordismClassHom d (mk M) = CobordismClass.mk M :=
  lift_mk _ _ _ M

/-- Two closed oriented manifolds have the same class in the oriented bordism group exactly when
they are cobordant. -/
theorem mk_eq_mk_iff {M N : ClosedOrientedManifold d} :
    mk M = mk N ↔ Nonempty (BordismB M N) := by
  refine ⟨fun h => ?_, mk_eq_mk⟩
  have h1 := congrArg (toCobordismClassHom d) h
  rw [toCobordismClassHom_mk, toCobordismClassHom_mk] at h1
  exact CobordismClass.mk_eq_mk_iff.1 h1

/-- The oriented bordism group is the group of classes of closed oriented manifolds under the
relation of being cobordant: the homomorphism that sends the class of a manifold to its class
is an isomorphism. -/
def toCobordismClass (d : ℕ) : BordismGroup d ≃+ CobordismClass d :=
  AddEquiv.ofBijective (toCobordismClassHom d) <| by
    refine ⟨fun x y h => ?_, fun c => ?_⟩
    · obtain ⟨M, rfl⟩ := exists_eq_mk x
      obtain ⟨N, rfl⟩ := exists_eq_mk y
      rw [toCobordismClassHom_mk, toCobordismClassHom_mk] at h
      exact mk_eq_mk (CobordismClass.mk_eq_mk_iff.1 h)
    · induction c using Quotient.inductionOn with
      | h M => exact ⟨mk M, toCobordismClassHom_mk M⟩

/-- The isomorphism onto the group of classes sends the class of a manifold to its class. -/
theorem toCobordismClass_mk (M : ClosedOrientedManifold d) :
    toCobordismClass d (mk M) = CobordismClass.mk M :=
  toCobordismClassHom_mk M

end BordismGroup

end BordismB

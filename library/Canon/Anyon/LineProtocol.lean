/-
Protocols of exchanges, charge measurements and ancillas on a line of identical anyons.
-/
import Canon.Anyon.MeasurementOnly.Measurement
import Canon.Anyon.MeasurementOnly.Points

/-!
# Adaptive protocols on a line of identical anyons

`N` anyons of one charge `x` stand on a line, and their states make up the orthogonal sum over
the total charges `c` of `Hom(c, x^⊗N)`. A protocol may exchange two neighbours, measure the
total charge of two neighbours, add ancillary anyons in a fusion-tree state of total charge `1`
and take away anyons that are known to be in a unit state of total charge `1`, choosing each step
from the outcomes obtained so far. An operation on some of the states of `N` anyons is implementable when a
protocol that halts with probability one leaves exactly the `N` anyons, in the image state up to
a phase.

## Main definitions

* `Anyon.IsFusionTreeState`: the states of a block with definite charges at all nodes of a
  fusion tree.
* `Anyon.LineOperation x`, `Anyon.LineOperation.effect`: the primitive operations and their
  effects.
* `Anyon.IsLineImplementable x N K W`: the map `W` of the subspace `K` is implementable.
* `Anyon.codeSpace`: the computational subspace of blocks of anyons of given total charge.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of a row of charges split after a first segment. -/
def appendIso : ∀ l l' : List C, chargeTensor (l ++ l') ≅ chargeTensor l ⊗ chargeTensor l'
  | [], l' => (λ_ (chargeTensor l')).symm
  | a :: l, l' => whiskerLeftIso a (appendIso l l') ≪≫
      (α_ a (chargeTensor l) (chargeTensor l')).symm

/-- A line of `j + k` copies of `x` split after the first `j`. -/
def lineSplit (x : C) (j k : ℕ) :
    chargeTensor (List.replicate (j + k) x) ≅
      chargeTensor (List.replicate j x) ⊗ chargeTensor (List.replicate k x) :=
  eqToIso (congrArg chargeTensor (List.replicate_add j k x)) ≪≫ appendIso _ _

/-- The product of the `N` charges at points on a line all carrying `x` is the line of `x`. -/
theorem chargeObj_const (x : C) (N : ℕ) :
    chargeObj (fun _ : Fin N => x) = chargeTensor (List.replicate N x) :=
  congrArg chargeTensor (List.ofFn_const N x)

/-- The morphism that puts a block of `k` anyons in the state `v` between the first `p` and the
last `q` anyons of a line. -/
def insertBlock (x : C) (p q : ℕ) {k : ℕ} (v : 𝟙_ C ⟶ chargeTensor (List.replicate k x)) :
    chargeTensor (List.replicate (p + q) x) ⟶ chargeTensor (List.replicate (p + (k + q)) x) :=
  (lineSplit x p q).hom ≫
    chargeTensor (List.replicate p x) ◁ ((λ_ _).inv ≫ v ▷ _ ≫ (lineSplit x k q).inv) ≫
    (lineSplit x p (k + q)).inv

/-- The product `f₁ ⊗ ⋯ ⊗ f_n` of states of `n` blocks of `m` anyons, from the product of their
charges `y` to the line of all their anyons. -/
def blockProduct (x y : C) (m : ℕ) :
    (n : ℕ) → (Fin n → (y ⟶ chargeTensor (List.replicate m x))) →
      (chargeTensor (List.replicate n y) ⟶ chargeTensor (List.replicate (n * m) x))
  | 0, _ => eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (Nat.zero_mul m).symm)
  | n + 1, f => (f 0 ⊗ₘ blockProduct x y m n (fun i => f i.succ)) ≫ (lineSplit x m (n * m)).inv ≫
      eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (by ring))

variable [BraidedCategory C]

/-- The exchange of the anyons at the places `i`, `i + 1` of a line of copies of `x`:
counterclockwise when `ε` is true, clockwise otherwise. -/
def lineExchange (x : C) {N : ℕ} (i : Fin (N - 1)) (ε : Bool) :
    chargeTensor (List.replicate N x) ⟶ chargeTensor (List.replicate N x) :=
  eqToHom (chargeObj_const x N).symm ≫
    braidMor (if ε then Braid.BraidGroup.σ i else (Braid.BraidGroup.σ i)⁻¹)
      (fun _ => x) (fun _ => x) (fun _ => rfl) ≫
    eqToHom (chargeObj_const x N)

end Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The computational subspace of `n` blocks of `m` anyons of charge `x`, each block of total
charge `y`, with total charge `c` through `t : c ⟶ y^⊗n`: the span of the states
`(f₁ ⊗ ⋯ ⊗ f_n) ∘ t` in the sector `c` of the states of the `n m` anyons, the image of
`Hom(y, x^⊗m)^⊗n`.

Convention: this is the source's encoding of two qutrits of four anyons `ε`, each of total charge `y`, for any numbers of blocks and anyons and any charges; for simple `y` and a unit state `t` the image is a copy of `Hom(y, x^⊗m)^⊗n`.

See more: cui-wang-universal-quantum-computation p.10
See more: standard textbooks -/
noncomputable def codeSpace (x y : C) (m n : ℕ) (c : SimpleClass C)
    (t : c.out ⟶ chargeTensor (List.replicate n y)) :
    Submodule ℂ (TotalState (chargeTensor (List.replicate (n * m) x))) :=
  letI := Classical.decEq (SimpleClass C)
  Submodule.span ℂ (Set.range fun f : Fin n → (y ⟶ chargeTensor (List.replicate m x)) =>
    (Pi.single c (t ≫ blockProduct x y m n f) :
      TotalState (chargeTensor (List.replicate (n * m) x))))

/-- The projection of the `j` anyons after the first `i` of `i + (j + l)` onto total charge `c`,
with the identities of the others. -/
noncomputable def intervalProj (x : C) (c : SimpleClass C) (i j l : ℕ) :
    chargeTensor (List.replicate (i + (j + l)) x) ⟶ chargeTensor (List.replicate (i + (j + l)) x) :=
  (lineSplit x i (j + l)).hom ≫
    chargeTensor (List.replicate i x) ◁ ((lineSplit x j l).hom ≫
      chargeProj c (chargeTensor (List.replicate j x)) ▷ chargeTensor (List.replicate l x) ≫
        (lineSplit x j l).inv) ≫
    (lineSplit x i (j + l)).inv

/-- In the state `v` of a block of `k` anyons, the `j` anyons after the first `i` have a definite
total charge. -/
def HasDefiniteCharge (x : C) {k : ℕ} {t : C} (v : t ⟶ chargeTensor (List.replicate k x))
    (i j : ℕ) : Prop :=
  ∃ (l : ℕ) (h : k = i + (j + l)) (c : SimpleClass C),
    v ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) h) ≫ intervalProj x c i j l =
      v ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) h)

/-- Some binary **fusion tree** on the `j` anyons after the first `i` has a definite charge at each
of its nodes in the state `v`: a single anyon is a tree, and two adjacent trees are joined at a
new node.

Convention: `v` is adjoint to the source's tree in `Hom(x^⊗k, t)`; a tree is any bracketing of the anyons in their order, its leaves included among the nodes; there is no tree on no anyons.

See more: cui-wang-universal-quantum-computation p.9
See more: rowell-wang-math-tqc p.31
See more: standard textbooks -/
inductive HasFusionTree (x : C) {k : ℕ} {t : C} (v : t ⟶ chargeTensor (List.replicate k x)) :
    ℕ → ℕ → Prop
  /-- One anyon, with a definite charge. -/
  | leaf {i : ℕ} (h : HasDefiniteCharge x v i 1) : HasFusionTree x v i 1
  /-- Two adjacent trees whose anyons together have a definite charge. -/
  | node {i j l : ℕ} (hl : HasFusionTree x v i j) (hr : HasFusionTree x v (i + j) l)
    (h : HasDefiniteCharge x v i (j + l)) : HasFusionTree x v i (j + l)

/-- A **fusion-tree state** of a block of `k` anyons of charge `x` with total charge `t`: a unit
state in which every edge of some binary fusion tree on the anyons, in their order on the line,
carries a definite charge, as in the pairing trees of a qudit and in the trees that fuse one
anyon after another.

Convention: `v` is adjoint to the source's tree in `Hom(x^⊗k, t)`; any bracketing in order is a tree; `t` is simple; for others, outside the source's domain, a unit state is that of `IsUnitState`; with multiplicities any unit vector of the given charges is allowed; the empty block has only the empty tree. In full: any bracketing of the anyons in order is a tree; `t` is simple, and for another `t`, outside the source's domain, a unit state is that of `Anyon.IsUnitState`; with fusion multiplicities any unit vector of the given charges is allowed.

See more: rowell-wang-math-tqc p.31
See more: standard textbooks
See more: cui-wang-universal-quantum-computation p.9 -/
def IsFusionTreeState (x : C) {k : ℕ} {t : C} (v : t ⟶ chargeTensor (List.replicate k x)) : Prop :=
  IsUnitState v ∧ (k = 0 ∨ HasFusionTree x v 0 k)

/-- A **primitive operation** of topological quantum computation on a line of anyons of charge
`x`, with the number of anyons on which it acts: exchanging two neighbours in either direction
(transporting one around the other), measuring the collective charge of two neighbours, creating
a block of ancillary anyons in a fusion-tree state of total charge `1`, and taking away a block
of anyons known to be in some unit state of total charge `1`, unentangled with the others.

Convention: the primitives are creation, charge measurement, transport and, where the source is silent, disposal, all on a line; measurement is of neighbours only and transport by single exchanges; blocks are created in fusion-tree states of total charge `1`, as from the vacuum; a block in any known unit state of total charge `1`, a fusion-tree state or not, may be removed, so removals include states that no single creation gives.

See more: bfn-measurement-only-topological p.1
See more: standard textbooks -/
inductive LineOperation (x : C)
  /-- Exchange the anyons at `i`, `i + 1` of `N`, counterclockwise when `ε` is true. -/
  | exchange (N : ℕ) (i : Fin (N - 1)) (ε : Bool)
  /-- Measure the total charge of the anyons at `i`, `i + 1` of `N`. -/
  | measure (N : ℕ) (i : Fin (N - 1))
  /-- Add `k` anyons in the state `v` after the first `p` of `p + q`. -/
  | create (p q : ℕ) {k : ℕ} (v : 𝟙_ C ⟶ chargeTensor (List.replicate k x))
      (hv : IsFusionTreeState x v)
  /-- Take away the `k` anyons after the first `p` of `p + (k + q)`, which are in the state `v`. -/
  | remove (p q : ℕ) {k : ℕ} (v : 𝟙_ C ⟶ chargeTensor (List.replicate k x)) (hv : IsUnitState v)

/-- The states of lines of any number of anyons of charge `x`: a state of the total charges for
each number. -/
abbrev LineState (x : C) : Type (max u v) :=
  ∀ N : ℕ, TotalState (chargeTensor (List.replicate N x))

/-- The squared norm of a state of lines, the orthogonal sum over the numbers of anyons.

Convention: where infinitely many numbers have non-zero states, outside the source's domain, the value is `0` by default. -/
noncomputable def lineNormSq {x : C} (Φ : LineState x) : ℝ :=
  ∑ᶠ N, totalNormSq (Φ N)

variable [BraidedCategory C]

open Classical in
/-- The effect on the states of lines of an operation with the recorded outcome `c`: for a
measurement, which is projective, the projection of the two anyons onto collective charge `c`,
and for the other operations, whose only outcome is recorded as the unit charge, the exchange,
the creation of the block, or its adjoint. States of another number of anyons go to `0`.

Convention: a measurement has one outcome for each charge; the effect is unnormalised, so its squared norm is the probability of the outcome; removal keeps all probability only where the block is in its state; outcomes an operation cannot give have effect `0`.

See more: bfn-measurement-only-topological p.1
See more: standard textbooks -/
noncomputable def LineOperation.effect {x : C} :
    LineOperation x → SimpleClass C → LineState x → LineState x
  | .exchange N i ε, c, Φ =>
    if c = SimpleClass.unit ℂ C then Pi.single N (applyTotal (lineExchange x i ε) (Φ N)) else 0
  | .measure N i, c, Φ => Pi.single N (applyTotal (adjacentProj c i.val (List.replicate N x)) (Φ N))
  | .create p q v _, c, Φ =>
    if c = SimpleClass.unit ℂ C then
      Pi.single _ (applyTotal (insertBlock x p q v) (Φ (p + q))) else 0
  | .remove p q (k := k) v _, c, Φ =>
    if c = SimpleClass.unit ℂ C then
      Pi.single _ (applyTotal (dagger (insertBlock x p q v)) (Φ (p + (k + q)))) else 0

open Classical in
/-- The map `W` of a subspace `K` of the states of `N` anyons of charge `x` is **implementable**:
an adaptive protocol of primitive operations, started in any unit state `ψ` of `K`, halts with
total probability `1`, and on every record of outcomes on which it halts with non-zero
probability leaves exactly `N` anyons in the unit state `W ψ` up to a phase, the unnormalised
state of the record being a multiple of it.

Convention: exact, up to a phase; the `N` anyons left are identical and are read as the computational ones in their order on the line; as records are finite, probability `1` of halting includes that no probability is lost by a removal.

See more: bfn-measurement-only-topological p.1
See more: standard textbooks -/
def IsLineImplementable (x : C) (N : ℕ)
    (K : Submodule ℂ (TotalState (chargeTensor (List.replicate N x))))
    (W : K → K) : Prop :=
  ∃ P : AdaptiveProtocol (LineOperation x) (SimpleClass C),
    ∀ ψ : K, totalNormSq (ψ : TotalState (chargeTensor (List.replicate N x))) = 1 →
      totalNormSq (W ψ : TotalState (chargeTensor (List.replicate N x))) = 1 ∧
      HasSum (fun h : {h : List (SimpleClass C) // P.next h = none} =>
          lineNormSq (P.applyHistory LineOperation.effect h.1
            (Pi.single N (ψ : TotalState (chargeTensor (List.replicate N x)))))) 1 ∧
        ∀ h : List (SimpleClass C), P.next h = none →
          ∃ a : ℂ, P.applyHistory LineOperation.effect h
              (Pi.single N (ψ : TotalState (chargeTensor (List.replicate N x)))) =
            a • Pi.single N (W ψ : TotalState (chargeTensor (List.replicate N x)))

end Anyon

import Canon.FoamCategories.Webster.GapSkip
import Canon.FoamCategories.Webster.DerivedTensor
import Canon.Lemmas.GradedModule.TensorGrading
import Canon.Lemmas.GradedModule.SimpleQuotient

/-!
# The bimodule of a coevaluation

Let `λ⁺` be a sequence of weights with `μ`, `μ*` in the places `j`, `j + 1` and let `λ` be the
sequence of the others. Webster's bimodule `K̃` is spanned by the Stendhal diagrams with one red cap
that joins the ends `μ` and `μ*` at the bottom, a grey box standing for an element of `L_μ` at its
maximum, modulo local relations and the relations that let a black strand pass under the cap. It has
`T̃^λ` at the top and `T̃^{λ⁺}` at the bottom. The bimodule `K` of a coevaluation is its quotient by
the violated diagrams, with `T^λ` at the top and `T^{λ⁺}` at the bottom.

Both are given here by a generator and relations, `K̃` over `T̃^λ ⊗ T̃^{λ⁺}` and `K` over
`T^λ ⊗ T^{λ⁺}`: the element `a ⊗ z` takes the generator `G` to `a G z'`, with `z'` the reflection
of `z`.

## Main definitions

* `FoamCat.Webster.CapPlace`: the places of the maximum of the cap.
* `FoamCat.Webster.insertTriple`, `FoamCat.Webster.Stendhal.insertDiagram`: what is placed below
  the maximum of a cap; `FoamCat.Webster.insertDiagram` is its class in `T^{λ⁺}`.
* `FoamCat.Webster.capScalar`: the scalar of a strand that passes under the cap.
* `FoamCat.Webster.IsStendhalCapRelation`: the relations on the generator of `K̃`.
* `FoamCat.Webster.IsCapRelation`: the relations on the generator of `K`, the classes of those.
* `FoamCat.Webster.coevaluationBimodule`: the bimodule, as a graded left module over
  `T^λ ⊗ T^{λ⁺}`.
* `FoamCat.Webster.cupBimodule`, `FoamCat.Webster.capBimodule`: it as a bimodule, and its
  reflection.

## Main statements

* `FoamCat.Webster.IsCapRelation.unit` to `FoamCat.Webster.IsCapRelation.fromRight`: the relations
  of `K` written out over `T^λ ⊗ T^{λ⁺}`; by `FoamCat.Webster.IsCapRelation.cases` there are no
  others.
-/

universe u v
namespace FoamCat.Webster
open KLR KLR.CupCap QuantumGroup CategoryTheory
open KLRAlgebra (Seq)
open scoped TensorProduct

variable {I : Type u} {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1))

/-- The labels of the two red ends of the cap. -/
abbrev capPair : Fin 2 → I → ℕ := ![lamPlus j.castSucc, lamPlus j.succ]

/-- A place of the maximum of the cap: an arrangement of the strands above it and the number of
black strands on the left of the maximum, which lies between the red strands `j - 1` and `j` of
the arrangement. -/
def CapPlace (ν : Multiset I) : Type u :=
  {x : StendhalTriple (lamPlus ∘ gapSkip j) ν × Fin (Multiset.card ν + 1) //
    ∀ m : Fin l, ((m : ℕ) < j → x.1.kappa m ≤ x.2) ∧ ((j : ℕ) ≤ m → x.2 ≤ x.1.kappa m)}

variable {lamPlus j} {ν g : Multiset I}

/-- The arrangement of the strands above the cap. -/
abbrev CapPlace.triple (x : CapPlace lamPlus j ν) : StendhalTriple (lamPlus ∘ gapSkip j) ν := x.1.1

/-- The number of black strands on the left of the maximum. -/
abbrev CapPlace.pos (x : CapPlace lamPlus j ν) : ℕ := x.1.2

/-- The labels of the black strands below the cap, when the strands of `s` leave its maximum. -/
def insertList (x : CapPlace lamPlus j ν) (s : Seq g) : List I :=
  (List.ofFn x.triple.seq.1).take x.pos ++ List.ofFn s.1 ++ (List.ofFn x.triple.seq.1).drop x.pos

/-- The labels below the cap are those above and those of the cap. -/
theorem coe_insertList (x : CapPlace lamPlus j ν) (s : Seq g) :
    (insertList x s : Multiset I) = ν + g := by
  have h1 : ((List.ofFn x.triple.seq.1 : List I) : Multiset I) = ν :=
    (Fin.univ_val_map x.triple.seq.1).symm.trans x.triple.seq.2
  have h2 : ((List.ofFn s.1 : List I) : Multiset I) = g :=
    (Fin.univ_val_map s.1).symm.trans s.2
  rw [insertList, ← Multiset.coe_add, ← Multiset.coe_add, h2, add_right_comm, Multiset.coe_add,
    List.take_append_drop, h1]

/-- The sequence with the labels of a list. -/
def seqOfList (L : List I) (h : (L : Multiset I) = ν) : Seq ν :=
  ⟨fun i => L.get (i.cast (by rw [← h, Multiset.coe_card])), by
    subst h
    rw [Fin.univ_val_map]
    exact congrArg _ (List.ofFn_get L)⟩

/-- The number of black strands on the left of a red strand after inserting. -/
def insertKappa (x : CapPlace lamPlus j ν) (s : StendhalTriple (capPair lamPlus j) g)
    (r : Fin (l + 2)) : ℕ :=
  if h : (r : ℕ) < j then x.triple.kappa ⟨r, by omega⟩
  else if h1 : (r : ℕ) ≤ j + 1 then x.pos + s.kappa ⟨r - j, by omega⟩
  else (x.triple.kappa ⟨r - 2, by omega⟩ : ℕ) + Multiset.card g

/-- The positions of the red strands below the cap are in range. -/
theorem insertKappa_le (x : CapPlace lamPlus j ν) (s : StendhalTriple (capPair lamPlus j) g)
    (r : Fin (l + 2)) : insertKappa x s r < Multiset.card (ν + g) + 1 := by
  rw [Multiset.card_add, insertKappa]
  split_ifs with h h1
  · have := (x.triple.kappa ⟨r, by omega⟩).isLt; omega
  · have := (s.kappa ⟨r - j, by omega⟩).isLt
    have := x.1.2.isLt
    show (x.1.2 : ℕ) + _ < _
    omega
  · have := (x.triple.kappa ⟨r - 2, by omega⟩).isLt; omega

/-- The red strands below the cap keep their order. -/
theorem insertKappa_mono (x : CapPlace lamPlus j ν) (s : StendhalTriple (capPair lamPlus j) g) :
    Monotone (insertKappa x s) := by
  intro r r' hr
  have hr' : (r : ℕ) ≤ r' := hr
  have key : ∀ m : Fin l, ((m : ℕ) < j → (x.triple.kappa m : ℕ) ≤ x.pos) ∧
      ((j : ℕ) ≤ m → x.pos ≤ (x.triple.kappa m : ℕ)) := fun m =>
    ⟨fun h => (x.2 m).1 h, fun h => (x.2 m).2 h⟩
  have kmono : ∀ {a b : Fin l}, (a : ℕ) ≤ b → (x.triple.kappa a : ℕ) ≤ x.triple.kappa b :=
    fun h => x.triple.kappa.monotone h
  simp only [insertKappa]
  split_ifs with a b c d e f
  · exact kmono hr'
  · exact ((key _).1 a).trans (Nat.le_add_right _ _)
  · exact (((key ⟨r, by omega⟩).1 a).trans ((key ⟨r' - 2, by omega⟩).2 (by simp; omega))).trans
      (Nat.le_add_right _ _)
  all_goals first
    | omega
    | exact Nat.add_le_add_left (s.kappa.monotone (show (⟨_, _⟩ : Fin 2) ≤ ⟨_, _⟩ from by simp; omega)) _
    | exact Nat.add_le_add ((key _).2 (by simp; omega)) (Nat.le_of_lt_succ (s.kappa _).isLt)
    | exact Nat.add_le_add_right (kmono (by simp; omega)) _

/-- The arrangement of all the strands below a cap with its maximum at `x`, when the red and
black strands that leave the maximum are arranged as in `s`: they are inserted at the place of the
maximum, the other strands keeping their order. Read from the left, the strands are those of `x` on
the left of the maximum, then those of `s`, then the other ones of `x`
(`FloerLinks.Webster.word_insertTriple`).

See more: webster-knot-invariants-higher-rep p.76
Convention: for any arrangement s of the two red ends and of the labels g between and beside them, not only for that of i^μ. -/
def insertTriple (x : CapPlace lamPlus j ν) (s : StendhalTriple (capPair lamPlus j) g) :
    StendhalTriple lamPlus (ν + g) where
  seq := seqOfList (insertList x s.seq) (coe_insertList x s.seq)
  kappa := ⟨fun r => ⟨insertKappa x s r, insertKappa_le x s r⟩, fun _ _ h => insertKappa_mono x s h⟩

section Algebra

variable {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) {n : ℕ}
  (lam : Fin n → I → ℕ)

/-- In `T̃^λ`: the dot on the black strand in the place `b`, for all arrangements at once; `0` if
there is no such strand. -/
noncomputable def Stendhal.dotAt (b : ℕ) : StendhalAlgebra Q lam ν :=
  if h : b < Multiset.card ν then ∑ᶠ s : StendhalTriple lam ν, StendhalAlgebra.dot Q lam ⟨b, h⟩ s
  else 0

/-- In `T̃^λ`: the crossing of the black strands in the places `b` and `b + 1`, for all arrangements
in which they are neighbours; `0` if there are no such strands. -/
noncomputable def Stendhal.crossAt (b : ℕ) : StendhalAlgebra Q lam ν :=
  if h : b < Multiset.card ν - 1 then
    ∑ᶠ s : {s : StendhalTriple lam ν // s.Adjacent ⟨b, h⟩},
      StendhalAlgebra.cross Q lam ⟨b, h⟩ s.1 s.2
  else 0

/-- In `T̃^λ`: all the crossings of the `m`-th red strand with a black strand next to it. -/
noncomputable def Stendhal.redAt (m : Fin n) : StendhalAlgebra Q lam ν :=
  ∑ᶠ s : {s : StendhalTriple lam ν × StendhalTriple lam ν // s.1.Step m s.2},
    (StendhalAlgebra.up Q lam s.2 + StendhalAlgebra.down Q lam s.2)

/-- The dot on the black strand in the place `b`, for all arrangements at once; `0` if there is
no such strand. -/
noncomputable def dotAt (b : ℕ) : TensorProductAlgebra Q lam ν :=
  if h : b < Multiset.card ν then
    ∑ᶠ s : StendhalTriple lam ν, TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam ⟨b, h⟩ s)
  else 0

/-- The crossing of the black strands in the places `b` and `b + 1`, for all arrangements in
which they are neighbours; `0` if there are no such strands. -/
noncomputable def crossAt (b : ℕ) : TensorProductAlgebra Q lam ν :=
  if h : b < Multiset.card ν - 1 then
    ∑ᶠ s : {s : StendhalTriple lam ν // s.Adjacent ⟨b, h⟩},
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam ⟨b, h⟩ s.1 s.2)
  else 0

/-- All the crossings of the `m`-th red strand with a black strand next to it. -/
noncomputable def redAt (m : Fin n) : TensorProductAlgebra Q lam ν :=
  ∑ᶠ s : {s : StendhalTriple lam ν × StendhalTriple lam ν // s.1.Step m s.2},
    (TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam s.2) +
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam s.2))

/-- The class of a dot. -/
@[simp]
theorem Stendhal.mk_dotAt (b : ℕ) :
    TensorProductAlgebra.mk Q lam (Stendhal.dotAt (ν := ν) Q lam b) = Webster.dotAt Q lam b := by
  unfold Stendhal.dotAt Webster.dotAt
  split_ifs
  · exact (TensorProductAlgebra.mk Q lam).toAddMonoidHom.map_finsum (Set.toFinite _)
  · exact map_zero _

/-- The class of a crossing of black strands. -/
@[simp]
theorem Stendhal.mk_crossAt (b : ℕ) :
    TensorProductAlgebra.mk Q lam (Stendhal.crossAt (ν := ν) Q lam b) =
      Webster.crossAt Q lam b := by
  unfold Stendhal.crossAt Webster.crossAt
  split_ifs
  · exact (TensorProductAlgebra.mk Q lam).toAddMonoidHom.map_finsum (Set.toFinite _)
  · exact map_zero _

/-- The classes of several crossings of black strands. -/
@[simp]
theorem Stendhal.mk_comp_crossAt (f : ℕ → ℕ) :
    (TensorProductAlgebra.mk Q lam ∘ fun i => Stendhal.crossAt (ν := ν) Q lam (f i)) =
      fun i => Webster.crossAt Q lam (f i) :=
  funext fun i => Stendhal.mk_crossAt Q lam (f i)

/-- The class of the crossings with a red strand. -/
@[simp]
theorem Stendhal.mk_redAt (m : Fin n) :
    TensorProductAlgebra.mk Q lam (Stendhal.redAt (ν := ν) Q lam m) = Webster.redAt Q lam m :=
  ((TensorProductAlgebra.mk Q lam).toAddMonoidHom.map_finsum (Set.toFinite _)).trans
    (finsum_congr fun _ => map_add _ _ _)

end Algebra

/-- The grading of a tensor product of two algebras by the sum of the degrees. -/
noncomputable abbrev sumGrading {k : Type v} [Field k] {A B : Type*} [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (P : ℤ → Submodule k A) (R : ℤ → Submodule k B) :
    ℤ → Submodule k (A ⊗[k] B) :=
  Submodule.tensorGrading P R

section Coevaluation

variable [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) (w : List I)

/-- The black labels of the strands that leave the maximum of the cap. -/
abbrev capContent (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) : Multiset I :=
  content C w (lamPlus j.castSucc)

variable {C Q D w}

/-- The image in `T̃^{λ⁺}` of a generating diagram of `T̃^{(μ, μ*)}` below the maximum at `x`. -/
noncomputable def Stendhal.insertGen (x : CapPlace lamPlus j ν) :
    StendhalAlgebra.Gen (capPair lamPlus j) g → StendhalAlgebra Q lamPlus (ν + g) :=
  Sum.elim (fun s => StendhalAlgebra.idem Q lamPlus (insertTriple x s))
    (Sum.elim
      (fun y => Stendhal.dotAt Q lamPlus (x.pos + y.1) *
        StendhalAlgebra.idem Q lamPlus (insertTriple x y.2))
      (Sum.elim
        (fun y => Stendhal.crossAt Q lamPlus (x.pos + y.1.1) *
          StendhalAlgebra.idem Q lamPlus (insertTriple x y.1.2))
        (Sum.elim
          (fun y => StendhalAlgebra.idem Q lamPlus (insertTriple x y.1.2.2) *
            Stendhal.redAt Q lamPlus ⟨j + y.1.1, by omega⟩ *
            StendhalAlgebra.idem Q lamPlus (insertTriple x y.1.2.1))
          fun y => StendhalAlgebra.idem Q lamPlus (insertTriple x y.1.2.1) *
            Stendhal.redAt Q lamPlus ⟨j + y.1.1, by omega⟩ *
            StendhalAlgebra.idem Q lamPlus (insertTriple x y.1.2.2))))

/-- A combination of diagrams of `T̃^{(μ, μ*)}` placed below the maximum of the cap at `x`, as an
element of `T̃^{λ⁺}`, before violated diagrams are killed: the algebra map that sends each
generating diagram to the one with all the strands outside added, straight. Cut by the idempotent of
the arrangements below the maximum, it is a map of algebras on `T̃^{(μ, μ*)}`
(`FoamCat.Webster.Stendhal.exists_hom_insertDiagram`). Below the cap it depends only on the class in
`T̃^{(μ, μ*)}` (`FoamCat.Webster.Stendhal.capTensor_insertDiagram_congr`).

See more: webster-knot-invariants-higher-rep p.76
Convention: on formal combinations of words in the generating diagrams, before the relations of T̃^{(μ, μ*)}; cut by the idempotent of the arrangements below the maximum it respects them, uncut it does not send their unit there; the two red ends are the strands j, j + 1 at the bottom. -/
noncomputable def Stendhal.insertDiagram (x : CapPlace lamPlus j ν) :
    FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) g) →ₐ[k]
      StendhalAlgebra Q lamPlus (ν + g) :=
  FreeAlgebra.lift k (Stendhal.insertGen x)

/-- The image of a generating diagram of `T^{(μ, μ*)}` below the maximum at `x`. -/
noncomputable def insertGen (x : CapPlace lamPlus j ν) :
    StendhalAlgebra.Gen (capPair lamPlus j) g → TensorProductAlgebra Q lamPlus (ν + g) :=
  Sum.elim (fun s => TensorProductAlgebra.idem Q lamPlus (insertTriple x s))
    (Sum.elim
      (fun y => dotAt Q lamPlus (x.pos + y.1) *
        TensorProductAlgebra.idem Q lamPlus (insertTriple x y.2))
      (Sum.elim
        (fun y => crossAt Q lamPlus (x.pos + y.1.1) *
          TensorProductAlgebra.idem Q lamPlus (insertTriple x y.1.2))
        (Sum.elim
          (fun y => TensorProductAlgebra.idem Q lamPlus (insertTriple x y.1.2.2) *
            redAt Q lamPlus ⟨j + y.1.1, by omega⟩ *
            TensorProductAlgebra.idem Q lamPlus (insertTriple x y.1.2.1))
          fun y => TensorProductAlgebra.idem Q lamPlus (insertTriple x y.1.2.1) *
            redAt Q lamPlus ⟨j + y.1.1, by omega⟩ *
            TensorProductAlgebra.idem Q lamPlus (insertTriple x y.1.2.2))))

/-- A combination of diagrams of `T^{(μ, μ*)}` placed below the maximum of the cap at `x`, as an
element of the algebra at the bottom: the algebra map that sends each generating diagram to the
one with all the strands outside added, straight. Cut by the idempotent of the arrangements below
the maximum, it is a map of algebras on `T̃^{(μ, μ*)}`
(`FloerLinks.Webster.InsertDescent.exists_hom_insertDiagram`). Below the cap it depends only on
the class in `T̃^{(μ, μ*)}` (`FloerLinks.Webster.InsertDescent.capTensor_insertDiagram_congr`).

See more: webster-knot-invariants-higher-rep p.76
Convention: on formal combinations of words in the generating diagrams, before the relations of T^{(μ, μ*)}; cut by the idempotent of the arrangements below the maximum it respects their local relations, uncut it does not send their unit there; the two red ends are the strands j, j + 1 at the bottom. -/
noncomputable def insertDiagram (x : CapPlace lamPlus j ν) :
    FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) g) →ₐ[k]
      TensorProductAlgebra Q lamPlus (ν + g) :=
  FreeAlgebra.lift k (insertGen x)

omit [Fintype I] [DecidableEq I] in
/-- The class of what is placed below the maximum. -/
@[simp]
theorem Stendhal.mk_insertDiagram (x : CapPlace lamPlus j ν)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) g)) :
    TensorProductAlgebra.mk Q lamPlus (Stendhal.insertDiagram x v) = Webster.insertDiagram x v := by
  refine AlgHom.congr_fun
    (φ₁ := (TensorProductAlgebra.mk Q lamPlus).comp (Stendhal.insertDiagram x))
    (FreeAlgebra.hom_ext (funext fun g => ?_)) v
  rcases g with s | y | y | y | y <;>
    simp [Stendhal.insertDiagram, Stendhal.insertGen, Webster.insertDiagram, Webster.insertGen,
      TensorProductAlgebra.idem]

variable (C Q w) in
/-- The idempotent of `T̃^{λ⁺}` of the arrangements below the maximum at `x` in which the strands
that leave it stand between the two red ends. -/
noncomputable def Stendhal.capIdem (x : CapPlace lamPlus j ν) :
    StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j) :=
  ∑ᶠ s : {s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j) //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (capContent C w lamPlus j)},
    StendhalAlgebra.idem Q lamPlus (insertTriple x s.1)

variable (C Q w) in
/-- The idempotent of the arrangements below the maximum at `x` in which the strands that leave
it stand between the two red ends. -/
noncomputable def capIdem (x : CapPlace lamPlus j ν) :
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) :=
  ∑ᶠ s : {s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j) //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (capContent C w lamPlus j)},
    TensorProductAlgebra.idem Q lamPlus (insertTriple x s.1)

/-- The black strands in the places `b` and `b + 1` above the cap are on the same side of its
maximum. -/
abbrev CapPlace.SameSide (x : CapPlace lamPlus j ν) (b : ℕ) : Prop := b + 1 ≠ x.pos

/-- From `x` to `y` the maximum moves to the right past the black strand in the place `b`. -/
abbrev CapPlace.Passes (x y : CapPlace lamPlus j ν) (b : ℕ) : Prop := x.pos = b ∧ y.pos = b + 1

/-- The place of a black strand below the cap, from its place above it. -/
def outerPlace (x : CapPlace lamPlus j ν) (g : Multiset I) (b : ℕ) : ℕ :=
  if b < x.pos then b else b + Multiset.card g

variable (C Q w) in
/-- The element of `T̃^λ ⊗ T̃^{λ⁺}` that takes the generator to `a G z`, for the cap `G` with its
maximum at `x`. -/
noncomputable def Stendhal.capTensor (a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (x : CapPlace lamPlus j ν) (z : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j) :=
  (a * StendhalAlgebra.idem Q _ x.triple) ⊗ₜ
    StendhalAlgebra.flip Q lamPlus (Stendhal.capIdem C Q w x * z)

variable (C Q w) in
/-- The element of `T^λ ⊗ T^{λ⁺}` that takes the generator to `a G z`, for the cap `G` with its
maximum at `x`. -/
noncomputable def capTensor (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (x : CapPlace lamPlus j ν) (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) :=
  (a * TensorProductAlgebra.idem Q _ x.triple) ⊗ₜ
    TensorProductAlgebra.flip Q lamPlus (capIdem C Q w x * z)

variable (C Q w) in
/-- The scalar `(-1) ^ g_i ∏ t_im ^ g_m`, over `m ≠ i`, of (7.27), for the label `i` of the strand
that passes under the cap. For `w` reduced for `w₀` and a cap from `μ` to `μ*` Lemma 7.16 holds for
this scalar and for no other (`FoamCat.Webster.Stendhal.capTensor_capLoop_sub_mem_iff`); with the
printed one it fails in general as we read it
(`FoamCat.Webster.Stendhal.exists_capTensor_capLoop_sub_printed_notMem`). The bimodule `K` does not
depend on it, since (7.27) follows from the other relations
(`FoamCat.Webster.fromLeft_mem_of_fromRight`, `FoamCat.Webster.exists_equiv_coevaluationBimodule`).
Here `g_m` is the number of strands with label `m` that leave the maximum and `t_im` is the
coefficient of `u ^ (-c_im)` in `Q_im`.

See more: webster-knot-invariants-higher-rep p.77
See more: webster-knot-invariants-higher-rep p.8
See more: webster-knot-invariants-higher-rep p.31
Convention: (7.27) prints t_ij with j the moving label, which we read as a likely misprint: a strand i pulled across a strand m of the cap leaves by Q_im(u, v), u its dot, the coefficient t_im of u^(-c_im) (p.8, p.31), so t_im is used, equal to the printed one if t is symmetric; w a reduced word of w₀, other words a default. -/
noncomputable def capScalar (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (i : I) : k :=
  ((capContent C w lamPlus j).map fun m =>
    if m = i then -1 else (Q i m).coeff (Finsupp.single 0 (-C.cartan i m).toNat)).prod

variable [Fact (IsParameterPolynomials C Q)]

variable (C Q D w) in
/-- The element of `L_μ` given by a combination of diagrams of `T̃^{(μ, μ*)}`, which acts on the
generator through the reflection. -/
noncomputable def boxElement
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j))) :
    pairModule C Q D w (lamPlus j.castSucc) (lamPlus j.succ) :=
  Submodule.mkQ (Submodule.span (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))
      (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ) :
        Set (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))))
    (TensorProductAlgebra.mk Q _
      (StendhalAlgebra.flip Q (capPair lamPlus j) (StendhalAlgebra.mk Q _ v)))

variable (C Q D w) in
/-- The relations on the generator of Webster's `K̃`, as elements of `T̃^λ ⊗ T̃^{λ⁺}` that kill it,
the second factor acting on the right through the reflection. They kill a diagram of the strands
that leave the maximum only if it is zero in `L_μ`
(`FurtherNotions.Webster.capTensor_insertDiagram_mem_iff`). In `K` the one with a scalar, (7.27),
follows from (7.28) and those of the box (`FoamCat.Webster.fromLeft_mem_of_fromRight`). With any
other scalar `K` would be zero for one strand
(`FurtherNotions.WebsterCapScalar.eq_top_of_ne_capScalar`). The relation that kills violated strands is
not imposed, and the scale `D` of the grading plays no part. The source's case has `λ⁺_(j+1)` the
dual of `λ⁺_j`; other pairs are a default by the same formulas.

See more: webster-knot-invariants-higher-rep p.77
See more: webster-knot-invariants-higher-rep p.76
Convention: x G z = x ⊗ reflected z; G sums all caps with v = 1; box relation: v = 0 in L_μ; (7.27)'s scalar read as (-1)^(g_i) ∏_(m≠i) t_im^(g_m), i moving, as (2.6e) forces: with the printed t_mi K̃ collapses if t_mi ≠ t_im; (7.28)'s is 1; w fixed reduced for w₀, μ* in place j+1, else defaults; D idle. -/
inductive IsStendhalCapRelation : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j) → Prop
  /-- The generator is the sum of the caps with their maximum at all the places. -/
  | unit : IsStendhalCapRelation (1 - ∑ᶠ x : CapPlace lamPlus j ν, Stendhal.capTensor C Q w 1 x 1)
  /-- The strands that leave the maximum act on `L_μ`. -/
  | box (x : CapPlace lamPlus j ν)
      (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j)))
      (hv : boxElement C Q D w v = 0) :
      IsStendhalCapRelation (Stendhal.capTensor C Q w 1 x (Stendhal.insertDiagram x v))
  /-- A dot outside the cap moves along its strand past the height of the maximum. -/
  | dot (x : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν)) :
      IsStendhalCapRelation
        (Stendhal.capTensor C Q w (StendhalAlgebra.dot Q _ b x.triple) x 1 -
          Stendhal.capTensor C Q w 1 x
            (Stendhal.dotAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) *
              Stendhal.capIdem C Q w x))
  /-- A crossing of black strands on one side of the cap moves past the height of the
  maximum. -/
  | cross (x y : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν - 1))
      (h : x.triple.Adjacent b) (hy : y.triple = x.triple.swap b) (hpos : y.pos = x.pos)
      (hb : (b : ℕ) + 1 ≠ x.pos) :
      IsStendhalCapRelation
        (Stendhal.capTensor C Q w (StendhalAlgebra.cross Q _ b x.triple h) x 1 -
          Stendhal.capTensor C Q w 1 y
            (Stendhal.crossAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) *
              Stendhal.capIdem C Q w x))
  /-- A crossing towards the left of a black and a red strand moves past the height of the
  maximum. -/
  | up (x y : CapPlace lamPlus j ν) (m : Fin l) (h : x.triple.Step m y.triple)
      (hpos : y.pos = x.pos) :
      IsStendhalCapRelation
        (Stendhal.capTensor C Q w (StendhalAlgebra.up Q _ h) x 1 -
          Stendhal.capTensor C Q w 1 y
            (Stendhal.redAt Q lamPlus (gapSkip j m) * Stendhal.capIdem C Q w x))
  /-- A crossing towards the right of a black and a red strand moves past the height of the
  maximum. -/
  | down (x y : CapPlace lamPlus j ν) (m : Fin l) (h : x.triple.Step m y.triple)
      (hpos : y.pos = x.pos) :
      IsStendhalCapRelation
        (Stendhal.capTensor C Q w (StendhalAlgebra.down Q _ h) y 1 -
          Stendhal.capTensor C Q w 1 x
            (Stendhal.redAt Q lamPlus (gapSkip j m) * Stendhal.capIdem C Q w y))
  /-- The strand on the left of the maximum that crosses under the cap to its right is the
  strand on the right of the maximum, times the scalar. -/
  | fromLeft (x y : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν))
      (hy : y.triple = x.triple) (hp : y.pos = b ∧ x.pos = b + 1)
      (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j))) :
      IsStendhalCapRelation
        (Stendhal.capTensor C Q w 1 x
            (Stendhal.insertDiagram x v * (Stendhal.redAt Q lamPlus j.castSucc *
              ((List.range (Multiset.card (capContent C w lamPlus j))).map
                fun i => Stendhal.crossAt Q lamPlus (y.pos + i)).prod *
              Stendhal.redAt Q lamPlus j.succ * Stendhal.capIdem C Q w y)) -
          capScalar C Q w lamPlus j (x.triple.seq b) •
            Stendhal.capTensor C Q w 1 y (Stendhal.insertDiagram y v))
  /-- The strand on the right of the maximum that crosses under the cap to its left is the
  strand on the left of the maximum. -/
  | fromRight (x y : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν))
      (hy : y.triple = x.triple) (hp : x.pos = b ∧ y.pos = b + 1)
      (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j))) :
      IsStendhalCapRelation
        (Stendhal.capTensor C Q w 1 x
            (Stendhal.insertDiagram x v * (Stendhal.redAt Q lamPlus j.succ *
              ((List.range (Multiset.card (capContent C w lamPlus j))).reverse.map
                fun i => Stendhal.crossAt Q lamPlus (x.pos + i)).prod *
              Stendhal.redAt Q lamPlus j.castSucc * Stendhal.capIdem C Q w y)) -
          Stendhal.capTensor C Q w 1 y (Stendhal.insertDiagram y v))

variable (C Q w) in
/-- The quotient map from `T̃^λ ⊗ T̃^{λ⁺}` onto `T^λ ⊗ T^{λ⁺}`, which kills the violated diagrams
above and below the cap. -/
noncomputable abbrev killViolated (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1))
    (ν : Multiset I) :
    StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j) →ₐ[k]
      TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) :=
  Algebra.TensorProduct.map (TensorProductAlgebra.mk Q _) (TensorProductAlgebra.mk Q _)

variable (C Q D w) in
/-- The relations on the generator of the bimodule `K` of a coevaluation, as elements of
`T^λ ⊗ T^{λ⁺}` that kill it: the classes of the relations of `K̃`, as `K` is the quotient of `K̃` by
the violated diagrams. They are (7.27) and the relations without a scalar
(`FoamCat.Webster.isCapRelation_iff`). Those other than (7.27), the one with a scalar, give the same
`K` (`FoamCat.Webster.span_isCapRelation_eq`). The scale `D` of the grading plays no part. The
source's case has `λ⁺_(j+1)` the dual of `λ⁺_j`; other pairs are a default by the same formulas.

See more: webster-knot-invariants-higher-rep p.76
See more: webster-knot-invariants-higher-rep p.77
See more: webster-knot-invariants-higher-rep p.81
Convention: K = K̃ modulo violated diagrams (p.81), over T; x G z = x ⊗ reflected z; G sums all caps, v = 1; box: v = 0 in L_μ; (7.27)'s scalar has t_im^(g_m), i moving, as (2.6e) forces: with the printed t_mi K̃ collapses if t_mi ≠ t_im; (7.28)'s is 1; w reduced for w₀, μ* in place j+1, else defaults; D idle. -/
def IsCapRelation (z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) : Prop :=
  ∃ y, IsStendhalCapRelation C Q D w y ∧ killViolated C Q w lamPlus j ν y = z

section Relations

omit [Fintype I]

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The class of the idempotent below the maximum. -/
@[simp]
theorem Stendhal.mk_capIdem (x : CapPlace lamPlus j ν) :
    TensorProductAlgebra.mk Q lamPlus (Stendhal.capIdem C Q w x) = Webster.capIdem C Q w x :=
  (TensorProductAlgebra.mk Q lamPlus).toAddMonoidHom.map_finsum (Set.toFinite _)

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The class of `a G z`. -/
@[simp]
theorem killViolated_capTensor (a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (x : CapPlace lamPlus j ν) (z : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    killViolated C Q w lamPlus j ν (Stendhal.capTensor C Q w a x z) =
      capTensor C Q w (TensorProductAlgebra.mk Q _ a) x (TensorProductAlgebra.mk Q _ z) := by
  refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg₂ (· ⊗ₜ[k] ·) (map_mul _ _ _) ?_)
  rw [← TensorProductAlgebra.flip_mk, map_mul, Stendhal.mk_capIdem]

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The class of the sum of all caps. -/
@[simp]
theorem killViolated_finsum_capTensor :
    killViolated C Q w lamPlus j ν (∑ᶠ x : CapPlace lamPlus j ν, Stendhal.capTensor C Q w 1 x 1) =
      ∑ᶠ x : CapPlace lamPlus j ν, capTensor C Q w 1 x 1 := by
  have : Finite (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
  refine ((killViolated C Q w lamPlus j ν).toAddMonoidHom.map_finsum (Set.toFinite _)).trans
    (finsum_congr fun x => (killViolated_capTensor _ _ _).trans ?_)
  rw [map_one, map_one]

omit [DecidableEq I] in
/-- An element of `L_μ` is zero when the diagrams lie in what is killed there. -/
theorem boxElement_eq_zero_iff
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j))) :
    boxElement C Q D w v = 0 ↔
      TensorProductAlgebra.flip Q (capPair lamPlus j)
          (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) ∈
        Submodule.span (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))
          (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ) :
            Set (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))) := by
  rw [TensorProductAlgebra.flip_mk]
  exact Submodule.Quotient.mk_eq_zero _

namespace IsCapRelation

/-- The generator is the sum of the caps with their maximum at all the places. -/
theorem unit : IsCapRelation C Q D w (1 - ∑ᶠ x : CapPlace lamPlus j ν, capTensor C Q w 1 x 1) :=
  ⟨_, .unit, by simp⟩

/-- The strands that leave the maximum act on `L_μ`. -/
theorem box (x : CapPlace lamPlus j ν)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j)))
    (hv : TensorProductAlgebra.flip Q (capPair lamPlus j)
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) ∈
      Submodule.span (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))
        (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ) :
          Set (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ)))) :
    IsCapRelation C Q D w (capTensor C Q w 1 x (insertDiagram x v)) :=
  ⟨_, .box x v ((boxElement_eq_zero_iff v).2 hv), by simp⟩

/-- A dot outside the cap moves along its strand past the height of the maximum. -/
theorem dot (x : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν)) :
    IsCapRelation C Q D w
      (capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ b x.triple)) x 1 -
        capTensor C Q w 1 x
          (dotAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) * capIdem C Q w x)) :=
  ⟨_, .dot x b, by simp⟩

/-- A crossing of black strands on one side of the cap moves past the height of the maximum. -/
theorem cross (x y : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν - 1))
    (h : x.triple.Adjacent b) (hy : y.triple = x.triple.swap b) (hpos : y.pos = x.pos)
    (hb : x.SameSide b) :
    IsCapRelation C Q D w
      (capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.cross Q _ b x.triple h)) x 1 -
        capTensor C Q w 1 y
          (crossAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) * capIdem C Q w x)) :=
  ⟨_, .cross x y b h hy hpos hb, by simp⟩

/-- A crossing towards the left of a black and a red strand moves past the height of the
maximum. -/
theorem up (x y : CapPlace lamPlus j ν) (m : Fin l) (h : x.triple.Step m y.triple)
    (hpos : y.pos = x.pos) :
    IsCapRelation C Q D w
      (capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h)) x 1 -
        capTensor C Q w 1 y (redAt Q lamPlus (gapSkip j m) * capIdem C Q w x)) :=
  ⟨_, .up x y m h hpos, by simp⟩

/-- A crossing towards the right of a black and a red strand moves past the height of the
maximum. -/
theorem down (x y : CapPlace lamPlus j ν) (m : Fin l) (h : x.triple.Step m y.triple)
    (hpos : y.pos = x.pos) :
    IsCapRelation C Q D w
      (capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ h)) y 1 -
        capTensor C Q w 1 x (redAt Q lamPlus (gapSkip j m) * capIdem C Q w y)) :=
  ⟨_, .down x y m h hpos, by simp⟩

/-- The strand on the left of the maximum that crosses under the cap to its right is the strand
on the right of the maximum, times the scalar. -/
theorem fromLeft (x y : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν))
    (hy : y.triple = x.triple) (hp : y.Passes x b)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j))) :
    IsCapRelation C Q D w
      (capTensor C Q w 1 x (insertDiagram x v * (redAt Q lamPlus j.castSucc *
          ((List.range (Multiset.card (capContent C w lamPlus j))).map
            fun i => crossAt Q lamPlus (y.pos + i)).prod *
          redAt Q lamPlus j.succ * capIdem C Q w y)) -
        capScalar C Q w lamPlus j (x.triple.seq b) • capTensor C Q w 1 y (insertDiagram y v)) :=
  ⟨_, .fromLeft x y b hy hp v, by simp [map_list_prod]⟩

/-- The strand on the right of the maximum that crosses under the cap to its left is the strand
on the left of the maximum. -/
theorem fromRight (x y : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν))
    (hy : y.triple = x.triple) (hp : x.Passes y b)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j))) :
    IsCapRelation C Q D w
      (capTensor C Q w 1 x (insertDiagram x v * (redAt Q lamPlus j.succ *
          ((List.range (Multiset.card (capContent C w lamPlus j))).reverse.map
            fun i => crossAt Q lamPlus (x.pos + i)).prod *
          redAt Q lamPlus j.castSucc * capIdem C Q w y)) -
        capTensor C Q w 1 y (insertDiagram y v)) :=
  ⟨_, .fromRight x y b hy hp v, by simp [map_list_prod]⟩

/-- There are no other relations. -/
@[cases_eliminator]
theorem cases
    {motive : ∀ z, IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z → Prop}
    (unit : motive _ unit) (box : ∀ x v hv, motive _ (box x v hv))
    (dot : ∀ x b, motive _ (dot x b))
    (cross : ∀ x y b h hy hpos hb, motive _ (cross x y b h hy hpos hb))
    (up : ∀ x y m h hpos, motive _ (up x y m h hpos))
    (down : ∀ x y m h hpos, motive _ (down x y m h hpos))
    (fromLeft : ∀ x y b hy hp v, motive _ (fromLeft x y b hy hp v))
    (fromRight : ∀ x y b hy hp v, motive _ (fromRight x y b hy hp v))
    {z} (h : IsCapRelation C Q D w z) : motive z h := by
  have key : ∀ {z'} {h' : IsCapRelation C Q D w z'}, motive z' h' → z = z' → motive z h := by
    rintro _ _ h' rfl
    exact h'
  obtain ⟨y, hy, hyz⟩ := h
  cases hy with
  | unit => exact key unit (by simp [← hyz])
  | box x v hv => exact key (box x v ((boxElement_eq_zero_iff v).1 hv)) (by simp [← hyz])
  | dot x b => exact key (dot x b) (by simp [← hyz])
  | cross x y b h hy hpos hb => exact key (cross x y b h hy hpos hb) (by simp [← hyz])
  | up x y m h hpos => exact key (up x y m h hpos) (by simp [← hyz])
  | down x y m h hpos => exact key (down x y m h hpos) (by simp [← hyz])
  | fromLeft x y b hy hp v =>
    exact key (fromLeft x y b hy hp v) (by simp [← hyz, map_list_prod])
  | fromRight x y b hy hp v =>
    exact key (fromRight x y b hy hp v) (by simp [← hyz, map_list_prod])

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- Sets of elements of `T^λ ⊗ T^{λ⁺}` are equal if the same elements satisfy them. -/
@[ext high]
theorem set_ext {S S' : Set (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))} (h : ∀ z, S z ↔ S' z) :
    S = S' :=
  Set.ext h

/-- The cases for an element that satisfies the set of the relations, as
`FoamCat.Webster.IsCapRelation.set_ext` gives it. -/
@[cases_eliminator]
theorem cases_setOf
    {motive : ∀ z, {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z} z → Prop}
    (unit : motive _ unit) (box : ∀ x v hv, motive _ (box x v hv))
    (dot : ∀ x b, motive _ (dot x b))
    (cross : ∀ x y b h hy hpos hb, motive _ (cross x y b h hy hpos hb))
    (up : ∀ x y m h hpos, motive _ (up x y m h hpos))
    (down : ∀ x y m h hpos, motive _ (down x y m h hpos))
    (fromLeft : ∀ x y b hy hp v, motive _ (fromLeft x y b hy hp v))
    (fromRight : ∀ x y b hy hp v, motive _ (fromRight x y b hy hp v))
    {z} (h : {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z} z) :
    motive z h :=
  cases (motive := motive) unit box dot cross up down fromLeft fromRight h

end IsCapRelation

end Relations

variable (C Q D w) in
/-- The grading of `T^λ ⊗ T^{λ⁺}` by the sum of the degrees. -/
noncomputable abbrev capGrading (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1))
    (ν : Multiset I) :
    ℤ → Submodule k (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :=
  sumGrading (grading C Q D (lamPlus ∘ gapSkip j) ν)
    (grading C Q D lamPlus (ν + capContent C w lamPlus j))

noncomputable instance instGradedAlgebraCapGrading :
    GradedAlgebra (capGrading C Q D w lamPlus j ν) :=
  Submodule.tensorGrading.instGradedAlgebra (k := k) (grading C Q D (lamPlus ∘ gapSkip j) ν)
    (grading C Q D lamPlus (ν + capContent C w lamPlus j))

variable (C Q D w) in
/-- The homogeneous parts of the relations. -/
def capKilled (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (ν : Multiset I) : Set (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)) :=
  {y | ∃ z, IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z ∧ ∃ n,
    y = GradedModule.component (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).isInternal
      n z}

variable (C Q D w) in
/-- The bimodule `K` of a coevaluation that adds the red strands `j`, `j + 1` of `λ⁺`, for the
block `ν` above it, as a graded left module over `T^λ ⊗ T^{λ⁺}`: the quotient of that algebra by
the left ideal of the relations, the generator having the degree of the generator of `L_μ`. For `w`
reduced for `w₀` and `μ*` in place `j + 1` it is given by the relations other than (7.27)
(`FoamCat.Webster.exists_equiv_coevaluationBimodule`), so the scalar there and the order of its
indices play no part in it; nor does it depend on `w`
(`FoamCat.Webster.exists_equiv_coevaluationBimodule_word`). Such a module is the same as a graded
bimodule with `T^λ` on the left and `T^{λ⁺}` on the right, since the reflection is an
antiautomorphism of `T^{λ⁺}` (`cupBimodule` is that bimodule). The violated diagrams are zero in it,
as they are in both algebras; one block `ν` is at the top and `ν + i^μ` at the bottom, the others
being zero.

See more: webster-knot-invariants-higher-rep p.76
See more: webster-knot-invariants-higher-rep p.81
See more: webster-knot-invariants-higher-rep p.70
See more: webster-knot-invariants-higher-rep p.77
Convention: units of 1/D as §7 grades in (1/D)ℤ (D = 0 outside its domain); w fixed reduced for w₀, μ* in place j+1, else defaults; a bimodule is a left module over T^λ ⊗ T^{λ+}, bottom acting by the reflection; G has degree -D ∑ d_i m(m-1)/2 as in L_μ; homogeneous parts killed, in that case the same ideal. -/
noncomputable def coevaluationBimodule (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1))
    (ν : Multiset I) :
    GradedModuleCatB (capGrading C Q D w lamPlus j ν) :=
  (GradedModuleCatB.quotObj _ (GradedModuleCatB.isHomogeneous_span
    (s := capKilled C Q D w lamPlus j ν) (by
      rintro y ⟨z, -, n, rfl⟩
      exact ⟨n, GradedModule.component_mem _ n z⟩)))⟦-(D * boxShift C w (lamPlus j.castSucc) : ℤ)⟧

variable (C Q D w) in
/-- The bimodule of a coevaluation with `T^λ` acting on the left at the top and `T^{λ⁺}` on the
right at the bottom. -/
noncomputable def cupBimodule (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1))
    (ν : Multiset I) :
    RightGradedModuleCat.GradedBimodule (grading C Q D (lamPlus ∘ gapSkip j) ν)
      (grading C Q D lamPlus (ν + capContent C w lamPlus j)) ℤ :=
  bimoduleOfLeft (TensorProductAlgebra.flipHom Q lamPlus) (unop_flipHom_mem C Q D)
    (coevaluationBimodule C Q D w lamPlus j ν)

variable (C Q D w) in
/-- The reflection of the bimodule of a coevaluation: diagrams with a red cup, `T^{λ⁺}` acting on
the left and `T^λ` on the right. -/
noncomputable def capBimodule (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1))
    (ν : Multiset I) :
    RightGradedModuleCat.GradedBimodule (grading C Q D lamPlus (ν + capContent C w lamPlus j))
      (grading C Q D (lamPlus ∘ gapSkip j) ν) ℤ :=
  bimoduleOfLeftSwap (TensorProductAlgebra.flipHom Q (lamPlus ∘ gapSkip j))
    (unop_flipHom_mem C Q D) (coevaluationBimodule C Q D w lamPlus j ν)

end Coevaluation

end FoamCat.Webster

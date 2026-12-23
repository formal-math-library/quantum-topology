import Canon.KLR.StendhalDegree
import Canon.Lemmas.KLR.TensorProductGrading

/-!
# Tests for the degree of a Stendhal diagram

The degree `KLR.StendhalAlgebra.diagramDegree` is evaluated on each kind of generating diagram
and on a diagram for a Cartan datum whose symmetrizers are `2` and `3`; it adds up under
stacking and does not depend on the order of the pieces; the local relations of Stendhal
diagrams are between diagrams of one degree; the class of a diagram in the algebras `T̃^λ` and
`T^λ` is homogeneous of the degree of the diagram for the gradings of these algebras, and the
degree is determined by the class when the class is not zero.
-/

namespace KLR.StendhalDegreeSanity

open KLRAlgebra (Seq lo hi)
open StendhalAlgebra (Gen diagramDegree)

universe u v

variable {I : Type u}

/-! ### The generating diagrams -/

section Generators

variable {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The diagram without dots and crossings whose strands are arranged as in `s`. -/
def idemG (s : StendhalTriple lam ν) : Gen lam ν :=
  Sum3.in₀ s

/-- The diagram with a single dot, on the black strand `a`, over the arrangement `s`. -/
def dotG (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) : Gen lam ν :=
  Sum3.in₁ (a, s)

/-- The diagram with a single crossing, of the neighbouring black strands `a` and `a + 1`, over
the arrangement `s`. -/
def crossG (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) (h : s.Adjacent a) :
    Gen lam ν :=
  Sum3.in₂ (Sum3.in₀ ⟨(a, s), h⟩)

/-- The diagram with a single crossing, in which a black strand passes from the right of the
`m`-th red strand to its left, from the arrangement `s` to `t`. -/
def upG {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) : Gen lam ν :=
  Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), h⟩)

/-- The diagram with a single crossing, in which a black strand passes from the left of the
`m`-th red strand to its right, from the arrangement `t` to `s`. -/
def downG {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) : Gen lam ν :=
  Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), h⟩)

/-- These are the generators of the algebra `T̃^λ` of Stendhal diagrams. -/
theorem ι_generators (k : Type v) [CommRing k] (a : Fin (Multiset.card ν))
    (b : Fin (Multiset.card ν - 1)) {m : Fin l} {s t : StendhalTriple lam ν} (hb : s.Adjacent b)
    (h : s.Step m t) :
    FreeAlgebra.ι k (idemG s) = StendhalAlgebra.idemF s ∧
      FreeAlgebra.ι k (dotG a s) = StendhalAlgebra.dotF a s ∧
      FreeAlgebra.ι k (crossG b s hb) = StendhalAlgebra.crossF b s hb ∧
      FreeAlgebra.ι k (upG h) = StendhalAlgebra.upF h ∧
      FreeAlgebra.ι k (downG h) = StendhalAlgebra.downF h :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Generators

/-! ### Values -/

section Values

variable (C : QuantumGroup.CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The diagram without dots and crossings has degree `0`. -/
theorem diagramDegree_nil : diagramDegree C lam ([] : List (Gen lam ν)) = 0 :=
  rfl

/-- An arrangement of straight strands adds nothing to the degree. -/
theorem diagramDegree_idemG (s : StendhalTriple lam ν) : diagramDegree C lam [idemG s] = 0 :=
  add_zero _

/-- A dot on a black strand with label `i` has degree `2 d_i`. -/
theorem diagramDegree_dotG (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    diagramDegree C lam [dotG a s] = 2 * (C.d (s.seq a) : ℤ) :=
  add_zero _

/-- The degree `2 d_i` of a dot on a black strand with label `i` is `⟨α_i, α_i⟩`. -/
theorem diagramDegree_dotG_eq_pairing (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    diagramDegree C lam [dotG a s] = C.pairing (s.seq a) (s.seq a) :=
  (diagramDegree_dotG C lam a s).trans (CartanPairing.pairing_self C _).symm

/-- A crossing of black strands with labels `i` and `j` has degree `-d_i a_{ij}`. -/
theorem diagramDegree_crossG (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    diagramDegree C lam [crossG a s h] =
      -((C.d (s.seq (lo a)) : ℤ) * C.cartan (s.seq (lo a)) (s.seq (hi a))) :=
  add_zero _

/-- A crossing of a black strand with label `i` and the `m`-th red strand has degree
`d_i λ_m^i`, whichever way the black strand goes. -/
theorem diagramDegree_upG_and_downG {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    diagramDegree C lam [upG h] = (C.d (s.seq h.strand) : ℤ) * lam m (s.seq h.strand) ∧
      diagramDegree C lam [downG h] = (C.d (s.seq h.strand) : ℤ) * lam m (s.seq h.strand) :=
  ⟨add_zero _, add_zero _⟩

/-- The degree of a diagram stacked on another is the sum of the two degrees. -/
theorem diagramDegree_append (D D' : List (Gen lam ν)) :
    diagramDegree C lam (D ++ D') = diagramDegree C lam D + diagramDegree C lam D' := by
  simp [diagramDegree]

/-- The degree counts the dots and crossings of the diagram, at whatever heights they are. -/
theorem diagramDegree_perm {D D' : List (Gen lam ν)} (h : D.Perm D') :
    diagramDegree C lam D = diagramDegree C lam D' :=
  (h.map _).sum_eq

/-- For a datum with all `d_i = 1`: a dot has degree `2`, a crossing of black strands with
labels `i`, `j` has degree `-a_{ij}`, and a crossing with the `m`-th red strand has degree
`λ_m^i`. -/
theorem diagramDegree_of_isSymmetric (hC : C.IsSymmetric) (a : Fin (Multiset.card ν))
    (b : Fin (Multiset.card ν - 1)) {m : Fin l} {s t : StendhalTriple lam ν} (hb : s.Adjacent b)
    (h : s.Step m t) :
    diagramDegree C lam [dotG a s] = 2 ∧
      diagramDegree C lam [crossG b s hb] = -C.cartan (s.seq (lo b)) (s.seq (hi b)) ∧
      diagramDegree C lam [upG h] = lam m (s.seq h.strand) := by
  have hd : ∀ i, (C.d i : ℤ) = 1 := fun i => by rw [hC i, Nat.cast_one]
  rw [diagramDegree_dotG, diagramDegree_crossG, (diagramDegree_upG_and_downG C lam h).1]
  simp [hd]

/-- A crossing of two black strands with the same label `i` has the negative degree `-2 d_i`. -/
theorem diagramDegree_crossG_of_eq (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) (he : s.seq (lo a) = s.seq (hi a)) :
    diagramDegree C lam [crossG a s h] = -(2 * (C.d (s.seq (lo a)) : ℤ)) ∧
      diagramDegree C lam [crossG a s h] < 0 := by
  have h1 : diagramDegree C lam [crossG a s h] = -(2 * (C.d (s.seq (lo a)) : ℤ)) := by
    rw [diagramDegree_crossG, ← he, C.cartan_diag, mul_comm]
  refine ⟨h1, ?_⟩
  rw [h1]
  have := C.d_pos (s.seq (lo a))
  omega

end Values

/-! ### The local relations are between diagrams of one degree -/

section Relations

variable (C : QuantumGroup.CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- A black strand with label `i` that crosses the `m`-th red strand and comes back has the
degree of the straight strand with `λ_m^i` dots, as the relation between the two asks. -/
theorem diagramDegree_down_up {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    diagramDegree C lam [downG h, upG h] =
      diagramDegree C lam (List.replicate (lam m (s.seq h.strand)) (dotG h.strand s)) := by
  have h1 : diagramDegree C lam [downG h, upG h] =
      (C.d (s.seq h.strand) : ℤ) * lam m (s.seq h.strand) +
        ((C.d (s.seq h.strand) : ℤ) * lam m (s.seq h.strand) + 0) :=
    rfl
  have h2 : ∀ n : ℕ, diagramDegree C lam (List.replicate n (dotG h.strand s)) =
      n * (2 * (C.d (s.seq h.strand) : ℤ)) := fun n => by
    induction n with
    | zero => simp [diagramDegree]
    | succ n ih =>
      rw [List.replicate_succ, ← List.singleton_append, diagramDegree_append, ih,
        diagramDegree_dotG]
      push_cast
      ring
  rw [h1, h2]
  ring

/-- For two neighbouring black strands with the same label, a crossing with a dot has the
degree `0` of the straight strands: the relation that lets a dot slide through such a crossing
up to the straight strands is between diagrams of one degree. -/
theorem diagramDegree_cross_dot_of_eq (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) (he : s.seq (lo a) = s.seq (hi a)) :
    diagramDegree C lam [crossG a s h, dotG (lo a) s] = diagramDegree C lam [idemG s] := by
  rw [← List.singleton_append, diagramDegree_append, (diagramDegree_crossG_of_eq C lam a s h he).1,
    diagramDegree_dotG, diagramDegree_idemG]
  ring

/-- A crossing of black strands with labels `i`, `j` and one with labels `j`, `i` have the same
degree. -/
theorem diagramDegree_crossG_swap (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) (h' : (s.swap a).Adjacent a) :
    diagramDegree C lam [crossG a (s.swap a) h'] = diagramDegree C lam [crossG a s h] := by
  rw [diagramDegree_crossG, diagramDegree_crossG]
  have h1 : (s.swap a).seq (lo a) = s.seq (hi a) :=
    congrArg s.seq.1 (Equiv.swap_apply_left (lo a) (hi a))
  have h2 : (s.swap a).seq (hi a) = s.seq (lo a) :=
    congrArg s.seq.1 (Equiv.swap_apply_right (lo a) (hi a))
  rw [h1, h2, C.symm]

end Relations

/-! ### The classes of the diagrams in the algebras -/

section Classes

variable (C : QuantumGroup.CartanDatum I) {k : Type v} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The class of a diagram in the algebra `T̃^λ`: the product of its generating diagrams. -/
noncomputable def diagramClass (D : List (Gen lam ν)) : StendhalAlgebra Q lam ν :=
  (D.map fun g => StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)).prod

/-- The class of a diagram in `T̃^λ` is homogeneous of the degree of the diagram. -/
theorem diagramClass_mem_grading (D : List (Gen lam ν)) :
    diagramClass Q lam D ∈
      StendhalAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν (diagramDegree C lam D) :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

/-- The class of a diagram in Webster's algebra `T^λ` is homogeneous of the degree of the
diagram. -/
theorem mk_diagramClass_mem_grading (D : List (Gen lam ν)) :
    TensorProductAlgebra.mk Q lam (diagramClass Q lam D) ∈
      TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν
        (diagramDegree C lam D) :=
  Submodule.mem_map_of_mem (diagramClass_mem_grading C Q lam D)

/-- The homogeneous elements of degree `n` of `T^λ` are the combinations of the classes of the
diagrams of degree `n`. -/
theorem grading_eq_span (n : ℤ) :
    TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n =
      Submodule.span k {y | ∃ D : List (Gen lam ν), diagramDegree C lam D = n ∧
        y = TensorProductAlgebra.mk Q lam (diagramClass Q lam D)} := by
  rw [TensorProductAlgebra.grading, StendhalAlgebra.grading, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
    exact ⟨D, hD, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨_, ⟨D, hD, rfl⟩, rfl⟩

/-- For a homogeneous matrix `Q`, two diagrams with the same class in `T̃^λ` have the same
degree, unless the class is zero: the degree is a property of the element of the algebra. -/
theorem diagramDegree_eq_of_diagramClass_eq (hQ : KLRAlgebra.IsHomogeneous C.pairing Q)
    {D D' : List (Gen lam ν)} (h : diagramClass Q lam D = diagramClass Q lam D')
    (h0 : diagramClass Q lam D ≠ 0) : diagramDegree C lam D = diagramDegree C lam D' := by
  by_contra hne
  have hi := (StendhalAlgebra.isInternal_grading (ν := ν) (lam := lam) hQ
    (CartanPairing.pairing_self C)).submodule_iSupIndep.pairwiseDisjoint hne
  exact h0 (Submodule.disjoint_def.1 hi _ (diagramClass_mem_grading C Q lam D)
    (h ▸ diagramClass_mem_grading C Q lam D'))

/-- For a homogeneous matrix `Q`, two diagrams with the same class in Webster's algebra `T^λ`
have the same degree, unless the class is zero. -/
theorem diagramDegree_eq_of_mk_diagramClass_eq (hQ : KLRAlgebra.IsHomogeneous C.pairing Q)
    {D D' : List (Gen lam ν)}
    (h : TensorProductAlgebra.mk Q lam (diagramClass Q lam D) =
      TensorProductAlgebra.mk Q lam (diagramClass Q lam D'))
    (h0 : TensorProductAlgebra.mk Q lam (diagramClass Q lam D) ≠ 0) :
    diagramDegree C lam D = diagramDegree C lam D' := by
  by_contra hne
  have hi := (TensorProductAlgebra.isInternal_grading (ν := ν) (lam := lam) hQ
    (CartanPairing.pairing_self C)).submodule_iSupIndep.pairwiseDisjoint hne
  exact h0 (Submodule.disjoint_def.1 hi _ (mk_diagramClass_mem_grading C Q lam D)
    (h ▸ mk_diagramClass_mem_grading C Q lam D'))

end Classes

/-! ### A diagram for a datum with symmetrizers `2` and `3` -/

/-- The Cartan datum with Cartan matrix `(2, -3; -2, 2)` and symmetrizers `d = (2, 3)`, so that
`⟨α_0, α_0⟩ = 4`, `⟨α_1, α_1⟩ = 6` and `⟨α_0, α_1⟩ = ⟨α_1, α_0⟩ = -6`. -/
def hyp : QuantumGroup.CartanDatum (Fin 2) where
  cartan := !![2, -3; -2, 2]
  d := ![2, 3]
  cartan_diag := by decide
  cartan_nonpos := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  d_pos := by decide
  symm := by decide

/-- One red strand, with the weight `λ` with `λ^0 = 5` and `λ^1 = 1`. -/
def sampleLam : Fin 1 → Fin 2 → ℕ :=
  fun _ => ![5, 1]

/-- The arrangement with the red strand on the left of two black strands with the labels
`1`, `0`. -/
def bottom : StendhalTriple sampleLam ({1, 0} : Multiset (Fin 2)) :=
  ⟨⟨![1, 0], rfl⟩, ⟨fun _ => 0, monotone_const⟩⟩

/-- The pair of the two black strands. -/
def pair : Fin (Multiset.card ({1, 0} : Multiset (Fin 2)) - 1) :=
  ⟨0, Nat.zero_lt_one⟩

/-- The second black strand. -/
def second : Fin (Multiset.card ({1, 0} : Multiset (Fin 2))) :=
  ⟨1, Nat.one_lt_two⟩

/-- The two black strands of `bottom` are neighbours. -/
theorem bottom_adjacent : bottom.Adjacent pair :=
  fun _ => Nat.zero_ne_one

/-- The arrangement with the red strand between two black strands with the labels `0`, `1`. -/
def top : StendhalTriple sampleLam ({1, 0} : Multiset (Fin 2)) :=
  ⟨(bottom.swap pair).seq, ⟨fun _ => 1, monotone_const⟩⟩

/-- From `bottom` with its black strands exchanged, the first black strand, with label `0`,
passes to the left of the red strand; this gives `top`. -/
theorem step_top : (bottom.swap pair).Step 0 top :=
  ⟨rfl, rfl, fun m' hm' => absurd (Subsingleton.elim m' 0) hm'⟩

/-- The diagram in which, from the bottom, the black strands with labels `1`, `0` cross on the
right of the red strand, the strand with label `1` gets a dot, and the strand with label `0`
crosses the red strand towards the left. -/
def sampleDiagram : List (Gen sampleLam ({1, 0} : Multiset (Fin 2))) :=
  [upG step_top, dotG second (bottom.swap pair), crossG pair bottom bottom_adjacent]

/-- The degree of the sample diagram is `22`: the crossing of the black strands gives
`-⟨α_1, α_0⟩ = 6`, the dot gives `⟨α_1, α_1⟩ = 6`, and the crossing with the red strand gives
`⟨α_0, λ⟩ = d_0 λ^0 = 10`. -/
theorem diagramDegree_sampleDiagram : diagramDegree hyp sampleLam sampleDiagram = 22 := by
  decide

/-- The three pieces of the sample diagram have the degrees `10`, `6` and `6`. -/
theorem diagramDegree_sampleDiagram_pieces :
    diagramDegree hyp sampleLam [upG step_top] = 10 ∧
      diagramDegree hyp sampleLam [dotG second (bottom.swap pair)] = 6 ∧
      diagramDegree hyp sampleLam [crossG pair bottom bottom_adjacent] = 6 := by
  decide

/-- The class of the sample diagram in `T̃^λ` is the product of a crossing with the red strand,
a dot and a crossing of the black strands, which fit on top of each other. -/
theorem diagramClass_sampleDiagram {k : Type v} [CommRing k]
    (Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k) :
    diagramClass Q sampleLam sampleDiagram =
      StendhalAlgebra.up Q sampleLam step_top *
        StendhalAlgebra.dot Q sampleLam second (bottom.swap pair) *
        StendhalAlgebra.cross Q sampleLam pair bottom bottom_adjacent := by
  simp [diagramClass, sampleDiagram, StendhalAlgebra.up, StendhalAlgebra.dot,
    StendhalAlgebra.cross, StendhalAlgebra.upF, StendhalAlgebra.dotF, StendhalAlgebra.crossF,
    upG, dotG, crossG, mul_assoc]

/-- The degree is not the number of dots and crossings. -/
theorem diagramDegree_sampleDiagram_ne_length :
    diagramDegree hyp sampleLam sampleDiagram ≠ sampleDiagram.length := by
  decide

end KLR.StendhalDegreeSanity

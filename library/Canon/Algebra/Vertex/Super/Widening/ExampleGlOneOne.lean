import Canon.Algebra.Vertex.Super
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

noncomputable section

open DirectSum LieSuperalgebra LieSuperalgebra.UniversalEnvelopingAlgebra

namespace SuperGlOneOne

variable (k : Type*) [Field k]

/-- The matrix `[[a, b], [c, d]]` on `k^{1|1} = k ⊕ k`, rows and columns indexed by
`Fin 1 ⊕ Fin 1` (the first index even, the second odd). -/
def mk (a b c d : k) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k :=
  Matrix.fromBlocks (Matrix.of fun _ _ => a) (Matrix.of fun _ _ => b) (Matrix.of fun _ _ => c)
    (Matrix.of fun _ _ => d)

variable {k}

omit [Field k] in
/-- Every `2 × 2` matrix on `k^{1|1}` is `[[a, b], [c, d]]` for its four entries. -/
theorem exists_mk (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) :
    ∃ a b c d : k, X = mk k a b c d := by
  refine ⟨X (.inl 0) (.inl 0), X (.inl 0) (.inr 0), X (.inr 0) (.inl 0), X (.inr 0) (.inr 0), ?_⟩
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    obtain rfl := Subsingleton.elim i 0 <;> obtain rfl := Subsingleton.elim j 0 <;>
    simp only [Fin.isValue, mk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]

omit [Field k] in
/-- Two matrices `[[a, b], [c, d]]` are equal exactly when their four entries are. -/
theorem mk_eq_mk_iff {a b c d a' b' c' d' : k} :
    mk k a b c d = mk k a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    exact ⟨congrFun (congrFun h (.inl 0)) (.inl 0), congrFun (congrFun h (.inl 0)) (.inr 0),
      congrFun (congrFun h (.inr 0)) (.inl 0), congrFun (congrFun h (.inr 0)) (.inr 0)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- The zero matrix is `[[0, 0], [0, 0]]`. -/
theorem mk_zero : mk k 0 0 0 0 = 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [mk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply]

/-- Sums of matrices on `k^{1|1}`, entrywise. -/
theorem mk_add_mk (a b c d a' b' c' d' : k) :
    mk k a b c d + mk k a' b' c' d' = mk k (a + a') (b + b') (c + c') (d + d') := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [mk, Matrix.add_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]

/-- Differences of matrices on `k^{1|1}`, entrywise. -/
theorem mk_sub_mk (a b c d a' b' c' d' : k) :
    mk k a b c d - mk k a' b' c' d' = mk k (a - a') (b - b') (c - c') (d - d') := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [mk, Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]

/-- Negatives of matrices on `k^{1|1}`, entrywise. -/
theorem neg_mk (a b c d : k) : -mk k a b c d = mk k (-a) (-b) (-c) (-d) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [mk, Matrix.neg_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]

/-- Scalar multiples of matrices on `k^{1|1}`, entrywise. -/
theorem smul_mk (r a b c d : k) : r • mk k a b c d = mk k (r * a) (r * b) (r * c) (r * d) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [mk, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, smul_eq_mul]

/-- The product of `2 × 2` matrices. -/
theorem mk_mul_mk (a b c d a' b' c' d' : k) :
    mk k a b c d * mk k a' b' c' d' =
      mk k (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [mk, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Finset.sum_const,
      Finset.card_singleton, one_smul]

/-- The supercommutator of `gl(1|1)` in coordinates: for `X = [[a, b], [c, d]]` and
`Y = [[a', b'], [c', d']]`, `XY - YX + 2 Y₁X₁` (`Z₁` the odd, off-diagonal part) is
`[[bc' + b'c, ab' + bd' - a'b - b'd], [ca' + dc' - c'a - d'c, cb' + c'b]]`. -/
theorem superBracket_mk (a b c d a' b' c' d' : k) :
    Matrix.superBracket (mk k a b c d) (mk k a' b' c' d') =
      mk k (b * c' + b' * c) (a * b' + b * d' - a' * b - b' * d)
        (c * a' + d * c' - c' * a - d' * c) (c * b' + c' * b) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.superBracket, mk, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_const, Finset.card_singleton, one_smul, Matrix.smul_apply, Matrix.zero_apply,
      mul_zero, zero_mul, zero_add, add_zero, smul_eq_mul] <;> ring

/-- The even matrices of `gl(1|1)` are the diagonal ones, `[[a, 0], [0, d]]`. -/
theorem mem_superGrading_zero_iff (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) :
    X ∈ Matrix.superGrading k 1 1 0 ↔ ∃ a d : k, X = mk k a 0 0 d := by
  obtain ⟨a, b, c, d, rfl⟩ := exists_mk X
  change (∀ i j, _) ↔ _
  constructor
  · intro h
    have hb := h (.inl 0) (.inr 0) (by decide)
    have hc := h (.inr 0) (.inl 0) (by decide)
    simp only [mk, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.of_apply] at hb hc
    exact ⟨a, d, by rw [hb, hc]⟩
  · rintro ⟨a', d', h⟩ i j hij
    obtain ⟨-, rfl, rfl, -⟩ := mk_eq_mk_iff.mp h
    rcases i with i | i <;> rcases j with j | j
    · exact (hij rfl).elim
    · simp only [mk, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    · simp only [mk, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
    · exact (hij rfl).elim

/-- The odd matrices of `gl(1|1)` are the off-diagonal ones, `[[0, b], [c, 0]]`. -/
theorem mem_superGrading_one_iff (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) :
    X ∈ Matrix.superGrading k 1 1 1 ↔ ∃ b c : k, X = mk k 0 b c 0 := by
  obtain ⟨a, b, c, d, rfl⟩ := exists_mk X
  change (∀ i j, _) ↔ _
  constructor
  · intro h
    have ha := h (.inl 0) (.inl 0) (by decide)
    have hd := h (.inr 0) (.inr 0) (by decide)
    simp only [mk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply] at ha hd
    exact ⟨b, c, by rw [ha, hd]⟩
  · rintro ⟨b', c', h⟩ i j hij
    obtain ⟨rfl, -, -, rfl⟩ := mk_eq_mk_iff.mp h
    rcases i with i | i <;> rcases j with j | j
    · simp only [mk, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    · exact (hij rfl).elim
    · exact (hij rfl).elim
    · simp only [mk, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]

/-- `k^{1|1}`'s endomorphisms split as even (diagonal) plus odd (off-diagonal):
`gl(1|1) = gl(1|1)₀ ⊕ gl(1|1)₁`. -/
theorem isCompl_superGrading :
    IsCompl (Matrix.superGrading k 1 1 0) (Matrix.superGrading k 1 1 1) := by
  refine ⟨Submodule.disjoint_def.mpr fun X h0 h1 => ?_, codisjoint_iff.mpr ?_⟩
  · obtain ⟨a, d, rfl⟩ := (mem_superGrading_zero_iff X).mp h0
    obtain ⟨b, c, h⟩ := (mem_superGrading_one_iff _).mp h1
    obtain ⟨rfl, -, -, rfl⟩ := mk_eq_mk_iff.mp h
    exact mk_zero
  · refine eq_top_iff.mpr fun X _ => ?_
    obtain ⟨a, b, c, d, rfl⟩ := exists_mk X
    refine Submodule.mem_sup.mpr ⟨mk k a 0 0 d, (mem_superGrading_zero_iff _).mpr ⟨a, d, rfl⟩,
      mk k 0 b c 0, (mem_superGrading_one_iff _).mpr ⟨b, c, rfl⟩, ?_⟩
    rw [mk_add_mk, add_zero, zero_add, zero_add, add_zero]

/-- The super vector space structure `gl(1|1) = gl(1|1)₀ ⊕ gl(1|1)₁`. -/
instance decomposition : Decomposition (Matrix.superGrading k 1 1) :=
  DirectSum.IsInternal.chooseDecomposition _
    ((DirectSum.isInternal_submodule_iff_isCompl _ zero_ne_one
      (Set.ext fun x => ⟨fun _ => (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) x,
        fun _ => trivial⟩)).mpr isCompl_superGrading)

variable (k) in
/-- The bracket of `gl(1|1)`, the supercommutator `Matrix.superBracket`, as a bilinear map. -/
def bracket : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k →ₗ[k]
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k →ₗ[k] Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k :=
  LinearMap.mk₂ k Matrix.superBracket
    (fun X X' Y => by
      obtain ⟨a, b, c, d, rfl⟩ := exists_mk X
      obtain ⟨a', b', c', d', rfl⟩ := exists_mk X'
      obtain ⟨e, f, g, h, rfl⟩ := exists_mk Y
      rw [mk_add_mk, superBracket_mk, superBracket_mk, superBracket_mk, mk_add_mk, mk_eq_mk_iff]
      refine ⟨by ring, by ring, by ring, by ring⟩)
    (fun r X Y => by
      obtain ⟨a, b, c, d, rfl⟩ := exists_mk X
      obtain ⟨e, f, g, h, rfl⟩ := exists_mk Y
      rw [smul_mk, superBracket_mk, superBracket_mk, smul_mk, mk_eq_mk_iff]
      refine ⟨by ring, by ring, by ring, by ring⟩)
    (fun X Y Y' => by
      obtain ⟨a, b, c, d, rfl⟩ := exists_mk X
      obtain ⟨e, f, g, h, rfl⟩ := exists_mk Y
      obtain ⟨e', f', g', h', rfl⟩ := exists_mk Y'
      rw [mk_add_mk, superBracket_mk, superBracket_mk, superBracket_mk, mk_add_mk, mk_eq_mk_iff]
      refine ⟨by ring, by ring, by ring, by ring⟩)
    (fun r X Y => by
      obtain ⟨a, b, c, d, rfl⟩ := exists_mk X
      obtain ⟨e, f, g, h, rfl⟩ := exists_mk Y
      rw [smul_mk, superBracket_mk, superBracket_mk, smul_mk, mk_eq_mk_iff]
      refine ⟨by ring, by ring, by ring, by ring⟩)

/-- The bracket of `gl(1|1)` is the supercommutator of matrices. -/
theorem bracket_apply (X Y : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) :
    bracket k X Y = Matrix.superBracket X Y :=
  rfl

/-- A homogeneous matrix of `gl(1|1)` of parity `i`, in coordinates. -/
theorem exists_mk_of_mem (i : ZMod 2) {X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k}
    (hX : X ∈ Matrix.superGrading k 1 1 i) :
    (i = 0 ∧ ∃ a d : k, X = mk k a 0 0 d) ∨ (i = 1 ∧ ∃ b c : k, X = mk k 0 b c 0) := by
  rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) i with rfl | rfl
  · exact .inl ⟨rfl, (mem_superGrading_zero_iff X).mp hX⟩
  · exact .inr ⟨rfl, (mem_superGrading_one_iff X).mp hX⟩

/-- A matrix `[[a, 0], [0, d]]` is even. -/
theorem mk_mem_zero {a b c d : k} (hb : b = 0) (hc : c = 0) :
    mk k a b c d ∈ Matrix.superGrading k 1 1 0 :=
  (mem_superGrading_zero_iff _).mpr ⟨a, d, by rw [hb, hc]⟩

/-- A matrix `[[0, b], [c, 0]]` is odd. -/
theorem mk_mem_one {a b c d : k} (ha : a = 0) (hd : d = 0) :
    mk k a b c d ∈ Matrix.superGrading k 1 1 1 :=
  (mem_superGrading_one_iff _).mpr ⟨b, c, by rw [ha, hd]⟩

/-- The parity `1` of `ZMod 2` has value `1`. -/
theorem val_one_zmod_two : (1 : ZMod 2).val = 1 :=
  rfl

variable (k) in
/-- The Lie superalgebra `gl(1|1)`: `2 × 2` matrices on `k^{1|1}` with the supercommutator
`[X, Y] = XY - (-1)^{|X||Y|} YX` of endomorphisms as bracket.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, p. 471, Example.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
def glOneOne : LieSuperalgebra (Matrix.superGrading k 1 1) where
  bracket := bracket k
  bracket_mem i j X Y hX hY := by
    rcases exists_mk_of_mem i hX with ⟨rfl, a, d, rfl⟩ | ⟨rfl, a, d, rfl⟩ <;>
    rcases exists_mk_of_mem j hY with ⟨rfl, e, h, rfl⟩ | ⟨rfl, e, h, rfl⟩ <;>
    simp only [bracket_apply, superBracket_mk, zero_add, add_zero,
      show (1 : ZMod 2) + 1 = 0 from rfl] <;>
    first | exact mk_mem_zero (by ring) (by ring) | exact mk_mem_one (by ring) (by ring)
  skew i j X Y hX hY := by
    rcases exists_mk_of_mem i hX with ⟨rfl, a, d, rfl⟩ | ⟨rfl, a, d, rfl⟩ <;>
    rcases exists_mk_of_mem j hY with ⟨rfl, e, h, rfl⟩ | ⟨rfl, e, h, rfl⟩ <;>
    simp only [bracket_apply, superBracket_mk, smul_mk, neg_mk, ZMod.val_zero, val_one_zmod_two,
      mul_zero, zero_mul, mul_one, pow_zero, pow_one, mk_eq_mk_iff] <;>
    refine ⟨by ring, by ring, by ring, by ring⟩
  jacobi i j l X Y Z hX hY hZ := by
    rcases exists_mk_of_mem i hX with ⟨rfl, a, d, rfl⟩ | ⟨rfl, a, d, rfl⟩ <;>
    rcases exists_mk_of_mem j hY with ⟨rfl, e, h, rfl⟩ | ⟨rfl, e, h, rfl⟩ <;>
    rcases exists_mk_of_mem l hZ with ⟨rfl, p, q, rfl⟩ | ⟨rfl, p, q, rfl⟩ <;>
    simp only [bracket_apply, superBracket_mk, smul_mk, mk_add_mk, ZMod.val_zero,
      val_one_zmod_two, mul_zero, zero_mul, mul_one, pow_zero, pow_one, ← mk_zero,
      mk_eq_mk_iff] <;>
    refine ⟨by ring, by ring, by ring, by ring⟩

/-- The element `H = [[1, 0], [0, 1]]` of `gl(1|1)` (even). -/
def H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k := mk k 1 0 0 1

/-- The element `G = [[0, 0], [0, 1]]` of `gl(1|1)` (even). -/
def G : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k := mk k 0 0 0 1

/-- The element `Q₊ = [[0, 0], [1, 0]]` of `gl(1|1)` (odd). -/
def Qplus : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k := mk k 0 0 1 0

/-- The element `Q₋ = [[0, 1], [0, 0]]` of `gl(1|1)` (odd). -/
def Qminus : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k := mk k 0 1 0 0

/-- The brackets printed for `gl(1|1)`: `[Q₊, Q₋] = H`, `[G, Q₊] = Q₊`, `[G, Q₋] = -Q₋`, and
`[H, Y] = 0` for every `Y`; the bracket is not zero.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, p. 471, Example.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
theorem glOneOne_bracket :
    (glOneOne k).bracket Qplus Qminus = H ∧ (glOneOne k).bracket G Qplus = Qplus ∧
      (glOneOne k).bracket G Qminus = -Qminus ∧ (∀ Y, (glOneOne k).bracket H Y = 0) ∧
        (glOneOne k).bracket ≠ 0 := by
  have h1 : (glOneOne k).bracket Qplus Qminus = H := by
    simp only [glOneOne, bracket_apply, Qplus, Qminus, H, superBracket_mk, mk_eq_mk_iff]
    refine ⟨by ring, by ring, by ring, by ring⟩
  refine ⟨h1, ?_, ?_, fun Y => ?_, fun h => ?_⟩
  · simp only [glOneOne, bracket_apply, Qplus, G, superBracket_mk, mk_eq_mk_iff]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · simp only [glOneOne, bracket_apply, Qminus, G, superBracket_mk, neg_mk, mk_eq_mk_iff]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · obtain ⟨a, b, c, d, rfl⟩ := exists_mk Y
    simp only [glOneOne, bracket_apply, H, superBracket_mk, ← mk_zero, mk_eq_mk_iff]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · rw [h, LinearMap.zero_apply, LinearMap.zero_apply, H, ← mk_zero, mk_eq_mk_iff] at h1
    exact one_ne_zero h1.1.symm

/-- `Q₊` is odd. -/
theorem Qplus_mem : (Qplus : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) ∈
    Matrix.superGrading k 1 1 1 :=
  (mem_superGrading_one_iff _).mpr ⟨0, 1, rfl⟩

/-- `Q₋` is odd. -/
theorem Qminus_mem : (Qminus : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) ∈
    Matrix.superGrading k 1 1 1 :=
  (mem_superGrading_one_iff _).mpr ⟨1, 0, rfl⟩

/-- `H` is even. -/
theorem H_mem : (H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) ∈ Matrix.superGrading k 1 1 0 :=
  (mem_superGrading_zero_iff _).mpr ⟨1, 1, rfl⟩

/-- `G` is even. -/
theorem G_mem : (G : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) ∈ Matrix.superGrading k 1 1 0 :=
  (mem_superGrading_zero_iff _).mpr ⟨0, 1, rfl⟩

/-- The defining relation of `U(g)` at homogeneous `x, y`:
`ι x ι y = (-1)^{|x||y|} ι y ι x + ι [x, y]`. -/
theorem ι_mul_ι {L : Type*} [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
    [Decomposition 𝓛] (g : LieSuperalgebra 𝓛) {i j : ZMod 2} {x y : L} (hx : x ∈ 𝓛 i)
    (hy : y ∈ 𝓛 j) :
    ι g x * ι g y = (-1 : k) ^ (i.val * j.val) • (ι g y * ι g x) + ι g (g.bracket x y) := by
  have h := RingQuot.mkAlgHom_rel k (EnvelopingRel.lie_compat (g := g) i j x y hx hy)
  simp only [map_mul, map_add, map_smul] at h
  exact h

/-- In a matrix superalgebra on `k^{1|1}`, homogeneous `X, Y` satisfy
`XY = (-1)^{|X||Y|} YX + [X, Y]`: the relation of `U(gl(1|1))` holds for matrices. -/
theorem mul_eq_smul_mul_add_superBracket {i j : ZMod 2}
    {X Y : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k} (hX : X ∈ Matrix.superGrading k 1 1 i)
    (hY : Y ∈ Matrix.superGrading k 1 1 j) :
    X * Y = (-1 : k) ^ (i.val * j.val) • (Y * X) + Matrix.superBracket X Y := by
  rcases exists_mk_of_mem i hX with ⟨rfl, a, d, rfl⟩ | ⟨rfl, a, d, rfl⟩ <;>
  rcases exists_mk_of_mem j hY with ⟨rfl, e, h, rfl⟩ | ⟨rfl, e, h, rfl⟩ <;>
  simp only [mk_mul_mk, superBracket_mk, smul_mk, mk_add_mk, ZMod.val_zero, val_one_zmod_two,
    mul_zero, zero_mul, mul_one, pow_zero, pow_one, mk_eq_mk_iff] <;>
  refine ⟨by ring, by ring, by ring, by ring⟩

variable (k) in
/-- The defining representation of `U(gl(1|1))` on `k^{1|1}`: the algebra map
`U(gl(1|1)) → Mat₂(k)` with `ι X ↦ X`. -/
def rep : (glOneOne k).UniversalEnvelopingAlgebra →ₐ[k] Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k :=
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k LinearMap.id, by
    rintro _ _ ⟨i, j, x, y, hx, hy⟩
    simp only [map_mul, map_add, map_smul, TensorAlgebra.lift_ι_apply, LinearMap.id_apply]
    exact mul_eq_smul_mul_add_superBracket hx hy⟩

/-- The representation sends `ι X` to `X`. -/
theorem rep_ι (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) : rep k (ι (glOneOne k) X) = X := by
  change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k X)) = X
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply, LinearMap.id_apply]

/-- The example: in `U(gl(1|1))` the relation at the odd generators `Q₊, Q₋` reads
`ι Q₊ ι Q₋ + ι Q₋ ι Q₊ = ι H` (the term `[Q₊, Q₋] = H` of the relation is non-zero), and
`ι H ≠ 0`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, p. 471, prose and
Example.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
theorem ι_Qplus_mul_ι_Qminus_add :
    ι (glOneOne k) Qplus * ι (glOneOne k) Qminus + ι (glOneOne k) Qminus * ι (glOneOne k) Qplus =
      ι (glOneOne k) H ∧ ι (glOneOne k) (H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [ι_mul_ι (glOneOne k) Qplus_mem Qminus_mem, (glOneOne_bracket (k := k)).1, val_one_zmod_two,
      mul_one, pow_one]
    module
  · have h1 := congrArg (rep k) h
    rw [rep_ι, map_zero, H, ← mk_zero, mk_eq_mk_iff] at h1
    exact one_ne_zero h1.1

/-- The even-odd relation: `ι G ι Q₊ - ι Q₊ ι G = ι Q₊` in `U(gl(1|1))`, with `ι Q₊ ≠ 0`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, p. 471, prose and
Example.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
theorem ι_G_mul_ι_Qplus_sub :
    ι (glOneOne k) G * ι (glOneOne k) Qplus - ι (glOneOne k) Qplus * ι (glOneOne k) G =
      ι (glOneOne k) Qplus ∧
        ι (glOneOne k) (Qplus : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [ι_mul_ι (glOneOne k) G_mem Qplus_mem, (glOneOne_bracket (k := k)).2.1, ZMod.val_zero,
      zero_mul, pow_zero, one_smul]
    abel
  · have h1 := congrArg (rep k) h
    rw [rep_ι, map_zero, Qplus, ← mk_zero, mk_eq_mk_iff] at h1
    exact one_ne_zero h1.2.2.1

/-- `U(gl(1|1))` is not super-commutative on its odd generators: `ι Q₊ ι Q₋ ≠ -ι Q₋ ι Q₊`
(in `Λ`-like quotients with zero bracket the two would agree), and it is not commutative:
`ι Q₊ ι Q₋ ≠ ι Q₋ ι Q₊`. In the defining representation the two products are `E₂₂` and `E₁₁`.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
theorem ι_Qplus_mul_ι_Qminus_ne :
    ι (glOneOne k) Qplus * ι (glOneOne k) Qminus ≠ -(ι (glOneOne k) Qminus * ι (glOneOne k) Qplus) ∧
      ι (glOneOne k) Qplus * ι (glOneOne k) Qminus ≠
        ι (glOneOne k) Qminus * ι (glOneOne k) Qplus := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (rep k) h
    rw [map_mul, map_neg, map_mul, rep_ι, rep_ι, Qplus, Qminus, mk_mul_mk, mk_mul_mk, neg_mk,
      mk_eq_mk_iff] at h1
    have h2 := h1.2.2.2
    simp only [mul_zero, add_zero, mul_one, neg_zero] at h2
    exact one_ne_zero h2
  · have h1 := congrArg (rep k) h
    rw [map_mul, map_mul, rep_ι, rep_ι, Qplus, Qminus, mk_mul_mk, mk_mul_mk, mk_eq_mk_iff] at h1
    have h2 := h1.2.2.2
    simp only [mul_zero, add_zero, mul_one] at h2
    exact one_ne_zero h2

/-- `ι H` commutes with every element of `U(gl(1|1))`: `ι H u = u ι H` (on generators, since `H`
is even and `[H, Y] = 0`). -/
theorem ι_H_mul_comm (u : (glOneOne k).UniversalEnvelopingAlgebra) :
    ι (glOneOne k) H * u = u * ι (glOneOne k) H := by
  have hgen : ∀ {j : ZMod 2} {y : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k},
      y ∈ Matrix.superGrading k 1 1 j →
        ι (glOneOne k) H * ι (glOneOne k) y = ι (glOneOne k) y * ι (glOneOne k) H := by
    intro j y hy
    rw [ι_mul_ι (glOneOne k) H_mem hy, (glOneOne_bracket (k := k)).2.2.2.1 y, map_zero, add_zero,
      ZMod.val_zero, zero_mul, pow_zero, one_smul]
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective k (glOneOne k).EnvelopingRel u
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | ι x =>
    change ι (glOneOne k) H * ι (glOneOne k) x = ι (glOneOne k) x * ι (glOneOne k) H
    obtain ⟨a, b, c, d, rfl⟩ := exists_mk x
    have hx : mk k a b c d = mk k a 0 0 d + mk k 0 b c 0 := by
      rw [mk_add_mk, add_zero, zero_add, zero_add, add_zero]
    rw [hx, map_add, mul_add, add_mul, hgen (mk_mem_zero rfl rfl), hgen (mk_mem_one rfl rfl)]
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]

/-- The source's `h`: the image `ι H` of `H = 1` lies in the super centre of `U(gl(1|1))`, and it
is not zero.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, p. 471, Example.
Catalogue: qt-con-universal-enveloping-algebra-of-a-lie-superalgebra. -/
theorem ι_H_mem_superCenter :
    ι (glOneOne k) H ∈ Superalgebra.superCenter (grading (glOneOne k)) ∧
      ι (glOneOne k) (H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) ≠ 0 := by
  have hH : ι (glOneOne k) H ∈ grading (glOneOne k) 0 :=
    Submodule.subset_span ⟨1, fun _ => 0, fun _ => H, fun _ => H_mem,
      by simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_const,
        Finset.card_singleton, one_smul],
      by simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]⟩
  refine ⟨LinearMap.mem_ker.mpr (LinearMap.ext fun u => ?_), ι_Qplus_mul_ι_Qminus_add.2⟩
  simp only [Superalgebra.supercommutator, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    ← DirectSum.apply_eq_component, Submodule.coe_subtype, LinearMap.zero_apply]
  rw [DirectSum.decompose_of_mem_ne (grading (glOneOne k)) hH (by decide), mul_zero, smul_zero,
    add_zero]
  change ι (glOneOne k) H * u - u * ι (glOneOne k) H = 0
  rw [ι_H_mul_comm, sub_self]

end SuperGlOneOne

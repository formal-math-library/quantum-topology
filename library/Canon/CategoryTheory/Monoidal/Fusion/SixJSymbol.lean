import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

noncomputable section

open scoped BigOperators Matrix

namespace CategoryTheory

open MonoidalCategory

variable {C : Type*} [Category C] [Preadditive C] (k : Type*) [Field k] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

def fusionCoeff (a b c : C) : ℕ := Module.finrank k (c ⟶ a ⊗ b)

open scoped Classical in
def recouplingLeft {I : Type*} (V : I → C) (a b c d : I) :
    DirectSum I (fun n => TensorProduct k (V d ⟶ V n ⊗ V c) (V n ⟶ V a ⊗ V b)) →ₗ[k]
      (V d ⟶ (V a ⊗ V b) ⊗ V c) :=
  DirectSum.toModule k I _ fun n => TensorProduct.lift (LinearMap.mk₂ k
    (fun (A : V d ⟶ V n ⊗ V c) (B : V n ⟶ V a ⊗ V b) => A ≫ B ▷ V c)
    (fun _ _ _ => Preadditive.add_comp _ _ _ _ _ _)
    (fun _ _ _ => Linear.smul_comp _ _ _ _ _ _)
    (fun _ _ _ => by simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add])
    (fun _ _ _ => by simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]))

open scoped Classical in
def recouplingRight {I : Type*} (V : I → C) (a b c d : I) :
    DirectSum I (fun m => TensorProduct k (V d ⟶ V a ⊗ V m) (V m ⟶ V b ⊗ V c)) →ₗ[k]
      (V d ⟶ (V a ⊗ V b) ⊗ V c) :=
  DirectSum.toModule k I _ fun m => TensorProduct.lift (LinearMap.mk₂ k
    (fun (Cm : V d ⟶ V a ⊗ V m) (D : V m ⟶ V b ⊗ V c) => Cm ≫ V a ◁ D ≫ (α_ _ _ _).inv)
    (fun _ _ _ => Preadditive.add_comp _ _ _ _ _ _)
    (fun _ _ _ => Linear.smul_comp _ _ _ _ _ _)
    (fun _ _ _ => by
      simp only [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add])
    (fun _ _ _ => by
      simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]))

end CategoryTheory

namespace FusionRule

section FusionAlgebra

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {C : Type*} [Category C] [Preadditive C] (k : Type*) [Field k] [Linear k C]
  [MonoidalCategory C] {I : Type*} {V : I → C}

/-- An irreducible family closed under tensor product in a `k`-linear monoidal category: the
objects `V i` are non-zero with the scalars for endomorphisms, there is no non-zero morphism
between two of them with different indices, and each `V i ⊗ V j` is a direct sum of finitely
many members of the family, repetitions allowed.

See more: ohtsuki-problems-invariants p.134
Convention: a direct sum `⊕ₗ Hₗ ⊗ V l` with finite-dimensional spaces `Hₗ`, almost all zero, is written as a finite list of summands with repetitions; the ground field is any field, the source's being `ℂ`. -/
structure IsIrreducibleClosedFamily (V : I → C) : Prop where
  not_isZero : ∀ i, ¬ IsZero (V i)
  exists_eq_smul_id : ∀ i (f : V i ⟶ V i), ∃ r : k, f = r • 𝟙 (V i)
  hom_eq_zero : ∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0
  exists_decomposition : ∀ i j, ∃ (n : ℕ) (f : Fin n → I) (b : Bicone fun x => V (f x)),
    Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ V i ⊗ V j)

variable {k}

/-- For given `a` and `b`, only members occurring in a decomposition of `V a ⊗ V b` have a
non-zero multiplicity in it, so there are finitely many. -/
theorem IsIrreducibleClosedFamily.finite_fusionCoeff (h : IsIrreducibleClosedFamily k V)
    (a b : I) : {c | fusionCoeff k (V a) (V b) (V c) ≠ 0}.Finite := by
  obtain ⟨n, f, B, ⟨hB⟩, ⟨e⟩⟩ := h.exists_decomposition a b
  refine (Set.finite_range f).subset fun c hc => ?_
  by_contra hcf
  have : Subsingleton (V c ⟶ V a ⊗ V b) := subsingleton_of_forall_eq 0 fun g => by
    rw [← cancel_mono e.inv, zero_comp]
    exact hB.isLimit.hom_ext fun ⟨x⟩ =>
      (h.hom_eq_zero c (f x) (fun hx => hcf ⟨x, hx.symm⟩) ((g ≫ e.inv) ≫ B.π x)).trans
        zero_comp.symm
  exact hc Module.finrank_zero_of_subsingleton

/-- The multiplication of the fusion rule algebra of an irreducible family `V` closed under
tensor product: the bilinear map on `I →₀ R`, in which the index set `I` is a basis, with value
`a · b = ∑ c, N^c_{a,b} • c` on two basis vectors, where `N^c_{a,b} = dim Hom(V c, V a ⊗ V b)` is
the number of times `V c` occurs in `V a ⊗ V b`. The sum is finite; `I` may be infinite.

See more: ohtsuki-problems-invariants p.134
Convention: the space with basis `I` is `I →₀ R`; the scalars are any commutative semiring `R` and the family lives over any field `k`, the source's being `R = k = ℂ`. -/
def mul (h : IsIrreducibleClosedFamily k V) (R : Type*) [CommSemiring R] :
    (I →₀ R) →ₗ[R] (I →₀ R) →ₗ[R] (I →₀ R) :=
  Finsupp.linearCombination R fun a => Finsupp.linearCombination R fun b =>
    ∑ c ∈ (h.finite_fusionCoeff a b).toFinset,
      Finsupp.single c (fusionCoeff k (V a) (V b) (V c) : R)

end FusionAlgebra

variable {I : Type*} (N : I → I → I → ℕ)

abbrev LeftLabel (a b c d : I) := Σ n : I, Fin (N d n c) × Fin (N n a b)

abbrev RightLabel (a b c d : I) := Σ m : I, Fin (N d a m) × Fin (N m b c)

/-- The matrices `W a b c d` are unitary and satisfy the pentagon relation, as the associativity
matrices of the multiplicities `N` in orthonormal bases do. Of the three systems of equations of a
set of 6j-symbols these are two; `IsSixjSymbols` adds the third, the tetrahedral symmetry. -/
def IsUnitaryAssociativity [Fintype I] [DecidableEq I] {K : Type*} [CommRing K] [StarRing K]
    (W : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) K) : Prop :=
  (∀ a b c d, W a b c d * (W a b c d)ᴴ = 1) ∧ (∀ a b c d, (W a b c d)ᴴ * W a b c d = 1) ∧
  ∀ (a b c d p e f g h : I) (X : Fin (N p e d)) (Y : Fin (N e f c))
    (Z : Fin (N f a b)) (C' : Fin (N p a h)) (D' : Fin (N h b g)) (D : Fin (N g c d)),
    ∑ Cm : Fin (N p f g), W f c d p ⟨e, X, Y⟩ ⟨g, Cm, D⟩ * W a b g p ⟨f, Cm, Z⟩ ⟨h, C', D'⟩ =
      ∑ q : I, ∑ U : Fin (N e a q), ∑ V : Fin (N q b c), ∑ R : Fin (N h q d),
        W a b c e ⟨f, Y, Z⟩ ⟨q, U, V⟩ * W a q d p ⟨e, X, U⟩ ⟨h, C', R⟩ *
          W b c d h ⟨q, R, V⟩ ⟨g, D', D⟩

open scoped ComplexConjugate in
/-- The tetrahedral symmetry relations. The entry of `W a b c d` at the labels `⟨n, X, Y⟩` and
`⟨m, C, D⟩` belongs to the tetrahedron `0 < 1 < 2 < 3` with edge colours `01, 12, 23, 03, 02, 13`
equal to `a, b, c, d, n, m` and with faces `023, 012, 013, 123` labelled `X, Y, C, D`; a reversed
edge carries the dual colour, so the duality is an involution. When the vertices `0, 1`, or `1, 2`, or `2, 3` change places, which
reverses the orientation, the entry divided by the square root of the product of the quantum
dimensions of its colours `n` and `m` becomes its complex conjugate. The bases of the multiplicity
spaces of a face before and after a change of two of its vertices are compared by unitary
matrices, `L` for the first two vertices and `R` for the last two. -/
def HasTetrahedralSymmetry [Fintype I] (dual : I → I) (μ : I → ℝ)
    (W : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) ℂ) : Prop :=
  (∀ a, dual (dual a) = a) ∧
  ∃ (L : ∀ c a b, Matrix (Fin (N c a b)) (Fin (N b (dual a) c)) ℂ)
    (R : ∀ c a b, Matrix (Fin (N c a b)) (Fin (N a c (dual b))) ℂ),
    (∀ c a b, L c a b * (L c a b)ᴴ = 1 ∧ (L c a b)ᴴ * L c a b = 1) ∧
    (∀ c a b, R c a b * (R c a b)ᴴ = 1 ∧ (R c a b)ᴴ * R c a b = 1) ∧
    (∀ (a b c d n m : I) (X : Fin (N d n c)) (D : Fin (N m b c))
        (Y' : Fin (N b (dual a) n)) (C' : Fin (N m (dual a) d)),
      (Real.sqrt (μ n * μ m) : ℂ) * W (dual a) n c m ⟨b, D, Y'⟩ ⟨d, C', X⟩ =
        Real.sqrt (μ b * μ d) * ∑ Y : Fin (N n a b), ∑ C : Fin (N d a m),
          conj (L n a b Y Y') * L d a m C C' * conj (W a b c d ⟨n, X, Y⟩ ⟨m, C, D⟩)) ∧
    (∀ (a b c d n m : I) (X : Fin (N d n c)) (C : Fin (N d a m))
        (Y' : Fin (N a n (dual b))) (D' : Fin (N c (dual b) m)),
      (Real.sqrt (μ n * μ m) : ℂ) * W n (dual b) m d ⟨a, C, Y'⟩ ⟨c, X, D'⟩ =
        Real.sqrt (μ a * μ c) * ∑ Y : Fin (N n a b), ∑ D : Fin (N m b c),
          conj (R n a b Y Y') * L m b c D D' * conj (W a b c d ⟨n, X, Y⟩ ⟨m, C, D⟩)) ∧
    ∀ (a b c d n m : I) (Y : Fin (N n a b)) (C : Fin (N d a m))
        (X' : Fin (N n d (dual c))) (D' : Fin (N b m (dual c))),
      (Real.sqrt (μ n * μ m) : ℂ) * W a m (dual c) n ⟨d, X', C⟩ ⟨b, Y, D'⟩ =
        Real.sqrt (μ d * μ b) * ∑ X : Fin (N d n c), ∑ D : Fin (N m b c),
          conj (R d n c X X') * R m b c D D' * conj (W a b c d ⟨n, X, Y⟩ ⟨m, C, D⟩)

/-- A set of 6j-symbols for fusion rule data: the finite label set `I`, the multiplicities
`N c a b` of `c` in `a · b`, the duality `dual` of labels and the quantum dimensions `μ`. There is
one complex number for six labels and four basis vectors, the entry of `W a b c d` at a left label
and a right label. The symbols satisfy the three systems of equations: unitarity, the pentagon
relation and tetrahedral symmetry.

See more: ohtsuki-problems-invariants p.135
See more: ohtsuki-problems-invariants p.134
See more: ohtsuki-problems-invariants p.135
Convention: the source leaves the equations to its references; they are read for a unitary theory: positive multiplicative dimensions, unitarity for the conjugate transpose, tetrahedral symmetry up to unitary matrices comparing the bases of a face, so independent of the choice of orthonormal bases. -/
structure IsSixjSymbols [Fintype I] [DecidableEq I] (dual : I → I) (μ : I → ℝ)
    (W : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) ℂ) : Prop where
  unitaryAssociativity : IsUnitaryAssociativity N W
  dim_pos : ∀ a, 0 < μ a
  dim_mul : ∀ a b, μ a * μ b = ∑ c, (N c a b : ℝ) * μ c
  tetrahedral : HasTetrahedralSymmetry N dual μ W

end FusionRule

namespace Kauffman

variable {K : Type*} [Field K] (q : Kˣ)

def qInt (n : ℕ) : K := balancedInt q n

def qFactorial (n : ℕ) : K := balancedFactorial q n

def theta (a b c : ℕ) : K :=
  let m := (a + b - c) / 2; let n := (b + c - a) / 2; let p := (a + c - b) / 2
  (-1) ^ (m + n + p) * qFactorial q (m + n + p + 1) * qFactorial q m * qFactorial q n *
    qFactorial q p / (qFactorial q (m + n) * qFactorial q (n + p) * qFactorial q (m + p))

def tet (a b e c d f : ℕ) : K :=
  let as := [(a + d + e) / 2, (b + c + e) / 2, (a + b + f) / 2, (c + d + f) / 2]
  let bs := [(b + d + e + f) / 2, (a + c + e + f) / 2, (a + b + c + d) / 2]
  let lo := as.foldr max 0; let hi := bs.foldr min (a + b + c + d + e + f)
  (bs.map fun y => (as.map fun x => qFactorial q (y - x)).prod).prod /
      ([a, b, c, d, e, f].map (qFactorial q)).prod *
    ∑ t ∈ Finset.range (hi + 1 - lo), (-1) ^ (lo + t) * qFactorial q (lo + t + 1) /
      ((as.map fun x => qFactorial q (lo + t - x)).prod *
        (bs.map fun y => qFactorial q (y - (lo + t))).prod)

def Admissible (a b c : ℕ) : Prop := Even (a + b + c) ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

instance instDecidableAdmissible (a b c : ℕ) : Decidable (Admissible a b c) := by
  unfold Admissible; infer_instance

open scoped Classical in
/-- The quantum `6j`-symbol (`q`-Racah coefficient) `{a b i; c d j}` of `U_q(sl₂)`,
in the normalisation of Kauffman and Lins: for colours `a`, `b`, `c`, `d`, `i`, `j` such that
`(a, b, j)`, `(c, d, j)`, `(a, d, i)` and `(b, c, i)` are admissible triples it is
`Tet[a b i; c d j] · Δ_i / (θ(a, d, i) · θ(b, c, i))` with `Δ_i = (-1)^i [i + 1]`, and `0` for
the other colours.

See more: egno-tensor-categories p.95
Convention: `q` is the `A²` of Kauffman–Lins, any unit of the field; 0 off admissible colours or where a denominator vanishes; colours are highest weights; with Kauffman–Lins trivalent vertices as bases, it is the associator coefficient of `(a ⊗ b) ⊗ c` in `d` from channel `j` to `i`. -/
def quantumSixj (a b i c d j : ℕ) : K :=
  if Admissible a b j ∧ Admissible c d j ∧ Admissible a d i ∧ Admissible b c i then
    tet q a b i c d j * ((-1) ^ i * qInt q (i + 1)) / (theta q a d i * theta q b c i)
  else 0

end Kauffman

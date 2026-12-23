/-
The gradings of the Kac–Moody 2-categories.
-/
import Canon.KacMoody.TwoCategory
import Canon.Bicategory.Presented.Graded
import Canon.QuantumGroup.CartanDatum
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.LinearCombination

/-!
# The gradings of the Kac–Moody 2-categories

For a symmetrizable Cartan matrix with symmetrizers `d_i`, simple roots and coroots pairing to
the Cartan matrix, and a homogeneous matrix `Q`, the defining relations of Rouquier's
2-category `KacMoody.A` and of the 2-category `KacMoody.U` of Khovanov and Lauda are
homogeneous for the following degrees of the generating 2-morphisms: a dot on `E_i` has degree
`2 d_i`, a crossing of `E_i` and `E_j` has degree `-d_i a_ij`, the unit `η_{i,λ}` and the counit
`ε'_{i,λ}` have degree `d_i (1 + ⟨h_i, λ⟩)`, and the counit `ε_{i,λ}` and the unit `η'_{i,λ}`
have degree `d_i (1 - ⟨h_i, λ⟩)`. This gives the gradings

* `KacMoody.A.grading` and
* `KacMoody.U.grading`

of the two 2-categories, in the sense of `CategoryTheory.Bicategory.Grading`.
-/

namespace KacMoody

universe u v w w'

open PresentedBicategory CategoryTheory

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Degrees

variable {Ex : Type w'} (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ)

/-- The degrees of the generating 2-morphisms: a dot on `E_i` has degree `2 d_i`, a crossing of
`E_i` and `E_j` has degree `-d_i a_ij`, the unit `η_{i,λ}` has degree `d_i (1 + ⟨h_i, λ⟩)` and
the counit `ε_{i,λ}` has degree `d_i (1 - ⟨h_i, λ⟩)`; the further generators have the degrees
`exDeg`. -/
def Gen.deg (exDeg : Ex → ℤ) : Gen I X Ex → ℤ
  | Sum.inl (i, _) => 2 * (C.d i : ℤ)
  | Sum.inr (Sum.inl (i, j, _)) => -((C.d i : ℤ) * C.cartan i j)
  | Sum.inr (Sum.inr (Sum.inl (i, lam))) => (C.d i : ℤ) * (1 + h i lam)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))) => (C.d i : ℤ) * (1 - h i lam)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) => exDeg e

/-- The degrees of the further generators of Rouquier's 2-category: `ψ_{ij,λ}` has degree `0`,
`φ_{i,λ,n}` has degree `d_i (⟨h_i, λ⟩ - 1 - 2 n)` and `χ_{i,λ,n}` has degree
`-d_i (1 + ⟨h_i, λ⟩ + 2 n)`, the opposites of the degrees of the entries of `ρ_{i,λ}`. -/
def invDeg : InvGen h → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl ⟨(i, lam), n⟩) => (C.d i : ℤ) * (h i lam - 1 - 2 * (n : ℕ))
  | Sum.inr (Sum.inr ⟨(i, lam), n⟩) => -((C.d i : ℤ) * (1 + h i lam + 2 * (n : ℕ)))

/-- The degrees of the unit `η'_{i,λ}`, which is `d_i (1 - ⟨h_i, λ⟩)`, and of the counit
`ε'_{i,λ}`, which is `d_i (1 + ⟨h_i, λ⟩)`, of the second duality. -/
def leftDeg : LeftGen I X → ℤ
  | Sum.inl (i, lam) => (C.d i : ℤ) * (1 - h i lam)
  | Sum.inr (i, lam) => (C.d i : ℤ) * (1 + h i lam)

end Degrees

section Homogeneous

variable {k : Type w} [CommRing k]

/-- The value of a polynomial in two variables at homogeneous elements of degrees `a` and `b`
is homogeneous of degree `n` if every monomial `u ^ r v ^ s` of it has `r a + s b = n`. -/
theorem evalTwo_mem_homogeneousPart {L : Type*} {G : Type*} {gdeg : G → ℤ}
    (p : MvPolynomial (Fin 2) k) {x y : PreCell k L G} {a b n : ℤ}
    (hx : x ∈ PreCell.homogeneousPart k gdeg a) (hy : y ∈ PreCell.homogeneousPart k gdeg b)
    (hp : ∀ m ∈ p.support, (m 0 : ℤ) * a + (m 1 : ℤ) * b = n) :
    KLRAlgebra.evalTwo p 1 x y ∈ PreCell.homogeneousPart k gdeg n :=
  Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _
    (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      one_mem_homogeneousPart (pow_mem_homogeneousPart hx (m 0)))
      (pow_mem_homogeneousPart hy (m 1))) (by rw [zero_add]; exact hp m hm))

/-- The divided difference of a polynomial in two variables at homogeneous elements of degrees
`a`, `b`, `a` is homogeneous of degree `n - a` if every monomial `u ^ r v ^ s` of the
polynomial has `r a + s b = n`. -/
theorem divDiff_mem_homogeneousPart {L : Type*} {G : Type*} {gdeg : G → ℤ}
    (p : MvPolynomial (Fin 2) k) {x y z : PreCell k L G} {a b n : ℤ}
    (hx : x ∈ PreCell.homogeneousPart k gdeg a) (hy : y ∈ PreCell.homogeneousPart k gdeg b)
    (hz : z ∈ PreCell.homogeneousPart k gdeg a)
    (hp : ∀ m ∈ p.support, (m 0 : ℤ) * a + (m 1 : ℤ) * b = n) :
    KLRAlgebra.divDiff p 1 x y z ∈ PreCell.homogeneousPart k gdeg (n - a) := by
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun j hj => ?_)
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
    (mul_mem_homogeneousPart one_mem_homogeneousPart (pow_mem_homogeneousPart hx j))
    (pow_mem_homogeneousPart hz (m 0 - 1 - j))) (pow_mem_homogeneousPart hy (m 1))) ?_
  have hj' : j < m 0 := Finset.mem_range.1 hj
  have h1 : ((m 0 - 1 - j : ℕ) : ℤ) = (m 0 : ℤ) - 1 - j := by omega
  rw [h1, ← hp m hm]
  ring

variable {α : I → X} {Ex : Type w'} (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ)
  (exDeg : Ex → ℤ)

/-- A dot has degree `2 d_i`. -/
theorem gen_dot_mem_homogeneousPart (lam : X) (u : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    gen k α lam u (Gen.dot i) v ∈
      PreCell.homogeneousPart k (Gen.deg C h exDeg) (2 * (C.d i : ℤ)) :=
  ι_mem_homogeneousPart (u, Gen.dot i _, v)

/-- A crossing of `E_i` and `E_j` has degree `-d_i a_ij`. -/
theorem gen_cross_mem_homogeneousPart (lam : X) (u : List (Letter I)) (i j : I)
    (v : List (Letter I)) :
    gen k α lam u (Gen.cross i j) v ∈
      PreCell.homogeneousPart k (Gen.deg C h exDeg) (-((C.d i : ℤ) * C.cartan i j)) :=
  ι_mem_homogeneousPart (u, Gen.cross i j _, v)

/-- A unit in the region `μ` has degree `d_i (1 + ⟨h_i, μ⟩)`. -/
theorem gen_unit_mem_homogeneousPart (lam : X) (u : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    gen k α lam u (Gen.unit i) v ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg)
      ((C.d i : ℤ) * (1 + h i (wordAct (act α) v lam))) :=
  ι_mem_homogeneousPart (u, Gen.unit i _, v)

/-- A counit in the region `μ` has degree `d_i (1 - ⟨h_i, μ⟩)`. -/
theorem gen_counit_mem_homogeneousPart (lam : X) (u : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    gen k α lam u (Gen.counit i) v ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg)
      ((C.d i : ℤ) * (1 - h i (wordAct (act α) v lam))) :=
  ι_mem_homogeneousPart (u, Gen.counit i _, v)

variable {C h}

/-- The pairing of a coroot with the weight obtained by letting a letter act. -/
theorem coroot_act (hα : ∀ i j, h i (α j) = C.cartan i j) (j : I) (l : Letter I) (mu : X) :
    h j (act α l mu) = h j mu + ((l.1 : ℤˣ) : ℤ) * C.cartan j l.2 := by
  simp [act, hα]

/-- The sideways crossing `σ_ij` has degree zero. -/
theorem sigma_mem_homogeneousPart (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i j : I) :
    sigma k α lam i j ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) 0 := by
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
    (gen_unit_mem_homogeneousPart C h exDeg lam [] j [(1, i), (-1, j)])
    (gen_cross_mem_homogeneousPart C h exDeg lam [(-1, j)] j i [(-1, j)]))
    (gen_counit_mem_homogeneousPart C h exDeg lam [(-1, j), (1, i)] j [])) ?_
  simp only [wordAct_cons, wordAct_nil, coroot_act hα, C.cartan_diag, Units.val_one,
    Units.val_neg]
  ring

/-- A dot has degree `i · i`. -/
theorem gen_dot_mem_homogeneousPart_pairing (lam : X) (u : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    gen k α lam u (Gen.dot i) v ∈
      PreCell.homogeneousPart k (Gen.deg C h exDeg) (C.pairing i i) :=
  mem_homogeneousPart_of_eq (gen_dot_mem_homogeneousPart C h exDeg lam u i v)
    (by rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm])

/-- The common relations are homogeneous for the degrees `KacMoody.Gen.deg`, when `Q` is
homogeneous and has zero diagonal. -/
theorem coreRel_homogeneous (hα : ∀ i j, h i (α j) = C.cartan i j)
    {Q : I → I → MvPolynomial (Fin 2) k} (hQ : KLRAlgebra.IsHomogeneous C.pairing Q)
    (hQ0 : ∀ i, Q i i = 0) (lam : X) (x y : List (Letter I))
    {ρ : PreCell k (Letter I) (Gen I X Ex)} (hρ : ρ ∈ coreRel k α Q lam x y) :
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n := by
  rcases hρ with ⟨i, j, -, -, rfl⟩ | ⟨i, j, -, -, -, rfl⟩ | ⟨i, j, -, -, -, rfl⟩ |
    ⟨i, -, -, rfl⟩ | ⟨i, -, -, rfl⟩ | ⟨i, j, l, -, -, -, rfl⟩ | ⟨i, j, -, -, rfl⟩ |
    ⟨i, -, -, rfl⟩ | ⟨i, -, -, rfl⟩
  · refine ⟨_, sub_mem (mul_mem_homogeneousPart
      (gen_cross_mem_homogeneousPart C h exDeg lam [] i j [])
      (gen_cross_mem_homogeneousPart C h exDeg lam [] j i [])) ?_⟩
    by_cases hij : i = j
    · subst hij
      rw [hQ0 i]
      simp [KLRAlgebra.evalTwo]
    · exact evalTwo_mem_homogeneousPart _
        (gen_dot_mem_homogeneousPart_pairing exDeg lam [(1, i)] j [])
        (gen_dot_mem_homogeneousPart_pairing exDeg lam [] i [(1, j)])
        (fun m hm => (hQ j i (Ne.symm hij) m hm).trans
          (by simp only [QuantumGroup.CartanDatum.pairing]; ring))
  · exact ⟨_, sub_mem (mul_mem_homogeneousPart
      (gen_dot_mem_homogeneousPart C h exDeg lam [] i [(1, j)])
      (gen_cross_mem_homogeneousPart C h exDeg lam [] i j []))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (gen_cross_mem_homogeneousPart C h exDeg lam [] i j [])
        (gen_dot_mem_homogeneousPart C h exDeg lam [(1, j)] i [])) (add_comm _ _))⟩
  · exact ⟨_, sub_mem (mul_mem_homogeneousPart
      (gen_dot_mem_homogeneousPart C h exDeg lam [(1, i)] j [])
      (gen_cross_mem_homogeneousPart C h exDeg lam [] i j []))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (gen_cross_mem_homogeneousPart C h exDeg lam [] i j [])
        (gen_dot_mem_homogeneousPart C h exDeg lam [] j [(1, i)])) (add_comm _ _))⟩
  · exact ⟨0, sub_mem (sub_mem
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h exDeg lam [] i [(1, i)])
        (gen_cross_mem_homogeneousPart C h exDeg lam [] i i []))
        (by rw [C.cartan_diag]; ring))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (gen_cross_mem_homogeneousPart C h exDeg lam [] i i [])
        (gen_dot_mem_homogeneousPart C h exDeg lam [(1, i)] i []))
        (by rw [C.cartan_diag]; ring))) one_mem_homogeneousPart⟩
  · exact ⟨0, add_mem (sub_mem
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h exDeg lam [(1, i)] i [])
        (gen_cross_mem_homogeneousPart C h exDeg lam [] i i []))
        (by rw [C.cartan_diag]; ring))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (gen_cross_mem_homogeneousPart C h exDeg lam [] i i [])
        (gen_dot_mem_homogeneousPart C h exDeg lam [] i [(1, i)]))
        (by rw [C.cartan_diag]; ring))) one_mem_homogeneousPart⟩
  · exact ⟨_, sub_mem (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (gen_cross_mem_homogeneousPart C h exDeg lam [] i j [(1, l)])
      (gen_cross_mem_homogeneousPart C h exDeg lam [(1, j)] i l []))
      (gen_cross_mem_homogeneousPart C h exDeg lam [] j l [(1, i)]))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (gen_cross_mem_homogeneousPart C h exDeg lam [(1, i)] j l [])
        (gen_cross_mem_homogeneousPart C h exDeg lam [] i l [(1, j)]))
        (gen_cross_mem_homogeneousPart C h exDeg lam [(1, l)] i j [])) (by ring))⟩
  · refine ⟨_, sub_mem (sub_mem (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (gen_cross_mem_homogeneousPart C h exDeg lam [] i j [(1, i)])
      (gen_cross_mem_homogeneousPart C h exDeg lam [(1, j)] i i []))
      (gen_cross_mem_homogeneousPart C h exDeg lam [] j i [(1, i)]))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (gen_cross_mem_homogeneousPart C h exDeg lam [(1, i)] j i [])
        (gen_cross_mem_homogeneousPart C h exDeg lam [] i i [(1, j)]))
        (gen_cross_mem_homogeneousPart C h exDeg lam [(1, i)] i j [])) (by ring))) ?_⟩
    by_cases hij : i = j
    · subst hij
      rw [hQ0 i]
      simp [KLRAlgebra.divDiff]
    · exact mem_homogeneousPart_of_eq (divDiff_mem_homogeneousPart _
        (gen_dot_mem_homogeneousPart_pairing exDeg lam [] i [(1, j), (1, i)])
        (gen_dot_mem_homogeneousPart_pairing exDeg lam [(1, i)] j [(1, i)])
        (gen_dot_mem_homogeneousPart_pairing exDeg lam [(1, i), (1, j)] i [])
        (hQ i j hij))
        (by simp only [QuantumGroup.CartanDatum.pairing, C.cartan_diag]; ring)
  · refine ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (gen_unit_mem_homogeneousPart C h exDeg lam [(1, i)] i [])
      (gen_counit_mem_homogeneousPart C h exDeg lam [] i [(1, i)])) ?_) one_mem_homogeneousPart⟩
    simp only [wordAct_cons, wordAct_nil, coroot_act hα, C.cartan_diag, Units.val_one]
    ring
  · refine ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (gen_unit_mem_homogeneousPart C h exDeg lam [] i [(-1, i)])
      (gen_counit_mem_homogeneousPart C h exDeg lam [(-1, i)] i [])) ?_) one_mem_homogeneousPart⟩
    simp only [wordAct_cons, wordAct_nil, coroot_act hα, C.cartan_diag, Units.val_one,
      Units.val_neg]
    ring

end Homogeneous

section Rouquier

variable {k : Type w} [CommRing k] {α : I → X} {C : QuantumGroup.CartanDatum I}
  {h : I → X →+ ℤ}

/-- The generator `ψ_{ij,λ}` has degree zero. -/
theorem psi_mem_homogeneousPart (lam : X) (i j : I) :
    psi k h lam i j ∈ PreCell.homogeneousPart k (Gen.deg C h (invDeg C h)) 0 :=
  ι_mem_homogeneousPart ([], Gen.extra (Sum.inl (i, j, lam)), [])

/-- The generator `φ_{i,λ,n}` has degree `d_i (⟨h_i, λ⟩ - 1 - 2 n)`. -/
theorem phi_mem_homogeneousPart (lam : X) (i : I) (n : Fin (h i lam).toNat) :
    phi k h lam i n ∈ PreCell.homogeneousPart k (Gen.deg C h (invDeg C h))
      ((C.d i : ℤ) * (h i lam - 1 - 2 * (n : ℕ))) := by
  have h1 := ι_mem_homogeneousPart (k := k) (gdeg := Gen.deg C h (invDeg C h))
    (([], Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), n⟩)), []) : Layer (Letter I) (Gen I X (InvGen h)))
  exact h1

/-- The generator `χ_{i,λ,n}` has degree `-d_i (1 + ⟨h_i, λ⟩ + 2 n)`. -/
theorem chi_mem_homogeneousPart (lam : X) (i : I) (n : Fin (-h i lam).toNat) :
    chi k h lam i n ∈ PreCell.homogeneousPart k (Gen.deg C h (invDeg C h))
      (-((C.d i : ℤ) * (1 + h i lam + 2 * (n : ℕ)))) := by
  have h1 := ι_mem_homogeneousPart (k := k) (gdeg := Gen.deg C h (invDeg C h))
    (([], Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), n⟩)), []) : Layer (Letter I) (Gen I X (InvGen h)))
  exact h1

/-- The relations inverting the maps `σ_ij` and `ρ_{i,λ}` are homogeneous for the degrees
`KacMoody.Gen.deg` and `KacMoody.invDeg`. -/
theorem invRel_homogeneous (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X)
    (x y : List (Letter I)) {ρ : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hρ : ρ ∈ invRel k α h lam x y) :
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (invDeg C h)) n := by
  have hσ := fun i j => sigma_mem_homogeneousPart (k := k) (invDeg C h) hα lam i j
  have hψ := fun i j => psi_mem_homogeneousPart (k := k) (C := C) (h := h) lam i j
  have hx := fun u i v => gen_dot_mem_homogeneousPart (k := k) (α := α) C h (invDeg C h) lam u i v
  have hη := fun u i v =>
    gen_unit_mem_homogeneousPart (k := k) (α := α) C h (invDeg C h) lam u i v
  have hε := fun u i v =>
    gen_counit_mem_homogeneousPart (k := k) (α := α) C h (invDeg C h) lam u i v
  rcases hρ with ⟨i, j, -, -, -, rfl⟩ | ⟨i, j, -, -, -, rfl⟩ | ⟨i, -, -, rfl⟩ | ⟨i, -, -, rfl⟩ |
    ⟨i, n, -, -, rfl⟩ | ⟨i, n, -, -, rfl⟩ | ⟨i, m, n, -, -, -, rfl⟩ | ⟨i, n, -, -, rfl⟩ |
    ⟨i, n, -, -, rfl⟩ | ⟨i, n, -, -, rfl⟩ | ⟨i, m, n, -, -, -, rfl⟩ | ⟨i, n, -, -, rfl⟩
  · exact ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (hσ i j) (hψ i j))
      (add_zero 0)) one_mem_homogeneousPart⟩
  · exact ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (hψ i j) (hσ i j))
      (add_zero 0)) one_mem_homogeneousPart⟩
  · refine ⟨0, sub_mem (add_mem (mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart (hσ i i) (hψ i i)) (add_zero 0))
      (Submodule.sum_mem _ fun n _ => mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (mul_mem_homogeneousPart (pow_mem_homogeneousPart (hx [] i [(-1, i)]) n) (hε [] i []))
        (phi_mem_homogeneousPart lam i n)) ?_)) one_mem_homogeneousPart⟩
    simp only [wordAct_nil]
    ring
  · refine ⟨0, sub_mem (add_mem (mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart (hψ i i) (hσ i i)) (add_zero 0))
      (Submodule.sum_mem _ fun n _ => mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (mul_mem_homogeneousPart (chi_mem_homogeneousPart lam i n) (hη [] i []))
        (pow_mem_homogeneousPart (hx [(-1, i)] i []) n)) ?_)) one_mem_homogeneousPart⟩
    simp only [wordAct_nil]
    ring
  · exact ⟨_, mul_mem_homogeneousPart (mul_mem_homogeneousPart (hψ i i)
      (pow_mem_homogeneousPart (hx [] i [(-1, i)]) n)) (hε [] i [])⟩
  · exact ⟨_, mul_mem_homogeneousPart (phi_mem_homogeneousPart lam i n) (hσ i i)⟩
  · exact ⟨_, mul_mem_homogeneousPart (mul_mem_homogeneousPart (phi_mem_homogeneousPart lam i n)
      (pow_mem_homogeneousPart (hx [] i [(-1, i)]) m)) (hε [] i [])⟩
  · refine ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (phi_mem_homogeneousPart lam i n)
        (pow_mem_homogeneousPart (hx [] i [(-1, i)]) n)) (hε [] i [])) ?_)
      one_mem_homogeneousPart⟩
    simp only [wordAct_nil]
    ring
  · exact ⟨_, mul_mem_homogeneousPart (hσ i i) (chi_mem_homogeneousPart lam i n)⟩
  · exact ⟨_, mul_mem_homogeneousPart (mul_mem_homogeneousPart (hη [] i [])
      (pow_mem_homogeneousPart (hx [(-1, i)] i []) n)) (hψ i i)⟩
  · exact ⟨_, mul_mem_homogeneousPart (mul_mem_homogeneousPart (hη [] i [])
      (pow_mem_homogeneousPart (hx [(-1, i)] i []) m)) (chi_mem_homogeneousPart lam i n)⟩
  · refine ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (hη [] i []) (pow_mem_homogeneousPart (hx [(-1, i)] i []) n))
      (chi_mem_homogeneousPart lam i n)) ?_) one_mem_homogeneousPart⟩
    simp only [wordAct_nil]
    ring

end Rouquier

section KhovanovLauda

variable {k : Type w} [CommRing k] {α : I → X} {C : QuantumGroup.CartanDatum I}
  {h : I → X →+ ℤ}

/-- A unit `η'` in the region `μ` has degree `d_i (1 - ⟨h_i, μ⟩)`. -/
theorem gen_lunit_mem_homogeneousPart (lam : X) (u : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    gen k α lam u (Gen.lunit i) v ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
      ((C.d i : ℤ) * (1 - h i (wordAct (act α) v lam))) :=
  ι_mem_homogeneousPart (u, Gen.lunit i _, v)

/-- A counit `ε'` in the region `μ` has degree `d_i (1 + ⟨h_i, μ⟩)`. -/
theorem gen_lcounit_mem_homogeneousPart (lam : X) (u : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    gen k α lam u (Gen.lcounit i) v ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
      ((C.d i : ℤ) * (1 + h i (wordAct (act α) v lam))) :=
  ι_mem_homogeneousPart (u, Gen.lcounit i _, v)

/-- The sideways crossing `σ'_ij` has degree zero. -/
theorem sigma'_mem_homogeneousPart (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) (i j : I) :
    sigma' k α lam i j ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) 0 := by
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
    (gen_lunit_mem_homogeneousPart lam [(-1, j), (1, i)] j [])
    (gen_cross_mem_homogeneousPart C h (leftDeg C h) lam [(-1, j)] i j [(-1, j)]))
    (gen_lcounit_mem_homogeneousPart lam [] j [(1, i), (-1, j)])) ?_
  simp only [wordAct_cons, wordAct_nil, coroot_act hα, C.cartan_diag, Units.val_one,
    Units.val_neg]
  linear_combination (-1 : ℤ) * C.symm i j

/-- The clockwise bubble with `m` dots in the region `λ` has degree
`2 d_i (1 - ⟨h_i, λ⟩ + m)`. -/
theorem bubbleCW_mem_homogeneousPart (lam : X) (i : I) (m : ℕ) :
    bubbleCW k α lam i m ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
      (2 * (C.d i : ℤ) * (1 - h i lam + m)) := by
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
    (gen_lunit_mem_homogeneousPart lam [] i [])
    (pow_mem_homogeneousPart
      (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [] i [(-1, i)]) m))
    (gen_counit_mem_homogeneousPart C h (leftDeg C h) lam [] i [])) ?_
  simp only [wordAct_nil]
  ring

/-- The counterclockwise bubble with `m` dots in the region `λ` has degree
`2 d_i (1 + ⟨h_i, λ⟩ + m)`. -/
theorem bubbleCCW_mem_homogeneousPart (lam : X) (i : I) (m : ℕ) :
    bubbleCCW k α lam i m ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
      (2 * (C.d i : ℤ) * (1 + h i lam + m)) := by
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
    (gen_unit_mem_homogeneousPart C h (leftDeg C h) lam [] i [])
    (pow_mem_homogeneousPart
      (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [(-1, i)] i []) m))
    (gen_lcounit_mem_homogeneousPart lam [] i [])) ?_
  simp only [wordAct_nil]
  ring

omit [AddCommGroup X] in
/-- The coefficient of `t ^ j` of the inverse of a series whose coefficient of `t ^ b` is
homogeneous of degree `e b`, for `b ≥ 1`, is homogeneous of degree `e j`. -/
theorem invSeries_mem_homogeneousPart {L : Type*} {G : Type*} {gdeg : G → ℤ} (c : k) (e : ℤ)
    {q : ℕ → PreCell k L G}
    (hq : ∀ b : ℕ, 1 ≤ b → q b ∈ PreCell.homogeneousPart k gdeg (e * b)) (n j : ℕ) :
    invSeries k c q n j ∈ PreCell.homogeneousPart k gdeg (e * j) := by
  induction n generalizing j with
  | zero => exact zero_mem _
  | succ n ih =>
    rw [invSeries_succ]
    by_cases hj : j = n
    · subst hj
      rw [Function.update_self]
      split_ifs with h0
      · subst h0
        exact mem_homogeneousPart_of_eq (algebraMap_mem_homogeneousPart c) (by simp)
      · refine neg_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b hb => ?_))
        have hb' : b < j := Finset.mem_range.1 hb
        refine mem_homogeneousPart_of_eq
          (mul_mem_homogeneousPart (ih b) (hq (j - b) (by omega))) ?_
        have h1 : ((j - b : ℕ) : ℤ) = (j : ℤ) - b := by omega
        rw [h1]
        ring
    · rw [Function.update_of_ne hj]
      exact ih j

/-- The clockwise bubble, fake or not, whose number of dots exceeds `⟨h_i, λ⟩ - 1` by `a` has
degree `2 d_i a`. -/
theorem cwBubble_mem_homogeneousPart (c : X → I → kˣ) (lam : X) (i : I) (a : ℕ) :
    cwBubble k α h c lam i a ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
      (2 * (C.d i : ℤ) * a) := by
  rw [cwBubble]
  split_ifs with h0
  · refine mem_homogeneousPart_of_eq (bubbleCW_mem_homogeneousPart lam i _) ?_
    rw [Int.toNat_of_nonneg h0]
    ring
  · refine invSeries_mem_homogeneousPart _ _ (fun b hb => ?_) _ _
    refine mem_homogeneousPart_of_eq (bubbleCCW_mem_homogeneousPart lam i _) ?_
    rw [Int.toNat_of_nonneg (by omega)]
    ring

/-- The counterclockwise bubble, fake or not, whose number of dots exceeds `-⟨h_i, λ⟩ - 1` by
`b` has degree `2 d_i b`. -/
theorem ccwBubble_mem_homogeneousPart (c : X → I → kˣ) (lam : X) (i : I) (b : ℕ) :
    ccwBubble k α h c lam i b ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
      (2 * (C.d i : ℤ) * b) := by
  rw [ccwBubble]
  split_ifs with h0
  · refine mem_homogeneousPart_of_eq (bubbleCCW_mem_homogeneousPart lam i _) ?_
    rw [Int.toNat_of_nonneg h0]
    ring
  · refine invSeries_mem_homogeneousPart _ _ (fun a ha => ?_) _ _
    refine mem_homogeneousPart_of_eq (bubbleCW_mem_homogeneousPart lam i _) ?_
    rw [Int.toNat_of_nonneg (by omega)]
    ring

/-- The relations of the 2-category of Khovanov and Lauda beyond the common ones are
homogeneous for the degrees `KacMoody.Gen.deg` and `KacMoody.leftDeg`. -/
theorem extendedRel_homogeneous (hα : ∀ i j, h i (α j) = C.cartan i j)
    (c : X → I → kˣ) (lam : X) (x y : List (Letter I))
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hρ : ρ ∈ extendedRel k α h c lam x y) :
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n := by
  have hσ := fun i j => sigma_mem_homogeneousPart (k := k) (leftDeg C h) hα lam i j
  have hσ' := fun i j => sigma'_mem_homogeneousPart (k := k) hα lam i j
  have hx := fun u i v => gen_dot_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam u i v
  have hτ := fun u i j v =>
    gen_cross_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam u i j v
  have hη := fun u i v =>
    gen_unit_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam u i v
  have hε := fun u i v =>
    gen_counit_mem_homogeneousPart (k := k) (α := α) C h (leftDeg C h) lam u i v
  have hη' := fun u i v =>
    gen_lunit_mem_homogeneousPart (k := k) (α := α) (C := C) (h := h) lam u i v
  have hε' := fun u i v =>
    gen_lcounit_mem_homogeneousPart (k := k) (α := α) (C := C) (h := h) lam u i v
  rcases hρ with ⟨i, -, -, rfl⟩ | ⟨i, -, -, rfl⟩ | ⟨i, -, -, rfl⟩ |
    ⟨i, j, -, -, rfl⟩ | ⟨i, m, -, -, -, rfl⟩ | ⟨i, m, hm, -, -, rfl⟩ |
    ⟨i, m, -, -, -, rfl⟩ | ⟨i, m, hm, -, -, rfl⟩ | ⟨i, j, -, -, -, rfl⟩ |
    ⟨i, j, -, -, -, rfl⟩ | ⟨i, -, -, rfl⟩ | ⟨i, -, -, rfl⟩ | ⟨i, -, -, rfl⟩ |
    ⟨i, -, -, rfl⟩
  · refine ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (hη' [] i [(1, i)]) (hε' [(1, i)] i [])) ?_) one_mem_homogeneousPart⟩
    simp only [wordAct_cons, wordAct_nil, coroot_act hα, C.cartan_diag, Units.val_one]
    ring
  · refine ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (hη' [(-1, i)] i []) (hε' [] i [(-1, i)])) ?_) one_mem_homogeneousPart⟩
    simp only [wordAct_cons, wordAct_nil, coroot_act hα, C.cartan_diag, Units.val_one,
      Units.val_neg]
    ring
  · refine ⟨_, sub_mem (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (hη [] i [(-1, i)]) (hx [(-1, i)] i [(-1, i)])) (hε [(-1, i)] i []))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (hη' [(-1, i)] i []) (hx [(-1, i)] i [(-1, i)])) (hε' [] i [(-1, i)])) ?_)⟩
    simp only [wordAct_cons, wordAct_nil, coroot_act hα, C.cartan_diag, Units.val_one,
      Units.val_neg]
    ring
  · refine ⟨_, sub_mem
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (mul_mem_homogeneousPart
        (hη [] j [(-1, i), (-1, j)])
        (hη [(-1, j)] i [(1, j), (-1, i), (-1, j)]))
        (hτ [(-1, j), (-1, i)] i j [(-1, i), (-1, j)]))
        (hε [(-1, j), (-1, i), (1, j)] i [(-1, j)]))
        (hε [(-1, j), (-1, i)] j []))
      (mem_homogeneousPart_of_eq
        (mul_mem_homogeneousPart (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (mul_mem_homogeneousPart
        (hη' [(-1, i), (-1, j)] i [])
        (hη' [(-1, i), (-1, j), (1, i)] j [(-1, i)]))
        (hτ [(-1, i), (-1, j)] i j [(-1, j), (-1, i)]))
        (hε' [(-1, i)] j [(1, i), (-1, j), (-1, i)]))
        (hε' [] i [(-1, j), (-1, i)])) ?_)⟩
    simp only [wordAct_cons, wordAct_nil, coroot_act hα, C.cartan_diag, Units.val_one,
      Units.val_neg]
    linear_combination (-2 : ℤ) * C.symm i j
  · exact ⟨_, bubbleCW_mem_homogeneousPart lam i m⟩
  · refine ⟨0, sub_mem (mem_homogeneousPart_of_eq (bubbleCW_mem_homogeneousPart lam i m) ?_)
      (algebraMap_mem_homogeneousPart _)⟩
    rw [hm]
    ring
  · exact ⟨_, bubbleCCW_mem_homogeneousPart lam i m⟩
  · refine ⟨0, sub_mem (mem_homogeneousPart_of_eq (bubbleCCW_mem_homogeneousPart lam i m) ?_)
      (algebraMap_mem_homogeneousPart _)⟩
    rw [hm]
    ring
  · exact ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (hσ i j) (hσ' i j))
      (add_zero 0)) one_mem_homogeneousPart⟩
  · exact ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (hσ' i j) (hσ i j))
      (add_zero 0)) one_mem_homogeneousPart⟩
  · refine ⟨_, add_mem
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart (hη' [(1, i)] i [])
        (hτ [] i i [(-1, i)])) (hε [(1, i)] i []))
      (Submodule.sum_mem _ fun f hf => mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (pow_mem_homogeneousPart (hx [] i []) _)
        (whisk_mem_homogeneousPart [(1, i)] []
          (cwBubble_mem_homogeneousPart c lam i f))) ?_)⟩
    have hf' : f < (1 - h i lam).toNat := Finset.mem_range.1 hf
    have h1 : (((1 - h i lam).toNat - 1 - f : ℕ) : ℤ) = -h i lam - f := by omega
    rw [h1]
    simp only [wordAct_nil, C.cartan_diag]
    ring
  · refine ⟨_, sub_mem
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart (hη [] i [(1, i)])
        (hτ [(-1, i)] i i [])) (hε' [] i [(1, i)]))
      (Submodule.sum_mem _ fun g hg => mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (whisk_mem_homogeneousPart [] [(1, i)]
          (ccwBubble_mem_homogeneousPart c (act α (1, i) lam) i g))
        (pow_mem_homogeneousPart (hx [] i []) _)) ?_)⟩
    have hg' : g < (h i (act α (1, i) lam) + 1).toNat := Finset.mem_range.1 hg
    have h1 : (((h i (act α (1, i) lam) + 1).toNat - 1 - g : ℕ) : ℤ) =
        h i (act α (1, i) lam) - g := by omega
    rw [h1]
    simp only [wordAct_cons, wordAct_nil, coroot_act hα, C.cartan_diag, Units.val_one]
    ring
  · refine ⟨0, sub_mem (add_mem one_mem_homogeneousPart (mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart (hσ i i) (hσ' i i)) (add_zero 0)))
      (Submodule.sum_mem _ fun f₁ hf₁ => Submodule.sum_mem _ fun f₂ hf₂ =>
        mem_homogeneousPart_of_eq
        (mul_mem_homogeneousPart (mul_mem_homogeneousPart (mul_mem_homogeneousPart
          (mul_mem_homogeneousPart
          (pow_mem_homogeneousPart (hx [] i [(-1, i)]) _)
          (hε [] i [])) (ccwBubble_mem_homogeneousPart c lam i f₂))
          (hη' [] i []))
          (pow_mem_homogeneousPart (hx [] i [(-1, i)]) _)) ?_)⟩
    have hf₁' : f₁ < (h i lam).toNat := Finset.mem_range.1 hf₁
    have hf₂' : f₂ < (h i lam).toNat - f₁ := Finset.mem_range.1 hf₂
    have h1 : (((h i lam).toNat - 1 - f₁ - f₂ : ℕ) : ℤ) = h i lam - 1 - f₁ - f₂ := by omega
    rw [h1]
    simp only [wordAct_nil]
    ring
  · refine ⟨0, sub_mem (add_mem one_mem_homogeneousPart (mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart (hσ' i i) (hσ i i)) (add_zero 0)))
      (Submodule.sum_mem _ fun g₁ hg₁ => Submodule.sum_mem _ fun g₂ hg₂ =>
        mem_homogeneousPart_of_eq
        (mul_mem_homogeneousPart (mul_mem_homogeneousPart (mul_mem_homogeneousPart
          (mul_mem_homogeneousPart
          (pow_mem_homogeneousPart (hx [(-1, i)] i []) _)
          (hε' [] i [])) (cwBubble_mem_homogeneousPart c lam i g₂))
          (hη [] i []))
          (pow_mem_homogeneousPart (hx [(-1, i)] i []) _)) ?_)⟩
    have hg₁' : g₁ < (-h i lam).toNat := Finset.mem_range.1 hg₁
    have hg₂' : g₂ < (-h i lam).toNat - g₁ := Finset.mem_range.1 hg₂
    have h1 : (((-h i lam).toNat - 1 - g₁ - g₂ : ℕ) : ℤ) = -h i lam - 1 - g₁ - g₂ := by omega
    rw [h1]
    simp only [wordAct_nil]
    ring

end KhovanovLauda

section Gradings

open Bicategory

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- If every `Q i j` with `i ≠ j` is homogeneous of degree `-2 (i · j)` for the weights
`i · i` of `u` and `j · j` of `v`, then the matrix `Q` is homogeneous for the form `i · j`. -/
theorem isHomogeneous_of_isWeightedHomogeneous {k : Type w} [CommRing k]
    (C : QuantumGroup.CartanDatum I) {Q : I → I → MvPolynomial (Fin 2) k}
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) :
    KLRAlgebra.IsHomogeneous C.pairing Q := by
  intro i j hij m hm
  have h1 := hQ i j hij (MvPolynomial.mem_support_iff.1 hm)
  have h2 : Finsupp.weight ![C.pairing i i, C.pairing j j] m =
      (m 0 : ℤ) * C.pairing i i + (m 1 : ℤ) * C.pairing j j := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp [Fin.sum_univ_two]
    · intro l
      exact zero_smul _ _
  rw [← h2, h1]
  have h3 := C.symm i j
  simp only [QuantumGroup.CartanDatum.pairing]
  linarith

instance A.locallyPreadditive : LocallyPreadditive (A k α h Q) :=
  PresentedBicategory.locallyPreadditive

instance U.locallyPreadditive (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)] :
    LocallyPreadditive (U k α h Q c) :=
  PresentedBicategory.locallyPreadditive

/-- The grading of Rouquier's 2-Kac–Moody algebra `A` for a symmetrizable Cartan matrix, with
symmetrizers `d_i` and `i · j = d_i a_ij`: a dot `x_i` has degree `2 d_i`, a crossing `τ_ij` has
degree `-d_i a_ij`, the unit `η_{i,λ}` has degree `d_i (1 + ⟨h_i, λ⟩)` and the counit `ε_{i,λ}`
has degree `d_i (1 - ⟨h_i, λ⟩)`; the entries of the inverses of the maps `σ_ij` and `ρ_{i,λ}`
get the opposite degrees of the entries of these maps. A 2-morphism has degree `n` when it is
the class of a combination of diagrams whose generators have degrees adding up to `n`. The
relations are homogeneous when the simple roots and coroots pair to the Cartan matrix, the
diagonal of `Q` is zero, and each `Q i j` with `i ≠ j` is homogeneous of degree `-2 (i · j)`
when `u` has degree `i · i` and `v` has degree `j · j`.

See more: rouquier-2-kac-moody p.33
See more: rouquier-2-kac-moody p.34
Convention: the coefficient ring `k` is in degree zero and each `Q i j` is asked to be weighted homogeneous, as it is after the source's base change to its ring `k•`, the quotient of its ring `k` by the coefficients of the monomials of `Q_ij` that have another degree. -/
@[instance_reducible]
def A.grading (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) :
    Grading (A k α h Q) :=
  PresentedBicategory.grading (Gen.deg C h (invDeg C h)) fun lam x y _ hρ _ =>
    hρ.elim (coreRel_homogeneous (invDeg C h) hα (isHomogeneous_of_isWeightedHomogeneous C hQ)
      hQ0 lam x y) (invRel_homogeneous hα lam x y)

/-- The grading of the 2-category `U` of Khovanov and Lauda, with `i · j = d_i a_ij`: a dot on
`E_i` has degree `i · i = 2 d_i`, a crossing of `E_i` and `E_j` has degree `-(i · j)`, the cups
and caps `η_{i,λ}` and `ε'_{i,λ}` have degree `d_i (1 + ⟨h_i, λ⟩)`, and `ε_{i,λ}` and `η'_{i,λ}`
have degree `d_i (1 - ⟨h_i, λ⟩)`. A 2-morphism has degree `n` when it is the class of a
combination of diagrams whose generators have degrees adding up to `n`. The relations are
homogeneous when the simple roots and coroots pair to the Cartan matrix, the diagonal of `Q`
is zero, and each `Q i j` with `i ≠ j` is homogeneous of degree `-2 (i · j)` when `u` has
degree `i · i` and `v` has degree `j · j`.

See more: khovanov-lauda-iii p.21
See more: khovanov-lauda-iii p.26
Convention: the grading is on the 2-morphisms between words, the 1-morphisms of `KacMoody.U`; the shifted 1-morphisms and their sums are formed from it afterwards, by `CategoryTheory.Bicategory.Shifted` and formal direct sums. -/
@[instance_reducible]
def U.grading (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
    (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) :
    Grading (U k α h Q c) :=
  PresentedBicategory.grading (Gen.deg C h (leftDeg C h)) fun lam x y _ hρ _ =>
    hρ.elim (coreRel_homogeneous (leftDeg C h) hα (isHomogeneous_of_isWeightedHomogeneous C hQ)
      hQ0 lam x y) (extendedRel_homogeneous hα c lam x y)

end Gradings

end KacMoody

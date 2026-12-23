import Canon.KLR.StendhalProjective
import Canon.Lemmas.KLR.OneStrandNonzero
import Canon.Lemmas.KLR.StendhalProjective

/-!
# Tests for the projective modules `P̃^i_κ` of the algebra of Stendhal diagrams

The elements of `P̃^i_κ = e(i, κ) T̃^λ` are the products `e(i, κ) x`, that is, the elements fixed
by left multiplication by `e(i, κ)`; the algebra acts by multiplication on the right, and
`P̃^i_κ` is a right ideal. The algebra `T̃^λ` is the direct sum of the `P̃^i_κ` of its triples,
each of them is projective, and a homomorphism between two of them is a left multiplication.
The image of `P̃^i_κ` in Webster's algebra `T^λ` is `P^i_κ = e(i, κ) T^λ`, which is zero for a
violated triple. Without black strands `P̃^i_κ` is all of `T̃^λ`. With one red strand and one
black strand, the straight diagram with the black strand on the left is not in the module of
the triple with the black strand on the right, and the crossing in which the black strand
passes to the left lies in the module of the triple along its top and not in the module of
the triple along its bottom.
-/

namespace KLR.StendhalProjectiveSanity

open StendhalAlgebra (projTilde idem up)
open MulOpposite

universe u v

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-! ### The module -/

section General

variable {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The elements of `P̃^i_κ` are the products `e(i, κ) x`. -/
theorem mem_projTilde_iff (s : StendhalTriple lam ν) (y : StendhalAlgebra Q lam ν) :
    y ∈ projTilde Q lam s ↔ ∃ x, y = idem Q lam s * x :=
  StendhalAlgebra.mem_projTilde_iff Q lam s y

/-- The elements of `P̃^i_κ` are the elements fixed by left multiplication by `e(i, κ)`. -/
theorem mem_projTilde_iff_idem_mul (s : StendhalTriple lam ν) (y : StendhalAlgebra Q lam ν) :
    y ∈ projTilde Q lam s ↔ idem Q lam s * y = y :=
  StendhalAlgebra.mem_projTilde_iff_idem_mul Q lam s y

/-- The idempotent `e(i, κ)` lies in `P̃^i_κ`. -/
theorem idem_mem_projTilde (s : StendhalTriple lam ν) : idem Q lam s ∈ projTilde Q lam s :=
  StendhalAlgebra.idem_mem_projTilde Q lam s

/-- The algebra acts on `P̃^i_κ` by multiplication on the right: `P̃^i_κ` is a right ideal. -/
theorem op_smul_mem_projTilde (s : StendhalTriple lam ν) {y : StendhalAlgebra Q lam ν}
    (hy : y ∈ projTilde Q lam s) (a : StendhalAlgebra Q lam ν) :
    op a • y = y * a ∧ y * a ∈ projTilde Q lam s :=
  ⟨rfl, (projTilde Q lam s).smul_mem (op a) hy⟩

/-- The modules `P̃^i_κ` of the triples of a block span `T̃^λ`. -/
theorem iSup_projTilde : ⨆ s : StendhalTriple lam ν, projTilde Q lam s = ⊤ :=
  StendhalAlgebra.iSup_projTilde Q lam

/-- The modules `P̃^i_κ` of the triples of a block are independent, so that `T̃^λ` is their
direct sum. -/
theorem iSupIndep_projTilde :
    iSupIndep fun s : StendhalTriple lam ν => projTilde Q lam s :=
  StendhalAlgebra.iSupIndep_projTilde Q lam

/-- The module `P̃^i_κ` is projective. -/
theorem projective_projTilde (s : StendhalTriple lam ν) :
    Module.Projective (StendhalAlgebra Q lam ν)ᵐᵒᵖ (projTilde Q lam s) :=
  StendhalAlgebra.projective_projTilde Q lam s

/-- A homomorphism from `P̃^i_κ` to `P̃^j_μ` is the left multiplication by the image of
`e(i, κ)`. -/
theorem projTilde_hom_apply (s t : StendhalTriple lam ν)
    (f : projTilde Q lam s →ₗ[(StendhalAlgebra Q lam ν)ᵐᵒᵖ] projTilde Q lam t)
    (y : projTilde Q lam s) :
    (f y : StendhalAlgebra Q lam ν) =
      (f ⟨idem Q lam s, idem_mem_projTilde Q lam s⟩ : StendhalAlgebra Q lam ν) * y :=
  StendhalAlgebra.projTilde_hom_apply Q lam s t f y

/-- The image of `P̃^i_κ` in Webster's algebra `T^λ` is the right ideal `P^i_κ = e(i, κ) T^λ`. -/
theorem exists_mem_projTilde_mk_eq_iff (s : StendhalTriple lam ν)
    (z : TensorProductAlgebra Q lam ν) :
    (∃ y ∈ projTilde Q lam s, TensorProductAlgebra.mk Q lam y = z) ↔
      ∃ x, z = TensorProductAlgebra.idem Q lam s * x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := (mem_projTilde_iff Q lam s y).1 hy
    exact ⟨TensorProductAlgebra.mk Q lam x, map_mul _ _ _⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x', rfl⟩ := TensorProductAlgebra.mk_surjective Q lam x
    exact ⟨idem Q lam s * x', (mem_projTilde_iff Q lam s _).2 ⟨x', rfl⟩, map_mul _ _ _⟩

/-- For a violated triple the image of `P̃^i_κ` in `T^λ` is zero. -/
theorem mk_eq_zero_of_isViolated {s : StendhalTriple lam ν} (hs : s.IsViolated)
    {y : StendhalAlgebra Q lam ν} (hy : y ∈ projTilde Q lam s) :
    TensorProductAlgebra.mk Q lam y = 0 := by
  obtain ⟨x, rfl⟩ := (mem_projTilde_iff Q lam s y).1 hy
  rw [map_mul]
  exact (congrArg (· * _) (TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam hs)).trans
    (zero_mul _)

end General

/-! ### Values -/

section Values

/-- Without black strands the straight diagram is the unit, and `P̃^i_κ` is all of `T̃^λ`. -/
theorem projTilde_zero {l : ℕ} (lam : Fin l → I → ℕ)
    (s : StendhalTriple lam (0 : Multiset I)) : projTilde Q lam s = ⊤ := by
  refine eq_top_iff.2 fun y _ => (mem_projTilde_iff_idem_mul Q lam s y).2 ?_
  rw [StendhalAlgebra.idem_eq_one_zero, one_mul]

open StendhalTriple (oneRight oneLeft oneRight_step)

variable (lam : Fin 1 → I → ℕ) (i : I)

/-- One red strand and one black strand: the straight diagram with the black strand on the left
of the red strand is not in the module of the triple with the black strand on the right. -/
theorem idem_oneLeft_notMem_projTilde_oneRight [Nontrivial k] :
    idem Q lam (oneLeft lam i) ∉ projTilde Q lam (oneRight lam i) := by
  intro h
  have h1 := (mem_projTilde_iff_idem_mul Q lam _ _).1 h
  rw [StendhalAlgebra.idem_mul_idem_of_ne Q lam (oneRight_step (lam := lam) (i := i)).ne] at h1
  exact StendhalAlgebra.idem_ne_zero_of_one Q lam i _ h1.symm

/-- One red strand and one black strand: the crossing in which the black strand passes to the
left of the red strand lies in the module of the triple along its top. -/
theorem up_mem_projTilde_oneLeft :
    up Q lam (oneRight_step (lam := lam) (i := i)) ∈ projTilde Q lam (oneLeft lam i) :=
  (mem_projTilde_iff_idem_mul Q lam _ _).2 (StendhalAlgebra.idem_mul_up Q lam _)

/-- One red strand and one black strand: the crossing in which the black strand passes to the
left of the red strand is not in the module of the triple along its bottom. -/
theorem up_notMem_projTilde_oneRight [Nontrivial k] :
    up Q lam (oneRight_step (lam := lam) (i := i)) ∉ projTilde Q lam (oneRight lam i) := by
  intro h
  have h1 := (mem_projTilde_iff_idem_mul Q lam _ _).1 h
  rw [← StendhalAlgebra.idem_mul_up Q lam (oneRight_step (lam := lam) (i := i)), ← mul_assoc,
    StendhalAlgebra.idem_mul_idem_of_ne Q lam (oneRight_step (lam := lam) (i := i)).ne,
    zero_mul] at h1
  exact StendhalAlgebra.up_ne_zero_of_one Q lam i _
    ((StendhalAlgebra.idem_mul_up Q lam _).symm.trans h1.symm)

end Values

end KLR.StendhalProjectiveSanity

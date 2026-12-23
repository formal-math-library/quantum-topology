import Canon.KLR.Duality
import Canon.Lemmas.KLR.Duality

/-!
# Tests for the duality of graded modules over the algebras `R(ν)`

For the dual `KLRAlgebra.projectiveDual c Q ν P`: the twisted action and the degrees; every
linear map `P → R(ν)` from a finitely generated module is an element; isomorphic modules have
isomorphic duals; the dual of `P{a}` is the dual of `P` shifted by `-a`; the dual of `R(ν)` is
`R(ν)`, the dual of `P_i{a} = R(ν) 1_i {a}` is `P_i{-a}`, and in general the dual of the module
cut out by a homogeneous idempotent matrix is cut out by the transpose of its image under `ψ`,
with the opposite shifts; the dual of a finitely generated graded projective module is again
one, its double dual is the module, and its class in the Grothendieck group is the image of the
class of the module under the bar involution.

For the helper `KLRAlgebra.IsSelfDual`: the modules `R(ν)` and `P_i` are self-dual, a module
isomorphic to a self-dual one is self-dual, the bar involution fixes the class of a self-dual
module, and over `R(i) = k[x]` the module `R(i){s}` is self-dual only for `s = 0`.
-/

namespace KLRAlgebra.DualitySanity

universe u v

open CategoryTheory GradedModuleCatB KTheory IdemModule

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [hc : Fact (∀ i j, c i j = c j i)] (ν : Multiset I)

/-! ### The dual module -/

/-- The action on the dual is twisted by the flip `ψ`: `(a • f)(p) = f(p) * ψ(a)`. -/
theorem dual_smul_apply (P : GradedModuleCatB (grading c Q ν)) (a : KLRAlgebra Q ν)
    (f : projectiveDual c Q ν P) (p : P) : (a • f).1 p = f.1 p * psi Q ν a :=
  dualSMul_apply (psiOp Q ν) a f.1 p

/-- An element of the dual has degree `d` exactly when it sends the component of degree `n` of
the module into the component of degree `n + d` of `R(ν)`, for every `n`. -/
theorem mem_dual_deg_iff (P : GradedModuleCatB (grading c Q ν)) (f : projectiveDual c Q ν P)
    (d : ℤ) :
    f ∈ (projectiveDual c Q ν P).deg d ↔
      ∀ (n : ℤ) (x : P), x ∈ P.deg n → f.1 x ∈ grading c Q ν (n + d) :=
  Iff.rfl

/-- For a finitely generated graded module `P`, every `R(ν)`-linear map `P → R(ν)` is an
element of the dual: the dual is `Hom(P, R(ν))` with the action twisted by `ψ`. -/
theorem exists_dual_eq (P : GradedModuleCatB (grading c Q ν)) [Module.Finite (KLRAlgebra Q ν) P]
    (g : P →ₗ[KLRAlgebra Q ν] KLRAlgebra Q ν) : ∃ f : projectiveDual c Q ν P, f.1 = g :=
  KLRAlgebra.exists_dual_eq c Q ν P g

/-- Two elements of the dual with the same underlying linear map are equal. -/
theorem dual_ext (P : GradedModuleCatB (grading c Q ν)) (f g : projectiveDual c Q ν P)
    (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- Isomorphic graded modules have isomorphic duals. -/
theorem nonempty_dual_iso {P P' : GradedModuleCatB (grading c Q ν)} (e : P ≅ P') :
    Nonempty (projectiveDual c Q ν P ≅ projectiveDual c Q ν P') :=
  KLRAlgebra.nonempty_dual_iso c Q ν e

/-- The duality inverts grading shifts: the dual of `P{a}` is the dual of `P` shifted by
`-a`. -/
theorem nonempty_dual_shift_iso (P : GradedModuleCatB (grading c Q ν)) (a : ℤ) :
    Nonempty (projectiveDual c Q ν (P.shift a) ≅ (projectiveDual c Q ν P).shift (-a)) :=
  KLRAlgebra.nonempty_dual_shift_iso c Q ν P a

/-- The dual of `R(ν)`, as a graded module over itself, is `R(ν)`. -/
theorem nonempty_dual_regular_iso :
    Nonempty (projectiveDual c Q ν (regular (grading c Q ν)) ≅ regular (grading c Q ν)) :=
  KLRAlgebra.nonempty_dual_regular_iso c Q ν

/-- The dual of `R(ν){a}` is `R(ν){-a}`. -/
theorem nonempty_dual_regular_shift_iso (a : ℤ) :
    Nonempty (projectiveDual c Q ν ((regular (grading c Q ν)).shift a) ≅
      (regular (grading c Q ν)).shift (-a)) := by
  obtain ⟨e1⟩ := KLRAlgebra.nonempty_dual_shift_iso c Q ν (regular (grading c Q ν)) a
  obtain ⟨e2⟩ := KLRAlgebra.nonempty_dual_regular_iso c Q ν
  obtain ⟨e3⟩ := nonempty_shift_iso (-a) e2
  exact ⟨e1 ≪≫ e3⟩

/-- The dual of `R(ν) e {a}`, for an idempotent `e` of degree `0`, is `R(ν) ψ(e) {-a}`. -/
theorem nonempty_dual_single_iso (e : KLRAlgebra Q ν) (he : e * e = e)
    (he0 : e ∈ grading c Q ν 0) (a : ℤ) :
    Nonempty (projectiveDual c Q ν (Datum.single e he he0 a).module ≅
      (Datum.single (psi Q ν e) (by rw [← psi_mul, he]) (psi_mem_grading Q c hc.out he0)
        (-a)).module) :=
  KLRAlgebra.nonempty_dual_single_iso c Q ν e he he0 a

/-- The dual of `P_i{a}` is `P_i{-a}`, for a sequence `i` and `P_i = R(ν) 1_i`. -/
theorem nonempty_dual_idem_iso (i : Seq ν) (a : ℤ) :
    Nonempty (projectiveDual c Q ν (Datum.single (idem Q i) (idem_mul_idem Q i)
        (idem_mem_grading c Q ν i) a).module ≅
      (Datum.single (idem Q i) (idem_mul_idem Q i) (idem_mem_grading c Q ν i) (-a)).module) :=
  KLRAlgebra.nonempty_dual_single_idem_iso c Q ν i a

/-- The dual of the module `(⊕ᵢ R(ν){dᵢ}) p` cut out by a homogeneous idempotent matrix `p` is
the module cut out by the transpose of `ψ(p)`, with the shifts `-dᵢ`. -/
theorem nonempty_dual_module_iso {ι : Type} [Fintype ι] (P : Datum (grading c Q ν) ι) :
    Nonempty (projectiveDual c Q ν P.module ≅
      (P.dual (psi Q ν).toAddMonoidHom (psi_mul Q)
        (fun _ _ hx => psi_mem_grading Q c hc.out hx)).module) := by
  classical
  exact IdemModule.nonempty_dual_module_iso (psiOp Q ν) (psiOp_mem_grading c Q ν)
    (psi Q ν).toAddMonoidHom (psi_mul Q) (fun _ _ hx => psi_mem_grading Q c hc.out hx)
    (fun _ => rfl) (psi_psi Q) P

/-- The dual of a finitely generated graded projective module is finitely generated
projective. -/
theorem isFGProjective_dual {P : GradedModuleCatB (grading c Q ν)}
    (hP : isFGProjective (grading c Q ν) P) :
    isFGProjective (grading c Q ν) (projectiveDual c Q ν P) :=
  KLRAlgebra.isFGProjective_dual c Q ν hP

/-- A finitely generated graded projective module is isomorphic to its double dual. -/
theorem nonempty_dual_dual_iso {P : GradedModuleCatB (grading c Q ν)}
    (hP : isFGProjective (grading c Q ν) P) :
    Nonempty (projectiveDual c Q ν (projectiveDual c Q ν P) ≅ P) :=
  KLRAlgebra.nonempty_dual_dual_iso c Q ν hP

/-- Every additive map of `K₀(R(ν))` with the values that define the bar involution sends the
class of a finitely generated graded projective module to the class of its dual. -/
theorem isBar_apply_of {β : K₀ c Q ν →+ K₀ c Q ν} (h : K0.IsBar c Q ν β)
    {P : GradedModuleCatB (grading c Q ν)} (hP : isFGProjective (grading c Q ν) P) :
    β (GradedK0.of P hP) =
      GradedK0.of (projectiveDual c Q ν P) (KLRAlgebra.isFGProjective_dual c Q ν hP) :=
  K0.IsBar.apply_of c Q ν h hP

/-- The bar involution of `K₀(R)` sends the class of a finitely generated graded projective
module to the class of its dual. -/
theorem bar_of_of [DecidableEq I] {P : GradedModuleCatB (grading c Q ν)}
    (hP : isFGProjective (grading c Q ν) P) :
    K0.bar c Q (DirectSum.of (K₀ c Q) ν (GradedK0.of P hP)) =
      DirectSum.of (K₀ c Q) ν
        (GradedK0.of (projectiveDual c Q ν P) (KLRAlgebra.isFGProjective_dual c Q ν hP)) :=
  K0.bar_of_of c Q ν hP

/-! ### Self-dual modules -/

/-- The module `R(ν)` is self-dual. -/
theorem isSelfDual_regular : IsSelfDual c Q ν (regular (grading c Q ν)) :=
  KLRAlgebra.isSelfDual_regular c Q ν

/-- The modules `P_i = R(ν) 1_i` are self-dual. -/
theorem isSelfDual_idem (i : Seq ν) :
    IsSelfDual c Q ν (Datum.single (idem Q i) (idem_mul_idem Q i)
      (idem_mem_grading c Q ν i) 0).module := by
  obtain ⟨e⟩ := KLRAlgebra.nonempty_dual_single_idem_iso c Q ν i 0
  have h : Datum.single (𝒜 := grading c Q ν) (idem Q i) (idem_mul_idem Q i)
      (idem_mem_grading c Q ν i) (-0) =
      Datum.single (idem Q i) (idem_mul_idem Q i) (idem_mem_grading c Q ν i) 0 := by
    rw [neg_zero]
  rw [h] at e
  exact ⟨e.symm⟩

/-- A graded module isomorphic to a self-dual one is self-dual. -/
theorem isSelfDual_of_iso {P P' : GradedModuleCatB (grading c Q ν)} (h : IsSelfDual c Q ν P)
    (e : P ≅ P') : IsSelfDual c Q ν P' :=
  h.of_iso c Q ν e

/-- The bar involution fixes the class of a self-dual finitely generated graded projective
module. -/
theorem bar_of_isSelfDual [DecidableEq I] {P : GradedModuleCatB (grading c Q ν)}
    (h : IsSelfDual c Q ν P) (hP : isFGProjective (grading c Q ν) P) :
    K0.bar c Q (DirectSum.of (K₀ c Q) ν (GradedK0.of P hP)) =
      DirectSum.of (K₀ c Q) ν (GradedK0.of P hP) :=
  h.bar_of c Q ν hP

/-- Over `R(i) = k[x]`, with `i · i ≥ 0` and `k` nonzero, the shifted module `R(i){s}` is
self-dual only for `s = 0`: exactly one shift of `R(i)` is self-dual. -/
theorem isSelfDual_regular_shift_iff [Nontrivial k] (i : I) (hi : 0 ≤ c i i) (s : ℤ) :
    IsSelfDual c Q {i} ((regular (grading c Q ({i} : Multiset I))).shift s) ↔ s = 0 :=
  KLRAlgebra.isSelfDual_regular_shift_iff c Q i hi s

/-- Over `R(i) = k[x]` the module `R(i){1}` is not self-dual. -/
theorem not_isSelfDual_regular_shift_one [Nontrivial k] (i : I) (hi : 0 ≤ c i i) :
    ¬ IsSelfDual c Q {i} ((regular (grading c Q ({i} : Multiset I))).shift 1) := fun h =>
  absurd ((KLRAlgebra.isSelfDual_regular_shift_iff c Q i hi 1).1 h) one_ne_zero

end KLRAlgebra.DualitySanity

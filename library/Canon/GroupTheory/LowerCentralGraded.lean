import Canon.Lemmas.GroupTheory.LowerCentralCommutator
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The graded Lie algebra of the lower central series

For a group `G` with the lower central series `Γ_1 = G`, `Γ_{k+1} = ⁅Γ_k, G⁆`, the commutator
`⁅x, y⁆ = x y x⁻¹ y⁻¹` makes the sum of the abelian groups `Γ_k / Γ_{k+1}`, `k ≥ 1`, tensored
with a commutative ring, a graded Lie algebra over the ring.

## Main definitions

* `Group.LowerCentralGraded R G`: the graded Lie algebra `⨁ k, R ⊗ Γ_k / Γ_{k+1}`.
* `Group.LowerCentralGraded.classOf R k g`: the element that an element `g` of `Γ_k` defines in
  the part of degree `k`.
-/

open scoped TensorProduct DirectSum commutatorElement

namespace Group

variable (R : Type*) [CommRing R] (G : Type*) [Group G]

namespace LowerCentralGraded

/-- The term `Γ_k` of the lower central series, numbered from one. -/
abbrev term (k : ℕ+) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries k.natPred

/-- The term `Γ_{k+1}`, inside `Γ_k`. -/
abbrev nextTerm (k : ℕ+) : Subgroup (term G k) :=
  ((⊤ : Subgroup G).lowerCentralSeries k).subgroupOf (term G k)

/-- The quotient `Γ_k / Γ_{k+1}`. -/
abbrev Quot (k : ℕ+) : Type _ :=
  term G k ⧸ nextTerm G k

/-- The classes of two elements of the same term commute. -/
theorem quot_mul_comm (k : ℕ+) (a b : Quot G k) : a * b = b * a := by
  induction a using QuotientGroup.induction_on with | H a => ?_
  induction b using QuotientGroup.induction_on with | H b => ?_
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  have h := commutator_mem (inv_mem b.2) (inv_mem a.2) (k := k)
    (by have := k.natPred_add_one; omega)
  simpa [commutatorElement_def, mul_assoc] using h

/-- The quotient of two consecutive terms as a commutative group. -/
@[implicit_reducible]
def commGroupQuot (k : ℕ+) : CommGroup (Quot G k) where
  __ := (inferInstance : Group (Quot G k))
  mul_comm := quot_mul_comm G k

attribute [local instance] commGroupQuot

variable {G}

/-- Two elements of `Γ_k` with the same image modulo `Γ_{k+1}` have the same class. -/
theorem quot_eq {k : ℕ+} {m : ℕ} (hm : m = k) {x y : term G k}
    (h : QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries m) (x : G) =
      QuotientGroup.mk' _ (y : G)) :
    (QuotientGroup.mk x : Quot G k) = QuotientGroup.mk y := by
  subst hm
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  exact QuotientGroup.eq.1 h

/-- The natural predecessor of a sum of positive numbers. -/
theorem natPred_add (p q : ℕ+) : (p + q).natPred = p.natPred + q.natPred + 1 := by
  have h1 := p.natPred_add_one
  have h2 := q.natPred_add_one
  have h3 := (p + q).natPred_add_one
  rw [PNat.add_coe] at h3
  omega

/-- The class in `Γ_{p+q} / Γ_{p+q+1}` of the commutator of elements of `Γ_p` and `Γ_q`. -/
def commutatorClass {p q : ℕ+} (g : term G p) (h : term G q) : Quot G (p + q) :=
  QuotientGroup.mk ⟨⁅(g : G), (h : G)⁆, commutator_mem g.2 h.2 (natPred_add p q).le⟩

/-- The commutator class is multiplicative in the first entry. -/
theorem commutatorClass_mul_left {p q : ℕ+} (g g' : term G p) (h : term G q) :
    commutatorClass (g * g') h = commutatorClass g h * commutatorClass g' h := by
  rw [commutatorClass, commutatorClass, commutatorClass, ← QuotientGroup.mk_mul]
  refine quot_eq (m := p.natPred + q.natPred + 2) ?_ ?_
  · have h1 := p.natPred_add_one
    have h2 := q.natPred_add_one
    rw [PNat.add_coe]
    omega
  · exact (mk_commutator_mul_left g.2 g'.2 h.2).trans (map_mul _ _ _).symm

/-- The commutator class is multiplicative in the second entry. -/
theorem commutatorClass_mul_right {p q : ℕ+} (g : term G p) (h h' : term G q) :
    commutatorClass g (h * h') = commutatorClass g h * commutatorClass g h' := by
  rw [commutatorClass, commutatorClass, commutatorClass, ← QuotientGroup.mk_mul]
  refine quot_eq (m := p.natPred + q.natPred + 2) ?_ ?_
  · have h1 := p.natPred_add_one
    have h2 := q.natPred_add_one
    rw [PNat.add_coe]
    omega
  · exact (mk_commutator_mul_right g.2 h.2 h'.2).trans (map_mul _ _ _).symm

variable (G)

/-- The bracket `Γ_p / Γ_{p+1} × Γ_q / Γ_{q+1} → Γ_{p+q} / Γ_{p+q+1}` of the classes of `x` and
`y`: the class of the commutator `x y x⁻¹ y⁻¹`. -/
def bracketQuot (p q : ℕ+) : Quot G p →* Quot G q →* Quot G (p + q) :=
  QuotientGroup.lift (nextTerm G p)
    (MonoidHom.mk'
      (fun g => QuotientGroup.lift (nextTerm G q)
        (MonoidHom.mk' (commutatorClass g) (commutatorClass_mul_right g)) fun h hh => by
          rw [MonoidHom.mem_ker, MonoidHom.mk'_apply, commutatorClass, QuotientGroup.eq_one_iff,
            Subgroup.mem_subgroupOf]
          exact commutator_mem g.2 hh (by
            have h1 := p.natPred_add_one
            rw [PNat.add_coe]
            omega))
      fun g g' => QuotientGroup.monoidHom_ext _
        (MonoidHom.ext fun h => commutatorClass_mul_left g g' h))
    fun g hg => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun h => by
      change commutatorClass g h = 1
      rw [commutatorClass, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact commutator_mem hg h.2 (by
        have h2 := q.natPred_add_one
        rw [PNat.add_coe]
        omega))

/-- The abelian group `Γ_k / Γ_{k+1}`, written additively. -/
abbrev Piece (k : ℕ+) : Type _ :=
  Additive (Quot G k)

/-- The bracket on `Γ_p / Γ_{p+1}` and `Γ_q / Γ_{q+1}` as a map of abelian groups. -/
def bracketPiece (p q : ℕ+) : Piece G p →ₗ[ℤ] Piece G q →ₗ[ℤ] Piece G (p + q) :=
  (AddMonoidHom.mk'
    (fun a => (MonoidHom.toAdditive (bracketQuot G p q a.toMul)).toIntLinearMap)
    fun a b => LinearMap.ext fun h =>
      congrArg Additive.ofMul (by rw [toMul_add, map_mul]; rfl)).toIntLinearMap

/-- The bracket on the parts of degree `p` and `q` after tensoring with the ring. -/
noncomputable def bracketTensor (p q : ℕ+) :
    R ⊗[ℤ] Piece G p →ₗ[R] R ⊗[ℤ] Piece G q →ₗ[R] R ⊗[ℤ] Piece G (p + q) :=
  LinearMap.liftBaseChange R ((LinearMap.baseChangeHom ℤ R _ _).comp (bracketPiece G p q))

end LowerCentralGraded

attribute [local instance] LowerCentralGraded.commGroupQuot

/-- The graded Lie algebra `gr(G) ⊗ R = ⊕_{k ≥ 1} (Γ_k / Γ_{k+1}) ⊗ R` of the lower central series
`Γ_1 = G`, `Γ_{k+1} = ⁅Γ_k, G⁆` of the group `G`, over the commutative ring `R`: the bracket of
the classes of `x ∈ Γ_k` and `y ∈ Γ_l` is the class of `x y x⁻¹ y⁻¹` in degree `k + l`.

See more: lima-filho-schenck-holonomy-lie-algebras p.2
Convention: any group and any commutative ring of coefficients, where the page takes a fundamental group and the rationals; the degrees are the positive integers and `Γ_k` is Mathlib's term `k - 1` of the lower central series. -/
def LowerCentralGraded : Type _ :=
  ⨁ k : ℕ+, R ⊗[ℤ] LowerCentralGraded.Piece G k

namespace LowerCentralGraded

noncomputable instance instAddCommGroup : AddCommGroup (LowerCentralGraded R G) :=
  inferInstanceAs (AddCommGroup (⨁ k : ℕ+, R ⊗[ℤ] Piece G k))

noncomputable instance instModule : Module R (LowerCentralGraded R G) :=
  inferInstanceAs (Module R (⨁ k : ℕ+, R ⊗[ℤ] Piece G k))

/-- The inclusion of the part of degree `k`. -/
noncomputable def incl (k : ℕ+) : R ⊗[ℤ] Piece G k →ₗ[R] LowerCentralGraded R G :=
  DirectSum.lof R ℕ+ (fun k => R ⊗[ℤ] Piece G k) k

/-- The part of degree `k`, the image of `R ⊗ Γ_k / Γ_{k+1}`.

See more: lima-filho-schenck-holonomy-lie-algebras p.2 -/
noncomputable def degreePart (k : ℕ+) : Submodule R (LowerCentralGraded R G) :=
  LinearMap.range (incl R G k)

variable {G}

/-- The class of an element `g` of `Γ_k` modulo `Γ_{k+1}`, tensored with `1`, as an element of
degree `k`. -/
noncomputable def cls (k : ℕ+) (g : term G k) : LowerCentralGraded R G :=
  incl R G k (1 ⊗ₜ Additive.ofMul (QuotientGroup.mk g))

variable (G)

/-- The bracket with the parts of degree `q`, for the first entry of degree `p`. -/
noncomputable def bracketLeft (p q : ℕ+) :
    R ⊗[ℤ] Piece G q →ₗ[R] R ⊗[ℤ] Piece G p →ₗ[R] LowerCentralGraded R G :=
  ((bracketTensor R G p q).compr₂ (incl R G (p + q))).flip

/-- The bracket with an element of degree `p` in the first entry. -/
noncomputable def bracketRow (p : ℕ+) :
    LowerCentralGraded R G →ₗ[R] R ⊗[ℤ] Piece G p →ₗ[R] LowerCentralGraded R G :=
  DirectSum.toModule R ℕ+ _ (bracketLeft R G p)

/-- The bracket of the graded Lie algebra, as a bilinear map. -/
noncomputable def bracketHom :
    LowerCentralGraded R G →ₗ[R] LowerCentralGraded R G →ₗ[R] LowerCentralGraded R G :=
  DirectSum.toModule R ℕ+ _ fun p => (bracketRow R G p).flip

variable {G}

/-- The bracket with an element of degree `p` in the first entry, on the part of degree `q`. -/
theorem bracketRow_incl (p q : ℕ+) (b : R ⊗[ℤ] Piece G q) :
    bracketRow R G p (incl R G q b) = bracketLeft R G p q b :=
  DirectSum.toModule_lof (ι := ℕ+) R (φ := bracketLeft R G p) q b

/-- The bracket of an element of degree `p`. -/
theorem bracketHom_incl_left (p : ℕ+) (a : R ⊗[ℤ] Piece G p) :
    bracketHom R G (incl R G p a) = (bracketRow R G p).flip a :=
  DirectSum.toModule_lof (ι := ℕ+) R (φ := fun p => (bracketRow R G p).flip) p a

/-- The bracket on the parts of degree `p` and `q`. -/
theorem bracketHom_incl (p q : ℕ+) (a : R ⊗[ℤ] Piece G p) (b : R ⊗[ℤ] Piece G q) :
    bracketHom R G (incl R G p a) (incl R G q b) = incl R G (p + q) (bracketTensor R G p q a b) := by
  rw [bracketHom_incl_left, LinearMap.flip_apply, bracketRow_incl, bracketLeft,
    LinearMap.flip_apply, LinearMap.compr₂_apply]

/-- The bracket of the classes of two elements is the class of their commutator. -/
theorem bracketHom_cls (p q : ℕ+) (g : term G p) (h : term G q) :
    bracketHom R G (cls R p g) (cls R q h) =
      cls R (p + q) ⟨⁅(g : G), (h : G)⁆, commutator_mem g.2 h.2 (natPred_add p q).le⟩ := by
  rw [cls, cls, bracketHom_incl]
  simp [bracketTensor, bracketPiece]
  rfl

/-- Two linear maps that agree on the classes are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module R M] {f f' : LowerCentralGraded R G →ₗ[R] M}
    (h : ∀ (k : ℕ+) (g : term G k), f (cls R k g) = f' (cls R k g)) : f = f' := by
  refine DirectSum.linearMap_ext _ fun k => TensorProduct.AlgebraTensorModule.ext fun r a => ?_
  change f (incl R G k (r ⊗ₜ a)) = f' (incl R G k (r ⊗ₜ a))
  induction a using Additive.rec with | _ a => ?_
  induction a using QuotientGroup.induction_on with | H g => ?_
  have e : r ⊗ₜ[ℤ] Additive.ofMul (QuotientGroup.mk g : Quot G k) =
      r • ((1 : R) ⊗ₜ[ℤ] Additive.ofMul (QuotientGroup.mk g : Quot G k)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [e, map_smul]
  exact congrArg (r • ·) (h k g)

/-- Classes in equal degrees of elements with the same image modulo the next term are equal. -/
theorem cls_congr {k k' : ℕ+} (e : k = k') {g : term G k} {g' : term G k'}
    (h : QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries k) (g : G) =
      QuotientGroup.mk' _ (g' : G)) : cls R k g = cls R k' g' := by
  subst e
  rw [cls, cls, quot_eq rfl h]

/-- To prove a property of all elements, prove it for zero, for the parts and for sums. -/
theorem induction_incl {motive : LowerCentralGraded R G → Prop} (x : LowerCentralGraded R G)
    (zero : motive 0) (incl : ∀ (k : ℕ+) (a : R ⊗[ℤ] Piece G k), motive (incl R G k a))
    (add : ∀ a b, motive a → motive b → motive (a + b)) : motive x :=
  DirectSum.induction_on x zero incl add

/-- The class of a product is the sum of the classes. -/
theorem cls_mul {k : ℕ+} (g g' : term G k) :
    cls R k (g * g') = cls R k g + cls R k g' := by
  rw [cls, cls, cls, QuotientGroup.mk_mul, ofMul_mul, TensorProduct.tmul_add, map_add]

/-- The class of an element of the next term vanishes. -/
theorem cls_eq_zero {k : ℕ+} {g : term G k}
    (h : (g : G) ∈ (⊤ : Subgroup G).lowerCentralSeries k) : cls R k g = 0 := by
  rw [cls, (QuotientGroup.eq_one_iff g).2 (Subgroup.mem_subgroupOf.2 h), ofMul_one,
    TensorProduct.tmul_zero, map_zero]

/-- The rearrangement that turns the cyclic form of the Jacobi identity into the Leibniz form. -/
theorem eq_add_of_cyclic {M : Type*} [AddCommGroup M] {A X Y Z V W : M} (hw : X + Y + Z = 0)
    (h1 : A + Y = 0) (h2 : V + W = 0) (h3 : W + Z = 0) : A = X + V := by
  linear_combination (norm := abel) h1 - h2 + h3 - hw

variable (G)

/-- The bracket is skew. -/
theorem bracketHom_add_swap (x y : LowerCentralGraded R G) :
    bracketHom R G x y + bracketHom R G y x = 0 := by
  suffices h : bracketHom R G + (bracketHom R G).flip = 0 from LinearMap.congr_fun₂ h x y
  refine hom_ext R fun p g => hom_ext R fun q h => ?_
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.flip_apply, bracketHom_cls,
    bracketHom_cls, LinearMap.zero_apply, LinearMap.zero_apply]
  have hm : ⁅(h : G), (g : G)⁆ ∈ term G (p + q) :=
    commutator_mem h.2 g.2 (by rw [natPred_add]; omega)
  rw [cls_congr R (add_comm q p) (g' := ⟨_, hm⟩) rfl, ← cls_mul]
  refine cls_eq_zero R ?_
  rw [Subgroup.coe_mul]
  change ⁅(g : G), (h : G)⁆ * ⁅(h : G), (g : G)⁆ ∈ _
  rw [← commutatorElement_inv (g : G) (h : G), mul_inv_cancel]
  exact one_mem _

/-- The bracket of every element with itself vanishes. -/
theorem bracketHom_self (x : LowerCentralGraded R G) : bracketHom R G x x = 0 := by
  induction x using induction_incl with
  | zero => rw [map_zero]
  | incl p a =>
    induction a using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul r a =>
      induction a using Additive.rec with | _ a => ?_
      induction a using QuotientGroup.induction_on with | H g => ?_
      have e : r ⊗ₜ[ℤ] Additive.ofMul (QuotientGroup.mk g : Quot G p) =
          r • ((1 : R) ⊗ₜ[ℤ] Additive.ofMul (QuotientGroup.mk g : Quot G p)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [e, map_smul, LinearMap.smul_apply]
      change r • r • bracketHom R G (cls R p g) (cls R p g) = 0
      rw [bracketHom_cls, cls_eq_zero R (by simp), smul_zero, smul_zero]
    | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply, ha, hb, zero_add, add_zero]
      rw [add_comm]
      exact bracketHom_add_swap R G _ _
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb, zero_add, add_zero]
    rw [add_comm]
    exact bracketHom_add_swap R G _ _

/-- The Jacobi identity in the form of Leibniz. -/
theorem bracketHom_leibniz (x y z : LowerCentralGraded R G) :
    bracketHom R G x (bracketHom R G y z) =
      bracketHom R G (bracketHom R G x y) z + bracketHom R G y (bracketHom R G x z) := by
  let B := bracketHom R G
  have key : ∀ (p q s : ℕ+) (a : term G p) (b : term G q) (c : term G s),
      B (cls R p a) (B (cls R q b) (cls R s c)) =
        B (B (cls R p a) (cls R q b)) (cls R s c) +
          B (cls R q b) (B (cls R p a) (cls R s c)) := fun p q s a b c => by
    have hs : ∀ u v, B u v + B v u = 0 := bracketHom_add_swap R G
    have hw : B (B (cls R p a) (cls R q b)) (cls R s c) +
        B (B (cls R q b) (cls R s c)) (cls R p a) +
          B (B (cls R s c) (cls R p a)) (cls R q b) = 0 := by
      simp only [B, bracketHom_cls]
      have hp := p.natPred_add_one
      have hq := q.natPred_add_one
      have hr := s.natPred_add_one
      have e1 : q + s + p = p + q + s := by rw [add_comm (q + s) p, add_assoc]
      have e2 : s + p + q = p + q + s := by rw [add_assoc s p q, add_comm]
      have h1 : ⁅⁅(b : G), (c : G)⁆, (a : G)⁆ ∈ term G (p + q + s) :=
        commutator_mem (commutator_mem b.2 c.2 le_rfl) a.2 (by simp only [natPred_add]; omega)
      have h2 : ⁅⁅(c : G), (a : G)⁆, (b : G)⁆ ∈ term G (p + q + s) :=
        commutator_mem (commutator_mem c.2 a.2 le_rfl) b.2 (by simp only [natPred_add]; omega)
      rw [cls_congr R e1 (g' := ⟨_, h1⟩) rfl, cls_congr R e2 (g' := ⟨_, h2⟩) rfl,
        ← cls_mul, ← cls_mul]
      refine cls_eq_zero R ?_
      have h := mk_hallWitt a.2 b.2 c.2
      rwa [show p.natPred + q.natPred + s.natPred + 3 = ((p + q + s : ℕ+) : ℕ) by
        rw [PNat.add_coe, PNat.add_coe]; omega] at h
    have h1 := hs (cls R p a) (B (cls R q b) (cls R s c))
    have h2 := hs (cls R q b) (B (cls R p a) (cls R s c))
    have h3 : B (B (cls R p a) (cls R s c)) (cls R q b) +
        B (B (cls R s c) (cls R p a)) (cls R q b) = 0 := by
      rw [← LinearMap.add_apply, ← map_add, hs, map_zero, LinearMap.zero_apply]
    exact eq_add_of_cyclic hw h1 h2 h3
  have k1 : ∀ (p q : ℕ+) (a : term G p) (b : term G q),
      B (cls R p a) (B (cls R q b) z) =
        B (B (cls R p a) (cls R q b)) z + B (cls R q b) (B (cls R p a) z) :=
    fun p q a b => LinearMap.congr_fun (hom_ext R (f := (B (cls R p a)).comp (B (cls R q b)))
      (f' := B (B (cls R p a) (cls R q b)) + (B (cls R q b)).comp (B (cls R p a)))
      fun s c => key p q s a b c) z
  have k2 : ∀ (p : ℕ+) (a : term G p), B (cls R p a) (B y z) =
      B (B (cls R p a) y) z + B y (B (cls R p a) z) :=
    fun p a => LinearMap.congr_fun (hom_ext R (f := (B (cls R p a)).comp (B.flip z))
      (f' := (B.flip z).comp (B (cls R p a)) + B.flip (B (cls R p a) z))
      fun q b => k1 p q a b) y
  exact LinearMap.congr_fun (hom_ext R (f := B.flip (B y z))
    (f' := (B.flip z).comp (B.flip y) + (B y).comp (B.flip z))
    fun p a => k2 p a) x

/-- The bracket of the graded Lie algebra: bilinear, and on classes the class of the
commutator.

See more: lima-filho-schenck-holonomy-lie-algebras p.2 -/
noncomputable def lieBracket (x y : LowerCentralGraded R G) : LowerCentralGraded R G :=
  bracketHom R G x y

/-- The commutator makes the sum of the tensored quotients a Lie ring. -/
noncomputable instance instLieRing : LieRing (LowerCentralGraded R G) where
  bracket := lieBracket R G
  add_lie x y z := by simp [lieBracket]
  lie_add x y z := by simp [lieBracket]
  lie_self x := bracketHom_self R G x
  leibniz_lie x y z := bracketHom_leibniz R G x y z

/-- The commutator makes the sum of the tensored quotients a Lie algebra over the ring. -/
noncomputable instance instLieAlgebra : LieAlgebra R (LowerCentralGraded R G) where
  lie_smul t x y := by simp [Bracket.bracket, lieBracket]

variable {G}

/-- The element that an element `g` of `Γ_k` defines in degree `k`: its class modulo `Γ_{k+1}`,
tensored with `1`.

See more: lima-filho-schenck-holonomy-lie-algebras p.2 -/
noncomputable def classOf (k : ℕ+) (g : G)
    (hg : g ∈ (⊤ : Subgroup G).lowerCentralSeries k.natPred) : LowerCentralGraded R G :=
  cls R k ⟨g, hg⟩

end LowerCentralGraded

end Group

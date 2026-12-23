import Canon.Algebra.Vertex.FieldTheory.Basic
import Canon.Algebra.Vertex.FieldTheory.Fields
import Canon.Lemmas.ComplementaryLemmas.VertexModes.Filtration
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Algebra.Nonarchimedean.Bases
import Mathlib.Topology.Algebra.Nonarchimedean.Completion


open VertexOperator TensorProduct

noncomputable section

variable {R V M N : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N]

namespace LaurentSeries

variable (R) in
def powerSeriesMap (c : ℕ → M →ₗ[R] N) : LaurentSeries M →ₗ[R] LaurentSeries N :=
  have fin : ∀ (f : LaurentSeries M) (n : ℤ),
      (Function.support fun k : ℕ => c k (f.coeff (n - k))).Finite := fun f n =>
    (Set.finite_Iic (n - f.order).toNat).subset fun k hk => by
      by_contra h
      simp only [Set.mem_Iic, not_le] at h
      exact hk (by dsimp only; rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), map_zero])
  { toFun := fun f => HahnSeries.ofSuppBddBelow (fun n => ∑ᶠ k : ℕ, c k (f.coeff (n - k)))
      ⟨f.order, fun n hn => by
        by_contra hlt
        exact hn (finsum_eq_zero_of_forall_eq_zero fun k => by
          rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), map_zero])⟩
    map_add' := fun f g => by
      ext n
      simp only [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_add, map_add]
      exact finsum_add_distrib (fin f n) (fin g n)
    map_smul' := fun r f => by
      ext n
      simp only [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_smul, map_smul,
        RingHom.id_apply]
      exact (smul_finsum' r (fin f n)).symm }

variable (R) in
def negVarModule : LaurentSeries M →ₗ[R] LaurentSeries M where
  toFun f := HahnSeries.ofSuppBddBelow (fun n => (n.negOnePow : ℤ) • f.coeff n)
    ⟨f.order, fun n hn => by
      by_contra hlt
      exact hn (by dsimp only; rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), smul_zero])⟩
  map_add' f g := by ext n; exact smul_add _ _ _
  map_smul' r f := by ext n; exact smul_comm _ _ _

end LaurentSeries

namespace VertexOperator

def hasseDeriv (k : ℕ) (A : VertexOperator R V) : VertexOperator R V where
  toFun v := HahnModule.of R (LaurentSeries.hasseDeriv R k ((HahnModule.of R).symm (A v)))
  map_add' v w := by rw [map_add, HahnModule.of_symm_add, map_add, HahnModule.of_add]
  map_smul' r v := by
    rw [map_smul]
    exact map_smul (LaurentSeries.hasseDeriv R k) r _

def intertwining [Algebra ℚ R] (Y : V →ₗ[R] VertexOperator R M) (T : Module.End R M) (c : M) :
    HVertexOperator ℤ R V M where
  toFun b := HahnModule.of R (LaurentSeries.powerSeriesMap R
    (fun k => algebraMap ℚ R (k.factorial : ℚ)⁻¹ • T ^ k)
    (LaurentSeries.negVarModule R ((HahnModule.of R).symm (Y b c))))
  map_add' b b' := by
    rw [map_add, LinearMap.add_apply, HahnModule.of_symm_add, map_add, map_add, HahnModule.of_add]
  map_smul' r b := by
    rw [map_smul, LinearMap.smul_apply]
    exact map_smul (LaurentSeries.powerSeriesMap R _ ∘ₗ LaurentSeries.negVarModule R) r _

end VertexOperator

namespace VertexAlgebra

variable (A : VertexAlgebra R V)

def IsCommutative : Prop := ∀ (a b : V) (m n : ℤ), Commute ((A.Y a)[[m]]) ((A.Y b)[[n]])

def center : Submodule R V where
  carrier := {b | ∀ (a : V) (n : ℤ), 0 ≤ n → ((A.Y a)[[n]]) b = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    intro a n hn
    rw [map_add, hx a n hn, hy a n hn, add_zero]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, implies_true]
  smul_mem' r x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro a n hn
    rw [map_smul, hx a n hn, smul_zero]

abbrev FourierModes : Type _ :=
  (ℤ →₀ V) ⧸ LinearMap.range (Finsupp.lsum ℕ fun n : ℤ =>
    (Finsupp.lsingle n : V →ₗ[R] ℤ →₀ V) ∘ₗ A.translation + n • Finsupp.lsingle (n - 1))

def fourierMode (a : V) (n : ℤ) : A.FourierModes := Submodule.Quotient.mk (Finsupp.single n a)

def IsFourierModeBracket (β : A.FourierModes →ₗ[R] A.FourierModes →ₗ[R] A.FourierModes) : Prop :=
  ∀ (a b : V) (m k : ℤ), β (A.fourierMode a m) (A.fourierMode b k) =
    ∑ᶠ n : ℕ, Ring.choose m n • A.fourierMode (((A.Y a)[[n]]) b) (m + k - n)

def fourierModesGrading (𝒱 : ℤ → Submodule R V) (d : ℤ) : Submodule R A.FourierModes :=
  Submodule.span R {x | ∃ (m n : ℤ) (a : V), a ∈ 𝒱 m ∧ -n + m - 1 = d ∧ x = A.fourierMode a n}

abbrev CompletedFourierModes : Type _ :=
  (V ⊗[R] LaurentSeries R) ⧸ LinearMap.range (TensorProduct.map A.translation LinearMap.id +
    TensorProduct.map LinearMap.id (LaurentSeries.derivative R))

def IsCompletedFourierModeBracket (β : A.CompletedFourierModes →ₗ[R] A.CompletedFourierModes →ₗ[R]
    A.CompletedFourierModes) : Prop :=
  ∀ (a b : V) (f g : LaurentSeries R),
    β (Submodule.Quotient.mk (a ⊗ₜ f)) (Submodule.Quotient.mk (b ⊗ₜ g)) =
      ∑ᶠ n : ℕ, Submodule.Quotient.mk
        (((A.Y a)[[n]]) b ⊗ₜ[R] (LaurentSeries.hasseDeriv R n f * g))

def residueMap : V ⊗[R] LaurentSeries R →ₗ[R] Module.End R V :=
  TensorProduct.lift (LinearMap.mk₂ R (fun a f =>
    { toFun := fun v => ((HahnModule.of R).symm (f • A.Y a v)).coeff (-1)
      map_add' := fun v w => by
        simp only [map_add, smul_add, HahnModule.of_symm_add, Int.reduceNeg,
          HahnSeries.coeff_add', Pi.add_apply]
      map_smul' := fun r v => by
        simp only [map_smul, ← smul_comm r f]
        rfl } : V → LaurentSeries R → Module.End R V)
    (fun a a' f => by
      ext v
      simp only [map_add, LinearMap.add_apply, smul_add, HahnModule.of_symm_add, Int.reduceNeg,
        HahnSeries.coeff_add', Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk])
    (fun r a f => by
      ext v
      simp only [map_smul, LinearMap.smul_apply, ← smul_comm r f, Int.reduceNeg,
        LinearMap.coe_mk, AddHom.coe_mk]
      rfl)
    (fun a f f' => by
      ext v
      simp only [add_smul, HahnModule.of_symm_add, Int.reduceNeg, HahnSeries.coeff_add',
        Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply])
    (fun r a f => by
      ext v
      simp only [smul_assoc, Int.reduceNeg, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.smul_apply]
      rfl))

end VertexAlgebra

namespace ComplementaryLemmas.VertexAlgebra

variable (A : VertexAlgebra R V) (g : A.Grading)

/-- The defining relation of the universal enveloping algebra of the Lie algebra `U'(V)` of Fourier
coefficients: the commutator of `a_[m]` and `b_[k]` is their bracket
`∑_{n ≥ 0} C(m, n) (a₍ₙ₎ b)_[m+k-n]`. -/
def ModeRelation (x y : TensorAlgebra R A.FourierModes) : Prop :=
  ∃ (a b : V) (m k : ℤ),
    x = TensorAlgebra.ι R (A.fourierMode a m) * TensorAlgebra.ι R (A.fourierMode b k) -
      TensorAlgebra.ι R (A.fourierMode b k) * TensorAlgebra.ι R (A.fourierMode a m) ∧
    y = TensorAlgebra.ι R (∑ᶠ n : ℕ, Ring.choose m n • A.fourierMode (((A.Y a)[[n]]) b) (m + k - n))

/-- The universal enveloping algebra `U(U'(V))` of the Lie algebra of Fourier coefficients of a
`ℤ`-graded vertex algebra. The grading enters only in its topology. -/
def ModeAlgebra (_ : A.Grading) : Type _ := RingQuot (ModeRelation A)

instance : Ring (ModeAlgebra A g) := inferInstanceAs (Ring (RingQuot (ModeRelation A)))

instance : Algebra R (ModeAlgebra A g) := inferInstanceAs (Algebra R (RingQuot (ModeRelation A)))

/-- The projection of the tensor algebra onto `U(U'(V))`. -/
def mkModeAlgebra : TensorAlgebra R A.FourierModes →ₐ[R] ModeAlgebra A g :=
  RingQuot.mkAlgHom R (ModeRelation A)

/-- The map `a ↦ a_[n]` into `U(U'(V))`. -/
def ofMode (n : ℤ) : V →ₗ[R] ModeAlgebra A g :=
  (mkModeAlgebra A g).toLinearMap ∘ₗ TensorAlgebra.ι R ∘ₗ Submodule.mkQ _ ∘ₗ Finsupp.lsingle n

end ComplementaryLemmas.VertexAlgebra

open ComplementaryLemmas.VertexAlgebra in
/-- The left ideal `I_N` of `U(U'(V))`, generated by the Fourier coefficients `a_[n]` with `a` of
degree `m` and `n ≥ N + m`. -/
def VertexAlgebra.EnvelopingAlgebra.leftIdeal (A : VertexAlgebra R V) (g : A.Grading) (N : ℤ) :
    Ideal (ModeAlgebra A g) :=
  ComplementaryLemmas.VertexModes.modeIdeal g (ofMode A g) N

namespace ComplementaryLemmas.VertexAlgebra

open _root_.VertexAlgebra.EnvelopingAlgebra (leftIdeal)

variable (A : VertexAlgebra R V) (g : A.Grading)

/-- The bracket of two Fourier coefficients is a finite sum. -/
theorem finite_support_bracket (a b : V) (m k : ℤ) : (Function.support fun n : ℕ =>
    Ring.choose m n • A.fourierMode (((A.Y a)[[n]]) b) (m + k - n)).Finite := by
  refine (Set.finite_Iic (-((HahnModule.of R).symm (A.Y a b)).order).toNat).subset fun j hj => ?_
  by_contra hjN
  rw [Set.mem_Iic, not_le] at hjN
  refine hj ?_
  dsimp only
  rw [ncoeff_eq_zero_of_lt_order _ _ _ (by omega), _root_.VertexAlgebra.fourierMode,
    Finsupp.single_zero, Submodule.Quotient.mk_zero, smul_zero]

theorem ofMode_commutator (a b : V) (m k : ℤ) :
    ofMode A g m a * ofMode A g k b - ofMode A g k b * ofMode A g m a =
      ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • ofMode A g (m + k - j) (((A.Y a)[[j]]) b) := by
  have h := RingQuot.mkAlgHom_rel R (s := ModeRelation A) ⟨a, b, m, k, rfl, rfl⟩
  rw [map_sub, map_mul, map_mul] at h
  let f : A.FourierModes →+ ModeAlgebra A g :=
    ((mkModeAlgebra A g).toLinearMap ∘ₗ TensorAlgebra.ι R).toAddMonoidHom
  exact h.trans ((f.map_finsum (finite_support_bracket A a b m k)).trans
    (finsum_congr fun j => map_zsmul f _ _))

/-- The Fourier coefficients generate `U(U'(V))`. -/
theorem adjoin_ofMode :
    Algebra.adjoin R (Set.range fun x : ℤ × V => ofMode A g x.1 x.2) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun y => ?_
  obtain ⟨y, rfl⟩ : ∃ z, mkModeAlgebra A g z = y :=
    RingQuot.mkAlgHom_surjective R (ModeRelation A) y
  induction y using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | ι y =>
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    induction f using Finsupp.induction_linear with
    | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
      exact zero_mem _
    | add f f' hf hf' =>
      rw [Submodule.Quotient.mk_add, map_add, map_add]
      exact add_mem hf hf'
    | single n a => exact Algebra.subset_adjoin ⟨(n, a), rfl⟩
  | mul y y' hy hy' =>
    rw [map_mul]
    exact mul_mem hy hy'
  | add y y' hy hy' =>
    rw [map_add]
    exact add_mem hy hy'

/-- The left ideals `I_N` are a basis of neighbourhoods of zero of a ring topology. -/
theorem isBasis_leftIdeal :
    RingSubgroupsBasis fun N : ℤ => (leftIdeal A g N).toAddSubgroup :=
  VertexModes.ringSubgroupsBasis_modeIdeal (ofMode_commutator A g) (adjoin_ofMode A g)

variable {A}

instance : TopologicalSpace (ModeAlgebra A g) := (isBasis_leftIdeal A g).topology

instance : NonarchimedeanRing (ModeAlgebra A g) := (isBasis_leftIdeal A g).nonarchimedean

instance : UniformSpace (ModeAlgebra A g) := IsTopologicalAddGroup.rightUniformSpace _

instance : IsUniformAddGroup (ModeAlgebra A g) := isUniformAddGroup_of_addCommGroup

instance : UniformContinuousConstSMul R (ModeAlgebra A g) where
  uniformContinuous_const_smul r :=
    uniformContinuous_addMonoidHom_of_continuous (f := DistribSMul.toAddMonoidHom _ r)
      ((continuous_const_mul (algebraMap R (ModeAlgebra A g) r)).congr fun x =>
        (Algebra.smul_def r x).symm)

variable (A)

/-- The completion `lim U(U'(V)) / I_N` of the universal enveloping algebra of the Lie algebra of
Fourier coefficients. -/
abbrev CompletedModeAlgebra : Type _ := UniformSpace.Completion (ModeAlgebra A g)

variable {A}

/-- The Fourier coefficient `a_[n]` as an element of the completion. -/
def completedMode (a : V) (n : ℤ) : CompletedModeAlgebra A g :=
  (ofMode A g n a : CompletedModeAlgebra A g)

/-- The coefficient of `z^{-n-1}` in the normally ordered product `:Y[a, z] Y[b, z]:`, the sum of
`a_[k] b_[n-k-1]` over `k < 0` and of `b_[n-k-1] a_[k]` over `k ≥ 0`. -/
def normalOrderedMode (a b : V) (n : ℤ) : CompletedModeAlgebra A g :=
  ∑' k : ℤ, if k < 0 then completedMode g a k * completedMode g b (n - k - 1)
    else completedMode g b (n - k - 1) * completedMode g a k

/-- The smallest closed two-sided ideal that contains `|0⟩_[-1] - 1` and the coefficients of all
series `Y[a₍₋₁₎ b, z] - :Y[a, z] Y[b, z]:`. -/
def relationIdeal : Ideal (CompletedModeAlgebra A g) :=
  sInf {I | I.IsTwoSided ∧ IsClosed (I : Set (CompletedModeAlgebra A g)) ∧
    completedMode g A.vacuum (-1) - 1 ∈ I ∧ ∀ (a b : V) (n : ℤ),
      completedMode g (((A.Y a)[[-1]]) b) n - normalOrderedMode g a b n ∈ I}

instance : (relationIdeal g).IsTwoSided where
  mul_mem_of_left y hx := by
    rw [relationIdeal, Submodule.mem_sInf] at hx ⊢
    intro I hI
    have := hI.1
    exact Ideal.IsTwoSided.mul_mem_of_left y (hx I hI)

end ComplementaryLemmas.VertexAlgebra

open ComplementaryLemmas.VertexAlgebra

/-- The **enveloping algebra** `Ũ(V)` of a `ℤ`-graded vertex algebra `V`. The universal enveloping
algebra of the Lie algebra of Fourier coefficients `a_[n]` is completed with respect to the left
ideals `I_N`, and then divided by the smallest closed two-sided ideal that makes the coefficient
`|0⟩_[-1]` of the vacuum equal to `1` and, for all `a` and `b`, the series `Y[a₍₋₁₎ b, z]` equal to
the normally ordered product of `Y[a, z]` and `Y[b, z]`.

The source completes the Lie algebra first, which gives the same completion. It does not print the
relation for the vacuum; without it there would be one more module, on which every Fourier
coefficient acts by zero. It does not ask that the ideal be closed, without which the quotient need
not be separated.

See more: frenkel-langlands-loop-groups p.88
See more: frenkel-langlands-loop-groups p.89
Convention: `|0⟩_[-1] = 1` is imposed and the ideal is taken closed; the page prints neither. -/
def VertexAlgebra.EnvelopingAlgebra (A : VertexAlgebra R V) (g : A.Grading) : Type _ :=
  CompletedModeAlgebra A g ⧸ relationIdeal g

namespace ComplementaryLemmas.VertexAlgebra

variable (A : VertexAlgebra R V) (g : A.Grading)

instance : Ring (A.EnvelopingAlgebra g) :=
  inferInstanceAs (Ring (CompletedModeAlgebra A g ⧸ relationIdeal g))

instance : Algebra R (A.EnvelopingAlgebra g) :=
  inferInstanceAs (Algebra R (CompletedModeAlgebra A g ⧸ relationIdeal g))

instance : TopologicalSpace (A.EnvelopingAlgebra g) :=
  inferInstanceAs (TopologicalSpace (CompletedModeAlgebra A g ⧸ (relationIdeal g).toAddSubgroup))

variable {A}

/-- The Fourier coefficient `a_[n]` in the enveloping algebra `Ũ(V)`. -/
def envelopingMode (a : V) (n : ℤ) : A.EnvelopingAlgebra g :=
  Ideal.Quotient.mk (relationIdeal g) (completedMode g a n)

end ComplementaryLemmas.VertexAlgebra

structure VertexModule (A : VertexAlgebra R V) (M : Type*) [AddCommGroup M] [Module R M] where
  Y : V →ₗ[R] VertexOperator R M
  Y_vacuum : ∀ n : ℤ, (Y A.vacuum)[[n]] = if n = -1 then 1 else 0
  borcherds : ∀ (a b : V) (m n r : ℤ) (c : M),
    ∑ᶠ j : ℕ, Ring.choose m j • ((Y (((A.Y a)[[r + j]]) b))[[m + n - j]]) c =
      ∑ᶠ j : ℕ, ((-1 : ℤ) ^ j * Ring.choose r j) • (((Y a)[[m + r - j]]) (((Y b)[[n + j]]) c) -
        (r.negOnePow : ℤ) • ((Y b)[[n + r - j]]) (((Y a)[[m + j]]) c))

def Module.End.expSeriesCoeff [Algebra ℚ R] (c : ℕ → Module.End R M) (q : ℕ) : Module.End R M :=
  ∑ k ∈ Finset.range (q + 1), algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
    PowerSeries.coeff q ((PowerSeries.mk fun n => if n = 0 then 0 else c n) ^ k)

variable (R) in
structure FockShift [Algebra ℚ R] (P Q : Type*) [AddCommGroup P] [Module R P] [AddCommGroup Q]
    [Module R Q] where
  mode : ℤ → Module.End R P
  norm : R
  lie_mode : ∀ m n : ℤ, ⁅mode m, mode n⁆ = if m + n = 0 then ((m : R) * norm) • 1 else 0
  mode_zero : mode 0 = 0
  shift : P →ₗ[R] Q
  modeQ : ℤ → Module.End R Q
  shift_comp_mode : ∀ n : ℤ, n ≠ 0 → shift ∘ₗ mode n = modeQ n ∘ₗ shift
  modeQ_zero : modeQ 0 = norm • 1
  annihilation_finite : ∀ v : P, ∃ N : ℕ, ∀ q, N ≤ q →
    Module.End.expSeriesCoeff (fun n => -algebraMap ℚ R (n : ℚ)⁻¹ • mode n) q v = 0

namespace FockShift

variable [Algebra ℚ R] {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  (F : FockShift R P Q)

def annihilation : P →ₗ[R] LaurentSeries P where
  toFun v := HahnSeries.ofSuppBddBelow (fun n : ℤ => if n ≤ 0 then Module.End.expSeriesCoeff
      (fun n => -algebraMap ℚ R (n : ℚ)⁻¹ • F.mode n) (-n).toNat v else 0) (by
    obtain ⟨K, hK⟩ := F.annihilation_finite v
    refine ⟨-K, fun n hn => ?_⟩
    by_contra h
    exact hn (by dsimp only; rw [if_pos (by omega), hK _ (by omega)]))
  map_add' v w := by
    ext n
    change (if n ≤ 0 then _ else (0 : P)) = (if n ≤ 0 then _ else (0 : P)) +
      (if n ≤ 0 then _ else (0 : P))
    split_ifs <;> simp only [neg_smul, map_add, add_zero]
  map_smul' r v := by
    ext n
    change (if n ≤ 0 then _ else (0 : P)) = r • (if n ≤ 0 then _ else (0 : P))
    split_ifs <;> simp only [neg_smul, map_smul, smul_zero]

def vertexOperator : HVertexOperator ℤ R P Q where
  toFun v := HahnModule.of R (LaurentSeries.powerSeriesMap R (fun p => F.shift ∘ₗ
    Module.End.expSeriesCoeff (fun m => algebraMap ℚ R (m : ℚ)⁻¹ • F.mode (-m)) p)
    (F.annihilation v))
  map_add' v w := by rw [map_add, map_add, HahnModule.of_add]
  map_smul' r v := by rw [map_smul, map_smul]; rfl

end FockShift

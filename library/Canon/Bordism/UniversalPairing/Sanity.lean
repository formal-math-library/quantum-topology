/-
Tests for the universal pairing.
-/
import Canon.Bordism.SigmaManifold.Sanity
import Canon.Bordism.UniversalPairing
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.UniversalPairing.Algebra
import Canon.Lemmas.UniversalPairing.ComponentClasses
import Canon.Lemmas.UniversalPairing.WellDefined

/-!
# Tests for `Canon.Bordism.UniversalPairing`

The conjugation is a conjugate-linear involution; the pairing of closed manifolds is sesquilinear,
Hermitian, has the empty manifold as unit and sends the point with itself to the positive and
negative point.  For empty `S` a universal pairing exists, is unique and is the pairing of closed
manifolds, and the zero form is none.  Along every `S` exactly one pairing exists and is Hermitian;
the total mass of its values is multiplicative; along the circle two discs pair to the sphere.
-/

noncomputable section

namespace BordismB.UniversalPairingSanity

open scoped Manifold ContDiff ComplexConjugate
open Function Set
open ClosedOrientedManifold (empty)
open SigmaManifoldSanity (ofClosedManifold fromClosed)

variable {n m : ℕ}

/-! ### The conjugation -/

/-- The conjugation on a multiple of one manifold. -/
theorem reverseConj_single (M : ClosedOrientedManifold n) (a : ℂ) :
    DiffeoClass.reverseConj n (Finsupp.single (DiffeoClass.mk M) a) =
      Finsupp.single (DiffeoClass.mk M.reverse) (conj a) := by
  simp [DiffeoClass.reverseConj, DiffeoClass.reverse_mk]

/-- The conjugation sends `I` times the positive point to `-I` times the negative point. -/
theorem reverseConj_point :
    DiffeoClass.reverseConj 0 (Finsupp.single (DiffeoClass.mk point) Complex.I) =
      Finsupp.single (DiffeoClass.mk negPoint) (-Complex.I) := by
  rw [reverseConj_single, Complex.conj_I]
  rfl

/-- The conjugation is an involution. -/
theorem reverseConj_reverseConj (x : DiffeoClass n →₀ ℂ) :
    DiffeoClass.reverseConj n (DiffeoClass.reverseConj n x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single c a =>
    induction c using Quotient.ind with
    | _ M =>
      change DiffeoClass.reverseConj n (DiffeoClass.reverseConj n
        (Finsupp.single (DiffeoClass.mk M) a)) = Finsupp.single (DiffeoClass.mk M) a
      rw [reverseConj_single, reverseConj_single, ClosedOrientedManifold.reverse_reverse,
        Complex.conj_conj]

/-- The conjugation is not complex linear. -/
theorem reverseConj_smul_I_ne :
    DiffeoClass.reverseConj 0 (Complex.I • Finsupp.single (DiffeoClass.mk point) 1) ≠
      Complex.I • DiffeoClass.reverseConj 0 (Finsupp.single (DiffeoClass.mk point) 1) := by
  intro h
  rw [Finsupp.smul_single, reverseConj_single, reverseConj_single, Finsupp.smul_single] at h
  have h1 := congrArg Complex.im (Finsupp.single_injective _ h)
  norm_num at h1

/-! ### The pairing of closed manifolds -/

/-- The pairing of multiples of two manifolds: their disjoint union with the second reversed,
with the second coefficient conjugated. -/
theorem closedUniversalPairing_single (M N : ClosedOrientedManifold n) (a b : ℂ) :
    closedUniversalPairing n (Finsupp.single (DiffeoClass.mk M) a)
        (Finsupp.single (DiffeoClass.mk N) b) =
      Finsupp.single (DiffeoClass.mk (M.sum N.reverse)) (a * conj b) := by
  simp [closedUniversalPairing, DiffeoClass.reverse_mk, DiffeoClass.disjointUnion_mk]

/-- The point paired with itself is the positive and the negative point. -/
theorem closedUniversalPairing_point_point :
    closedUniversalPairing 0 (Finsupp.single (DiffeoClass.mk point) 1)
        (Finsupp.single (DiffeoClass.mk point) 1) =
      Finsupp.single (DiffeoClass.mk (point.sum negPoint)) 1 := by
  rw [closedUniversalPairing_single, map_one, one_mul]
  rfl

/-- A positive and a negative point are not two positive points. -/
theorem mk_point_negPoint_ne_point_point :
    DiffeoClass.mk (point.sum negPoint) ≠ DiffeoClass.mk (point.sum point) := by
  intro h
  obtain ⟨f, hf⟩ := DiffeoClass.mk_eq_mk.1 h
  let z : negPoint.carrier := (0 : EuclideanSpace ℝ (Fin 0))
  have h1 := Manifold.Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero
    finrank_euclideanSpace_fin (hf (Sum.inr z))
  have hp : ∀ q : (point.sum point).carrier,
      (point.sum point).orientation.toFun q = (Manifold.Orientation.euclidean 0).toFun 0 := by
    rintro (q | q) <;>
      rw [show q = (0 : EuclideanSpace ℝ (Fin 0)) from
        Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _] <;> rfl
  have h2 : (Manifold.Orientation.euclidean 0).toFun (0 : EuclideanSpace ℝ (Fin 0)) =
      -(Manifold.Orientation.euclidean 0).toFun 0 := (hp (f (Sum.inr z))).symm.trans h1.symm
  exact Module.Ray.ne_neg_self _ h2

/-- So the point paired with itself is not the double of the point. -/
theorem closedUniversalPairing_point_point_ne :
    closedUniversalPairing 0 (Finsupp.single (DiffeoClass.mk point) 1)
        (Finsupp.single (DiffeoClass.mk point) 1) ≠
      Finsupp.single (DiffeoClass.mk (point.sum point)) 1 := by
  rw [closedUniversalPairing_point_point]
  exact fun h => mk_point_negPoint_ne_point_point (Finsupp.single_left_injective one_ne_zero h)

/-- The pairing is conjugate-linear in the second variable: a factor `I` comes out as `-I`. -/
theorem closedUniversalPairing_smul_right (x y : DiffeoClass n →₀ ℂ) :
    closedUniversalPairing n x (Complex.I • y) = -Complex.I • closedUniversalPairing n x y := by
  rw [LinearMap.map_smulₛₗ, starRingEnd_apply, ← starRingEnd_apply, Complex.conj_I]

/-- Pairing with the empty manifold does nothing. -/
theorem closedUniversalPairing_empty (x : DiffeoClass n →₀ ℂ) :
    closedUniversalPairing n x (Finsupp.single (DiffeoClass.mk (empty n)) 1) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
  | single c a =>
    induction c using Quotient.ind with
    | _ M =>
      change closedUniversalPairing n (Finsupp.single (DiffeoClass.mk M) a)
        (Finsupp.single (DiffeoClass.mk (empty n)) 1) = Finsupp.single (DiffeoClass.mk M) a
      have he : DiffeoClass.mk (empty n).reverse = DiffeoClass.mk (empty n) :=
        DiffeoClass.mk_eq_mk.2 ⟨Diffeomorph.refl (𝓡 n) (empty n).carrier ∞,
          fun x => (show (empty n).carrier from x).elim⟩
      rw [closedUniversalPairing_single, ← DiffeoClass.disjointUnion_mk, he,
        DiffeoClass.disjointUnion_mk, map_one, mul_one]
      exact congrArg (fun c => Finsupp.single c a)
        (DiffeoClass.mk_eq_mk.2 ⟨M.sumEmpty, ClosedOrientedManifold.preserves_sumEmpty M⟩)

/-- The pairing is Hermitian for the conjugation. -/
theorem closedUniversalPairing_conj_symm (x y : DiffeoClass n →₀ ℂ) :
    closedUniversalPairing n y x = DiffeoClass.reverseConj n (closedUniversalPairing n x y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [map_add, map_add, LinearMap.add_apply, map_add, hx, hx']
  | single c a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => rw [map_add, LinearMap.add_apply, map_add, map_add, hy, hy']
    | single d b =>
      induction c using Quotient.ind with
      | _ M =>
        induction d using Quotient.ind with
        | _ N =>
          change closedUniversalPairing n (Finsupp.single (DiffeoClass.mk N) b)
              (Finsupp.single (DiffeoClass.mk M) a) = DiffeoClass.reverseConj n
              (closedUniversalPairing n (Finsupp.single (DiffeoClass.mk M) a)
                (Finsupp.single (DiffeoClass.mk N) b))
          rw [closedUniversalPairing_single, closedUniversalPairing_single, reverseConj_single,
            ClosedOrientedManifold.reverse_sum, ClosedOrientedManifold.reverse_reverse, map_mul,
            Complex.conj_conj, mul_comm]
          exact congrArg (fun c => Finsupp.single c _) (DiffeoClass.mk_eq_mk.2
            ⟨N.sumComm M.reverse, ClosedOrientedManifold.preserves_sumComm N M.reverse⟩)

/-! ### The predicate of the universal pairing -/

/-- When every two manifolds have a union there is at most one universal pairing. -/
theorem isUniversalPairing_unique {S : ClosedOrientedManifold m}
    (hU : ∀ A B : SigmaManifold S, ∃ X, A.IsUnion B X)
    {f g : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing S f) (hg : IsUniversalPairing S g) : f = g := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']
  | single c a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => rw [map_add, map_add, hy, hy']
    | single d b =>
      induction c using Quotient.ind with
      | _ A =>
        induction d using Quotient.ind with
        | _ B =>
          obtain ⟨X, hX⟩ := hU A B
          change f (Finsupp.single (SigmaManifold.Class.mk A) a)
              (Finsupp.single (SigmaManifold.Class.mk B) b) =
            g (Finsupp.single (SigmaManifold.Class.mk A) a)
              (Finsupp.single (SigmaManifold.Class.mk B) b)
          rw [← mul_one a, ← mul_one b, ← smul_eq_mul, ← smul_eq_mul, ← Finsupp.smul_single,
            ← Finsupp.smul_single]
          simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply]
          exact congrArg (fun v => conj b • a • v) ((hf A B X hX).trans (hg A B X hX).symm)

/-- Every two bordisms from the empty manifold pair to the class of their gluing. -/
theorem isUniversalPairing_apply_ofBordism {S : ClosedOrientedManifold m}
    {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing S f) (W W' : BordismB (empty m) S) :
    f (Finsupp.single (SigmaManifold.Class.mk (SigmaManifoldSanity.ofBordism W)) 1)
        (Finsupp.single (SigmaManifold.Class.mk (SigmaManifoldSanity.ofBordism W')) 1) =
      Finsupp.single (DiffeoClass.mk (SigmaManifoldSanity.closedGlue W W')) 1 :=
  hf _ _ _ ⟨_, _, _, _, SigmaManifoldSanity.isUnionAlong_closedGlue W W'⟩

/-- For empty `S` every union is, up to diffeomorphism, the disjoint union of the first manifold
and the reverse of the second. -/
theorem mk_eq_mk_sum_of_isUnion {A B : SigmaManifold (empty m)}
    {X : ClosedOrientedManifold (m + 1)} (h : A.IsUnion B X) {M N : ClosedOrientedManifold (m + 1)}
    (hA : SigmaManifold.Class.mk (ofClosedManifold M) = SigmaManifold.Class.mk A)
    (hB : SigmaManifold.Class.mk (ofClosedManifold N) = SigmaManifold.Class.mk B) :
    DiffeoClass.mk X = DiffeoClass.mk (M.sum N.reverse) := by
  obtain ⟨-, -, i, j, -, -, hi, hj, hinji, hinjj, hcover, hmeet, hpi, hpj, -⟩ := h
  obtain ⟨g₀, hg₀, -⟩ := SigmaManifold.Class.mk_eq_mk.1 hA
  obtain ⟨k₀, hk₀, -⟩ := SigmaManifold.Class.mk_eq_mk.1 hB
  let g := (SigmaManifoldSanity.ofClosedDiffeomorph M).trans g₀
  let k := (SigmaManifoldSanity.ofClosedDiffeomorph N).trans k₀
  have hg : M.orientation.Preserves A.orientation g :=
    (SigmaManifoldSanity.preserves_ofClosedDiffeomorph M).diffeomorph_trans hg₀
  have hk : N.orientation.Preserves B.orientation k :=
    (SigmaManifoldSanity.preserves_ofClosedDiffeomorph N).diffeomorph_trans hk₀
  have hl : M.orientation.Preserves X.orientation (i ∘ g) := fun x =>
    (hpi (g x)).comp (hg x) (hi.mdifferentiableAt (by simp))
      (g.contMDiff.mdifferentiableAt (by simp))
  have hr : (-N.orientation).Preserves X.orientation (j ∘ k) := by
    refine Manifold.Orientation.preserves_neg_neg_iff.1 ?_
    rw [Manifold.Orientation.neg_neg]
    exact fun x => (hpj (k x)).comp (hk x) (hj.mdifferentiableAt (by simp))
      (k.contMDiff.mdifferentiableAt (by simp))
  let F : (M.sum N.reverse).carrier → X.carrier := Sum.elim (i ∘ g) (j ∘ k)
  have hsm : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ F :=
    ContMDiff.sumElim (hi.comp g.contMDiff) (hj.comp k.contMDiff)
  have hF : (M.sum N.reverse).orientation.Preserves X.orientation F :=
    (Manifold.Orientation.preserves_sum_iff M.orientation (-N.orientation) X.orientation F).2
      ⟨hl, hr⟩
  have hbij : Bijective F := by
    refine ⟨(hinji.comp g.injective).sumElim (hinjj.comp k.injective) fun a b hab => ?_, ?_⟩
    · obtain ⟨p, -⟩ := (hmeet (g a) (k b)).1 hab
      exact isEmptyElim p
    · intro z
      rcases hcover.symm.subset (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨Sum.inl (g.symm x), congrArg i (g.apply_symm_apply x)⟩
      · exact ⟨Sum.inr (k.symm y), congrArg j (k.apply_symm_apply y)⟩
  have hd : ∀ q, Bijective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) F q) := fun q => by
    obtain ⟨T, hT, -⟩ := hF q
    exact (funext hT : ⇑T = _) ▸ T.bijective
  obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hsm hbij hd
  exact (DiffeoClass.mk_eq_mk.2 ⟨φ, hφ ▸ hF⟩).symm

/-- For empty `S`, the class of a closed manifold representing a given one. -/
def closedClass (c : SigmaManifold.Class (empty m)) : DiffeoClass (m + 1) :=
  DiffeoClass.mk (SigmaManifoldSanity.exists_class_ofClosed_eq
    (SigmaManifoldSanity.exists_class_mk_eq c).choose).choose

/-- The representative chosen for the class of `M` is diffeomorphic to `M`. -/
theorem closedClass_mk (M : ClosedOrientedManifold (m + 1)) :
    closedClass (SigmaManifold.Class.mk (ofClosedManifold M)) = DiffeoClass.mk M := by
  refine DiffeoClass.mk_eq_mk.2 ((SigmaManifoldSanity.class_ofClosed_eq_iff _ _).1 ?_)
  exact (SigmaManifoldSanity.exists_class_ofClosed_eq _).choose_spec.trans
    (SigmaManifoldSanity.exists_class_mk_eq _).choose_spec

/-- The pairing of closed manifolds, read on the classes of manifolds bounded by the empty
manifold. -/
def emptyPairing (m : ℕ) : (SigmaManifold.Class (empty m) →₀ ℂ) →ₗ[ℂ]
    (SigmaManifold.Class (empty m) →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ) :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun x y => closedUniversalPairing (m + 1) (Finsupp.lmapDomain ℂ ℂ closedClass x)
      (Finsupp.lmapDomain ℂ ℂ closedClass y))
    (fun _ _ _ => by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ => by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply])
    (fun _ _ _ => by simp only [map_add])
    (fun _ _ _ => by simp only [map_smul, map_smulₛₗ])

/-- For empty `S` the pairing of closed manifolds is a universal pairing: there is one. -/
theorem isUniversalPairing_emptyPairing : IsUniversalPairing (empty m) (emptyPairing m) := by
  intro A B X hX
  obtain ⟨M, hM⟩ := SigmaManifoldSanity.exists_class_ofClosed_eq A
  obtain ⟨N, hN⟩ := SigmaManifoldSanity.exists_class_ofClosed_eq B
  rw [mk_eq_mk_sum_of_isUnion hX hM hN, emptyPairing, LinearMap.mk₂'ₛₗ_apply,
    Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, ← hM, ← hN, closedClass_mk, closedClass_mk,
    closedUniversalPairing_single, map_one, one_mul]

/-- For empty `S` every universal pairing has the values of the pairing of closed manifolds. -/
theorem isUniversalPairing_apply_ofClosed
    {f : (SigmaManifold.Class (empty m) →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class (empty m) →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing (empty m) f) (M N : ClosedOrientedManifold (m + 1)) :
    f (Finsupp.single (SigmaManifold.Class.mk (ofClosedManifold M)) 1)
        (Finsupp.single (SigmaManifold.Class.mk (ofClosedManifold N)) 1) =
      closedUniversalPairing (m + 1) (Finsupp.single (DiffeoClass.mk M) 1)
        (Finsupp.single (DiffeoClass.mk N) 1) := by
  rw [hf _ _ (M.sum N.reverse) ⟨fun q => isEmptyElim q.2, fun q => isEmptyElim q.2, _, _,
    SigmaManifoldSanity.isUnionAlong_ofClosed M N _ _⟩, closedUniversalPairing_single, map_one,
    one_mul]

/-- The zero form is not a universal pairing. -/
theorem not_isUniversalPairing_zero : ¬ IsUniversalPairing (empty m) 0 := by
  intro h
  have h1 := isUniversalPairing_apply_ofClosed h (empty (m + 1)) (empty (m + 1))
  rw [closedUniversalPairing_single, map_one, one_mul, LinearMap.zero_apply,
    LinearMap.zero_apply] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.1 h1.symm)

/-! ### Along a surface with points -/

open SigmaManifoldSanity (ofBordism closedGlue isUnionAlong_closedGlue isUnion_disc_disc)

/-- Along every `S`, also one of finitely many signed points, exactly one form is the universal
pairing: unions exist, and their classes depend on the classes of the two pieces alone. -/
theorem existsUnique_isUniversalPairing (S : ClosedOrientedManifold m) :
    ∃! f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
        (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ),
      IsUniversalPairing S f :=
  BordismB.existsUnique_isUniversalPairing S

/-- Along every `S` the pairing is Hermitian for the conjugation which reverses manifolds. -/
theorem isUniversalPairing_conj_symm {S : ClosedOrientedManifold m}
    {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing S f) (x y : SigmaManifold.Class S →₀ ℂ) :
    f y x = DiffeoClass.reverseConj (m + 1) (f x y) :=
  hf.apply_swap x y

/-- Dimension zero is included: along the two ends of an interval exactly one form is the
universal pairing. -/
theorem existsUnique_isUniversalPairing_endPoints :
    ∃! f : (SigmaManifold.Class SigmaManifoldSanity.endPoints →₀ ℂ) →ₗ[ℂ]
        (SigmaManifold.Class SigmaManifoldSanity.endPoints →₀ ℂ) →ₛₗ[starRingEnd ℂ]
          (DiffeoClass 1 →₀ ℂ),
      IsUniversalPairing SigmaManifoldSanity.endPoints f :=
  BordismB.existsUnique_isUniversalPairing _

/-- Along every `S` the total mass of the pairing of two combinations is the product of the mass
of the first and the conjugate mass of the second: every pair of manifolds gives one manifold. -/
theorem sum_coeff_isUniversalPairing {S : ClosedOrientedManifold m}
    {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing S f) (x y : SigmaManifold.Class S →₀ ℂ) :
    Finsupp.linearCombination ℂ (fun _ => (1 : ℂ)) (f x y) =
      Finsupp.linearCombination ℂ (fun _ => (1 : ℂ)) x *
        conj (Finsupp.linearCombination ℂ (fun _ => (1 : ℂ)) y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_mul]
  | single c a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', mul_add]
    | single d b =>
      obtain ⟨A, rfl⟩ := SigmaManifoldSanity.exists_class_mk_eq c
      obtain ⟨B, rfl⟩ := SigmaManifoldSanity.exists_class_mk_eq d
      obtain ⟨X, hX⟩ := A.exists_isUnion B
      rw [← mul_one a, ← mul_one b, ← smul_eq_mul, ← smul_eq_mul, ← Finsupp.smul_single,
        ← Finsupp.smul_single]
      simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, hf A B X hX,
        Finsupp.linearCombination_single]
      simp [mul_comm]

/-- So a combination whose coefficients do not add up to zero pairs with itself to a non-zero
combination. -/
theorem isUniversalPairing_self_ne_zero_of_sum_ne_zero {S : ClosedOrientedManifold m}
    {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing S f) {x : SigmaManifold.Class S →₀ ℂ}
    (hx : Finsupp.linearCombination ℂ (fun _ => (1 : ℂ)) x ≠ 0) : f x x ≠ 0 := by
  intro h
  have h1 := sum_coeff_isUniversalPairing hf x x
  rw [h, map_zero] at h1
  exact hx ((mul_eq_zero.1 h1.symm).elim id fun h2 => (map_eq_zero _).1 h2)

/-- The disc paired with itself along the circle is the round sphere. -/
theorem isUniversalPairing_disc_disc
    {f : (SigmaManifold.Class circle →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class circle →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass 2 →₀ ℂ)}
    (hf : IsUniversalPairing circle f) :
    f (Finsupp.single (SigmaManifold.Class.mk (ofBordism disc)) 1)
        (Finsupp.single (SigmaManifold.Class.mk (ofBordism disc)) 1) =
      Finsupp.single (DiffeoClass.mk (ClosedOrientedManifold.sphere 2)) 1 := by
  rw [hf _ _ (closedGlue disc disc) ⟨_, _, _, _, isUnionAlong_closedGlue disc disc⟩,
    DiffeoClass.mk_eq_mk.2 (isUnion_disc_disc ⟨_, _, _, _, isUnionAlong_closedGlue disc disc⟩)]

/-- The zero form is not the universal pairing along the circle either. -/
theorem not_isUniversalPairing_zero_circle : ¬ IsUniversalPairing circle 0 := by
  intro h
  have h1 := isUniversalPairing_disc_disc h
  rw [LinearMap.zero_apply, LinearMap.zero_apply] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.1 h1.symm)

/-! ### Orientation and positivity -/

open SigmaManifoldSanity (projectivePlane isUnion_ofClosed_empty_right
  not_diffeomorphic_projectivePlane_reverse)

/-- The projective plane paired with the empty manifold is the plane, for which the opposite
orientation gives another class. -/
theorem isUniversalPairing_projectivePlane_empty
    {f : (SigmaManifold.Class (empty 3) →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class (empty 3) →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass 4 →₀ ℂ)}
    (hf : IsUniversalPairing (empty 3) f) :
    f (Finsupp.single (SigmaManifold.Class.mk (ofClosedManifold (m := 3) projectivePlane)) 1)
          (Finsupp.single (SigmaManifold.Class.mk (ofClosedManifold (empty (3 + 1)))) 1) =
        Finsupp.single (DiffeoClass.mk projectivePlane) 1 ∧
      DiffeoClass.mk projectivePlane ≠ DiffeoClass.mk projectivePlane.reverse :=
  ⟨hf _ _ _ (isUnion_ofClosed_empty_right (m := 3) projectivePlane), fun h =>
    not_diffeomorphic_projectivePlane_reverse (DiffeoClass.mk_eq_mk.1 h)⟩

/-- The value sees the orientation of the union: some two four-manifolds, such as the projective
plane and the empty manifold, pair to a class other than that of their union reversed. -/
theorem exists_isUniversalPairing_apply_ne_reverse :
    ∃ (A B : SigmaManifold (empty 3)) (X : ClosedOrientedManifold 4), A.IsUnion B X ∧
      ∀ f : (SigmaManifold.Class (empty 3) →₀ ℂ) →ₗ[ℂ]
          (SigmaManifold.Class (empty 3) →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass 4 →₀ ℂ),
        IsUniversalPairing (empty 3) f →
          f (Finsupp.single (SigmaManifold.Class.mk A) 1)
              (Finsupp.single (SigmaManifold.Class.mk B) 1) ≠
            Finsupp.single (DiffeoClass.mk X).reverse 1 := by
  refine ⟨_, _, projectivePlane, isUnion_ofClosed_empty_right (m := 3) projectivePlane,
    fun f hf h => ?_⟩
  rw [(isUniversalPairing_projectivePlane_empty hf).1] at h
  exact (isUniversalPairing_projectivePlane_empty hf).2
    ((Finsupp.single_left_inj one_ne_zero).1 h)

/-- The pairing of closed manifolds is positive in every dimension: only zero pairs with itself
to zero. -/
theorem closedUniversalPairing_self_eq_zero_iff {x : DiffeoClass n →₀ ℂ} :
    closedUniversalPairing n x x = 0 ↔ x = 0 := by
  refine ⟨fun h => by_contra fun hx => ?_, fun h => by simp [h]⟩
  refine UniversalPairing.sum_sum_single_ne_zero DiffeoClass.disjointUnion
    DiffeoClass.reverse DiffeoClass.componentCount DiffeoClass.componentCount_injective
    DiffeoClass.reverse_injective DiffeoClass.componentCount_disjointUnion hx ?_
  rw [← h]
  simp [closedUniversalPairing, Finsupp.sum, LinearMap.sum_apply, Finset.smul_sum]

/-- Along empty `S` every universal pairing is positive. -/
theorem isUniversalPairing_empty_self_ne_zero
    {f : (SigmaManifold.Class (empty m) →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class (empty m) →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing (empty m) f) {x : SigmaManifold.Class (empty m) →₀ ℂ} (hx : x ≠ 0) :
    f x x ≠ 0 := by
  rw [(existsUnique_isUniversalPairing (empty m)).unique hf isUniversalPairing_emptyPairing,
    emptyPairing, LinearMap.mk₂'ₛₗ_apply, Ne, closedUniversalPairing_self_eq_zero_iff]
  refine fun h => hx (Finsupp.mapDomain_injective ?_ (h.trans Finsupp.mapDomain_zero.symm))
  intro c d hcd
  obtain ⟨A, rfl⟩ := SigmaManifoldSanity.exists_class_mk_eq c
  obtain ⟨B, rfl⟩ := SigmaManifoldSanity.exists_class_mk_eq d
  obtain ⟨M, hM⟩ := SigmaManifoldSanity.exists_class_ofClosed_eq A
  obtain ⟨N, hN⟩ := SigmaManifoldSanity.exists_class_ofClosed_eq B
  rw [← hM, ← hN, closedClass_mk, closedClass_mk] at hcd
  rw [← hM, ← hN, SigmaManifoldSanity.class_ofClosed_eq_iff]
  exact DiffeoClass.mk_eq_mk.1 hcd

end BordismB.UniversalPairingSanity

end

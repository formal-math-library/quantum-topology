import Canon.Geometry.Manifold.Chain.Intersection
import Canon.Geometry.Manifold.ProperlyEmbedded
import Canon.Geometry.Manifold.Transversality
import Canon.Geometry.Manifold.Submanifold.Normal
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary


open Set
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {a b : ℕ}

namespace OrientedCornerMap

/-- The compact oriented manifold `A` with its map to `X` is a *properly embedded* submanifold of
`X`, in the sense of `Manifold.IsProperlyEmbedded`: the map is a smooth embedding, and the points
of `A` on the boundary of `X` are exactly the boundary points of `A`. -/
def IsProperlyEmbedded [IsManifold I ∞ X] (A : OrientedCornerMap I X a) : Prop :=
  Manifold.IsProperlyEmbedded (modelWithCornersEuclideanQuadrant a) I A.toFun

def IsClosedInInterior (B : OrientedCornerMap I X b) : Prop :=
  IsSmoothEmbedding (modelWithCornersEuclideanQuadrant b) I ∞ B.toFun ∧
    (modelWithCornersEuclideanQuadrant b).boundary B.carrier = ∅ ∧
      range B.toFun ⊆ I.interior X

end OrientedCornerMap

def IsSubmanifoldIntersectionRegime [IsManifold I ∞ X] (A : OrientedCornerMap I X a)
    (B : OrientedCornerMap I X b) : Prop :=
  CompactSpace X ∧ T2Space X ∧ ConnectedSpace A.carrier ∧ ConnectedSpace B.carrier ∧
    A.IsProperlyEmbedded ∧ B.IsClosedInInterior ∧
      IsTransverse (modelWithCornersEuclideanQuadrant a) I (modelWithCornersEuclideanQuadrant b)
        A.toFun B.toFun

variable [IsManifold I ∞ X] [FiniteDimensional ℝ E]

noncomputable def submanifoldIntersectionNumber (oM : FormOrientation I X (a + b))
    (A : OrientedCornerMap I X a) (B : OrientedCornerMap I X b) : ℤ :=
  A.intersectionNumber (fun x ↦ oM.orientationAt x) B

omit [IsManifold I ∞ X] [FiniteDimensional ℝ E] in
theorem sign_someVector_rayOfNeZero {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    (w : V [⋀^ι]→ₗ[ℝ] ℝ) (hw : w ≠ 0) (v : ι → V) :
    SignType.sign ((rayOfNeZero ℝ w hw).someVector v) = SignType.sign (w v) := by
  have hs : SameRay ℝ (rayOfNeZero ℝ w hw).someVector w :=
    (ray_eq_iff _ _).1 (Module.Ray.someVector_ray (rayOfNeZero ℝ w hw))
  obtain ⟨r₁, r₂, h₁, h₂, he⟩ := hs.exists_pos (Module.Ray.someVector_ne_zero _) hw
  have hv := congrArg (fun f : V [⋀^ι]→ₗ[ℝ] ℝ ↦ f v) he
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at hv
  have hsg := congrArg SignType.sign hv
  rwa [sign_mul, sign_mul, sign_pos h₁, sign_pos h₂, one_mul, one_mul] at hsg

open Classical in
theorem intersectionSign_orientationAt_mk (vol : VolumeForm I X (a + b))
    (A : OrientedCornerMap I X a) (B : OrientedCornerMap I X b) (p : A.carrier)
    (q : B.carrier) :
    A.intersectionSign
        (fun x ↦ FormOrientation.orientationAt (Quotient.mk _ vol) x) B p q =
      (if A.orientation p = (EuclideanSpace.basisFun (Fin a) ℝ).toBasis.orientation then 1
        else -1) *
      (if B.orientation q = (EuclideanSpace.basisFun (Fin b) ℝ).toBasis.orientation then 1
        else -1) *
      ((SignType.sign (vol.toFun (A.toFun p) (Fin.append
        (fun i ↦ (mfderiv (modelWithCornersEuclideanQuadrant a) I A.toFun p
          (EuclideanSpace.basisFun (Fin a) ℝ i) : E))
        (fun j ↦ (mfderiv (modelWithCornersEuclideanQuadrant b) I B.toFun q
          (EuclideanSpace.basisFun (Fin b) ℝ j) : E)))) : SignType) : ℤ) := by
  simp only [OrientedCornerMap.intersectionSign]
  congr 2
  exact sign_someVector_rayOfNeZero _ _ _

omit [IsManifold I ∞ X] [FiniteDimensional ℝ E] in
theorem map_append_basis_eq_det_mul {V EA EB : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup EA] [Module ℝ EA] [AddCommGroup EB] [Module ℝ EB]
    (w : V [⋀^Fin (a + b)]→ₗ[ℝ] ℝ) (LA : EA →ₗ[ℝ] V) (LB : EB →ₗ[ℝ] V)
    (eA bA : Module.Basis (Fin a) ℝ EA) (eB bB : Module.Basis (Fin b) ℝ EB) :
    w (Fin.append (LA ∘ bA) (LB ∘ bB)) =
      eA.det bA * eB.det bB * w (Fin.append (LA ∘ eA) (LB ∘ eB)) := by
  classical
  have : Module.Free ℝ EA := Module.Free.of_basis eA
  have : Module.Free ℝ EB := Module.Free.of_basis eB
  have : Module.Finite ℝ EA := Module.Finite.of_basis eA
  have : Module.Finite ℝ EB := Module.Finite.of_basis eB
  have hβ : ∀ (c : Module.Basis (Fin a) ℝ EA) (d : Module.Basis (Fin b) ℝ EB),
      Fin.append (LA ∘ c) (LB ∘ d) = LA.coprod LB ∘ ((c.prod d).reindex finSumFinEquiv) := by
    intro c d
    funext i
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
    · simp
    · simp
  rw [hβ, hβ]
  set β := (eA.prod eB).reindex finSumFinEquiv
  set β' := (bA.prod bB).reindex finSumFinEquiv
  have hg := AlternatingMap.eq_smul_basis_det β (w.compLinearMap (LA.coprod LB))
  have key : w (LA.coprod LB ∘ β') = w (LA.coprod LB ∘ β) * β.det β' := by
    have h1 : w (LA.coprod LB ∘ β') = (w.compLinearMap (LA.coprod LB)) β' := rfl
    rw [h1, hg, AlternatingMap.smul_apply, smul_eq_mul]
    rfl
  rw [key]
  set φA := eA.equiv bA (Equiv.refl _)
  set φB := eB.equiv bB (Equiv.refl _)
  have hA : eA.det bA = LinearMap.det φA.toLinearMap := by
    have h : ⇑bA = φA.toLinearMap ∘ eA := by
      funext i
      simp [φA]
    rw [h, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  have hB : eB.det bB = LinearMap.det φB.toLinearMap := by
    have h : ⇑bB = φB.toLinearMap ∘ eB := by
      funext i
      simp [φB]
    rw [h, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  have hdet : β.det β' = eA.det bA * eB.det bB := by
    have h : ⇑β' = (φA.toLinearMap.prodMap φB.toLinearMap) ∘ β := by
      funext i
      refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
      · simp [β, β', φA, φB]
      · simp [β, β', φA, φB]
    rw [h, Module.Basis.det_comp, Module.Basis.det_self, mul_one, LinearMap.det_prodMap, hA, hB]
  rw [hdet]
  ring

omit [IsManifold I ∞ X] [FiniteDimensional ℝ E] in
open Classical in
theorem sign_det_eq_ite {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]
    [Module ℝ V] (e b : Module.Basis ι ℝ V) :
    ((SignType.sign (e.det b) : SignType) : ℤ) =
      if b.orientation = e.orientation then 1 else -1 := by
  by_cases h : b.orientation = e.orientation
  · rw [if_pos h, sign_pos ((e.orientation_eq_iff_det_pos b).1 h.symm)]
    rfl
  · rw [if_neg h]
    have hne : ¬ 0 < e.det b := fun hp ↦ h ((e.orientation_eq_iff_det_pos b).2 hp).symm
    have h0 : e.det b ≠ 0 := (e.isUnit_det b).ne_zero
    rw [sign_neg (lt_of_le_of_ne (not_lt.1 hne) h0)]
    rfl

theorem intersectionSign_eq_sign_basis (vol : VolumeForm I X (a + b))
    (A : OrientedCornerMap I X a) (B : OrientedCornerMap I X b) (p : A.carrier) (q : B.carrier)
    (bA : Module.Basis (Fin a) ℝ (EuclideanSpace ℝ (Fin a)))
    (hbA : bA.orientation = A.orientation p)
    (bB : Module.Basis (Fin b) ℝ (EuclideanSpace ℝ (Fin b)))
    (hbB : bB.orientation = B.orientation q) :
    A.intersectionSign
        (fun x ↦ FormOrientation.orientationAt (Quotient.mk _ vol) x) B p q =
      ((SignType.sign (vol.toFun (A.toFun p) (Fin.append
        (fun i ↦ (mfderiv (modelWithCornersEuclideanQuadrant a) I A.toFun p (bA i) : E))
        (fun j ↦ (mfderiv (modelWithCornersEuclideanQuadrant b) I B.toFun q (bB j) : E)))) :
          SignType) : ℤ) := by
  classical
  have key : ∀ (x : X) (w : TangentSpace I x [⋀^Fin (a + b)]→ₗ[ℝ] ℝ)
      (LA : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] TangentSpace I x)
      (LB : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] TangentSpace I x),
      (if A.orientation p = (EuclideanSpace.basisFun (Fin a) ℝ).toBasis.orientation then 1
        else -1) *
      (if B.orientation q = (EuclideanSpace.basisFun (Fin b) ℝ).toBasis.orientation then 1
        else -1) *
      ((SignType.sign (w (Fin.append (LA ∘ (EuclideanSpace.basisFun (Fin a) ℝ).toBasis)
        (LB ∘ (EuclideanSpace.basisFun (Fin b) ℝ).toBasis))) : SignType) : ℤ) =
      ((SignType.sign (w (Fin.append (LA ∘ bA) (LB ∘ bB))) : SignType) : ℤ) := by
    intro x w LA LB
    rw [map_append_basis_eq_det_mul w LA LB (EuclideanSpace.basisFun (Fin a) ℝ).toBasis bA
      (EuclideanSpace.basisFun (Fin b) ℝ).toBasis bB, sign_mul, sign_mul, SignType.coe_mul,
      SignType.coe_mul, sign_det_eq_ite, sign_det_eq_ite, hbA, hbB]
  rw [intersectionSign_orientationAt_mk]
  exact key (A.toFun p) (vol.toFun (A.toFun p))
    (mfderiv (modelWithCornersEuclideanQuadrant a) I A.toFun p).toLinearMap
    (mfderiv (modelWithCornersEuclideanQuadrant b) I B.toFun q).toLinearMap

omit [IsManifold I ∞ X] [FiniteDimensional ℝ E] in
theorem append_eq_append_finAddFlip {V : Type*} (v : Fin a → V) (w : Fin b → V)
    (i : Fin (b + a)) : Fin.append w v i = Fin.append v w (finAddFlip i) := by
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
  · rw [finAddFlip_apply_castAdd, Fin.append_left, Fin.append_right]
  · rw [finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

open Fin.NatCast in
theorem val_iterate_finRotate (n k : ℕ) (j : Fin n) :
    (((finRotate n)^[k] j : Fin n) : ℕ) = (j + k) % n := by
  match n, j with
  | 0, j => exact j.elim0
  | m + 1, j =>
    have key : (finRotate (m + 1))^[k] j = j + (k : Fin (m + 1)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, finRotate_apply, Nat.cast_succ, add_assoc]
    rw [key, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]

theorem blockSwap_eq_finRotate_pow (a b : ℕ) :
    ((finCongr (add_comm a b)).trans finAddFlip : Equiv.Perm (Fin (a + b))) =
      finRotate (a + b) ^ a := by
  ext j
  rw [Equiv.Perm.coe_pow, val_iterate_finRotate]
  obtain ⟨k, hk⟩ := j
  simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_mk]
  by_cases h : k < b
  · rw [finAddFlip_apply_mk_left h, Nat.mod_eq_of_lt (by omega)]
    simp only
    omega
  · rw [finAddFlip_apply_mk_right (by omega), Nat.mod_eq_sub_mod (by omega : a + b ≤ k + a),
      Nat.mod_eq_of_lt (by omega)]
    simp only
    omega

theorem sign_blockSwap (a b : ℕ) :
    Equiv.Perm.sign ((finCongr (add_comm a b)).trans finAddFlip : Equiv.Perm (Fin (a + b))) =
      (-1) ^ (a * b) := by
  rw [blockSwap_eq_finRotate_pow, map_pow, sign_finRotate, ← pow_mul]
  cases a with
  | zero => simp
  | succ a =>
    have h1 : a + 1 + b - 1 = a + b := by omega
    have h2 : (a + b) * (a + 1) = a * (a + 1) + (a + 1) * b := by ring
    rw [h1, h2, pow_add, (Nat.even_mul_succ_self a).neg_one_pow, one_mul]

open Classical in
theorem submanifoldIntersectionNumber_comm (vol : VolumeForm I X (a + b))
    (vol' : VolumeForm I X (b + a))
    (hvol : ∀ (x : X) (w : Fin (b + a) → TangentSpace I x),
      vol'.toFun x w = vol.toFun x (w ∘ finCongr (add_comm a b)))
    (A : OrientedCornerMap I X a) (B : OrientedCornerMap I X b) :
    submanifoldIntersectionNumber (Quotient.mk _ vol) A B =
      (-1) ^ (a * b) * submanifoldIntersectionNumber (Quotient.mk _ vol') B A := by
  have key : ∀ (x y : X) (_ : x = y) (s t : ℤ) (v : Fin a → TangentSpace I x)
      (w : Fin b → TangentSpace I x),
      s * t * ((SignType.sign (vol.toFun x (Fin.append v w)) : SignType) : ℤ) =
        (-1) ^ (a * b) *
          (t * s * ((SignType.sign (vol'.toFun y (Fin.append w v)) : SignType) : ℤ)) := by
    rintro x _ rfl s t v w
    rw [hvol]
    rw [show Fin.append w v ∘ finCongr (add_comm a b) =
        Fin.append v w ∘
          ((finCongr (add_comm a b)).trans finAddFlip : Equiv.Perm (Fin (a + b))) from
      funext fun i ↦ append_eq_append_finAddFlip v w _]
    rw [AlternatingMap.map_perm, sign_blockSwap]
    rcases Nat.even_or_odd (a * b) with h | h
    · rw [h.neg_one_pow, h.neg_one_pow, one_smul]
      ring
    · rw [h.neg_one_pow, h.neg_one_pow]
      simp only [Units.neg_smul, one_smul, Left.sign_neg, SignType.coe_neg]
      ring
  have hpt : ∀ (p : A.carrier) (q : B.carrier), A.toFun p = B.toFun q →
      A.intersectionSign (fun x ↦ FormOrientation.orientationAt (Quotient.mk _ vol) x) B p q =
        (-1) ^ (a * b) * B.intersectionSign
          (fun x ↦ FormOrientation.orientationAt (Quotient.mk _ vol') x) A q p := by
    intro p q hpq
    rw [intersectionSign_orientationAt_mk, intersectionSign_orientationAt_mk]
    exact key _ _ hpq _ _ _ _
  simp only [submanifoldIntersectionNumber, OrientedCornerMap.intersectionNumber, finsum_eq_if]
  rw [← finsum_comp_equiv (Equiv.prodComm A.carrier B.carrier)]
  rcases Nat.even_or_odd (a * b) with h | h
  · rw [h.neg_one_pow, one_mul]
    refine finsum_congr fun pq ↦ ?_
    by_cases hc : A.toFun pq.1 = B.toFun pq.2
    · rw [if_pos hc, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, if_pos hc.symm,
        hpt _ _ hc, h.neg_one_pow, one_mul]
    · rw [if_neg hc, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
        if_neg (Ne.symm hc)]
  · rw [h.neg_one_pow, neg_one_mul, ← finsum_neg_distrib]
    refine finsum_congr fun pq ↦ ?_
    by_cases hc : A.toFun pq.1 = B.toFun pq.2
    · rw [if_pos hc, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, if_pos hc.symm,
        hpt _ _ hc, h.neg_one_pow, neg_one_mul]
    · rw [if_neg hc, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
        if_neg (Ne.symm hc), neg_zero]

end Manifold

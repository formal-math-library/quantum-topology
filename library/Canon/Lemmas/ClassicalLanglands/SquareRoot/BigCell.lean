/-
The Lie algebra of a group with a big cell.
-/
import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The tangent space at the unit of a group with a big cell

If the multiplication `U⁻ × T × U⁺ → G` is an open immersion onto a dense principal open, the
tangent vectors of `G` at the unit with values in `R` are those of the torus together with one
copy of `R` for each root.

## Main results

* `HopfAlgebra.bigCellTangent_bijective`: the tangent space is `Hom(X, R) × (ι → R)`.
* `HopfAlgebra.tangentAdjoint_torusPoint_torusTangent`, `tangentAdjoint_torusPoint_rootTangent`:
  the torus acts trivially on the first factor and by the root `α` on the copy of `α`.
-/

noncomputable section

open Coalgebra WithConv TrivSqZeroExt

universe u

namespace HopfAlgebra

variable {k : Type*} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type*} [AddCommGroup X] {R : Type*} [CommRing R] [Algebra k R]
  {S : Type*} [CommRing S] [Algebra k S]

/-- Algebra maps out of the functions of a torus agree if they agree on the characters. -/
theorem algHom_ext_single {φ ψ : AddMonoidAlgebra k X →ₐ[k] R}
    (h : ∀ x, φ (AddMonoidAlgebra.single x 1) = ψ (AddMonoidAlgebra.single x 1)) : φ = ψ :=
  AddMonoidAlgebra.algHom_ext' (MonoidHom.ext fun x ↦ h x.toAdd) (by ext)

/-- The image of a root point. -/
theorem pointsMap_rootPoint (φ : R →ₐ[k] S) (u : H →ₐ[k] Polynomial k) (x : R) :
    pointsMap k H φ (rootPoint u x) = rootPoint u (φ x) := by
  rw [rootPoint, rootPoint, Points.pointsMap_ofAlgHom, ← AlgHom.comp_assoc,
    ← Polynomial.aeval_algHom]

/-- The image of a point of the torus. -/
theorem pointsMap_torusPoint (φ : R →ₐ[k] S) (torus : H →ₐ[k] AddMonoidAlgebra k X)
    (t : Multiplicative X →* R) :
    pointsMap k H φ (torusPoint torus t) = torusPoint torus ((φ : R →* S).comp t) := by
  rw [torusPoint, torusPoint, Points.pointsMap_ofAlgHom, ← AlgHom.comp_assoc]
  congr 2
  exact algHom_ext_single (fun x ↦ by simp)

/-- The trivial point of the torus is the unit. -/
theorem torusPoint_one (torus : H →ₐc[k] AddMonoidAlgebra k X) :
    torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) (1 : Multiplicative X →* R) = 1 := by
  refine Points.toAlgHom_injective (AlgHom.ext fun x ↦ ?_)
  have h : AddMonoidAlgebra.lift k R X 1 =
      (Algebra.ofId k R).comp (Bialgebra.counitAlgHom k (AddMonoidAlgebra k X)) :=
    algHom_ext_single (fun y ↦ by simp)
  rw [torusPoint, Points.toAlgHom_ofAlgHom, Points.toAlgHom_one_apply, h]
  simp

/-- The torus points multiply pointwise. -/
theorem torusPoint_mul (torus : H →ₐc[k] AddMonoidAlgebra k X) (t t' : Multiplicative X →* R) :
    torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) (t * t') =
      torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t *
        torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t' := by
  have h : toConv (AddMonoidAlgebra.lift k R X t) * toConv (AddMonoidAlgebra.lift k R X t') =
      toConv (AddMonoidAlgebra.lift k R X (t * t')) :=
    WithConv.ext (algHom_ext_single fun y ↦ by simp [AlgHom.convMul_apply])
  refine Units.ext (WithConv.ext ?_)
  have := AlgHom.convMul_comp_bialgHom_distrib (toConv (AddMonoidAlgebra.lift k R X t))
    (toConv (AddMonoidAlgebra.lift k R X t')) torus
  rw [h] at this
  exact this

variable {u : H →ₐ[k] Polynomial k} {α : X} {torus : H →ₐc[k] AddMonoidAlgebra k X}

/-- A root homomorphism takes sums to products. -/
theorem IsRootHom.rootPoint_add (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) α u) (x y : R) :
    rootPoint u (x + y) = rootPoint u x * rootPoint u y := by
  have h := congrArg (pointsMap k H (MvPolynomial.aeval ![x, y])) hu.2.1
  simpa [map_mul, pointsMap_rootPoint] using h

/-- A root homomorphism takes zero to the unit. -/
theorem IsRootHom.rootPoint_zero (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) α u) :
    rootPoint u (0 : R) = 1 := by
  have h := hu.rootPoint_add (0 : R) 0
  rw [add_zero] at h
  exact mul_eq_left.mp h.symm

/-- The torus conjugates a root point by the root. -/
theorem IsRootHom.conj_rootPoint (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) α u)
    (t : Multiplicative X →* R) (x : R) :
    torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t * rootPoint u x * (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t)⁻¹ =
      rootPoint u (t (Multiplicative.ofAdd α) * x) := by
  let q : Polynomial (AddMonoidAlgebra k X) →ₐ[k] R :=
    Polynomial.aevalTower (AddMonoidAlgebra.lift k R X t) x
  have h := congrArg (pointsMap k H q) hu.2.2
  have hq : ((q : _ →* R).comp (universalTorusPoint k X)) = t := by
    ext y; simp [q, universalTorusPoint]
  have hX : q Polynomial.X = x := by simp [q]
  have hU : q (universalTorusPoint k X (Multiplicative.ofAdd α)) = t (Multiplicative.ofAdd α) :=
    DFunLike.congr_fun hq _
  rwa [map_mul, map_mul, map_inv, pointsMap_torusPoint, pointsMap_rootPoint, pointsMap_rootPoint,
    hq, map_mul, hX, hU] at h

variable (R) in
/-- The tangent vector of a root homomorphism: the derivative at zero. -/
def IsRootHom.rootTangent (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) α u) : tangentSpace k H R :=
  (exists_tangentPoint_eq (g := rootPoint u (DualNumber.eps : DualNumber R))
    (by rw [pointsMap_rootPoint, fstAlgHom_apply, DualNumber.fst_eps, hu.rootPoint_zero])).choose

/-- The point of the tangent vector of a root homomorphism. -/
theorem IsRootHom.tangentPoint_rootTangent (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) α u) :
    tangentPoint (hu.rootTangent R) = rootPoint u (DualNumber.eps : DualNumber R) :=
  (exists_tangentPoint_eq (g := rootPoint u (DualNumber.eps : DualNumber R))
    (by rw [pointsMap_rootPoint, fstAlgHom_apply, DualNumber.fst_eps, hu.rootPoint_zero])).choose_spec

/-- The point of a multiple of the tangent vector of a root homomorphism. -/
theorem IsRootHom.tangentPoint_smul_rootTangent (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) α u) (r : R) :
    tangentPoint (r • hu.rootTangent R) = rootPoint u (inr r : DualNumber R) := by
  rw [tangentPoint_smul, hu.tangentPoint_rootTangent, pointsMap_rootPoint]
  congr 1
  ext <;> simp [scaleAlgHom]

/-- The torus acts on the tangent vector of a root by the root. -/
theorem IsRootHom.tangentAdjoint_torusPoint_rootTangent (hu : IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) α u)
    (t : Multiplicative X →* R) :
    tangentAdjoint (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t) (hu.rootTangent R) =
      t (Multiplicative.ofAdd α) • hu.rootTangent R := by
  refine tangentPoint_injective ?_
  rw [tangentPoint_tangentAdjoint, hu.tangentPoint_rootTangent, hu.tangentPoint_smul_rootTangent,
    pointsMap_torusPoint, hu.conj_rootPoint]
  congr 1
  ext <;> simp

/-- The point of `T(R[ε])` over the unit given by an additive map `c : X → R`. -/
def dualCharacter (c : X →+ R) : Multiplicative X →* DualNumber R where
  toFun x := inl 1 + inr (c x.toAdd)
  map_one' := by simp
  map_mul' x y := TrivSqZeroExt.ext (by simp) (by simp [add_comm])

@[simp]
theorem fst_dualCharacter (c : X →+ R) (x : Multiplicative X) : (dualCharacter c x).fst = 1 := by
  simp [dualCharacter]

@[simp]
theorem snd_dualCharacter (c : X →+ R) (x : Multiplicative X) :
    (dualCharacter c x).snd = c x.toAdd := by
  simp [dualCharacter]

/-- A point of the torus over the unit exists as a tangent vector. -/
theorem exists_tangentPoint_eq_dualCharacter (torus : H →ₐc[k] AddMonoidAlgebra k X)
    (c : X →+ R) :
    ∃ D, tangentPoint D = torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) (dualCharacter c) := by
  refine exists_tangentPoint_eq ?_
  rw [pointsMap_torusPoint,
    show ((fstAlgHom k R : DualNumber R →* R).comp (dualCharacter c)) = 1 by ext; simp,
    torusPoint_one]

/-- The tangent vectors of the torus, indexed by additive maps `X → R`. -/
def torusTangent (torus : H →ₐc[k] AddMonoidAlgebra k X) :
    (X →+ R) →ₗ[R] tangentSpace k H R where
  toFun c := (exists_tangentPoint_eq_dualCharacter torus c).choose
  map_add' c c' := tangentPoint_injective <| by
    rw [tangentPoint_add, (exists_tangentPoint_eq_dualCharacter torus c).choose_spec,
      (exists_tangentPoint_eq_dualCharacter torus c').choose_spec,
      (exists_tangentPoint_eq_dualCharacter torus _).choose_spec, ← torusPoint_mul]
    congr 1
    ext x <;> simp [add_comm]
  map_smul' r c := tangentPoint_injective <| by
    rw [RingHom.id_apply, tangentPoint_smul,
      (exists_tangentPoint_eq_dualCharacter torus c).choose_spec,
      (exists_tangentPoint_eq_dualCharacter torus _).choose_spec, pointsMap_torusPoint]
    congr 1
    ext x <;> simp [scaleAlgHom]

/-- The point of a tangent vector of the torus. -/
theorem tangentPoint_torusTangent (torus : H →ₐc[k] AddMonoidAlgebra k X) (c : X →+ R) :
    tangentPoint (torusTangent torus c) = torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) (dualCharacter c) :=
  (exists_tangentPoint_eq_dualCharacter torus c).choose_spec

/-- The torus acts trivially on its own tangent vectors. -/
theorem tangentAdjoint_torusPoint_torusTangent (torus : H →ₐc[k] AddMonoidAlgebra k X)
    (t : Multiplicative X →* R) (c : X →+ R) :
    tangentAdjoint (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t) (torusTangent torus c) =
      torusTangent torus c := by
  refine tangentPoint_injective ?_
  rw [tangentPoint_tangentAdjoint, tangentPoint_torusTangent, pointsMap_torusPoint,
    ← torusPoint_mul, mul_comm _ (dualCharacter c), torusPoint_mul, mul_inv_cancel_right]

section BigCell

variable {ι : Type*} [Fintype ι] {root : ι → X} {u : ι → (H →ₐ[k] Polynomial k)}
  (hu : ∀ i, IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) (root i) (u i)) {lneg lpos : List ι}

/-- The sum of the tangent vectors of the torus and of the roots. -/
def bigCellTangent : (X →+ R) × (ι → R) →ₗ[R] tangentSpace k H R :=
  (torusTangent torus).coprod (∑ i, (LinearMap.proj i).smulRight ((hu i).rootTangent R))

/-- The value of `bigCellTangent`. -/
theorem bigCellTangent_apply (c : X →+ R) (a : ι → R) :
    bigCellTangent hu (c, a) = torusTangent torus c + ∑ i, a i • (hu i).rootTangent R := by
  simp [bigCellTangent]

/-- The point of `U⁻ × T × U⁺` over the unit with coordinates `(c, a)`. -/
def cellAlgHom (c : X →+ R) (a : ι → R) :
    MvPolynomial ι (AddMonoidAlgebra k X) →ₐ[k] DualNumber R where
  __ := MvPolynomial.eval₂Hom
    ((AddMonoidAlgebra.lift k (DualNumber R) X (dualCharacter c) : _ →+* DualNumber R))
    fun i ↦ inr (a i)
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k X)
      (MvPolynomial ι (AddMonoidAlgebra k X)), MvPolynomial.algebraMap_eq]
    simpa using AlgHom.commutes (AddMonoidAlgebra.lift k (DualNumber R) X (dualCharacter c)) r

omit [Fintype ι] in
@[simp]
theorem cellAlgHom_X (c : X →+ R) (a : ι → R) (i : ι) :
    cellAlgHom (k := k) c a (MvPolynomial.X i) = inr (a i) := by
  simp [cellAlgHom]

omit [Fintype ι] in
@[simp]
theorem cellAlgHom_C_single (c : X →+ R) (a : ι → R) (x : X) :
    cellAlgHom (k := k) (ι := ι) c a (MvPolynomial.C (AddMonoidAlgebra.single x 1)) =
      dualCharacter c (Multiplicative.ofAdd x) := by
  simp [cellAlgHom]

variable (hlneg : lneg.Nodup) (hlpos : lpos.Nodup) (hdisj : ∀ i, i ∈ lneg ↔ ¬ i ∈ lpos)

include hlneg hlpos hdisj in
/-- The point of a sum of tangent vectors is the big cell map at the point with those
coordinates. -/
theorem tangentPoint_bigCellTangent (c : X →+ R) (a : ι → R) :
    tangentPoint (bigCellTangent hu (c, a)) = Points.ofAlgHom k H
      ((cellAlgHom c a).comp (bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos)) := by
  classical
  let f : ι → tangentSpace k H R := fun i ↦ a i • (hu i).rootTangent R
  have hsum : bigCellTangent hu (c, a) =
      (lneg.map f).sum + torusTangent torus c + (lpos.map f).sum := by
    rw [bigCellTangent_apply, ← List.sum_toFinset f hlneg, ← List.sum_toFinset f hlpos]
    have hd : Disjoint lneg.toFinset lpos.toFinset := by
      simp [Finset.disjoint_left, hdisj]
    have hun : lneg.toFinset ∪ lpos.toFinset = Finset.univ := by
      ext i; simp [hdisj]; tauto
    rw [add_right_comm, ← Finset.sum_union hd, hun, add_comm]
  rw [hsum, tangentPoint_add, tangentPoint_add, tangentPoint_list_sum, tangentPoint_list_sum,
    tangentPoint_torusTangent, bigCellMap, ← Points.pointsMap_ofAlgHom]
  erw [Points.ofAlgHom_toAlgHom]
  rw [map_mul, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map,
    pointsMap_torusPoint]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg List.prod ?_) ?_) (congrArg List.prod ?_)
  · refine List.map_congr_left fun i _ ↦ ?_
    simp [f, pointsMap_rootPoint, (hu i).tangentPoint_smul_rootTangent]
  · congr 1
    ext x <;> simp
  · refine List.map_congr_left fun i _ ↦ ?_
    simp [f, pointsMap_rootPoint, (hu i).tangentPoint_smul_rootTangent]

include hlneg hlpos hdisj in
/-- A group with a big cell has the tangent space `Hom(X, R) × (ι → R)` at the unit. -/
theorem bigCellTangent_bijective
    (hcell : IsDenseBasicOpenImmersion (bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos)) :
    Function.Bijective (bigCellTangent hu : (X →+ R) × (ι → R) →ₗ[R] tangentSpace k H R) := by
  set m := bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos with hm
  obtain ⟨hinj, f, hf, hsurj⟩ := hcell
  let _ : Algebra H (MvPolynomial ι (AddMonoidAlgebra k X)) := m.toRingHom.toAlgebra
  have : IsLocalization.Away f (MvPolynomial ι (AddMonoidAlgebra k X)) := by
    refine IsLocalization.Away.mk f hf (fun a ↦ ?_) (fun a b h ↦ ⟨0, ?_⟩)
    · obtain ⟨h, n, hn⟩ := hsurj a
      exact ⟨n, h, hn⟩
    · simpa using hinj h
  have hpt : ∀ (c : X →+ R) (a : ι → R),
      tangentAlgHom (bigCellTangent hu (c, a)) = (cellAlgHom c a).comp m := fun c a ↦ by
    have h := congrArg Points.toAlgHom (tangentPoint_bigCellTangent hu hlneg hlpos hdisj c a)
    rwa [toAlgHom_tangentPoint, Points.toAlgHom_ofAlgHom] at h
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨c, a⟩ h
    have h0 : (cellAlgHom c a).comp m = (cellAlgHom (0 : X →+ R) (0 : ι → R)).comp m := by
      rw [← hpt, ← hpt, h, Prod.mk_zero_zero, map_zero]
    have heq : (cellAlgHom c a).toRingHom = (cellAlgHom (k := k) (0 : X →+ R) (0 : ι → R)).toRingHom :=
      IsLocalization.ringHom_ext (Submonoid.powers f)
        (RingHom.ext fun x ↦ (AlgHom.congr_fun h0 x :))
    refine Prod.ext (AddMonoidHom.ext fun x ↦ ?_) (funext fun i ↦ ?_)
    · have := congrArg TrivSqZeroExt.snd (RingHom.congr_fun heq
        (MvPolynomial.C (AddMonoidAlgebra.single x 1)))
      simpa using this
    · have := congrArg TrivSqZeroExt.snd (RingHom.congr_fun heq (MvPolynomial.X i))
      simpa using this
  · intro D
    have hfu : IsUnit ((tangentAlgHom D : H →+* DualNumber R) f) := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      have h := congrArg TrivSqZeroExt.fst (AlgHom.congr_fun (hpt 0 0) f)
      have h' := (hf.map (cellAlgHom (R := R) (0 : X →+ R) (0 : ι → R))).map (fstAlgHom k R)
      simp only [fst_tangentAlgHom, AlgHom.comp_apply] at h
      simpa [← h] using h'
    let ψ : MvPolynomial ι (AddMonoidAlgebra k X) →+* DualNumber R :=
      IsLocalization.Away.lift f hfu
    have hψ : ∀ x, ψ (m x) = tangentAlgHom D x := fun x ↦ IsLocalization.Away.lift_eq f hfu x
    have hfst : (fstAlgHom k R).toRingHom.comp ψ =
        (fstAlgHom k R).toRingHom.comp
          (cellAlgHom (k := k) (0 : X →+ R) (0 : ι → R)).toRingHom := by
      refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun x ↦ ?_)
      have h := congrArg TrivSqZeroExt.fst (AlgHom.congr_fun (hpt 0 0) x)
      simp only [fst_tangentAlgHom, AlgHom.comp_apply] at h
      simpa [RingHom.algebraMap_toAlgebra, hψ] using h
    have hfst' : ∀ y, (ψ y).fst = (cellAlgHom (k := k) (0 : X →+ R) (0 : ι → R) y).fst :=
      RingHom.congr_fun hfst
    let a : ι → R := fun i ↦ (ψ (MvPolynomial.X i)).snd
    let c : X →+ R :=
      { toFun := fun x ↦ (ψ (MvPolynomial.C (AddMonoidAlgebra.single x 1))).snd
        map_zero' := by
          rw [← AddMonoidAlgebra.one_def, map_one, map_one, TrivSqZeroExt.snd_one]
        map_add' := fun x y ↦ by
          have hxy : AddMonoidAlgebra.single (x + y) (1 : k) =
              AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single y 1 := by
            rw [AddMonoidAlgebra.single_mul_single, one_mul]
          rw [hxy, map_mul, map_mul, TrivSqZeroExt.snd_mul, hfst', hfst']
          simp [add_comm] }
    refine ⟨(c, a), tangentPoint_injective (Points.toAlgHom_injective ?_)⟩
    rw [toAlgHom_tangentPoint, toAlgHom_tangentPoint, hpt]
    refine AlgHom.ext fun x ↦ ?_
    rw [AlgHom.comp_apply, ← hψ]
    have hψk : ∀ r : k, ψ (algebraMap k _ r) = algebraMap k (DualNumber R) r := fun r ↦ by
      rw [← m.commutes, hψ, AlgHom.commutes]
    have key : (⟨ψ, hψk⟩ : MvPolynomial ι (AddMonoidAlgebra k X) →ₐ[k] DualNumber R) =
        cellAlgHom c a := by
      refine MvPolynomial.algHom_ext' (algHom_ext_single fun x ↦ ?_) fun i ↦ ?_
      · refine TrivSqZeroExt.ext ?_ ?_
        · simpa using hfst' (MvPolynomial.C (AddMonoidAlgebra.single x 1))
        · simp [c]
      · refine TrivSqZeroExt.ext ?_ ?_
        · simpa using hfst' (MvPolynomial.X i)
        · simp [a]
    exact (AlgHom.congr_fun key (m x)).symm

end BigCell

end HopfAlgebra

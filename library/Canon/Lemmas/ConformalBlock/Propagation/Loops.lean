/-
Loops, the insertion operators of a tensor product of level modules, and the positive subalgebra.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.Coinvariants
import Canon.Lemmas.ConformalBlock.Integrable.Affine
import Mathlib.RingTheory.Flat.Basic

/-!
# Loops acting at several points

The coordinates of an element of the affine algebra, the commutator of two tuples of loops acting
on a tensor product of level modules, and the local nilpotence of a tuple of loops of an element
which is locally nilpotent at each point.
-/

noncomputable section

open scoped TensorProduct
open HahnSeries

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance] LieRing.ofAssociativeRing

namespace CFT.Propagation

open LieAlgebra LieModule.Cohomology

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

/-- The coordinate of an element along the central element. -/
def centralCoord : AffineLaurent κ hκ hκs →ₗ[ℂ] ℂ where
  toFun z := TrivialLieModule.equiv ℂ _ ℂ ((ofProd (kacMoodyCocycle ℂ g κ hκ hκs)).symm z).2
  map_add' y z := by rw [of_symm_add, Prod.snd_add, map_add]
  map_smul' r z := by rw [of_symm_smul, Prod.smul_snd, map_smul, RingHom.id_apply]

/-- The loop of an element. -/
def loopCoord : AffineLaurent κ hκ hκs →ₗ[ℂ] LaurentSeries ℂ ⊗[ℂ] g where
  toFun z := ((ofProd (kacMoodyCocycle ℂ g κ hκ hκs)).symm z).1
  map_add' y z := by rw [of_symm_add, Prod.fst_add]
  map_smul' r z := by rw [of_symm_smul, Prod.smul_fst, RingHom.id_apply]

/-- The coordinates of the central element. -/
theorem coord_center : centralCoord hκ hκs (AffineLaurent.center hκ hκs) = 1 ∧
    loopCoord hκ hκs (AffineLaurent.center hκ hκs) = 0 := by
  simp [centralCoord, loopCoord, AffineLaurent.center]

/-- The coordinates of a loop. -/
theorem coord_loop (u : LaurentSeries ℂ ⊗[ℂ] g) :
    centralCoord hκ hκs (AffineLaurent.loop hκ hκs u) = 0 ∧
      loopCoord hκ hκs (AffineLaurent.loop hκ hκs u) = u := by
  simp [centralCoord, loopCoord, AffineLaurent.loop]

/-- An element is the sum of its loop and a multiple of the central element. -/
theorem eq_loop_add_center (z : AffineLaurent κ hκ hκs) :
    z = AffineLaurent.loop hκ hκs (loopCoord hκ hκs z) +
      centralCoord hκ hκs z • AffineLaurent.center hκ hκs := by
  apply (ofProd (kacMoodyCocycle ℂ g κ hκ hκs)).symm.injective
  rw [of_symm_add, of_symm_smul]
  simp only [AffineLaurent.loop, AffineLaurent.center, loopCoord, centralCoord, LinearMap.coe_mk,
    AddHom.coe_mk, Equiv.symm_apply_apply]
  refine Prod.ext (by simp) ?_
  simp only [Prod.snd_add, Prod.smul_snd, zero_add]
  rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

variable {hκ hκs} {ℓ : ℂ}

/-- In a level module the bracket of two loops is the loop of the bracket and a residue term. -/
theorem comm_loop {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : AffineLaurent.LevelModule hκ hκs ℓ M) (f h : LaurentSeries ℂ) (x y : g) :
    ρ.toLieHom (AffineLaurent.loop hκ hκs (f ⊗ₜ x)) *
          ρ.toLieHom (AffineLaurent.loop hκ hκs (h ⊗ₜ y)) -
        ρ.toLieHom (AffineLaurent.loop hκ hκs (h ⊗ₜ y)) *
          ρ.toLieHom (AffineLaurent.loop hκ hκs (f ⊗ₜ x)) =
      ρ.toLieHom (AffineLaurent.loop hκ hκs ((f * h) ⊗ₜ ⁅x, y⁆)) +
        (κ x y * LaurentSeries.residuePairing ℂ f h * ℓ) • 1 := by
  rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, AffineLaurent.loop_lie_loop, map_add, map_smul,
    ρ.map_center, smul_smul, mul_comm (κ x y)]

/-- Moving one loop past another on a vector. -/
theorem loop_loop_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : AffineLaurent.LevelModule hκ hκs ℓ M) (f h : LaurentSeries ℂ) (x y : g) (m : M) :
    ρ.toLieHom (AffineLaurent.loop hκ hκs (f ⊗ₜ x))
        (ρ.toLieHom (AffineLaurent.loop hκ hκs (h ⊗ₜ y)) m) =
      ρ.toLieHom (AffineLaurent.loop hκ hκs (h ⊗ₜ y))
          (ρ.toLieHom (AffineLaurent.loop hκ hκs (f ⊗ₜ x)) m) +
        ρ.toLieHom (AffineLaurent.loop hκ hκs ((f * h) ⊗ₜ ⁅x, y⁆)) m +
        (κ x y * LaurentSeries.residuePairing ℂ f h * ℓ) • m := by
  have h1 := LinearMap.congr_fun (comm_loop ρ f h x y) m
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply] at h1
  rw [eq_add_of_sub_eq h1]
  abel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)]
  [∀ i, Module ℂ (H i)] (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i))

/-- The commutator of two tuples of loops. -/
theorem tupleAction_comm (c d : ι → LaurentSeries ℂ) (x y : g) :
    tupleAction ρ c x * tupleAction ρ d y - tupleAction ρ d y * tupleAction ρ c x =
      tupleAction ρ (c * d) ⁅x, y⁆ +
        (κ x y * (∑ i, LaurentSeries.residuePairing ℂ (c i) (d i)) * ℓ) • 1 := by
  simp only [tupleAction_apply, loopMap_apply, Pi.mul_apply]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (γ := ι) (f := fun j i =>
    factorMap H j ((ρ j).toLieHom (AffineLaurent.loop hκ hκs (d j ⊗ₜ y))) *
      factorMap H i ((ρ i).toLieHom (AffineLaurent.loop hκ hκs (c i ⊗ₜ x)))),
    Finset.mul_sum, Finset.sum_mul, Finset.sum_smul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [factorMap_mul, factorMap_mul, ← map_sub, comm_loop, map_add, map_smul, factorMap_one]
  · intro j _ hj
    rw [factorMap_commute (Ne.symm hj), sub_self]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- A vector on which each factor operator is nilpotent is killed by a power of their sum. -/
theorem exists_pow_sum_eq_zero {T : Type*} [AddCommGroup T] [Module ℂ T] {σ : Type*}
    (s : Finset σ) (u : σ → Module.End ℂ T) (hcomm : ∀ i j, Commute (u i) (u j)) (v : T)
    (h : ∀ i ∈ s, ∃ n, (u i ^ n) v = 0) : ∃ n, ((∑ i ∈ s, u i) ^ n) v = 0 := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, by simp⟩
  | cons a s ha ih =>
    obtain ⟨p, hp⟩ := h a (Finset.mem_cons_self a s)
    obtain ⟨q, hq⟩ := ih fun i hi => h i (Finset.mem_cons_of_mem hi)
    refine ⟨p + q, ?_⟩
    have hc : Commute (u a) (∑ i ∈ s, u i) := Commute.sum_right _ _ _ fun i _ => hcomm a i
    rw [Finset.sum_cons, hc.add_pow, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← Nat.cast_comm, ← nsmul_eq_mul, LinearMap.smul_apply]
    rcases le_or_gt p m with hm | hm
    · rw [(hc.pow_pow m (p + q - m)).eq, Module.End.mul_apply,
        show m = (m - p) + p by omega, pow_add, Module.End.mul_apply, hp, map_zero, map_zero,
        smul_zero]
    · rw [Module.End.mul_apply, show p + q - m = (p - m) + q by omega, pow_add,
        Module.End.mul_apply, hq, map_zero, map_zero, smul_zero]

/-- The insertion of an element which is locally nilpotent at each point is
locally nilpotent. -/
theorem exists_tupleAction_pow_eq_zero (c : ι → LaurentSeries ℂ) (x : g)
    (hnil : ∀ i (f : LaurentSeries ℂ) (w : H i),
      ∃ n, ((ρ i).toLieHom (AffineLaurent.loop hκ hκs (f ⊗ₜ x)) ^ n) w = 0)
    (v : ⨂[ℂ] j, H j) : ∃ n, (tupleAction ρ c x ^ n) v = 0 := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    obtain ⟨n, hn⟩ : ∃ n, (tupleAction ρ c x ^ n) (PiTensorProduct.tprod ℂ f) = 0 := by
      simp only [tupleAction_apply, loopMap_apply]
      refine exists_pow_sum_eq_zero _ _ (fun i j => ?_) _ fun i _ => ?_
      · rcases eq_or_ne i j with rfl | hij
        · exact Commute.refl _
        · exact factorMap_commute hij _ _
      · obtain ⟨n, hn⟩ := hnil i (c i) (f i)
        refine ⟨n, ?_⟩
        rw [factorMap_pow, factorMap_tprod]
        exact (PiTensorProduct.tprod ℂ).map_coord_zero i (by simp [hn])
    exact ⟨n, by rw [map_smul, hn, smul_zero]⟩
  | add v w hv hw =>
    obtain ⟨p, hp⟩ := hv
    obtain ⟨q, hq⟩ := hw
    refine ⟨p + q, ?_⟩
    rw [map_add]
    rw [show (tupleAction ρ c x ^ (p + q)) v = 0 by
      rw [Nat.add_comm, pow_add, Module.End.mul_apply, hp, map_zero],
      show (tupleAction ρ c x ^ (p + q)) w = 0 by rw [pow_add, Module.End.mul_apply, hq, map_zero],
      add_zero]

end CFT.Propagation

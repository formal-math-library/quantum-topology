import Canon.AlgebraicGeometry.AbelianVariety.TateModule.Galois
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.KrullDimension.Field

open CategoryTheory MonObj MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]

private theorem subsingleton_points_unit (K : Type u) [Field K] [Algebra k K] :
    Subsingleton (Points (𝟙_ (Over (Spec (.of k)))) K) :=
  ⟨fun x y => CartesianMonoidalCategory.toUnit_unique (x : _ ⟶ _) y⟩

/-- Test (easiest instance): `Gal(k^sep/k)` acts continuously on `T_ℓ(Spec k)`, for the Krull
topology on the group and the `ℓ`-adic topology on the module. -/
theorem tateModuleGaloisRep_tensorUnit_isContinuousLinear (ℓ : ℕ) [Fact ℓ.Prime] :
    (tateModuleGaloisRep (𝟙_ (Over (Spec (.of k)))) ℓ).IsContinuousLinear := by
  have := subsingleton_points_unit (k := k) (SeparableClosure k)
  have : Subsingleton (tateModule (𝟙_ (Over (Spec (.of k)))) ℓ) :=
    ⟨fun _ _ => Subtype.ext <| funext fun _ => Subsingleton.elim _ _⟩
  unfold Representation.IsContinuousLinear Representation.IsJointlyContinuous
  exact @continuous_of_const _ _ (@instTopologicalSpaceProd _ _ _ (moduleTopology ℤ_[ℓ] _))
    (moduleTopology ℤ_[ℓ] _) _ fun _ _ => Subsingleton.elim _ _

end AlgebraicGeometry.GroupScheme

namespace LAdicRep

variable {ℓ : ℕ} [Fact ℓ.Prime] {K Ks : Type*} [Field K] [Field Ks] [Algebra K Ks]
  [IsSepClosure K Ks]

/-- The trivial one-dimensional `ℓ`-adic representation `ℚ_ℓ` of `Gal(K^s/K)`. -/
private def trivialOne : LAdicRep ℓ (Field.absoluteGaloisGroupOf K Ks) :=
  ⟨FDRep.of (Representation.trivial ℚ_[ℓ] (Field.absoluteGaloisGroupOf K Ks) ℚ_[ℓ]), by
    unfold Representation.IsContinuousLinear Representation.IsJointlyContinuous
    exact @continuous_snd _ _ _ (moduleTopology ℚ_[ℓ] _)⟩

/-- Characterisation: `x ∈ K^s` lies in the field cut out by `ρ` iff every `σ` with `ρ(σ) = 1`
fixes `x`. -/
theorem mem_kernelField_iff (V : LAdicRep ℓ (Field.absoluteGaloisGroupOf K Ks)) (x : Ks) :
    x ∈ kernelField V ↔ ∀ σ : Field.absoluteGaloisGroupOf K Ks, V.obj.ρ σ = 1 → σ x = x := by
  unfold kernelField
  rw [IntermediateField.mem_fixedField_iff]
  exact forall_congr' fun σ => imp_congr_left MonoidHom.mem_ker

/-- Characterisation: the field cut out by `ρ` is stable under `Gal(K^s/K)` (it is normal over
`K`, as `Ker ρ` is a normal subgroup). -/
theorem apply_mem_kernelField (V : LAdicRep ℓ (Field.absoluteGaloisGroupOf K Ks))
    (σ : Field.absoluteGaloisGroupOf K Ks) {x : Ks} (hx : x ∈ kernelField V) :
    σ x ∈ kernelField V := by
  rw [mem_kernelField_iff] at hx ⊢
  intro τ hτ
  have h1 : V.obj.ρ (σ⁻¹ * τ * σ) = 1 := by
    rw [map_mul, map_mul, hτ, _root_.mul_one, ← map_mul, _root_.inv_mul_cancel, map_one]
  have h2 := congrArg σ (hx _ h1)
  simpa only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] using h2

/-- Degenerate case: the trivial representation cuts out `K` itself. -/
theorem kernelField_trivialOne : kernelField (trivialOne (ℓ := ℓ) (K := K) (Ks := Ks)) = ⊥ := by
  unfold kernelField
  rw [show MonoidHom.ker (trivialOne (ℓ := ℓ) (K := K) (Ks := Ks)).obj.ρ = ⊤ from
    eq_top_iff.2 fun _ _ => MonoidHom.mem_ker.2 rfl]
  exact InfiniteGalois.fixedField_bot

end LAdicRep

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A]
  (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-- Characterisation: if `#A_p(k̄) = p^j` then the `p`-rank of `A` is `j`. -/
theorem pRank_eq_of_card (j : ℕ) (h : Nat.card (torsionPoints A p (AlgebraicClosure k)) = p ^ j) :
    pRank A p = j := by
  unfold pRank
  rw [h, Nat.log_pow hp.out.one_lt]

/-- Degenerate case: the zero-dimensional group scheme `Spec k` has `p`-rank `0`. -/
theorem pRank_tensorUnit : pRank (𝟙_ (Over (Spec (.of k)))) p = 0 := by
  have := subsingleton_points_unit (k := k) (AlgebraicClosure k)
  unfold pRank
  rw [Nat.card_of_subsingleton (0 : torsionPoints (𝟙_ (Over (Spec (.of k)))) p _),
    Nat.log_one_right]

/-- Degenerate case: the zero-dimensional group scheme `Spec k` is ordinary (`0 = 0`). -/
theorem isOrdinary_tensorUnit : IsOrdinary (𝟙_ (Over (Spec (.of k)))) p := by
  unfold IsOrdinary
  rw [pRank_tensorUnit, Nat.cast_zero]
  change (0 : WithBot ℕ∞) = topologicalKrullDim (PrimeSpectrum k)
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]

/-- Test (ordinary elliptic curve): a one-dimensional `A` with `#A_p(k̄) = p` is ordinary. -/
theorem isOrdinary_of_card_eq_self (hdim : topologicalKrullDim A.left = 1)
    (h : Nat.card (torsionPoints A p (AlgebraicClosure k)) = p) : IsOrdinary A p := by
  unfold IsOrdinary
  rw [pRank_eq_of_card A p 1 (by rw [h, pow_one]), hdim, Nat.cast_one]

/-- Non-instance (supersingular elliptic curve): a one-dimensional `A` with `A_p(k̄) = 0` is not
ordinary. -/
theorem not_isOrdinary_of_card_eq_one (hdim : topologicalKrullDim A.left = 1)
    (h : Nat.card (torsionPoints A p (AlgebraicClosure k)) = 1) : ¬IsOrdinary A p := by
  unfold IsOrdinary
  rw [pRank_eq_of_card A p 0 (by rw [h, pow_zero]), hdim, Nat.cast_zero]
  exact zero_ne_one

variable {S : Scheme.{u}} (B : Over S) [GrpObj B] [IsCommMonObj B]

/-- Characterisation: if the fibre of `B` at the geometric point `x̄` over `x` has `p^j`
`p`-torsion points, then `x` lies in the stratum of `p`-rank `j`. -/
theorem mem_pRankStratum_of_card (x : S) (j : ℕ)
    (h : Nat.card (AddSubgroup.torsionBy (Additive (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap (S.residueField x) (AlgebraicClosure (S.residueField x))))
        ≫ S.fromSpecResidueField x) ⟶ B)) p) = p ^ j) :
    x ∈ pRankStratum B p j := by
  change pRankAt B p x = j
  unfold pRankAt
  rw [h, Nat.log_pow hp.out.one_lt]

/-- Degenerate case: over the trivial group scheme `S → S` every point has `p`-rank `0`. -/
theorem pRankStratum_tensorUnit_zero : pRankStratum (𝟙_ (Over S)) p 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  change pRankAt (𝟙_ (Over S)) p x = 0
  unfold pRankAt
  have : Subsingleton (Additive (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap (S.residueField x) (AlgebraicClosure (S.residueField x))))
        ≫ S.fromSpecResidueField x) ⟶ 𝟙_ (Over S))) :=
    ⟨fun a b => CartesianMonoidalCategory.toUnit_unique (a : _ ⟶ _) b⟩
  rw [Nat.card_of_subsingleton (0 : AddSubgroup.torsionBy _ p), Nat.log_one_right]

/-- Characterisation: strata of different `p`-rank are disjoint. -/
theorem pRankStratum_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (pRankStratum B p i) (pRankStratum B p j) :=
  Set.disjoint_left.2 fun _ hi hj => hij (hi.symm.trans hj)

/-- Characterisation: the strata cover `S`. -/
theorem iUnion_pRankStratum : ⋃ j, pRankStratum B p j = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨pRankAt B p x, rfl⟩

end AlgebraicGeometry.GroupScheme

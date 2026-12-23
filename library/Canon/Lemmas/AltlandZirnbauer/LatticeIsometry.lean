import Canon.Lemmas.FurtherTheory.SpaceGroup

/-!
# Groups with a lattice act on Euclidean space

A group with a normal subgroup `ℤ^d` of finite index acts on Euclidean space by isometries, the
subgroup by a lattice of translations (`FurtherTheory.LatticeAction.exists_isometry`).  Conjugation
gives the linear parts, which preserve an average of inner products; the translation parts are
averages over the cosets.
-/

noncomputable section

open Module

namespace FurtherTheory.LatticeAction

variable {d : ℕ} {G : Type*} [Group G] {N : Subgroup G} (b : Multiplicative (Fin d → ℤ) ≃* N)

/-- The coordinates of an element of the subgroup. -/
def coord (n : N) : Fin d → ℝ := fun j => ((b.symm n).toAdd j : ℝ)

theorem coord_mul (m n : N) : coord b (m * n) = coord b m + coord b n := by
  funext j
  simp [coord]

theorem coord_basis (j : Fin d) :
    coord b (b (Multiplicative.ofAdd (Pi.single j 1))) = Pi.single j 1 := by
  funext i
  rw [coord, MulEquiv.symm_apply_apply, toAdd_ofAdd]
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem end_ext {A B : End ℝ (Fin d → ℝ)} (h : ∀ n, A (coord b n) = B (coord b n)) : A = B :=
  (Pi.basisFun ℝ (Fin d)).ext fun j => by
    rw [Pi.basisFun_apply, ← coord_basis b, h]

variable [N.Normal]

/-- Conjugation in coordinates, extended to real ones. -/
def conjEnd (g : G) : End ℝ (Fin d → ℝ) :=
  Fintype.linearCombination ℝ fun j =>
    coord b (MulAut.conjNormal g (b (Multiplicative.ofAdd (Pi.single j 1))))

theorem conjEnd_coord (g : G) (n : N) :
    conjEnd b g (coord b n) = coord b (MulAut.conjNormal g n) := by
  let W : (Fin d → ℤ) →+ (Fin d → ℝ) :=
    AddMonoidHom.mk' (fun k => coord b (MulAut.conjNormal g (b (Multiplicative.ofAdd k))))
      fun k l => by rw [ofAdd_add, map_mul, map_mul, coord_mul]
  obtain ⟨k, rfl⟩ := b.surjective n
  rw [conjEnd, Fintype.linearCombination_apply]
  show _ = W k.toAdd
  conv_rhs => rw [← Finset.univ_sum_single k.toAdd, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Pi.single j (k.toAdd j) = k.toAdd j • (Pi.single j 1 : Fin d → ℤ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
  simp [coord, W]

/-- Conjugation as a representation of the quotient group. -/
def conjRep : G ⧸ N →* End ℝ (Fin d → ℝ) :=
  QuotientGroup.lift N
    { toFun := conjEnd b
      map_one' := end_ext b fun n => by rw [conjEnd_coord, map_one]; rfl
      map_mul' := fun g h => end_ext b fun n => by
        rw [conjEnd_coord, map_mul, Module.End.mul_apply, conjEnd_coord, conjEnd_coord]; rfl }
    fun m hm => end_ext b fun n => by
      show conjEnd b m (coord b n) = coord b n
      rw [conjEnd_coord]
      congr 1
      have h : (⟨m, hm⟩ : N) * n = n * ⟨m, hm⟩ := b.symm.injective (by simp [mul_comm])
      refine Subtype.ext ?_
      rw [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul]
      exact congrArg Subtype.val h

theorem conjRep_coord (g : G) (n : N) :
    conjRep b g (coord b n) = coord b (MulAut.conjNormal g n) := conjEnd_coord b g n

/-- All the images of a vector under the finite group. -/
def orbitMap : (Fin d → ℝ) →ₗ[ℝ] PiLp 2 fun _ : G ⧸ N => EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (G ⧸ N → EuclideanSpace ℝ (Fin d))).symm.toLinearMap ∘ₗ
    LinearMap.pi fun p =>
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ₗ conjRep b p

theorem orbitMap_apply (v : Fin d → ℝ) (p : G ⧸ N) :
    orbitMap b v p = WithLp.toLp 2 (conjRep b p v) := rfl

theorem orbitMap_injective : Function.Injective (orbitMap b) := fun v w h => by
  have h₁ := congrArg (fun x => x 1) h
  simp only [orbitMap_apply, map_one, Module.End.one_apply] at h₁
  exact (WithLp.toLp_injective 2) h₁

/-- How an element permutes chosen representatives of the cosets. -/
def cocycle (g : G) (p : G ⧸ N) : N :=
  ⟨g * p.out * (g * p).out⁻¹, by
    rw [← QuotientGroup.eq_one_iff]
    simp⟩

theorem cocycle_mul (g h : G) (p : G ⧸ N) :
    cocycle (g * h) p = MulAut.conjNormal g (cocycle h p) * cocycle g ((h : G ⧸ N) * p) := by
  refine Subtype.ext ?_
  simp [cocycle, mul_assoc, MulAut.conjNormal_apply]

theorem cocycle_coe (n : N) (p : G ⧸ N) : cocycle (n : G) p = n := by
  refine Subtype.ext ?_
  have h : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.2
  simp [cocycle, h]

variable [N.FiniteIndex]

/-- The quotient is finite. -/
local instance : Fintype (G ⧸ N) := @Fintype.ofFinite _ Subgroup.finite_quotient_of_finiteIndex

theorem norm_orbitMap (g : G) (v : Fin d → ℝ) :
    ‖orbitMap b (conjRep b g v)‖ = ‖orbitMap b v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Fintype.sum_equiv (Equiv.mulRight (g : G ⧸ N)) _ _ fun p => ?_
  rw [orbitMap_apply, orbitMap_apply, Equiv.coe_mulRight, map_mul, Module.End.mul_apply]

theorem exists_orthoCoord : ∃ T : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
    ∀ v, ‖T v‖ = ‖orbitMap b v‖ := by
  have h : finrank ℝ (LinearMap.range (orbitMap b)) = d :=
    (LinearMap.finrank_range_of_inj (orbitMap_injective b)).trans (by simp)
  let e : LinearMap.range (orbitMap b) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((stdOrthonormalBasis ℝ (LinearMap.range (orbitMap b))).reindex (finCongr h)).repr
  exact ⟨(LinearEquiv.ofInjective (orbitMap b) (orbitMap_injective b)).trans e.toLinearEquiv,
    fun v => e.norm_map _⟩

/-- Coordinates of space in which the finite group acts by isometries. -/
def orthoCoord : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := (exists_orthoCoord b).choose

theorem norm_orthoCoord (v : Fin d → ℝ) : ‖orthoCoord b v‖ = ‖orbitMap b v‖ :=
  (exists_orthoCoord b).choose_spec v

/-- The translation part: an average over the cosets. -/
def shift (g : G) : Fin d → ℝ :=
  (Fintype.card (G ⧸ N) : ℝ)⁻¹ • ∑ p : G ⧸ N, coord b (cocycle g p)

theorem shift_mul (g h : G) : shift b (g * h) = conjRep b g (shift b h) + shift b g := by
  rw [shift, shift, shift, map_smul, ← smul_add, map_sum,
    ← Equiv.sum_comp (Equiv.mulLeft (h : G ⧸ N)) fun p => coord b (cocycle g p),
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by
    rw [cocycle_mul, coord_mul, conjRep_coord, Equiv.coe_mulLeft]

theorem shift_coe (n : N) : shift b (n : G) = coord b n := by
  rw [shift, Finset.sum_congr rfl fun p _ => by rw [cocycle_coe], Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

/-- The affine map of an element. -/
def move (g : G) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  orthoCoord b (conjRep b g ((orthoCoord b).symm x) + shift b g)

theorem move_mul (g h : G) (x) : move b (g * h) x = move b g (move b h x) := by
  rw [move, move, move, LinearEquiv.symm_apply_apply, shift_mul, map_add (conjRep b g), add_assoc,
    QuotientGroup.mk_mul, map_mul, Module.End.mul_apply]

theorem move_coe (n : N) (x) : move b (n : G) x = x + orthoCoord b (coord b n) := by
  rw [move, (QuotientGroup.eq_one_iff (n : G)).2 n.2, map_one, Module.End.one_apply, map_add,
    LinearEquiv.apply_symm_apply, shift_coe]

theorem move_one (x) : move b 1 x = x := by
  have h := move_coe b 1 x
  rwa [Subgroup.coe_one, show coord b 1 = 0 by funext j; simp [coord], map_zero, add_zero] at h

theorem isometry_move (g : G) : Isometry (move b g) := Isometry.of_dist_eq fun x y => by
  rw [dist_eq_norm, dist_eq_norm, move, move, ← map_sub, add_sub_add_right_eq_sub, ← map_sub,
    ← map_sub, norm_orthoCoord, norm_orbitMap, ← norm_orthoCoord, LinearEquiv.apply_symm_apply]

/-- **Groups with a lattice act on Euclidean space.** A group with a normal subgroup `ℤ^d` of finite
index acts by isometries so that the subgroup acts by a lattice of translations. -/
theorem exists_isometry :
    ∃ (f : G →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
      (V : N → EuclideanSpace ℝ (Fin d)), (∀ (n : N) x, f n x = x + V n) ∧
        LinearIndependent ℝ fun j : Fin d => V (b (Multiplicative.ofAdd (Pi.single j 1))) := by
  refine ⟨MonoidHom.mk' (fun g => ⟨⟨move b g, move b g⁻¹, fun x => ?_, fun x => ?_⟩,
    isometry_move b g⟩) fun g h => IsometryEquiv.ext fun x => move_mul b g h x,
    fun n => orthoCoord b (coord b n), fun n x => move_coe b n x, ?_⟩
  · rw [← move_mul, inv_mul_cancel, move_one]
  · rw [← move_mul, mul_inv_cancel, move_one]
  · have h : (fun j => orthoCoord b (coord b (b (Multiplicative.ofAdd (Pi.single j 1))))) =
        (orthoCoord b).toLinearMap ∘ Pi.basisFun ℝ (Fin d) := funext fun j => by
      rw [coord_basis, Function.comp_apply, Pi.basisFun_apply, LinearEquiv.coe_coe]
    exact h ▸ (Pi.basisFun ℝ (Fin d)).linearIndependent.map' _ (LinearEquiv.ker _)

end FurtherTheory.LatticeAction

end

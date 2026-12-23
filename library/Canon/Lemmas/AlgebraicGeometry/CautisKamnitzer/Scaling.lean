/-
Chains under diagonal automorphisms that commute with `z` up to a unit.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Correspondence

/-!
# Scalings of chains

A family `u` of units indexed by the coordinates, with `u (b, j+1) = c * u (b, j)` for one unit `c`,
gives a diagonal automorphism `D` of `A^{2N}` with `z D = c D z`, hence a bijection of chains.  The
action of the torus on the varieties of chains is of this form.

## Main results

* `CautisKamnitzer.Chain.scale`: the image of a chain.
* `CautisKamnitzer.Chain.scale_map`, `CautisKamnitzer.Chain.scale_scale`: naturality, composition.
* `CautisKamnitzer.Chain.member_scale_eq_comap_iff`, `CautisKamnitzer.Chain.dropPair_scale`: the
  correspondence of a cap is stable and its map commutes with scalings.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule

variable {A B : Type} [CommRing A] [CommRing B] {N n j : ℕ}

/-- Multiplication of each coordinate by a unit. -/
def scaleEquiv (u : Fin 2 × Fin N → Aˣ) : (Fin 2 × Fin N → A) ≃ₗ[A] (Fin 2 × Fin N → A) where
  toFun v i := (u i : A) * v i
  invFun v i := ((u i)⁻¹ : Aˣ) * v i
  map_add' v w := funext fun i => mul_add _ _ _
  map_smul' r v := funext fun i => by
    simp [mul_left_comm]
  left_inv v := funext fun i => Units.inv_mul_cancel_left _ _
  right_inv v := funext fun i => Units.mul_inv_cancel_left _ _

/-- Scaling coordinatewise. -/
theorem scaleEquiv_apply (u : Fin 2 × Fin N → Aˣ) (v : Fin 2 × Fin N → A) (i : Fin 2 × Fin N) :
    scaleEquiv u v i = (u i : A) * v i :=
  rfl

/-- The units grow by the factor `c` along each block. -/
def IsShiftCompatible (u : Fin 2 × Fin N → Aˣ) (c : Aˣ) : Prop :=
  ∀ (b : Fin 2) (j : Fin N) (h : (j : ℕ) + 1 < N), u (b, ⟨j + 1, h⟩) = c * u (b, j)

variable {u : Fin 2 × Fin N → Aˣ} {c : Aˣ}

/-- `z D = c D z`. -/
theorem shift_scaleEquiv (hu : IsShiftCompatible u c) (v : Fin 2 × Fin N → A) :
    shift A N (scaleEquiv u v) = (c : A) • scaleEquiv u (shift A N v) := by
  funext ⟨b, j⟩
  by_cases h : (j : ℕ) + 1 < N
  · rw [shift_apply_of_lt _ _ _ h, Pi.smul_apply, scaleEquiv_apply, scaleEquiv_apply,
      shift_apply_of_lt _ _ _ h, hu b j h, Units.val_mul, smul_eq_mul, mul_assoc]
  · rw [shift_apply_of_le _ _ _ (Nat.le_of_not_lt h), Pi.smul_apply, scaleEquiv_apply,
      shift_apply_of_le _ _ _ (Nat.le_of_not_lt h), mul_zero, smul_zero]

/-- The scalings commute with taking images under `z`. -/
theorem map_shift_map_scaleEquiv (hu : IsShiftCompatible u c)
    (S : Submodule A (Fin 2 × Fin N → A)) :
    (S.map (scaleEquiv u).toLinearMap).map (shift A N) =
      (S.map (shift A N)).map (scaleEquiv u).toLinearMap := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [LinearEquiv.coe_coe, shift_scaleEquiv hu]
    exact smul_mem _ _ (mem_map_of_mem (mem_map_of_mem hv))
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨((c⁻¹ : Aˣ) : A) • scaleEquiv u v, smul_mem _ _ (mem_map_of_mem hv), ?_⟩
    rw [map_smul, shift_scaleEquiv hu, smul_smul, Units.inv_mul, one_smul]
    rfl

/-- The scalings commute with taking preimages under `z`. -/
theorem map_scaleEquiv_comap_shift (hu : IsShiftCompatible u c)
    (S : Submodule A (Fin 2 × Fin N → A)) :
    (S.comap (shift A N)).map (scaleEquiv u).toLinearMap =
      (S.map (scaleEquiv u).toLinearMap).comap (shift A N) := by
  ext w
  obtain ⟨v, rfl⟩ := (scaleEquiv u).surjective w
  rw [show scaleEquiv u v = (scaleEquiv u).toLinearMap v from rfl,
    mem_map_equiv, mem_comap, mem_comap, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    shift_scaleEquiv hu]
  refine ⟨fun h => smul_mem _ _ (mem_map_of_mem h), fun h => ?_⟩
  have := smul_mem _ ((c⁻¹ : Aˣ) : A) h
  rw [smul_smul, Units.inv_mul, one_smul] at this
  rwa [mem_map_equiv, LinearEquiv.symm_apply_apply] at this

/-- Base change of a scaled submodule. -/
theorem coordMap_map_scaleEquiv (f : A →+* B) (u : Fin 2 × Fin N → Aˣ)
    (S : Submodule A (Fin 2 × Fin N → A)) :
    coordMap f (S.map (scaleEquiv u).toLinearMap) =
      (coordMap f S).map (scaleEquiv fun i => Units.map (f : A →* B) (u i)).toLinearMap := by
  have h (v : Fin 2 × Fin N → A) :
      f ∘ scaleEquiv u v = scaleEquiv (fun i => Units.map (f : A →* B) (u i)) (f ∘ v) :=
    funext fun i => map_mul f _ _
  refine le_antisymm (span_le.2 ?_) (map_le_iff_le_comap.2 (span_le.2 ?_))
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨f ∘ v, comp_mem_coordMap hv, (h v).symm⟩
  · rintro _ ⟨v, hv, rfl⟩
    show scaleEquiv _ (f ∘ v) ∈ coordMap f _
    rw [← h]
    exact comp_mem_coordMap (mem_map_of_mem hv)

namespace Chain

/-- The image of a chain under a scaling compatible with `z`. -/
def scale (hu : IsShiftCompatible u c) (L : Chain A N n) : Chain A N n where
  space i := (L.space i).map (scaleEquiv u).toLinearMap
  space_zero := by rw [L.space_zero, Submodule.map_bot]
  le_succ i := map_mono (L.le_succ i)
  map_shift_le i := (map_shift_map_scaleEquiv hu _).le.trans (map_mono (L.map_shift_le i))
  finite_quotient _ := inferInstance
  projective_quotient i :=
    haveI := L.projective_quotient i
    Module.Projective.of_equiv (Submodule.Quotient.equiv _ _ (scaleEquiv u) rfl)
  rankAtStalk_quotient i q := by
    rw [← Module.rankAtStalk_eq_of_equiv (Submodule.Quotient.equiv _ _ (scaleEquiv u) rfl)]
    exact L.rankAtStalk_quotient i q

/-- The members of a scaled chain. -/
theorem member_scale (hu : IsShiftCompatible u c) (L : Chain A N n) (k : ℕ) :
    (L.scale hu).member k = (L.member k).map (scaleEquiv u).toLinearMap :=
  rfl

/-- Scalings commute with base change. -/
theorem scale_map (hu : IsShiftCompatible u c) (L : Chain A N n) (f : A →+* B)
    (hu' : IsShiftCompatible (fun i => Units.map (f : A →* B) (u i)) (Units.map (f : A →* B) c)) :
    (L.scale hu).map f = (L.map f).scale hu' :=
  Chain.ext (funext fun i => coordMap_map_scaleEquiv f u (L.space i))

/-- Scalings compose by multiplying the units. -/
theorem scale_scale {u' : Fin 2 × Fin N → Aˣ} {c' : Aˣ} (hu : IsShiftCompatible u c)
    (hu' : IsShiftCompatible u' c') (h : IsShiftCompatible (u * u') (c * c')) (L : Chain A N n) :
    (L.scale hu').scale hu = L.scale h := by
  refine Chain.ext (funext fun i => ?_)
  show ((L.space i).map _).map _ = _
  rw [← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun v => funext fun i => (mul_assoc _ _ _).symm

/-- Scaling by one changes nothing. -/
theorem scale_one (h : IsShiftCompatible (1 : Fin 2 × Fin N → Aˣ) 1) (L : Chain A N n) :
    L.scale h = L :=
  Chain.ext (funext fun i => by
    show (L.space i).map _ = _
    rw [show (scaleEquiv (1 : Fin 2 × Fin N → Aˣ)).toLinearMap = LinearMap.id from
      LinearMap.ext fun v => funext fun i => one_mul _, Submodule.map_id])

/-- Scalings commute with forgetting the last member. -/
theorem truncate_scale (hu : IsShiftCompatible u c) (L : Chain A N (n + 1)) :
    (L.scale hu).truncate = L.truncate.scale hu :=
  rfl

/-- Scalings commute with keeping the first steps. -/
theorem take_scale (hu : IsShiftCompatible u c) (L : Chain A N n) (h : j ≤ n) :
    (L.scale hu).take h = (L.take h).scale hu :=
  rfl

/-- The correspondence of a cap is stable under scalings. -/
theorem member_scale_eq_comap_iff (hu : IsShiftCompatible u c) (L : Chain A N n) (k l : ℕ) :
    (L.scale hu).member k = ((L.scale hu).member l).comap (shift A N) ↔
      L.member k = (L.member l).comap (shift A N) := by
  rw [member_scale, member_scale, ← map_scaleEquiv_comap_shift hu]
  exact (Submodule.map_injective_of_injective (scaleEquiv u).injective).eq_iff

/-- Dropping a pair commutes with scalings. -/
theorem dropPair_scale (hu : IsShiftCompatible u c) (L : Chain A N (n + 2)) (hj : j ≤ n)
    (hN : n + 2 ≤ N) (hL : L.member (j + 2) = (L.member j).comap (shift A N))
    (hL' : (L.scale hu).member (j + 2) = ((L.scale hu).member j).comap (shift A N)) :
    dropPair (L.scale hu) hj hN hL' = (dropPair L hj hN hL).scale hu :=
  ext_member fun k hk => by
    rcases le_total k j with hkj | hkj
    · rw [member_scale, member_dropPair_of_le _ hj hN hL' hkj,
        member_dropPair_of_le L hj hN hL hkj, member_scale]
    · rw [member_scale, member_dropPair_of_ge _ hj hN hL' hkj hk,
        member_dropPair_of_ge L hj hN hL hkj hk, member_scale, map_shift_map_scaleEquiv hu]

end Chain

end CautisKamnitzer

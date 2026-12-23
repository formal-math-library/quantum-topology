/-
Tests for the outer classes that fix second homology.
-/
import Canon.GroupTheory.OuterHomology
import Canon.Lemmas.GroupHomology.InfiniteCyclic
import Canon.Lemmas.GroupHomology.IntSquare

/-!
# Tests for `OuterMulAut.secondHomologyFixing`

A class is a member exactly when some, equivalently every, representative acts trivially; the
subgroup is everything for the infinite cyclic group, and the exchange of the factors of `ℤ²` is
outside it, as a cocycle shows, while the point reflection and the shear of `ℤ²`, the group of
the torus, are nontrivial classes inside it.
-/

namespace OuterMulAut

open CategoryTheory groupHomology Finsupp

/-- An automorphism represents a member exactly when it acts trivially on second homology, so the
choice of representative does not matter. -/
theorem mk_mem_secondHomologyFixing_iff {Γ : Type} [Group Γ] (φ : MulAut Γ) :
    (QuotientGroup.mk φ : OuterMulAut Γ) ∈ secondHomologyFixing Γ ↔
      map (φ : Γ ≃* Γ).toMonoidHom (trivialResHom _) 2 = 𝟙 _ := by
  constructor
  · rintro ⟨ψ, hψ, h⟩
    obtain ⟨g, hg⟩ := QuotientGroup.eq.1 (h : (QuotientGroup.mk ψ : OuterMulAut Γ) = _)
    have hφ : φ = ψ * MulAut.conj g := by rw [hg, mul_inv_cancel_left]
    rw [hφ]
    exact (mapCycles₂_comp_H2π_eq_iff _).1 ((MulAut.secondHomologyFixing Γ).mul_mem hψ
      ((mapCycles₂_comp_H2π_eq_iff _).2 (map_conj_eq_id g)))
  · intro h
    exact ⟨φ, (mapCycles₂_comp_H2π_eq_iff _).2 h, rfl⟩

/-- Inner automorphisms act as the identity on second homology, so the action of automorphisms
descends to outer classes. -/
theorem conj_mem_secondHomologyFixing {Γ : Type} [Group Γ] (g : Γ) :
    MulAut.conj g ∈ MulAut.secondHomologyFixing Γ :=
  (mapCycles₂_comp_H2π_eq_iff _).2 (map_conj_eq_id g)

/-- Every outer class of the infinite cyclic group is a member, its second homology being zero;
in particular the inversion, which moves first homology. -/
theorem secondHomologyFixing_int : secondHomologyFixing (Multiplicative ℤ) = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective c
  exact (mk_mem_secondHomologyFixing_iff φ).2
    ((groupHomology.isZero_of_two_le_int (Rep.trivial ℤ (Multiplicative ℤ) ℤ) 0).eq_of_src _ _)

/-- The product cocycle `(p, q) ↦ p₁ q₂` of `ℤ²`, on two-chains. -/
noncomputable def cocyclePairing :
    ((Multiplicative ℤ × Multiplicative ℤ) × (Multiplicative ℤ × Multiplicative ℤ) →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun p => p.1.1.toAdd * p.2.2.toAdd

/-- The pairing vanishes on boundaries. -/
theorem cocyclePairing_d₃₂
    (w : (Multiplicative ℤ × Multiplicative ℤ) × (Multiplicative ℤ × Multiplicative ℤ) ×
      (Multiplicative ℤ × Multiplicative ℤ) →₀ ℤ) :
    cocyclePairing (d₃₂ (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ) w) = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => erw [map_add, map_add, hv, hw, add_zero]
  | single p r =>
    erw [d₃₂_trivial_single]
    simp only [cocyclePairing, map_add, map_sub, linearCombination_single, smul_eq_mul,
      Prod.fst_mul, Prod.snd_mul, toAdd_mul]
    ring

/-- The exchange of the two factors of `ℤ²` reverses the orientation class, so it is not a
member. -/
theorem swap_not_mem_secondHomologyFixing :
    (QuotientGroup.mk (MulEquiv.prodComm : MulAut (Multiplicative ℤ × Multiplicative ℤ)) :
        OuterMulAut (Multiplicative ℤ × Multiplicative ℤ)) ∉
      secondHomologyFixing (Multiplicative ℤ × Multiplicative ℤ) := by
  intro h
  rw [mk_mem_secondHomologyFixing_iff, ← cancel_epi (H2π _), H2π_comp_map, Category.comp_id] at h
  let a : Multiplicative ℤ × Multiplicative ℤ := (Multiplicative.ofAdd 1, 1)
  let b : Multiplicative ℤ × Multiplicative ℤ := (1, Multiplicative.ofAdd 1)
  let z : cycles₂ (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ) :=
    ⟨single (a, b) 1 - single (b, a) 1, by
      refine LinearMap.mem_ker.2 ?_
      rw [map_sub]
      erw [d₂₁_single, d₂₁_single]
      simp [mul_comm a b]
      abel⟩
  have hz := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) z
  obtain ⟨w, hw⟩ := (H2π_eq_iff _ z).1 hz
  have h0 := congrArg cocyclePairing hw
  erw [cocyclePairing_d₃₂, map_sub, coe_mapCycles₂] at h0
  simp [z, a, b, cocyclePairing, trivialResHom, map_sub] at h0

/-- The point reflection `(k, l) ↦ (-k, -l)` of `ℤ²`, the group of the torus, is a nontrivial
class that fixes second homology although it negates the first. -/
theorem inv_mem_secondHomologyFixing :
    (QuotientGroup.mk (MulEquiv.inv (Multiplicative ℤ × Multiplicative ℤ)) :
        OuterMulAut (Multiplicative ℤ × Multiplicative ℤ)) ∈
      secondHomologyFixing (Multiplicative ℤ × Multiplicative ℤ) ∧
    (QuotientGroup.mk (MulEquiv.inv (Multiplicative ℤ × Multiplicative ℤ)) :
        OuterMulAut (Multiplicative ℤ × Multiplicative ℤ)) ≠ 1 := by
  refine ⟨(mk_mem_secondHomologyFixing_iff _).2 (intSquare_map_eq_id _ (fun _ => 0) fun g h => ?_),
    fun h => ?_⟩
  · simp
  · obtain ⟨c, hc⟩ := (QuotientGroup.eq_one_iff _).1 h
    have h2 := DFunLike.congr_fun hc (Multiplicative.ofAdd (1 : ℤ), 1)
    rw [MulAut.conj_apply, mul_comm c, mul_inv_cancel_right] at h2
    exact absurd (congrArg (fun p => Multiplicative.toAdd p.1) h2) (by decide)

/-- The shear `(k, l) ↦ (k, k + l)` of `ℤ²` as an automorphism. -/
def shear : MulAut (Multiplicative ℤ × Multiplicative ℤ) where
  toFun p := (p.1, p.1 * p.2)
  invFun p := (p.1, p.1⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_mul' p q := by simp [mul_mul_mul_comm]

/-- The shear of `ℤ²`, of infinite order, is a member. -/
theorem shear_mem_secondHomologyFixing :
    (QuotientGroup.mk shear : OuterMulAut (Multiplicative ℤ × Multiplicative ℤ)) ∈
      secondHomologyFixing (Multiplicative ℤ × Multiplicative ℤ) := by
  refine (mk_mem_secondHomologyFixing_iff _).2
    (intSquare_map_eq_id _ (fun g => g.1.toAdd * (g.1.toAdd - 1) / 2) fun g h => ?_)
  obtain ⟨a, ha⟩ := Int.even_mul_pred_self g.1.toAdd
  obtain ⟨b, hb⟩ := Int.even_mul_pred_self h.1.toAdd
  obtain ⟨d, hd⟩ := Int.even_mul_pred_self (g * h).1.toAdd
  simp only [ha, hb, hd]
  rw [Prod.fst_mul, toAdd_mul] at hd
  simp only [shear, MulEquiv.toMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [toAdd_mul, show (d + d) / 2 = d by omega, show (a + a) / 2 = a by omega,
    show (b + b) / 2 = b by omega]
  linarith [add_mul g.1.toAdd g.2.toAdd h.1.toAdd]

end OuterMulAut

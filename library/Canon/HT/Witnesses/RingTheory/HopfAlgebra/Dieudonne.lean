import Canon.RingTheory.HopfAlgebra.Dieudonne
import Canon.RingTheory.HopfAlgebra.Dieudonne.Sanity
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

universe u

open TensorProduct LaurentPolynomial

namespace HT.Witnesses.RingTheory.HopfAlgebra.Dieudonne

/-- `Δ^[n] g = g^{⊗n}` for a grouplike element `g` of a coalgebra. -/
theorem iterComul_of_grouplike {κ C : Type*} [CommSemiring κ] [AddCommMonoid C] [Module κ C]
    [Coalgebra κ C] (g : C) (hΔ : Coalgebra.comul (R := κ) g = g ⊗ₜ[κ] g)
    (hε : Coalgebra.counit (R := κ) g = 1) (n : ℕ) :
    Coalgebra.iterComul κ C n g = PiTensorProduct.tprod κ fun _ : Fin n => g := by
  induction n with
  | zero =>
    simp only [Coalgebra.iterComul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      PiTensorProduct.isEmptyEquiv_symm_apply]
    rw [hε, one_smul]
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    simp only [Coalgebra.iterComul, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hΔ, _root_.TensorProduct.map_tmul, ih]
    simp only [LinearEquiv.coe_coe, PiTensorProduct.subsingletonEquiv_symm_apply']
    refine (TensorPower.tprod_mul_tprod κ (fun _ : Fin n => g) (fun _ : Fin 1 => g)).trans ?_
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

/-- The Frobenius twist of a grouplike element is grouplike: `Δ(g^(p)) = g^(p) ⊗ g^(p)`. -/
theorem comul_twist_of_grouplike {H : Type u} [CommRing H] [HopfAlgebra κ H] (x : H)
    (hΔ : Coalgebra.comul (R := κ) x = x ⊗ₜ[κ] x) :
    Coalgebra.comul (R := κ) (HopfAlgebra.FrobeniusTwist.twist κ p H x) =
      HopfAlgebra.FrobeniusTwist.twist κ p H x ⊗ₜ[κ]
        HopfAlgebra.FrobeniusTwist.twist κ p H x := by
  let alg : Algebra κ κ := (frobenius κ p).toAlgebra
  change Coalgebra.comul (R := κ) (A := HopfAlgebra.FrobeniusTwist κ p H)
    (@TensorProduct.tmul κ _ κ H _ _ alg.toModule _ 1 x : HopfAlgebra.FrobeniusTwist κ p H) = _
  erw [@TensorProduct.comul_tmul κ κ κ H _ _ _ _ alg alg.toModule _ _
    (@IsScalarTower.right κ κ _ _ alg) _ _ 1 x]
  rw [CommSemiring.comul_apply, hΔ]
  rfl

/-- The `κ`-algebra map `κ[T, T⁻¹] → κ[T, T⁻¹]^(p)`, `T^n ↦ (T^n)^(p)`. -/
def gmVerschiebungAlgHom :
    LaurentPolynomial κ →ₐ[κ] HopfAlgebra.FrobeniusTwist κ p (LaurentPolynomial κ) :=
  AddMonoidAlgebra.lift κ (HopfAlgebra.FrobeniusTwist κ p (LaurentPolynomial κ)) ℤ
    ((HopfAlgebra.FrobeniusTwist.twist κ p (LaurentPolynomial κ)).toMonoidHom.comp
      (AddMonoidAlgebra.of κ ℤ))

theorem gmVerschiebungAlgHom_T (n : ℤ) :
    gmVerschiebungAlgHom κ p (T n) =
      HopfAlgebra.FrobeniusTwist.twist κ p (LaurentPolynomial κ) (T n) := by
  rw [T, gmVerschiebungAlgHom, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- The Verschiebung of `G_m` as a bialgebra map `κ[T, T⁻¹] → κ[T, T⁻¹]^(p)`. -/
def gmVerschiebungBialgHom :
    LaurentPolynomial κ →ₐc[κ] HopfAlgebra.FrobeniusTwist κ p (LaurentPolynomial κ) :=
  BialgHom.ofAlgHom (gmVerschiebungAlgHom κ p)
    (AddMonoidAlgebra.algHom_ext (fun n => by
      change Coalgebra.counit (R := κ) (gmVerschiebungAlgHom κ p (T n)) =
        Coalgebra.counit (R := κ) (T n : LaurentPolynomial κ)
      rw [gmVerschiebungAlgHom_T, HopfAlgebra.FrobeniusTwist.counit_twist, counit_T, one_pow])
      (Subsingleton.elim _ _))
    (AddMonoidAlgebra.algHom_ext (fun n => by
      change Algebra.TensorProduct.map (gmVerschiebungAlgHom κ p) (gmVerschiebungAlgHom κ p)
          (Coalgebra.comul (R := κ) (T n : LaurentPolynomial κ)) =
        Coalgebra.comul (R := κ) (gmVerschiebungAlgHom κ p (T n))
      rw [comul_T, Algebra.TensorProduct.map_tmul, gmVerschiebungAlgHom_T,
        comul_twist_of_grouplike κ p _ (comul_T n)])
      (Subsingleton.elim _ _))

theorem gmVerschiebungBialgHom_T (n : ℤ) :
    gmVerschiebungBialgHom κ p (T n) =
      HopfAlgebra.FrobeniusTwist.twist κ p (LaurentPolynomial κ) (T n) :=
  gmVerschiebungAlgHom_T κ p n

/-- The Verschiebung `V : κ[T, T⁻¹] → κ[T, T⁻¹]^(p)`, `T^n ↦ (T^n)^(p)`, of the multiplicative
group `G_m` over a field `κ` of characteristic `p`: on `x = ∑ aₙ T^n` the presentation
`V x = ∑ aₙ (T^n)^(p)` has `Δ^[p] x = ∑ aₙ (T^n)^{⊗p}` exactly. -/
def verschiebungLaurent : HopfAlgebra.Verschiebung κ p (LaurentPolynomial κ) where
  toBialgHom := gmVerschiebungBialgHom κ p
  exists_sub_mem_range x := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨[], by simp, by simp⟩
    | add x y hx hy =>
      obtain ⟨l, hl, hl'⟩ := hx
      obtain ⟨m, hm, hm'⟩ := hy
      refine ⟨l ++ m, ?_, ?_⟩
      · rw [map_add, hl, hm, List.map_append, List.sum_append]
      · rw [map_add, List.map_append, List.sum_append, add_sub_add_comm]
        exact add_mem hl' hm'
    | single n r =>
      have hs : (AddMonoidAlgebra.single n r : LaurentPolynomial κ) = r • T n := by
        rw [T, AddMonoidAlgebra.smul_single', mul_one]
      refine ⟨[(r, T n)], ?_, ?_⟩
      · rw [hs, map_smul, gmVerschiebungBialgHom_T]
        simp
      · rw [hs, map_smul, iterComul_of_grouplike (T n : LaurentPolynomial κ) (comul_T n)
          (counit_T n)]
        simp

/-- `F ∘ V = [p]` on `G_m`: `F (V T^n) = (T^n)^p`. -/
theorem frobeniusMap_verschiebungLaurent_T (n : ℤ) :
    HopfAlgebra.frobeniusMap κ p (LaurentPolynomial κ)
        ((verschiebungLaurent κ p).toBialgHom (T n)) = T n ^ p := by
  change HopfAlgebra.frobeniusMap κ p (LaurentPolynomial κ) (gmVerschiebungBialgHom κ p (T n)) = _
  rw [gmVerschiebungBialgHom_T, HopfAlgebra.frobeniusMap_twist]

/-- The Verschiebung of `G_m` is nonzero: `V T ≠ 0`. -/
theorem verschiebungLaurent_T_ne_zero :
    (verschiebungLaurent κ p).toBialgHom (T 1) ≠ 0 := by
  intro h
  have h' := frobeniusMap_verschiebungLaurent_T κ p 1
  rw [h, map_zero] at h'
  exact ((isUnit_T (R := κ) 1).pow p).ne_zero h'.symm

/-- The Verschiebung `T^n ↦ (T^n)^(2)` of the multiplicative group `G_m = Spec 𝔽₂[T, T⁻¹]` over
`𝔽₂` (Demazure–Gabriel IV.3.4; Hopkins–Lurie, *Ambidexterity*, Notation 1.3.2). -/
def verschGm : HopfAlgebra.Verschiebung (ZMod 2) 2 (LaurentPolynomial (ZMod 2)) :=
  verschiebungLaurent (ZMod 2) 2

end HT.Witnesses.RingTheory.HopfAlgebra.Dieudonne


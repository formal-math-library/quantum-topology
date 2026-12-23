/-
The braiding of the universal R-matrix on the weight representations of the h-adic quantum group is
the braiding of the representations of Lusztig's integral form.
-/
import Canon.Lemmas.Checks.QuantumGroupReps.HadicTensor
import Canon.Lemmas.FurtherTheory.FockRosly.UniversalBraiding
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiBraiding

/-!
# The braiding under the equivalence with `Rep_ħ^fd(G)`

Let `B` be a form on the weights of a connected reductive group `G` and `D` ribbon data over
`ℂ⟦ħ⟧` with `q ^ B (x, y) = exp (ħ B (x, y))`.  Under the monoidal equivalence of the weight
representations of the h-adic quantum group with `Rep_ħ^fd(G)` the braiding of the universal
R-matrix corresponds to the braiding of `q ^ B`.  Hence its inverse is
`w ⊗ v ↦ q ^ (-B (x, y)) Θ (v ⊗ w)` with Lusztig's quasi-R-matrix `Θ`, in which all root vectors
occur.

* `Checks.QuantumGroupReps.isRMatrixBraiding_iff`: the two conditions on a braiding agree.
* `Checks.QuantumGroupReps.map_braiding_toFormal`: the equivalence is braided.
* `Checks.QuantumGroupReps.exists_isQuasiRMatrix`: the formula with the quasi-R-matrix.
-/

open CategoryTheory MonoidalCategory PowerSeries TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep

noncomputable section

namespace Checks.QuantumGroupReps

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))} [IsRootForm G B] [DecidableEq I]
  {M N : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G)}
  {D : RibbonDatum G ℂ⟦X⟧ formalParameter}
  (hD : ∀ x y, D.bicharacter x y = hadicPow (pairing B (weightForm x) (weightForm y)))

include hD in
/-- **The R-matrix braiding of two weight representations is the braiding of `q ^ B`**: a morphism
has the values of the one exactly when it has the values of the other. -/
theorem isRMatrixBraiding_iff {c : M ⊗ N ⟶ N ⊗ M} :
    IsRMatrixBraiding c ↔ D.IsBraidingAt (toLusztig M) (toLusztig N) c.hom := by
  refine ⟨fun h x y v w hv hw hE => ?_, fun h => ?_⟩
  · rw [hD]
    refine h.1 _ _ v w hv (fun i => ?_) hw
    rw [← action_E]
    exact hE i 1 one_ne_zero
  · let f : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M := c.hom
    have h1 : ∀ (l m : Module.Dual ℂ (Λ →+ ℂ)) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
        (∀ i, M.E i v = 0) → w ∈ weightSpace N.H m →
          f (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
      intro l m v w hv hE hw
      by_cases hl : weightSpace M.H l = ⊥
      · rw [hl, Submodule.mem_bot] at hv
        rw [hv, zero_tmul, tmul_zero, map_zero, smul_zero]
      by_cases hm : weightSpace N.H m = ⊥
      · rw [hm, Submodule.mem_bot] at hw
        rw [hw, zero_tmul, tmul_zero, map_zero, smul_zero]
      obtain ⟨x, rfl⟩ := M.mem_of_weightSpace_ne_bot l hl
      obtain ⟨y, rfl⟩ := N.mem_of_weightSpace_ne_bot m hm
      rw [← hD]
      refine h x y v w hv hw fun i n hn => ?_
      refine (isUnit_qFactorial (G := G) i n).smul_eq_zero.mp ?_
      refine (LinearMap.congr_fun (smul_action_E M i n) v).trans ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [pow_succ, Module.End.mul_apply, hE]
      exact map_zero _
    exact ⟨h1, fun i l m v w k hv hE hw => apply_pow_F_tmul_eq_comm_sum M N f i (c.comm_F i) hv
      (hE i) (fun m w hw => h1 l m v w hv hE hw) k hw⟩

section Braided

variable [BraidedCategory (HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G))]
  [BraidedCategory (FormalLusztigRep G)]
  (hβ : ∀ M N : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G),
    IsRMatrixBraiding (β_ M N).hom)
  (hβ' : FreeLusztigRep.IsRMatrixBraiding D)

include hD hβ hβ' in
/-- The two braidings are the same linear map. -/
theorem braiding_toFormal (M N : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G)) :
    (β_ ((toFormal G B).obj M) ((toFormal G B).obj N)).hom.hom.1 = (β_ M N).hom.hom := by
  let g := (tensorIso M N).inv ≫ (β_ ((toFormal G B).obj M) ((toFormal G B).obj N)).hom ≫
    (tensorIso N M).hom
  obtain ⟨c, hc⟩ := (toFormal G B).map_surjective g
  have h1 : c.hom = (β_ ((toFormal G B).obj M) ((toFormal G B).obj N)).hom.hom.1 :=
    congrArg (fun f => f.hom.1) hc
  have h2 : IsRMatrixBraiding c := (isRMatrixBraiding_iff hD).mpr (by
    rw [h1]
    exact hβ' ((toFormal G B).obj M) ((toFormal G B).obj N))
  rw [← FurtherTheory.FockRosly.eq_of_isRMatrixBraiding h2 (hβ M N), h1]

include hD hβ hβ' in
/-- **The equivalence is braided.** -/
theorem map_braiding_toFormal
    (M N : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G)) :
    Functor.LaxMonoidal.μ (toFormal G B) M N ≫ (toFormal G B).map (β_ M N).hom =
      (β_ ((toFormal G B).obj M) ((toFormal G B).obj N)).hom ≫
        Functor.LaxMonoidal.μ (toFormal G B) N M :=
  hom_ext_formal (braiding_toFormal hD hβ hβ' M N).symm

end Braided

/-- **The braiding of the universal R-matrix is given by Lusztig's quasi-R-matrix** `Θ`: its
inverse sends `w ⊗ v`, for `v` of weight `x` and `w` of weight `y`, to
`q ^ (-B (x, y)) Θ (v ⊗ w)`. -/
theorem exists_isQuasiRMatrix
    (hD : ∀ x y, D.bicharacter x y = hadicPow (pairing B (weightForm x) (weightForm y)))
    [BraidedCategory (HadicWeightRep (weightForm : Λ →+ _).range B (simpleRoot G))]
    (hβ : ∀ M N : HadicWeightRep (weightForm : Λ →+ _).range B (simpleRoot G),
      IsRMatrixBraiding (β_ M N).hom) :
    ∃ Θ, RestrictedUq.IsQuasiRMatrix G.cartan ℂ⟦X⟧ formalParameter Θ ∧
      ∀ M N : HadicWeightRep (weightForm : Λ →+ _).range B (simpleRoot G),
        LusztigRep.IsLusztigBraidingInvAt D Θ (toLusztig M) (toLusztig N) (β_ M N).inv.hom := by
  obtain ⟨_, hC⟩ :=
    D.exists_isRMatrixBraiding_of_isDomain two_ne_zero_formal formalParameter_pow_ne_one
  obtain ⟨Θ, hΘ, h⟩ := hC.isLusztigBraiding two_ne_zero_formal formalParameter_pow_ne_one
  refine ⟨Θ, hΘ, fun M N => ?_⟩
  have h1 := braiding_toFormal hD hβ hC M N
  let e := β_ ((toFormal G B).obj M) ((toFormal G B).obj N)
  have h2 : e.inv.hom.1 = (β_ M N).inv.hom := LinearMap.ext fun t => by
    have e1 : e.hom.hom.1 ((β_ M N).inv.hom t) = t := (LinearMap.congr_fun h1 _).trans
      (congrArg (fun k => k.hom t) (β_ M N).inv_hom_id)
    have e2 : e.inv.hom.1 (e.hom.hom.1 ((β_ M N).inv.hom t)) = (β_ M N).inv.hom t :=
      congrArg (fun k => k.hom.1 ((β_ M N).inv.hom t)) e.hom_inv_id
    exact (congrArg e.inv.hom.1 e1.symm).trans e2
  rw [← h2]
  exact h ((toFormal G B).obj M) ((toFormal G B).obj N)

omit [DecidableEq I] in
/-- **The form of given ribbon data.**  For `q ^ (1 / d) = exp (ħ / d)` the form of the data extends
to the linear forms on the Lie algebra of the torus, and `q ^ B (x, y) = exp (ħ B (x, y))`. -/
theorem exists_isRootForm_bicharacter (hq : D.qRoot = formalRoot D.denom) :
    ∃ B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ)), IsRootForm G B ∧
      ∀ x y, D.bicharacter x y = hadicPow (pairing B (weightForm x) (weightForm y)) := by
  obtain ⟨B, hB, h⟩ := exists_isRootForm D.denom_ne_zero D.form D.form_symm D.form_root
  refine ⟨B, hB, fun x y => ?_⟩
  have hd : (D.denom : ℂ) ≠ 0 := Int.cast_ne_zero.mpr D.denom_ne_zero
  have h1 : pairing B (weightForm x) (weightForm y) = D.form x y * (D.denom : ℂ)⁻¹ := by
    have h2 : B (weightForm y) (weightForm x) = B (weightForm x) (weightForm y) :=
      hB.isSymm.eq _ _
    rw [pairing, h2, add_self_div_two, ← h x y]
    field_simp
  rw [h1, hadicPow_int_mul, RibbonDatum.bicharacter, hq]
  rfl

end Checks.QuantumGroupReps

end

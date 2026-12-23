/-
Moves of tree claspers of degree at least two keep the linking numbers of links in the model space.
-/
import Canon.Lemmas.Clasper.ClaspLinking
import Canon.Lemmas.Clasper.TreeSurgery.TreeMove
import Canon.Lemmas.Clasper.VassilievBridge
import Canon.Lemmas.Knot.SingularLinkMap

/-!
# `C_k`-moves and linking numbers

For links without arcs in the model space `ℝ × ℂ` the Gauss linking integral of two different
components has order at most one, so it vanishes on the terms `J_k` with `k ≥ 2` of the
Vassiliev–Goussarov filtration.  A `C_k`-move changes a link within `J_k`.  So `C_k`-equivalent
links have the same linking integrals for `k ≥ 2`.

## Main results

* `Clasper.isVassilievOfOrderLE_one_modelLinking`: the linking integral has order at most one.
* `Clasper.Link.IsCMove.modelLinking_eq`: a `C_k`-move with `k ≥ 2` keeps it.
* `Clasper.Link.CEquivalent.modelLinking_eq`: so does `C_k`-equivalence with `k ≥ 2`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The linking integral of two different components is a Vassiliev invariant of order at most
one of links in the model space. -/
theorem isVassilievOfOrderLE_one_modelLinking {c : ℕ} {i j : Fin c} (hij : i ≠ j) :
    Knot.Link.IsVassilievOfOrderLE 1
      fun L : Knot.Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) c => modelLinking (L i) (L j) :=
  (Knot.Link.isVassilievOfOrderLE_one_linkingIntegral hij).comp_map modelToEuclidean
    modelToEuclidean.contDiff.contMDiff modelToEuclidean.injective fun x => by
      rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
      exact modelToEuclidean.injective

namespace Link

variable {c k : ℕ} {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}
  {P : Fin 0 × Bool → ℝ × ℂ} {γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) P c}

/-- A `C_k`-move with `k ≥ 2` keeps the linking integral of two different components. -/
theorem IsCMove.modelLinking_eq (h : γ.IsCMove o k γ') (hk : 2 ≤ k) {i j : Fin c} (hij : i ≠ j) :
    modelLinking (γ.toFun i) (γ.toFun j) = modelLinking (γ'.toFun i) (γ'.toFun j) := by
  let φ : Quot (Equivalent (I := 𝓘(ℝ, ℝ × ℂ)) (M := ℝ × ℂ) (P := P) (c := c)) → ℝ :=
    Quot.lift (fun η => modelLinking (η.toFun i) (η.toFun j)) fun _ _ he => he.modelLinking_eq hij
  have hle : vassilievFiltration o γ k ≤ (FreeAbelianGroup.lift φ).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨F, A, B, R, hF, -, hR, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum]
    simp only [map_zsmul, FreeAbelianGroup.lift_apply_of, φ]
    exact sum_sign_smul_eq_zero_of_isVassilievOfOrderLE (Nat.lt_of_succ_le hk) hF.2.1
      (fun u => (hF.2.2 u).1) (fun u => (hF.2.2 u).2.2.2.1)
      (fun u l hl => (hF.2.2 u).2.2.2.2 l hl) (hF.2.2 0).2.1.2.2 hR (isVassilievOfOrderLE_one_modelLinking hij)
  have h1 : FreeAbelianGroup.lift φ _ = 0 := hle h.sub_mem
  rwa [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
    sub_eq_zero] at h1

/-- `C_k`-equivalence with `k ≥ 2` keeps the linking integral of two different components. -/
theorem CEquivalent.modelLinking_eq (h : CEquivalent o k γ γ') (hk : 2 ≤ k) {i j : Fin c}
    (hij : i ≠ j) :
    modelLinking (γ.toFun i) (γ.toFun j) = modelLinking (γ'.toFun i) (γ'.toFun j) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with hxy | hxy
    · exact hxy.modelLinking_eq hk hij
    · exact hxy.modelLinking_eq hij
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

end Link

end Clasper

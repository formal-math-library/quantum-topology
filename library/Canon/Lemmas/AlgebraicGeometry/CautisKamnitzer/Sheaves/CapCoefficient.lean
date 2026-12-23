/-
The section of the divisor of a cap in the longer chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapDivisor
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.PlaneBases

/-!
# The section of the divisor of a cap in the longer chains

In the longer chains `z` maps the step `i + 1` to the step `i`.  In homogeneous bases of the two
steps its coefficient cuts out the chains with `z L (i + 2) ⊆ L i`, has the weight of the product of
the two bundles shifted by that of `z`, and the section of `E' ⊗ E^∨` it gives does not depend on
the bases up to multiples of the coefficient by what is set to zero.

## Main definitions and results

* `CautisKamnitzer.capCoefficient`, `CautisKamnitzer.capGen`
* `CautisKamnitzer.IsCrossingBasis.isCapDivisor_capCoefficient`
* `CautisKamnitzer.IsCrossingBasis.exists_capCoefficient_smul_sub`
-/

noncomputable section

open AlgebraicGeometry GradedRingDiagram Matrix

namespace CautisKamnitzer

open Chain

variable {N n : ℕ} (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The coefficient of `z` from the step `i + 1` to the step `i`. -/
def capCoefficient (U : ChartSet (n + 2)) (c' e : Fin 2 × Fin N → chartOverlap hn U) :
    chartOverlap hn U :=
  c' ⬝ᵥ shift _ N e

/-- The product of the vector of the step `i` and the form of the step `i + 1`. -/
def capGen (U : ChartSet (n + 2)) (e' c : Fin 2 × Fin N → chartOverlap hn U) :
    (Fin 2 × Fin N) × Fin 2 × Fin N → chartOverlap hn U :=
  fun p => e' p.1 * c p.2

/-- Restriction commutes with the coefficient. -/
theorem chartRes_capCoefficient {U V : ChartSet (n + 2)} (h : U ≤ V)
    (c' e : Fin 2 × Fin N → chartOverlap hn U) :
    chartRes hn h (capCoefficient hn U c' e) =
      capCoefficient hn V (chartRes hn h ∘ c') (chartRes hn h ∘ e) :=
  ((chartRes hn h).toRingHom.map_dotProduct c' _).trans
    (congrArg ((chartRes hn h ∘ c') ⬝ᵥ ·) (shift_comp (chartRes hn h).toRingHom e))

namespace IsCrossingBasis

variable {hn d w i} {U : ChartSet (n + 2)} {c e c' e' : Fin 2 × Fin N → chartOverlap hn U}
  {η η' : ℤ} (h : IsCrossingBasis hn d w i (U, U) c e c' e' η η')
include h

/-- **`E' ⊗ E^∨` is trivialised by `e' ⊗ c`.** -/
theorem isTrivialisedBy_stepTwistData :
    (stepTwistData hn d w i).IsTrivialisedBy U (capGen hn U e' c) (capGen hn U c' e) (η' + -η) :=
  h.isTrivialisedBy_line.tensor h.isTrivialisedBy_dual

/-- The weight of the coefficient. -/
theorem capCoefficient_mem_piece :
    capCoefficient hn U c' e ∈ (chartDiagram hn d w).piece U (η - d - η') := by
  unfold capCoefficient dotProduct
  refine sum_mem fun p _ => ?_
  by_cases hp : (p.2 : ℕ) + 1 < N
  · rw [shift_apply_of_lt _ _ _ hp]
    rw [show η - d - η' = (-η' - -torusWeight d w p) +
        (η - torusWeight d w (p.1, (⟨p.2 + 1, hp⟩ : Fin N))) by
      simp only [torusWeight]; push_cast; ring]
    exact mul_mem_piece (X := chartDiagram hn d w) (h.form' p) (h.vec _)
  · rw [shift_apply_of_le _ _ _ (Nat.le_of_not_lt hp), mul_zero]
    exact zero_mem _

omit h in
/-- `z` keeps every member but the empty one inside the previous one. -/
theorem shift_mem_member {A : Type} [CommRing A] (L : Chain A N (n + 2)) {k : ℕ} (hk : k < n + 2)
    {x : Fin 2 × Fin N → A} (hx : x ∈ L.member (k + 1)) : shift A N x ∈ L.member k :=
  L.map_shift_member hk ⟨x, hx, rfl⟩

omit h in
/-- The chains with `z L (a + 2) ⊆ L a` in bases of the two steps. -/
theorem map_shift_member_le_iff_dot {A : Type} [CommRing A] {L : Chain A N (n + 2)} {a : ℕ}
    (ha : a ≤ n) {c e c' e' : Fin 2 × Fin N → A} (hb : IsStepBasis L (a + 1) c e)
    (hb' : IsStepBasis L a c' e') :
    (L.member (a + 2)).map (shift A N) ≤ L.member a ↔ c' ⬝ᵥ shift A N e = 0 := by
  refine ⟨fun hle => hb'.2.2.1 _ (hle ⟨e, hb.1, rfl⟩), fun h0 => ?_⟩
  rw [Submodule.map_le_iff_le_comap]
  intro x hx
  have hx' := hb.2.2.2 x hx
  have hz : shift A N e ∈ L.member a :=
    (hb'.mem_iff (shift_mem_member L (k := a + 1) (by omega) hb.1)).2 h0
  show shift A N x ∈ L.member a
  rw [← sub_add_cancel x ((c ⬝ᵥ x) • e), map_add, map_smul]
  exact add_mem (shift_mem_member L (k := a) (by omega) hx') (Submodule.smul_mem _ _ hz)

/-- **The coefficient cuts out the chains with `z L (i + 2) ⊆ L i`.** -/
theorem isCapDivisor_capCoefficient :
    IsCapDivisor (chartChain hn U) i (capCoefficient hn U c' e) := fun A _ _ θ => by
  refine (map_shift_member_le_iff_dot (Nat.le_of_lt_succ i.2) (h.basis.map θ.toRingHom)
    (h.basis'.map θ.toRingHom)).trans ?_
  refine Eq.congr_left ?_
  exact ((θ.toRingHom.map_dotProduct c' _).trans
    (congrArg ((θ ∘ c') ⬝ᵥ ·) (shift_comp θ.toRingHom e))).symm

/-- The coefficient is regular. -/
theorem isSMulRegular_capCoefficient :
    IsSMulRegular (chartOverlap hn U) (capCoefficient hn U c' e) := by
  obtain ⟨v, hv⟩ := U.2
  exact isSMulRegular_iff_right_eq_zero_of_smul.2 fun q hq =>
    capDivisor_eq_zero hn (isUniversalFor_chartChain hn U)
      (Finset.mem_image_of_mem (wordFrame hn) hv) (a := i) (by omega)
      h.isCapDivisor_capCoefficient hq

/-- Other bases change the coefficient by the two changes of basis. -/
theorem capCoefficient_eq_mul {c₁ e₁ c₁' e₁' : Fin 2 × Fin N → chartOverlap hn U}
    {η₁ η₁' : ℤ} (h₁ : IsCrossingBasis hn d w i (U, U) c₁ e₁ c₁' e₁' η₁ η₁') :
    capCoefficient hn U c' e = capCoefficient hn U c₁' e₁ * ((c' ⬝ᵥ e₁') * (e ⬝ᵥ c₁)) := by
  let R := chartOverlap hn U
  let x := e - (c₁ ⬝ᵥ e) • e₁
  let y := shift R N e₁ - (c₁' ⬝ᵥ shift R N e₁) • e₁'
  have hi : (i : ℕ) + 1 < n + 2 := by omega
  have hx : c' ⬝ᵥ shift R N x = 0 := h.basis'.2.2.1 _
    (shift_mem_member _ (by omega) (h₁.basis.2.2.2 e h.basis.1))
  have hy : c' ⬝ᵥ y = 0 := h.basis'.2.2.1 _
    (h₁.basis'.2.2.2 _ (shift_mem_member _ hi h₁.basis.1))
  simp only [x, map_sub, map_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hx
  simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hy
  simp only [capCoefficient]
  rw [sub_eq_zero.1 hx, sub_eq_zero.1 hy, dotProduct_comm c₁ e]
  ring

/-- **The section does not depend on the bases** up to the coefficient times what is set to
zero. -/
theorem exists_capCoefficient_smul_sub {c₁ e₁ c₁' e₁' : Fin 2 × Fin N → chartOverlap hn U}
    {η₁ η₁' : ℤ} (h₁ : IsCrossingBasis hn d w i (U, U) c₁ e₁ c₁' e₁' η₁ η₁') :
    ∃ x ∈ (stepTwistData hn d w i).den U,
      capCoefficient hn U c₁' e₁ • capGen hn U e₁' c₁ -
          capCoefficient hn U c' e • capGen hn U e' c =
        capCoefficient hn U c₁' e₁ •
          (show (Fin 2 × Fin N) × Fin 2 × Fin N → chartOverlap hn U from x) := by
  refine ⟨_, h.isTrivialisedBy_stepTwistData.sub_mem _
    h₁.isTrivialisedBy_stepTwistData.mem_num, ?_⟩
  have hdot : capGen hn U c' e ⬝ᵥ capGen hn U e₁' c₁ = (c' ⬝ᵥ e₁') * (e ⬝ᵥ c₁) := by
    exact dotProduct_prod_mul _ _ _ _
  show _ = capCoefficient hn U c₁' e₁ • (capGen hn U e₁' c₁ -
    (capGen hn U c' e ⬝ᵥ capGen hn U e₁' c₁) • capGen hn U e' c)
  rw [smul_sub, hdot, smul_smul, ← h.capCoefficient_eq_mul h₁]

end IsCrossingBasis

end CautisKamnitzer

end

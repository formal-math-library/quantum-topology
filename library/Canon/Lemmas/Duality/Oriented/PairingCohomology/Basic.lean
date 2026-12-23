/-
The cup pairing on cocycles.
-/
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Canon.Lemmas.Duality.PairingCohomology

/-!
# The cup pairing on cocycles

* `AlgebraicTopology.Oriented.cocycleCupPairing`: the cup pairing as a bilinear map on cocycles and
  cocycles with compact support.
-/

open Set Submodule

noncomputable section

namespace AlgebraicTopology

namespace Oriented

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- The cup pairing, on a Hausdorff oriented manifold, as a bilinear map on the cocycles of
degree `j` and the cocycles with compact support of the complementary degree `q`. -/
def cocycleCupPairing (hO : IsOrientation O) {j q : ℕ} (hjq : j + q = n) :
    singularCocyclesB ℚ M ℚ j →ₗ[ℚ] compactSupportCocycles (univ : Set M) q →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ
    (fun ψ φ => cupPairing O univ (ψ : singularCochain M ℚ j) (φ : singularCochain M ℚ q))
    (fun ψ ψ' φ => cupPairing_add_left hO isOpen_univ hjq
      (by rw [cocyclesOn_univ]; exact ψ.2) (by rw [cocyclesOn_univ]; exact ψ'.2) φ.2)
    (fun c ψ φ => cupPairing_smul_left hO isOpen_univ hjq c
      (by rw [cocyclesOn_univ]; exact ψ.2) φ.2)
    (fun ψ φ φ' => cupPairing_add_right hO isOpen_univ hjq
      (by rw [cocyclesOn_univ]; exact ψ.2) φ.2 φ'.2)
    (fun c ψ φ => cupPairing_smul_right hO isOpen_univ hjq c
      (by rw [cocyclesOn_univ]; exact ψ.2) φ.2)

end Oriented

end AlgebraicTopology

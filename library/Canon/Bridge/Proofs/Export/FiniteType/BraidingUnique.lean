import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.QuantumGroup.RMatrixBraiding

/-!
# A braiding given by the universal R-matrix is unique

The values on vectors killed by every `E i` and the commutation with the quantum group determine
such a map, as these vectors generate the first factor.

## Main results

* `Export.RMatrixUnique.eq_of_isRMatrixBraiding`
-/

noncomputable section

open scoped TensorProduct

namespace Export.RMatrixUnique

open QuantumGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : CartanDatum ι} {k : Type*} [Field k]
  {s : kˣ} {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]

/-- Two braidings of a pair of modules given by the universal R-matrix are equal. -/
theorem eq_of_isRMatrixBraiding {c c' : V ⊗[k] W →ₗ[k] W ⊗[k] V}
    (hc : IsRMatrixBraiding C s c) (hc' : IsRMatrixBraiding C s c') : c = c' := by
  let L := RootDatum.rootLattice C
  let q : kˣ := s ^ C.index
  let P : Uq k q L → Module.End k (V ⊗[k] W) :=
    Hopf.tensorRep (IsRMatrixBraiding.action k q L V) (IsRMatrixBraiding.action k q L W)
  have hPtmul : ∀ (a a₁ b₁ : Uq k q L) (v : V) (w : W),
      Coalgebra.comul (R := k) a = a₁ ⊗ₜ[k] b₁ → P a (v ⊗ₜ[k] w) = (a₁ • v) ⊗ₜ[k] (b₁ • w) := by
    intro a a₁ b₁ v w h
    simp [P, Hopf.tensorRep, h, IsRMatrixBraiding.action, Module.endTensorEndAlgHom_apply]
  have hPadd : ∀ (a a₁ b₁ a₂ b₂ : Uq k q L) (v : V) (w : W),
      Coalgebra.comul (R := k) a = a₁ ⊗ₜ[k] b₁ + a₂ ⊗ₜ[k] b₂ →
        P a (v ⊗ₜ[k] w) = (a₁ • v) ⊗ₜ[k] (b₁ • w) + (a₂ • v) ⊗ₜ[k] (b₂ • w) := by
    intro a a₁ b₁ a₂ b₂ v w h
    simp [P, Hopf.tensorRep, h, IsRMatrixBraiding.action, Module.endTensorEndAlgHom_apply]
  have hcomm : ∀ a z, c z = c' z → c (P a z) = c' (P a z) := fun a z h => by
    have h1 := LinearMap.congr_fun (hc.2.2.2.2.1 a) z
    have h2 := LinearMap.congr_fun (hc'.2.2.2.2.1 a) z
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2, h]
  let Q : V → Prop := fun v => ∀ w, c (v ⊗ₜ[k] w) = c' (v ⊗ₜ[k] w)
  have hQ : ∀ (a : Uq k q L) (v : V), Q v → Q (a • v) := by
    intro a
    induction a using Uq.induction_on with
    | algebraMap r =>
      intro v hv w
      rw [algebraMap_smul, ← TensorProduct.smul_tmul', map_smul, map_smul, hv w]
    | K γ =>
      intro v hv w
      have h := hcomm (Uq.K k q L γ) (v ⊗ₜ[k] (Uq.K k q L (-γ) • w)) (hv _)
      rw [hPtmul _ _ _ _ _ ((Uq.comul_apply _).trans (Uq.comul_K γ)), ← mul_smul,
        Uq.K_mul_K_neg, one_smul] at h
      exact h
    | E i =>
      intro v hv w
      have h := hcomm (Uq.E k q L i) (v ⊗ₜ[k] (Uq.K k q L (-L.root i) • w)) (hv _)
      rw [hPadd _ _ _ _ _ _ _ ((Uq.comul_apply _).trans (Uq.comul_E i)), map_add, map_add,
        ← mul_smul (Uq.K k q L _), Uq.K_mul_K_neg, one_smul, one_smul, hv] at h
      exact add_right_cancel h
    | F i =>
      intro v hv w
      have h := hcomm (Uq.F k q L i) (v ⊗ₜ[k] w) (hv w)
      have hK : Q (Uq.K k q L (-L.root i) • v) := fun u => by
        have h := hcomm (Uq.K k q L (-L.root i))
          (v ⊗ₜ[k] (Uq.K k q L (L.root i) • u)) (hv _)
        rwa [hPtmul _ _ _ _ _ ((Uq.comul_apply _).trans (Uq.comul_K _)), ← mul_smul,
          Uq.K_neg_mul_K, one_smul] at h
      rw [hPadd _ _ _ _ _ _ _ ((Uq.comul_apply _).trans (Uq.comul_F i)), map_add, map_add,
        one_smul, hK] at h
      exact add_right_cancel h
    | add a d ha hd =>
      intro v hv w
      rw [add_smul, TensorProduct.add_tmul, map_add, map_add, ha v hv w, hd v hv w]
    | mul a d ha hd => intro v hv; rw [mul_smul]; exact ha _ (hd v hv)
  refine TensorProduct.ext' fun v w => ?_
  have hv : v ∈ Submodule.span (Uq k q L)
      {v : V | (∃ x : ι → ℤ, v ∈ weightSpace q L V (C.weight x)) ∧
        ∀ i, Uq.E k q L i • v = 0} := hc.2.2.1 ▸ Submodule.mem_top
  refine (?_ : Q v) w
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨x, hv⟩, hEv⟩ := hv
    intro w
    have hw : w ∈ ⨆ y : ι → ℤ, weightSpace q L W (C.weight y) := hc.2.2.2.1 ▸ Submodule.mem_top
    induction hw using Submodule.iSup_induction' with
    | mem y w hw => rw [hc.2.2.2.2.2.1 x y v w hv hEv hw, hc'.2.2.2.2.2.1 x y v w hv hEv hw]
    | zero => simp
    | add w w' _ _ h h' => simp [TensorProduct.tmul_add, h, h']
  | zero => intro w; simp
  | add x y _ _ hx hy => intro w; simp [TensorProduct.add_tmul, hx w, hy w]
  | smul a x _ hx => exact hQ a x hx

end Export.RMatrixUnique

end

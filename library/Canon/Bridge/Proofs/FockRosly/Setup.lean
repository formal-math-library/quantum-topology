import Canon.Bridge.Proofs.FockRosly.BraidingValue
import Canon.Bridge.Proofs.FockRosly.Datum
import Canon.Bridge.Proofs.FockRosly.FirstOrder
import Canon.Lemmas.LinearAlgebraicGroup.SplitDatum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Existence

/-!
# The braided setting of the Fock–Rosly quantisation

A connected reductive group with a maximal torus, a nondegenerate invariant symmetric form, a
base and Chevalley generators gives the data of the quantum group of half the form: a root datum
matched with the group, the braiding of the universal R-matrix on the weight representations with
weights in the character lattice, and the standard r-matrix of the form, to which that braiding
reduces to first order on every classical limit.

## Main results

* `Bridge.FockRosly.exists_first_order_rValue`: the braiding to first order on classical limits.
* `Bridge.FockRosly.exists_braided_setup`: these data.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory LinearAlgebraicGroup Lie.SplitReductive
open scoped TensorProduct Matrix.Norms.L2Operator Topology

namespace Bridge.FockRosly

open QuantumGroup (HadicWeightRep IsCartanForm)
open QuantumGroup.HadicWeightRep (pairing)
open Canon.SerreAlgebra (genE genF)
open Canon.FormalQuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {ι : Type} [Fintype ι] [DecidableEq ι]
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)} {e f : ι → lieAlgebra G}

/-- An integer bilinear form kept by a reflection has the coroot as twice the ratio of its
values. -/
theorem two_mul_apply_of_reflection {A : Type*} [AddCommGroup A] (B : A →ₗ[ℤ] A →ₗ[ℤ] ℂ) (x r : A)
    (c : ℤ) (h : B (x - c • r) (-r) = B x r) : 2 * B x r = (c : ℂ) * B r r := by
  simp only [map_neg, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
    zsmul_eq_mul] at h
  linear_combination -h

omit [Fintype ι] in
/-- A root datum matched with the group gives the values of half the form on the roots. -/
theorem two_mul_form_of_match {D : Canon.CartanDatum ι}
    {R : Canon.RootDatum D (characterLattice G T)}
    {B₀ : characterLattice G T →ₗ[ℤ] characterLattice G T →ₗ[ℤ] ℂ}
    {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
    (h : Bridge.FormalRep.IsGroupMatch G T κ R B₀ (characterLattice G T).subtype Ψ)
    (hroot : ∀ i, (R.root i : Module.Dual ℂ (lieSubalgebra G T)) = α i)
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))}
    (hBκ : ∀ l m, B l m = (lieSubalgebra G T).dualForm κ l m / 2)
    (hsymm : ∀ l m, B l m = B m l) (i : ι) (μ : characterLattice G T) :
    2 * B (α i) μ.1 = B (α i) (α i) * (R.coroot i μ : ℂ) := by
  have hneg : R.reflection i (R.root i) = -R.root i := by
    rw [Canon.RootDatum.reflection_apply, R.coroot_root, D.a_self]
    abel
  have hr : B₀ (μ - R.coroot i μ • R.root i) (-R.root i) = B₀ μ (R.root i) := by
    rw [← R.reflection_apply, ← hneg]
    exact h.form_reflection i μ (R.root i)
  have key := two_mul_apply_of_reflection B₀ μ (R.root i) (R.coroot i μ) hr
  have e₁ : B₀ μ (R.root i) = (lieSubalgebra G T).dualForm κ μ.1 (α i) :=
    (h.form μ (R.root i)).trans (by rw [← hroot i]; rfl)
  have e₂ : B₀ (R.root i) (R.root i) = (lieSubalgebra G T).dualForm κ (α i) (α i) :=
    (h.form (R.root i) (R.root i)).trans (by rw [← hroot i]; rfl)
  rw [hsymm (α i) μ.1, hBκ, hBκ]
  linear_combination (1 / 2 : ℂ) * key - e₁ + (1 / 2 : ℂ) * (R.coroot i μ : ℂ) * e₂

/-- A braiding of the R-matrix on highest vectors is the exchange after `1 + ħ r` modulo `ħ²` on
classical limits, for the standard r-matrix `r` of the form. -/
theorem exists_first_order_rValue (hG : IsReductive G)
    (S : IsDatum (lieSubalgebra G T) κ (definingHom G))
    (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f) {D : Canon.CartanDatum ι}
    {R : Canon.RootDatum D (characterLattice G T)}
    {B₀ : characterLattice G T →ₗ[ℤ] characterLattice G T →ₗ[ℤ] ℂ}
    {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
    (h : Bridge.FormalRep.IsGroupMatch G T κ R B₀ (characterLattice G T).subtype Ψ)
    (hgen : ∀ i, Ψ (genE ℂ (Matrix.of D.a) i) = e i ∧ Ψ (genF ℂ (Matrix.of D.a) i) = f i)
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))}
    [Fact (∀ i, α i ∈ characterLattice G T)] [IsCartanForm B α]
    (hBκ : ∀ l m, B l m = (lieSubalgebra G T).dualForm κ l m / 2)
    [BraidedCategory (HadicWeightRep (characterLattice G T) B α)]
    (hbr : ∀ M N : HadicWeightRep (characterLattice G T) B α,
      QuantumGroup.HadicWeightRep.IsRMatrixBraiding (β_ M N).hom)
    {r : lieAlgebra G ⊗[ℂ] lieAlgebra G} (hr : (lieSubalgebra G T).IsStandardRMatrix κ α r)
    (had : ∀ i, ∀ y ∈ rootVectors (lieSubalgebra G T) (-α i),
      TensorProduct.map (LieAlgebra.ad ℂ (lieAlgebra G) y) LinearMap.id r +
          TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ (lieAlgebra G) y) r =
        y ⊗ₜ[ℂ] ((2 : ℂ)⁻¹ • (S.dualVec (α i) : lieAlgebra G)) -
          ((2 : ℂ)⁻¹ • (S.dualVec (α i) : lieAlgebra G)) ⊗ₜ[ℂ] y) :
    ∀ (W W' :
        HadicWeightRep (characterLattice G T) B α)
      {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
      {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}
      {π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}
      {π' : W'.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V'}
      (σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) (σ' : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V'),
      W.IsClassicalLimit G T e f ρ π → W'.IsClassicalLimit G T e f ρ' π' →
      IsDifferential G ρ σ → IsDifferential G ρ' σ' → ∀ (v : W.M) (w : W'.M),
        ∃ z : W'.M ⊗[ℂ⟦X⟧] W.M,
          (β_ W W').hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) =
              (w ⊗ₜ[ℂ⟦X⟧] v + (PowerSeries.X : ℂ⟦X⟧) • z : W'.M ⊗[ℂ⟦X⟧] W.M) ∧
            ∀ (φ : Module.Dual ℂ⟦X⟧ W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M)
              (φ₀ : Module.Dual ℂ V) (ψ₀ : Module.Dual ℂ V'),
              (∀ u, φ₀ (π u) = constantCoeff (φ u)) → (∀ u, ψ₀ (π' u) = constantCoeff (ψ u)) →
                constantCoeff
                    (TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ ⊗ₜ[ℂ⟦X⟧] φ) z) =
                  rValue σ σ' φ₀ ψ₀ (π v) (π' w) r := by
  intro W W' V V' _ _ _ _ ρ ρ' π π' σ σ' hπ hπ' hd hd' v w
  obtain ⟨-, σ₁, hd₁, hH, hE, hF⟩ := exists_limitAction hG.1 hπ
  obtain ⟨-, σ₂, hd₂, hH', -, hF'⟩ := exists_limitAction hG.1 hπ'
  obtain rfl : σ = σ₁ := LieHom.ext fun A => congrFun (hd.eq_of_isClosed_zariski hG.1 hd₁) A
  obtain rfl : σ' = σ₂ := LieHom.ext fun A => congrFun (hd'.eq_of_isClosed_zariski hG.1 hd₂) A
  refine exists_braiding_first_order hF hH hF' hH'
    (hvec := fun i => (2 : ℂ)⁻¹ • S.dualVec (α i)) (fun i l => ?_) (fun i => ?_)
    (fun l m v hv hv0 w hw φ ψ => rValue_highest h hgen S hBκ hr hH hE hF hH' hv hv0 hw φ ψ)
    (β_ W W').hom (fun l m v hv hv0 w hw => (hbr W W').1 l m v w hv hv0 hw) v w
  · rw [pairing, hBκ, hBκ, S.dualForm_comm (α i) l, add_self_div_two, S.dualForm_eq, map_smul,
      smul_eq_mul]
    ring
  · exact had i (f i) (mem_rootVectors.2 fun x => by
      rw [((hef.2.1 i).2.2 x).2, LinearMap.neg_apply, neg_smul])

/-- **The braided setting.** -/
theorem exists_braided_setup (hG : IsReductive G) (hT : IsMaximalTorus G T) (hκ : κ.Nondegenerate)
    (hsymm : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (hα : (lieSubalgebra G T).IsRootBase α)
    (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f) :
    ∃ (_ : IsCartanForm ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α)
      (_ : Fact (∀ i, α i ∈ characterLattice G T))
      (D : Canon.CartanDatum ι) (R : Canon.RootDatum D (characterLattice G T))
      (B₀ : characterLattice G T →ₗ[ℤ] characterLattice G T →ₗ[ℤ] ℂ)
      (Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G),
      Bridge.FormalRep.IsGroupMatch G T κ R B₀ (characterLattice G T).subtype Ψ ∧
      (∀ i, (R.root i : Module.Dual ℂ (lieSubalgebra G T)) = α i) ∧
      (∀ i, Ψ (genE ℂ (Matrix.of D.a) i) = e i ∧ Ψ (genF ℂ (Matrix.of D.a) i) = f i) ∧
      (∀ i (μ : characterLattice G T),
        2 * (lieSubalgebra G T).dualForm ((2 : ℂ) • κ) (α i) μ.1 =
          (lieSubalgebra G T).dualForm ((2 : ℂ) • κ) (α i) (α i) * (R.coroot i μ : ℂ)) ∧
      ∃ _ : BraidedCategory
        (HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α),
      (∀ M N :
          HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α,
        QuantumGroup.HadicWeightRep.IsRMatrixBraiding (β_ M N).hom) ∧
      ∃ r, (lieSubalgebra G T).IsStandardRMatrix κ α r ∧
        ∀ (W W' :
            HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α)
          {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
          {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}
          {π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}
          {π' : W'.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V'}
          (σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) (σ' : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V'),
          W.IsClassicalLimit G T e f ρ π → W'.IsClassicalLimit G T e f ρ' π' →
          IsDifferential G ρ σ → IsDifferential G ρ' σ' → ∀ (v : W.M) (w : W'.M),
            ∃ z : W'.M ⊗[ℂ⟦X⟧] W.M,
              (β_ W W').hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) =
                  (w ⊗ₜ[ℂ⟦X⟧] v + (PowerSeries.X : ℂ⟦X⟧) • z : W'.M ⊗[ℂ⟦X⟧] W.M) ∧
                ∀ (φ : Module.Dual ℂ⟦X⟧ W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M)
                  (φ₀ : Module.Dual ℂ V) (ψ₀ : Module.Dual ℂ V'),
                  (∀ u, φ₀ (π u) = constantCoeff (φ u)) → (∀ u, ψ₀ (π' u) = constantCoeff (ψ u)) →
                    constantCoeff
                        (TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ ⊗ₜ[ℂ⟦X⟧] φ) z) =
                      rValue σ σ' φ₀ ψ₀ (π v) (π' w) r := by
  have S := hT.isDatum hG hκ hsymm hinv
  obtain ⟨hB, hfact, D, R, B₀, Ψ, h, hroot, hgen, hA⟩ := exists_setup hG hT hκ hsymm hinv hα hef
  have hBκ := dualForm_two_smul (S := S)
  have hD := h.reductive.finiteType
  have hBμ := two_mul_form_of_match h hroot hBκ fun l m => hB.isSymm.eq l m
  have hR := isUniversalR_universalRMatrix hD (scaling_mul_cartan hA)
    hD.exists_isLongestWord.choose_spec
  have hbr := isRMatrixBraiding (Λ := characterLattice G T) hA hD hR
  obtain ⟨r, hr, had⟩ := exists_standardRMatrix S hα
  let hbc := braidedCategory (Λ := characterLattice G T) hA hD hR
  exact ⟨hB, hfact, D, R, B₀, Ψ, h, hroot, hgen, hBμ, hbc, hbr, r, hr,
    exists_first_order_rValue hG S hef h hgen hBκ hbr hr had⟩

end Bridge.FockRosly

end

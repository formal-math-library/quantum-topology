import Canon.Bridge.Proofs.FockRosly.Limits
import Canon.Bridge.Proofs.FockRosly.StandardRMatrix
import Canon.Lemmas.FockRosly.QuantizationCore
import Canon.Lemmas.LinearAlgebraicGroup.ExteriorWeights

/-!
# The classical limits as data of the quantization

The classical limits of the weight representations of a connected reductive group form the data
from which the reduction of the graph algebra is built. Their differentials on duals are minus
the transposes, the Casimir tensor of the form commutes with the group, and the entries of the
group and the inverse determinant are matrix coefficients.

## Main results

* `Bridge.FockRosly.exists_classicalData`: the data.
* `Bridge.FockRosly.dual_differential`: the differential of the limit of a dual.
* `Bridge.FockRosly.pairDeriv_casimirTensor`: the invariance of the Casimir tensor.
* `Bridge.FockRosly.exists_coefficient`: coefficients of rational representations.
* `Bridge.FockRosly.exists_quantization_of_braiding`: the quantization, given the braiding to
  first order.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory LinearAlgebraicGroup TensorProduct
open scoped Matrix.Norms.L2Operator Topology

namespace Bridge.FockRosly

open QuantumGroup (HadicWeightRep IsCartanForm)
open QuantumGroup.HadicWeightRep (dual)
open Canon.SerreAlgebra (genE genF)
open FockRoslyModel (ClassicalData genOp endDeriv pairDeriv IsCoefficient)
open Combinatorics (CiliatedGraph)

attribute [local instance 100] LieRing.ofAssociativeRing

section Casimir

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The operator on a tensor product of a tensor of two elements. -/
def pairAction (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ W) :
    L ⊗[ℂ] L →ₗ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
  TensorProduct.homTensorHomMap (RingHom.id ℂ) V W V W ∘ₗ
    TensorProduct.map (σ : L →ₗ[ℂ] Module.End ℂ V) (τ : L →ₗ[ℂ] Module.End ℂ W)

/-- The value on elementary tensors. -/
theorem pairAction_tmul (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (x y : L) (v : V)
    (w : W) : pairAction σ τ (x ⊗ₜ y) (v ⊗ₜ w) = σ x v ⊗ₜ τ y w := by
  simp [pairAction]

/-- The commutator with the action is the adjoint action on the tensor. -/
theorem tensorHom_mul_pairAction (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (A : L)
    (t : L ⊗[ℂ] L) :
    tensorHom σ τ A ∘ₗ pairAction σ τ t - pairAction σ τ t ∘ₗ tensorHom σ τ A =
      pairAction σ τ (TensorProduct.map (LieAlgebra.ad ℂ L A) LinearMap.id t +
        TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ L A) t) := by
  induction t with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, LinearMap.comp_add, LinearMap.add_comp] at hs ht ⊢
    rw [add_sub_add_comm, hs, ht]
    abel
  | tmul x y =>
    refine TensorProduct.ext' fun v w => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, TensorProduct.map_tmul, map_add,
      LinearMap.add_apply, pairAction_tmul, tensorHom_tmul, LinearMap.id_apply,
      LieAlgebra.ad_apply, LieHom.map_lie, LieRing.of_associative_ring_bracket,
      Module.End.mul_apply, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

/-- The Casimir tensor of an invariant form is invariant. -/
theorem map_ad_casimirTensor [Module.Finite ℂ L] {κ : LinearMap.BilinForm ℂ L}
    (hs : ∀ x y, κ x y = κ y x) (hb : Function.Bijective κ) (hinv : κ.lieInvariant L) (A : L) :
    TensorProduct.map (LieAlgebra.ad ℂ L A) LinearMap.id (LieAlgebra.casimirTensor κ) +
      TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ L A) (LieAlgebra.casimirTensor κ) = 0 := by
  refine contract_injective κ hs hb ?_
  rw [map_add, map_zero, contract_map κ (LieAlgebra.ad ℂ L A) (-LieAlgebra.ad ℂ L A) LinearMap.id
      (fun x a => by rw [LinearMap.neg_apply, map_neg, LinearMap.neg_apply, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, hinv A x a, neg_neg]),
    contract_map κ LinearMap.id LinearMap.id _ (fun _ _ => rfl), contract_casimirTensor κ hs hb]
  simp

end Casimir

section Representations

variable {n : Type} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

/-- The inverse of the determinant, as a representation. -/
def detInv : Representation ℂ G ℂ where
  toFun g := ((g : GL n ℂ) : Matrix n n ℂ).det⁻¹ • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g g' := LinearMap.ext fun c => by
    simp [Matrix.det_mul]
    ring

variable {G}

/-- The inverse of the determinant is rational. -/
theorem isRational_detInv : IsRational G (detInv G) := fun c φ => by
  have hdet : (fun g : GL n ℂ => (g : Matrix n n ℂ).det⁻¹) ∈ regularFunctions n ℂ :=
    Algebra.subset_adjoin (Or.inr rfl)
  exact ⟨φ c • fun g : GL n ℂ => (g : Matrix n n ℂ).det⁻¹, Subalgebra.smul_mem _ hdet _,
    fun g => (φ.map_smul _ c).trans (mul_comm _ _)⟩

/-- The defining representation is rational. -/
theorem isRational_definingRep : IsRational G (definingRep G) := fun v φ => by
  refine ⟨∑ i, ∑ j, (v j * φ (Pi.single i 1)) • fun g : GL n ℂ => (g : Matrix n n ℂ) i j,
    sum_mem fun i _ => sum_mem fun j _ =>
      Subalgebra.smul_mem _ (entry_mem_regularFunctions ℂ i j) _, fun g => ?_⟩
  conv_lhs => rw [pi_eq_sum_univ' (definingRep G g v)]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [definingRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end Representations

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {ι : Type} [DecidableEq ι] [Fintype ι]
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))}
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)} [IsCartanForm B α]
  [Fact (∀ i, α i ∈ characterLattice G T)]
  [BraidedCategory (HadicWeightRep (characterLattice G T) B α)]
  {D₀ : Canon.CartanDatum ι} {R₀ : Canon.RootDatum D₀ (characterLattice G T)}
  {B₀ : characterLattice G T →ₗ[ℤ] characterLattice G T →ₗ[ℤ] ℂ}
  {Ψ : D₀.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  (h : Bridge.FormalRep.IsGroupMatch G T κ R₀ B₀ (characterLattice G T).subtype Ψ)
  {e f : ι → lieAlgebra G}
  (hgen : ∀ i, Ψ (genE ℂ (Matrix.of D₀.a) i) = e i ∧ Ψ (genF ℂ (Matrix.of D₀.a) i) = f i)
  (hroot : ∀ i, (R₀.root i : Module.Dual ℂ (lieSubalgebra G T)) = α i)
  (hB : ∀ i (μ : characterLattice G T),
    2 * B (α i) μ.1 = B (α i) (α i) * (R₀.coroot i μ : ℂ))
  (hG : IsReductive G) (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
  (hT : IsMaximalTorus G T)

omit [BraidedCategory (HadicWeightRep (characterLattice G T) B α)] [Fintype ι] [DecidableEq ι] in
include hG in
/-- A subspace stable under the group is stable under the differential. -/
theorem differential_mem {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {σ : lieAlgebra G → Module.End ℂ V} (hd : IsDifferential G ρ σ) {U : Submodule ℂ V}
    (hU : ∀ g, ∀ u ∈ U, ρ g u ∈ U) (A : lieAlgebra G) {v : V} (hv : v ∈ U) : σ A v ∈ U := by
  by_contra hne
  obtain ⟨φ, hφ, hφU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  obtain ⟨γ, hγ⟩ := exists_oneParameter_of_isClosed_zariski hG.1 A
  refine hφ ((hd A γ hγ v φ).unique ?_)
  have h0 : (fun t : ℝ => φ (ρ (γ t) v)) = fun _ => 0 := funext fun t => by
    rw [← Submodule.mem_bot ℂ, ← hφU]
    exact Submodule.mem_map_of_mem (hU (γ t) v hv)
  rw [h0]
  exact hasDerivAt_const _ _

include h hgen hroot hB hG hconn hT in
/-- **The classical limits give the data of the reduction**, when the braiding is trivial modulo
`ħ`. -/
theorem exists_classicalData
    (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f)
    (hflat : ∀ (W W' : HadicWeightRep (characterLattice G T) B α) (v : W.M) (w : W'.M),
      ∃ z : W'.M ⊗[ℂ⟦X⟧] W.M, (β_ W W').hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) =
        (w ⊗ₜ[ℂ⟦X⟧] v + (PowerSeries.X : ℂ⟦X⟧) • z : W'.M ⊗[ℂ⟦X⟧] W.M)) :
    ∃ D : ClassicalData (characterLattice G T) B α G,
      ∀ W : HadicWeightRep (characterLattice G T) B α,
        W.IsClassicalLimit G T e f (D.R W) (D.π W) := by
  choose V acg mod ρ π hfin hπ using fun W =>
    exists_isClassicalLimit h hroot hB hgen hG hconn hT hef W
  refine ⟨
    { V := V
      acg := acg
      mod := mod
      R := ρ
      π := π
      π_surjective := fun W => (hπ W).2.1
      π_eq_zero := fun W v => ⟨(hπ W).2.2.1 v, ?_⟩
      rational := fun W => (hπ W).2.2.2.1
      hom_equivariant := fun {W W'} g x v v' hv =>
        classicalLimit_hom_equivariant h hgen hG hconn (hπ W) (hπ W') g x v v' hv
      tensor_equivariant := fun W W' x v v' w w' hv hw =>
        classicalLimit_tensor_equivariant h hgen hG hconn (hπ W) (hπ W') (hπ (W ⊗ W'))
          x v v' w w' hv hw
      unit_equivariant := fun x v =>
        classicalLimit_unit_equivariant h hgen hG hconn (hπ _) x v
      braiding_flat := hflat
      invariant := fun W U hU g u hu =>
        classicalLimit_invariant h hgen hG hconn (hπ W) U (fun x v => hU (.inl x) v)
          (fun i v => hU (.inr (.inl i)) v) (fun i v => hU (.inr (.inr i)) v) g hu
      exists_projection := fun W U hU => ?_
      exists_sum := fun W W' => exists_sum h hgen hG (hπ W) (hπ W') hroot hB hT },
    hπ⟩
  · rintro ⟨w, rfl⟩
    rw [map_smulₛₗ, constantCoeff_X, zero_smul]
  · obtain ⟨-, σ, hσ, hH, hE, hF⟩ := exists_limitAction hG.1 (hπ W)
    exact exists_projection h hgen hG hconn (hπ W) hroot hB U
      (fun x v hv => by rw [hH]; exact differential_mem hG hσ hU _ hv)
      (fun i v hv => by rw [hE]; exact differential_mem hG hσ hU _ hv)
      (fun i v hv => by rw [hF]; exact differential_mem hG hσ hU _ hv)

variable {D : ClassicalData (characterLattice G T) B α G}
  (hlim : ∀ W : HadicWeightRep (characterLattice G T) B α,
    W.IsClassicalLimit G T e f (D.R W) (D.π W))
  {σ : ∀ W, lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ (D.V W)}
  (hσ : ∀ W, IsDifferential G (D.R W) (σ W) ∧
    (∀ (x : lieSubalgebra G T) (w : W.M), D.π W (W.H x w) = σ W (x : lieAlgebra G) (D.π W w)) ∧
    (∀ i (w : W.M), D.π W (W.E i w) = σ W (e i) (D.π W w)) ∧
    ∀ i (w : W.M), D.π W (W.F i w) = σ W (f i) (D.π W w))

include h hgen hσ hlim in
/-- **The differential of the limit of a dual is minus the transpose.** -/
theorem dual_differential (W : HadicWeightRep (characterLattice G T) B α) (x : lieAlgebra G)
    (φ φ' : (dual W).M) (hφ : D.π (dual W) φ' = σ (dual W) x (D.π (dual W) φ)) (v v' : W.M)
    (hv : D.π W v' = σ W x (D.π W v)) :
    constantCoeff ((show Module.Dual ℂ⟦X⟧ W.M from φ') v) =
      -constantCoeff ((show Module.Dual ℂ⟦X⟧ W.M from φ) v') := by
  let F : (dual W).M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] Module.Dual ℂ (D.V W) :=
    { toFun := fun ψ => D.formRed W ψ
      map_add' := fun ψ ψ' => LinearMap.ext fun u => by
        obtain ⟨w, rfl⟩ := D.π_surjective W u
        exact (D.formRed_π W (ψ + ψ') w).trans ((map_add constantCoeff _ _).trans
          (congrArg₂ (· + ·) (D.formRed_π W ψ w).symm (D.formRed_π W ψ' w).symm))
      map_smul' := fun c ψ => LinearMap.ext fun u => by
        obtain ⟨w, rfl⟩ := D.π_surjective W u
        exact (D.formRed_π W (c • ψ) w).trans ((map_mul constantCoeff c _).trans
          (congrArg (constantCoeff c * ·) (D.formRed_π W ψ w).symm)) }
  obtain ⟨P, hP⟩ := exists_descend (D.π_surjective (dual W)) (hlim (dual W)).2.2.1 F
  have hP' : ∀ (ψ : (dual W).M) (w : W.M),
      P (D.π (dual W) ψ) (D.π W w) = constantCoeff ((show Module.Dual ℂ⟦X⟧ W.M from ψ) w) :=
    fun ψ w => by
      rw [hP]
      exact D.formRed_π W _ w
  obtain ⟨-, hH', hE', hF'⟩ := hσ (dual W)
  obtain ⟨-, hH, hE, hF⟩ := hσ W
  have hK : ∀ μ (w : W.M), D.π W (W.K μ w) = D.π W w := fun μ w => map_K μ w
  have hext : ∀ {a b : D.V (dual W) →ₗ[ℂ] Module.Dual ℂ (D.V W)},
      (∀ ψ w, a (D.π (dual W) ψ) (D.π W w) = b (D.π (dual W) ψ) (D.π W w)) → a = b := fun hab =>
    LinearMap.ext fun y => LinearMap.ext fun z => by
      obtain ⟨ψ, rfl⟩ := D.π_surjective (dual W) y
      obtain ⟨w, rfl⟩ := D.π_surjective W z
      exact hab ψ w
  have hcase : ∀ (A : lieAlgebra G) (T' : Module.End ℂ⟦X⟧ (dual W).M) (U : Module.End ℂ⟦X⟧ W.M),
      (∀ ψ, D.π (dual W) (T' ψ) = σ (dual W) A (D.π (dual W) ψ)) →
      (∀ w, D.π W (U w) = σ W A (D.π W w)) →
      (∀ (ψ : (dual W).M) (w : W.M), (show Module.Dual ℂ⟦X⟧ W.M from T' ψ) w =
        -(show Module.Dual ℂ⟦X⟧ W.M from ψ) (U w)) →
      P ∘ₗ σ (dual W) A = dualHom (σ W) A ∘ₗ P := fun A T' U hT' hU hTU => hext fun ψ w => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, dualHom_apply, ← hT', ← hU, hP', hP', hTU,
      map_neg]
  have key := intertwines_of_generators h hgen (σ (dual W)) (dualHom (σ W)) P
    (fun y => hcase _ ((dual W).H y) (W.H y) (fun ψ => hH' y ψ) (fun w => hH y w) fun _ _ => rfl)
    (fun i => hcase _ ((dual W).E i) (W.E i * W.K (-α i)) (fun ψ => hE' i ψ)
      (fun w => (hE i _).trans (congrArg (σ W (e i)) (hK _ w))) fun _ _ => rfl)
    (fun i => hcase _ ((dual W).F i) (W.K (α i) * W.F i) (fun ψ => hF' i ψ)
      (fun w => (hK _ _).trans (hF i w)) fun _ _ => rfl) x
  have := LinearMap.congr_fun (LinearMap.congr_fun key (D.π (dual W) φ)) (D.π W v)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, dualHom_apply, ← hφ, ← hv, hP', hP'] at this
  exact this

include h hG hconn hlim hσ in
/-- **The Casimir tensor pairs the two ends alike.** -/
theorem pairDeriv_casimirTensor (g : G) (W W' : HadicWeightRep (characterLattice G T) B α)
    (φ : (dual W).M) (v : W.M) (ψ : (dual W').M) (w : W'.M) :
    pairDeriv D (fun W => (σ W : lieAlgebra G →ₗ[ℂ] Module.End ℂ (D.V W))) true true g g φ v ψ w
        (LieAlgebra.casimirTensor κ) =
      pairDeriv D (fun W => (σ W : lieAlgebra G →ₗ[ℂ] Module.End ℂ (D.V W))) false false g g
        φ v ψ w (LieAlgebra.casimirTensor κ) := by
  have := finite_of_surjective (hlim W).2.1
  have := finite_of_surjective (hlim W').2.1
  let q : Module.Dual ℂ (D.V W ⊗[ℂ] D.V W') := TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
    (D.formRed W φ) (D.formRed W' ψ))
  have hT : ∀ t : lieAlgebra G ⊗[ℂ] lieAlgebra G,
      pairDeriv D (fun W => (σ W : lieAlgebra G →ₗ[ℂ] Module.End ℂ (D.V W))) true true g g φ v ψ w
          t =
        q (pairAction (σ W) (σ W') t ((D.R W).tprod (D.R W') g (D.π W v ⊗ₜ D.π W' w))) := by
    intro t
    rw [Representation.tprod_apply, TensorProduct.map_tmul]
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul x y => simp [pairDeriv, endDeriv, pairAction_tmul, q]
  have hF : ∀ t : lieAlgebra G ⊗[ℂ] lieAlgebra G,
      pairDeriv D (fun W => (σ W : lieAlgebra G →ₗ[ℂ] Module.End ℂ (D.V W))) false false g g φ v ψ
          w t =
        q ((D.R W).tprod (D.R W') g (pairAction (σ W) (σ W') t (D.π W v ⊗ₜ D.π W' w))) := by
    intro t
    rw [Representation.tprod_apply]
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul x y => simp [pairDeriv, endDeriv, pairAction_tmul, q]
  rw [hT, hF]
  refine congrArg q (map_representation_of_differential hG hconn
    (isRational_tprod G (hlim W).2.2.2.1 (hlim W').2.2.2.1)
    (isRational_tprod G (hlim W).2.2.2.1 (hlim W').2.2.2.1)
    (σ := tensorHom (σ W) (σ W')) (σ' := tensorHom (σ W) (σ W'))
    (isDifferential_tprod G (hσ W).1 (hσ W').1) (isDifferential_tprod G (hσ W).1 (hσ W').1)
    _ (fun A => ?_) g _)
  refine (sub_eq_zero.1 ?_).symm
  rw [tensorHom_mul_pairAction, map_ad_casimirTensor (fun x y => h.symm.eq x y) h.bijective
    h.invariant, map_zero]

include h hgen hroot hB hG hconn hT hlim hσ in
/-- **The matrix coefficients of a rational representation are coefficients of a weight
representation**, with the derivatives of its differential. -/
theorem exists_coefficient {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsRational G ρ) {τ : lieAlgebra G → Module.End ℂ V}
    (hτ : IsDifferential G ρ τ) (v₀ : V) (ψ : Module.Dual ℂ V) :
    ∃ (W : HadicWeightRep (characterLattice G T) B α) (φ : (dual W).M) (v : W.M),
      (∀ g : G, constantCoeff ((show Module.Dual ℂ⟦X⟧ W.M from φ) (D.lift g W v)) =
          ψ (ρ g v₀)) ∧
        ∀ (b : Bool) (g : G) (x : lieAlgebra G),
          endDeriv D (fun W => (σ W : lieAlgebra G →ₗ[ℂ] Module.End ℂ (D.V W))) b g
              (show Module.Dual ℂ⟦X⟧ W.M from φ) v x =
            if b then -ψ (τ x (ρ g v₀)) else ψ (ρ g (τ x v₀)) := by
  obtain ⟨W, π, hπ⟩ := exists_isClassicalLimit_of_isRational h hroot hB hgen hG hconn hT
    (hlim (𝟙_ _)).1.2.2.2.1 ρ hρ
  obtain ⟨v, rfl⟩ := hπ.2.1 v₀
  let b := Module.Free.chooseBasis ℂ⟦X⟧ W.M
  let φ : Module.Dual ℂ⟦X⟧ W.M := b.constr ℂ⟦X⟧ fun k => C (ψ (π (b k)))
  have hφ : ∀ u, constantCoeff (φ u) = ψ (π u) := fun u => by
    refine Eq.trans ?_ (congrArg (fun z => ψ (π z)) (b.sum_repr u))
    simp only [φ, Module.Basis.constr_apply_fintype, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [map_smulₛₗ]
  obtain ⟨c, hc⟩ := exists_descend (D.π_surjective W) (hlim W).2.2.1 π
  have hcg : ∀ g z, c (D.R W g z) = ρ g (c z) := fun g z => by
    obtain ⟨u, rfl⟩ := D.π_surjective W z
    rw [← D.π_lift g W u, hc, hc]
    exact (classicalLimit_hom_equivariant h hgen hG hconn (hlim W) hπ (𝟙 W) g u _
      (D.π_lift g W u).symm).symm
  have hcx : ∀ x z, c (σ W x z) = τ x (c z) :=
    IsDifferential.apply_comp_eq hG.1 (hσ W).1 hτ c hcg
  have hred : ∀ z, D.formRed W φ z = ψ (c z) := fun z => by
    obtain ⟨u, rfl⟩ := D.π_surjective W z
    rw [D.formRed_π, hφ, hc]
  refine ⟨W, φ, v, fun g => ?_, fun b g x => ?_⟩
  · rw [hφ, ← hc, D.π_lift, hcg, hc]
  · cases b
    · simp [endDeriv, hred, hcg, hcx, hc]
    · simp [endDeriv, hred, hcg, hcx, hc]

include h hgen hroot hB hG hconn hT hlim hσ in
/-- The entries of the group are coefficients, with the fields of the two ends as derivatives. -/
theorem exists_entry (i j : n) :
    ∃ (W : HadicWeightRep (characterLattice G T) B α) (φ : (dual W).M) (v : W.M),
      (∀ g : G, constantCoeff ((show Module.Dual ℂ⟦X⟧ W.M from φ) (D.lift g W v)) =
          ((g : GL n ℂ) : Matrix n n ℂ) i j) ∧
        ∀ (b : Bool) (g : G),
          endDeriv D (fun W => (σ W : lieAlgebra G →ₗ[ℂ] Module.End ℂ (D.V W))) b g
              (show Module.Dual ℂ⟦X⟧ W.M from φ) v =
            CiliatedGraph.endField G b ((g : GL n ℂ) : Matrix n n ℂ) i j := by
  obtain ⟨W, φ, v, hv, hd⟩ := exists_coefficient h hgen hroot hB hG hconn hT hlim hσ
    (definingRep G) isRational_definingRep isDifferential_definingRep (Pi.single j 1)
    (LinearMap.proj i)
  refine ⟨W, φ, v, fun g => (hv g).trans (by simp [definingRep]), fun b g =>
    LinearMap.ext fun x => (hd b g x).trans ?_⟩
  cases b <;>
    simp [CiliatedGraph.endField, definingRep, Matrix.mul_apply, Matrix.mulVec, dotProduct]

include h hgen hroot hB hG hconn hT hlim hσ in
/-- The inverse of the determinant is a coefficient. -/
theorem exists_det : IsCoefficient D fun g : G => ((g : GL n ℂ) : Matrix n n ℂ).det⁻¹ := by
  obtain ⟨τ, hτ⟩ := (isRational_detInv (G := G)).exists_lieHom_isDifferential hG.1
  obtain ⟨W, φ, v, hv, -⟩ := exists_coefficient h hgen hroot hB hG hconn hT hlim hσ
    (detInv G) isRational_detInv hτ (1 : ℂ) LinearMap.id
  exact ⟨W, φ, v, fun g => (hv g).trans (by simp [detInv])⟩

include h hgen hroot hB hG hconn hT in
/-- **The completed graph algebra quantises the Fock–Rosly bracket**, given the braiding to first
order. -/
theorem exists_quantization_of_braiding {V H : Type} [Finite V] [Finite H]
    {Γ : CiliatedGraph V H} {S : Set H} (hS : Γ.IsOrientation S)
    (hα : (lieSubalgebra G T).IsRootBase α)
    (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f)
    {r : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    (hybe : LieAlgebra.IsClassicalYangBaxter ℂ r ∧
      ∀ x : lieAlgebra G, ⁅x, r + TensorProduct.comm ℂ _ _ r⁆ = 0)
    (hr : r + TensorProduct.comm ℂ _ _ r = LieAlgebra.casimirTensor κ)
    (hflat : ∀ (W W' : HadicWeightRep (characterLattice G T) B α) (v : W.M) (w : W'.M),
      ∃ z : W'.M ⊗[ℂ⟦X⟧] W.M, (β_ W W').hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) =
        (w ⊗ₜ[ℂ⟦X⟧] v + (PowerSeries.X : ℂ⟦X⟧) • z : W'.M ⊗[ℂ⟦X⟧] W.M))
    (hbr : ∀ (W W' : HadicWeightRep (characterLattice G T) B α) {V V' : Type} [AddCommGroup V]
      [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (ρ : Representation ℂ G V)
      (ρ' : Representation ℂ G V') (π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V)
      (π' : W'.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V') (_ : W.IsClassicalLimit G T e f ρ π)
      (_ : W'.IsClassicalLimit G T e f ρ' π') (τ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V)
      (τ' : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V') (_ : IsDifferential G ρ τ)
      (_ : IsDifferential G ρ' τ') (v : W.M) (w : W'.M),
      ∃ z : W'.M ⊗[ℂ⟦X⟧] W.M, (β_ W W').hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) =
          (w ⊗ₜ[ℂ⟦X⟧] v + (PowerSeries.X : ℂ⟦X⟧) • z : W'.M ⊗[ℂ⟦X⟧] W.M) ∧
        ∀ (φ : Module.Dual ℂ⟦X⟧ W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) (φ₀ : Module.Dual ℂ V)
          (ψ₀ : Module.Dual ℂ V'), (∀ u, φ₀ (π u) = constantCoeff (φ u)) →
          (∀ u, ψ₀ (π' u) = constantCoeff (ψ u)) →
          constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ ⊗ₜ[ℂ⟦X⟧] φ) z) =
            TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
              (φ₀ ∘ₗ (τ : lieAlgebra G →ₗ[ℂ] Module.End ℂ V).flip (π v))
              (ψ₀ ∘ₗ (τ' : lieAlgebra G →ₗ[ℂ] Module.End ℂ V').flip (π' w))) r) :
    ∃ P : PoissonAlgebra ℂ (powerRegularFunctions G S), Γ.IsFockRoslyBracket G S r P ∧
      ∃ Q : PoissonAlgebra.Quantization P (Hadic.completion ℂ (CiliatedGraph.RelationAlgebra
          (Λ := characterLattice G T) (B := B) (α := α) Γ S)),
        ∀ W : HadicWeightRep (characterLattice G T) B α,
          ∃ (W₀ : Type) (_ : AddCommGroup W₀) (_ : Module ℂ W₀) (R : Representation ℂ G W₀)
            (π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W₀),
            W.IsClassicalLimit G T e f R π ∧
              ∀ (edge : S) (φ : Module.Dual ℂ⟦X⟧ W.M) (φ₀ : Module.Dual ℂ W₀) (v : W.M),
                (∀ w, φ₀ (π w) = constantCoeff (φ w)) → ∀ g : S → G,
                  (Q.reduction (Γ.completedEntry S edge W φ v)).1 g =
                    φ₀ (R (g edge) (π v)) := by
  have hex := exists_classicalData h hgen hroot hB hG hconn hT hef hflat
  refine hex.elim fun D hlim => ?_
  choose hfin σ hσ using fun W => exists_limitAction hG.1 (hlim W)
  have hD : D.IsFirstOrder (fun W => (σ W : lieAlgebra G →ₗ[ℂ] Module.End ℂ (D.V W))) r :=
    { dual_diff := fun W x φ φ' hφ v v' hv =>
        dual_differential h hgen hlim hσ W x φ φ' hφ v v' hv
      braiding := fun W W' v w => by
        obtain ⟨z, hz, hz'⟩ := hbr W W' (D.R W) (D.R W') (D.π W) (D.π W') (hlim W) (hlim W')
          (σ W) (σ W') (hσ W).1 (hσ W').1 v w
        exact ⟨z, hz, fun φ ψ => hz' φ ψ _ _ (D.formRed_π W φ) (D.formRed_π W' ψ)⟩ }
  have hq := FockRoslyModel.exists_quantization D hS hD
    (fun g W W' φ v ψ w => by
      rw [hr]
      exact pairDeriv_casimirTensor h hG hconn hlim hσ g W W' φ v ψ w) hybe
    (exists_entry h hgen hroot hB hG hconn hT hlim hσ)
    (exists_det h hgen hroot hB hG hconn hT hlim hσ)
  refine hq.imp fun P hP => ⟨hP.1, hP.2.imp fun Q hQ W =>
    ⟨D.V W, D.acg W, D.mod W, D.R W, D.π W, hlim W, fun edge φ φ₀ v hφ g => ?_⟩⟩
  exact (hQ W edge φ v g).trans ((hφ _).symm.trans (congrArg φ₀ (D.π_lift _ W v)))

end Bridge.FockRosly

end

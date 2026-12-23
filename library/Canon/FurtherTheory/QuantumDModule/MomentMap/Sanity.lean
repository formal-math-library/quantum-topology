/-
Tests for quantum moment maps.
-/
import Canon.AlgebraicTopology.FactorizationHomology.QuantumReduction
import Canon.FurtherTheory.QuantumDModule.MomentMap
import Canon.Lemmas.FurtherTheory.EllipticDouble.AdjointMap
import Canon.Lemmas.FurtherTheory.QuantumDModule.HopfActions
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNRibbon
import Canon.Lemmas.StatementNotions.JosephLetzter.LocallyFinite
import Canon.QuantumGroup.QuantumDModule.EllipticDouble.Coefficients.Sanity

/-!
# Tests for quantum moment maps

* The equation at a group-like element, at a primitive one and at a coinvariant.
* For `H` itself with the coproduct and the adjoint action the quantum moment maps are the algebra
  maps that make the action on `A` inner.
* For the group algebra of a normal subgroup: the inclusion into `k[G]`, and which identities are
  quantum moment maps for the trivial action.
* The algebra of quantum differential operators of a factorizable ribbon Hopf algebra has one.
* The same notion as a structure: `HopfAlgebra.QuantumMomentMap`.
-/

namespace FurtherTheory.IsQuantumMomentMap

universe u v w

open TensorProduct Coalgebra FurtherTheory.HopfActions Hopf Hopf.RibbonCompletion

section Values

variable {k H H' A : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring H'] [Algebra k H']
  [Ring A] [Algebra k A] {δ : Bialgebra.ComoduleAlgebra k H H'}
  {ad : Bialgebra.ModuleAlgebra k H H'} {act : Bialgebra.ModuleAlgebra k H A} {μ : H' →ₐ[k] A}

/-- Value. On an element of degree `g` the equation reads `μ(x) a = (g ▷ a) μ(x)`. -/
theorem mul_of_coact_eq_tmul (h : IsQuantumMomentMap δ ad act μ) {g : H} {x : H'}
    (hx : δ.coact x = g ⊗ₜ[k] x) (a : A) : μ x * a = act.act g a * μ x := by
  rw [h.mul_eq, hx]
  rfl

/-- Value (the classical moment map). On a primitive element the equation reads
`[μ(x), a] = y ▷ a`. -/
theorem commutator_of_coact_eq (h : IsQuantumMomentMap δ ad act μ) {y : H} {x : H'}
    (hx : δ.coact x = y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x) (a : A) : μ x * a - a * μ x = act.act y a := by
  rw [h.mul_eq, hx]
  simp

/-- Property. The coinvariants of `H'` go to the centre of `A`. -/
theorem commute_of_coact_eq (h : IsQuantumMomentMap δ ad act μ) {x : H'}
    (hx : δ.coact x = 1 ⊗ₜ[k] x) (a : A) : Commute (μ x) a := by
  rw [Commute, SemiconjBy, mul_of_coact_eq_tmul h hx, map_one, Module.End.one_apply]

/-- Link. A quantum moment map is the same as a `HopfAlgebra.QuantumMomentMap`. -/
theorem iff_exists_quantumMomentMap (δ' : LeftComodule k H H')
    (hδ : ∀ x, δ'.coact x = δ.coact x) : IsQuantumMomentMap δ ad act μ ↔
      ∃ f : HopfAlgebra.QuantumMomentMap δ' ad.act.toLinearMap act.act.toLinearMap,
        f.toAlgHom = μ := by
  have e : ∀ (f : H' →ₐ[k] A) (a : A) (t : H ⊗[k] H'), TensorProduct.lift
      ((LinearMap.mul k A).compl₁₂ (act.act.toLinearMap.flip a) f.toLinearMap) t =
        LinearMap.mul' k A (TensorProduct.map (act.act.toLinearMap.flip a) f.toLinearMap t) :=
    fun f a t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul h x => rfl
      | add s t hs ht => simp only [map_add, hs, ht]
  constructor
  · exact fun h => ⟨⟨μ, h.map_act, fun x a => by rw [hδ, e]; exact h.mul_eq x a⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f.map_smul, fun x a => by rw [f.mul_eq, hδ, e]⟩

end Values

section Regular

variable {k H A : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Ring A] [Algebra k A]
  {act : Bialgebra.ModuleAlgebra k H A} {μ : H →ₐ[k] A}

/-- Link (Lu's definition). For `H` itself, with the coproduct and the adjoint action, an algebra
map is a quantum moment map exactly when it makes the action inner, `h ▷ a = μ(h₁) a μ(S h₂)`. -/
theorem iff_inner : IsQuantumMomentMap (regularComodule k H) (adjointModule k H) act μ ↔
    ∀ h a, act.act h a = ∑ i ∈ (ℛ k h).index,
      μ ((ℛ k h).left i) * a * μ (HopfAlgebra.antipode k ((ℛ k h).right i)) := by
  have e₁ : ∀ h a, ((convUnit μ).val * QuantumGroup.QuiverFrobenius.constHom a *
      (convUnit μ)⁻¹.val).ofConv h = ∑ i ∈ (ℛ k h).index, μ ((ℛ k h).left i) * a *
        μ (HopfAlgebra.antipode k ((ℛ k h).right i)) := fun h a => by
    rw [(ℛ k h).convMul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_constHom_apply]; rfl
  have e₂ : ∀ x a, LinearMap.mul' k A (TensorProduct.map (act.act.toLinearMap.flip a) μ.toLinearMap
      ((regularComodule k H).coact x)) =
        (QuantumGroup.QuiverFrobenius.actionHom act a * (convUnit μ).val).ofConv x := fun _ _ => rfl
  constructor
  · intro h x a
    rw [← e₁, ← QuantumGroup.QuiverFrobenius.actionHom_apply]
    refine LinearMap.congr_fun (congrArg WithConv.ofConv ?_) x
    rw [Units.eq_mul_inv_iff_mul_eq]
    refine WithConv.ext (LinearMap.ext fun y => ?_)
    rw [← e₂, ← h.mul_eq, mul_constHom_apply]
    rfl
  · refine fun h => ⟨fun x y => ?_, fun x a => ?_⟩
    · rw [h]
      refine (congrArg μ (Hopf.adjoint_eq_sum x y)).trans ((map_sum μ _ _).trans ?_)
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul]
    · have e : QuantumGroup.QuiverFrobenius.actionHom act a = (convUnit μ).val *
          QuantumGroup.QuiverFrobenius.constHom a * (convUnit μ)⁻¹.val :=
        WithConv.ext (LinearMap.ext fun y => (h y a).trans (e₁ y a).symm)
      rw [e₂, e, Units.inv_mul_cancel_right, mul_constHom_apply]
      rfl

/-- Example. The identity of a Hopf algebra is a quantum moment map for its adjoint action. -/
theorem id_adjoint :
    IsQuantumMomentMap (regularComodule k H) (adjointModule k H) (adjointModule k H)
      (AlgHom.id k H) :=
  iff_inner.2 fun h x => Hopf.adjoint_eq_sum h x

/-- Value. The counit of `H` is a quantum moment map exactly when the action on `A` is trivial. -/
theorem counit_iff : IsQuantumMomentMap (regularComodule k H) (adjointModule k H) act
    ((Algebra.ofId k A).comp (Bialgebra.counitAlgHom k H)) ↔
      ∀ h a, act.act h a = counit (R := k) h • a := by
  refine iff_inner.trans (forall₂_congr fun h a => ?_)
  have e : ∑ i ∈ (ℛ k h).index,
      ((Algebra.ofId k A).comp (Bialgebra.counitAlgHom k H)) ((ℛ k h).left i) * a *
        ((Algebra.ofId k A).comp (Bialgebra.counitAlgHom k H))
          (HopfAlgebra.antipode k ((ℛ k h).right i)) = counit (R := k) h • a := by
    conv_rhs => rw [← sum_counit_smul (ℛ k h), map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Algebra.ofId_apply, HopfAlgebra.counit_antipode, Algebra.algebraMap_eq_smul_one,
      smul_smul, mul_comm]
  rw [e]

end Regular

section Group

variable (k : Type*) [CommRing k] {G : Type*} [Group G] (N : Subgroup G) [N.Normal] {A : Type*}
  [Ring A] [Algebra k A]

/-- Value. The quantum moment maps on the group algebra of a normal subgroup, with `n ↦ n ⊗ n` and
conjugation, element by element. -/
theorem normal_iff (act : Bialgebra.ModuleAlgebra k (MonoidAlgebra k G) A)
    (μ : MonoidAlgebra k N →ₐ[k] A) :
    IsQuantumMomentMap (diagonal k N) (onGroup k MulAut.conjNormal) act μ ↔
      (∀ (g : G) (n : N), μ (MonoidAlgebra.single (MulAut.conjNormal g n) 1) =
        act.act (MonoidAlgebra.single g 1) (μ (MonoidAlgebra.single n 1))) ∧
      ∀ (n : N) (a : A), μ (MonoidAlgebra.single n 1) * a =
        act.act (MonoidAlgebra.single (n : G) 1) a * μ (MonoidAlgebra.single n 1) := by
  refine ⟨fun h => ⟨fun g n => ?_, fun n a => mul_of_coact_eq_tmul h (diagonal_single k N n) a⟩,
    fun h => ⟨fun g x => ?_, fun x a => ?_⟩⟩
  · rw [← onGroup_single, h.map_act]
  · induction g using MonoidAlgebra.induction_on with
    | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
    | smul r g hg => simp only [map_smul, LinearMap.smul_apply, hg]
    | of g =>
      induction x using MonoidAlgebra.induction_on with
      | add x y hx hy => simp only [map_add, hx, hy]
      | smul r x hx => simp only [map_smul, hx]
      | of n => rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, onGroup_single, h.1]
  · induction x using MonoidAlgebra.induction_on with
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | smul r x hx => simp only [map_smul, smul_mul_assoc, hx]
    | of n => rw [MonoidAlgebra.of_apply, diagonal_single, h.2]; rfl

/-- Example. The inclusion of the group algebra of a normal subgroup is a quantum moment map for the
conjugation action. -/
theorem inclusion : IsQuantumMomentMap (diagonal k N) (onGroup k MulAut.conjNormal)
    (onGroup k MulAut.conj) (MonoidAlgebra.mapDomainAlgHom k k N.subtype) := by
  refine (normal_iff k N _ _).2 ⟨fun g n => by simp [onGroup_single], fun n a => ?_⟩
  induction a using MonoidAlgebra.induction_on with
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | smul r a ha => simp only [map_smul, smul_mul_assoc, mul_smul_comm, ha]
  | of g => simp [MonoidAlgebra.of_apply, onGroup_single, MonoidAlgebra.single_mul_single]

/-- Non-example. For the trivial action of `G` on the group algebra of a commutative normal subgroup
the identity is a quantum moment map only if the subgroup is central. -/
theorem id_trivial_iff [Nontrivial k] (hN : ∀ m n : N, m * n = n * m) :
    IsQuantumMomentMap (diagonal k N) (onGroup k MulAut.conjNormal) (ofAut 1)
      (AlgHom.id k (MonoidAlgebra k N)) ↔ N ≤ Subgroup.center G := by
  have e : ∀ (g : G) (n : N), MulAut.conjNormal g n = n ↔ g * n = n * g := fun g n => by
    rw [← Subtype.coe_inj, MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul]
  refine (normal_iff k N _ _).trans ⟨fun h n hn => Subgroup.mem_center_iff.2 fun g => ?_,
    fun h => ⟨fun g n => ?_, fun n a => ?_⟩⟩
  · have h' := h.1 g ⟨n, hn⟩
    rw [ofAut_single] at h'
    exact (e g ⟨n, hn⟩).1 (MonoidAlgebra.single_left_injective one_ne_zero h')
  · rw [ofAut_single, (e g n).2 (Subgroup.mem_center_iff.1 (h n.2) g)]
    rfl
  · rw [ofAut_single]
    induction a using MonoidAlgebra.induction_on with
    | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
    | smul r a ha => simp only [map_smul, smul_mul_assoc, mul_smul_comm, ha]
    | of m => simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, hN]

end Group

section Double

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- Example (the adjoint action on a quantum D-module). If the modules of the class separate the
elements of a ribbon Hopf algebra and Rosso's map is a bijection onto the locally finite part `U'`,
there is a quantum moment map from `U'` to the algebra `D_q(U)` that takes the matrices
`(ρ_W ⊗ id)(R₂₁ R)` to `ν_W² B_W A_W⁻¹ B_W⁻¹ A_W`. -/
theorem exists_ellipticDouble {𝓡 : RibbonCompletion k U} (hU : 𝓡.HasEnoughModules)
    {e : 𝓡.coefficientSpace ≃ₗ[k] (locallyFinitePart k U).1}
    (he : 𝓡.IsRossoMap ((locallyFinitePart k U).1.val.toLinearMap ∘ₗ e.toLinearMap)) :
    ∃ μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble,
      IsQuantumMomentMap (locallyFinitePart k U).2.1 (locallyFinitePart k U).2.2
        𝓡.EllipticDouble.2.1 μ ∧
      ∀ W hW, (μ.toLinearMap ∘ₗ e.toLinearMap).lTensor _ (𝓡.canonicalElement W hW) =
        𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW) := by
  obtain ⟨μ, hμ, hval⟩ := EllipticAction.exists_isQuantumMomentMap hU he
    (δ := (locallyFinitePart k U).2.1) (ad := (locallyFinitePart k U).2.2)
    (CoidealSubalgebra.map_coact CoidealSubalgebra.isCoidealSubalgebra_adLocallyFinite)
    fun _ _ => rfl
  exact ⟨μ, hμ, (hval μ).1 rfl⟩

/-- Example. A finite-dimensional factorizable ribbon Hopf algebra `U` has a quantum moment map from
`U` itself to `D_q(U)`, so that its action on `D_q(U)` is inner. -/
theorem exists_factorizable {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U]
    [FiniteDimensional k U] {R : U ⊗[k] U} {v : U} (hv : IsRibbonElement k R v)
    (hF : Hopf.IsFactorizable k R) : ∃ μ : U →ₐ[k] (ofRibbonElement hv).EllipticDouble,
      IsQuantumMomentMap (regularComodule k U) (adjointModule k U)
        (ofRibbonElement hv).EllipticDouble.2.1 μ := by
  let F : Module.Dual k U →ₗ[k] U := (TensorProduct.lid k U).toLinearMap ∘ₗ
    LinearMap.applyₗ (TensorProduct.comm k U U R * R) ∘ₗ LinearMap.rTensorHom (R := k) U
  have hb : Function.Bijective F := (EllipticDouble.Sanity.isFactorizable_ofRibbonElement_iff hv).1
    ((EllipticDouble.Sanity.isFactorizable_ofRibbonElement_iff_isFactorizable hv).2 hF)
  have hmem : ∀ x : U, x ∈ (locallyFinitePart k U).1 := fun x =>
    ⟨⊤, inferInstance, Submodule.mem_top, fun _ _ _ => Submodule.mem_top⟩
  let e' : U →ₐ[k] (locallyFinitePart k U).1 := (AlgHom.id k U).codRestrict _ hmem
  let e : (ofRibbonElement hv).coefficientSpace ≃ₗ[k] (locallyFinitePart k U).1 :=
    (LinearEquiv.ofTop _ (EllipticDouble.Sanity.coefficientSpace_eq_top _ fun _ => trivial)).trans
      ((LinearEquiv.ofBijective F hb).trans (LinearEquiv.ofBijective e'.toLinearMap
        ⟨fun x y h => congrArg Subtype.val h, fun y => ⟨y, rfl⟩⟩))
  obtain ⟨μ, hμ, -⟩ := exists_ellipticDouble (ofRibbonElement.hasEnoughModules hv) (e := e)
    ((EllipticDouble.Sanity.isRossoMap_ofRibbonElement_iff hv _).2 fun _ => rfl)
  refine ⟨μ.comp e', fun x y => (congrArg μ (Subtype.ext
    (HopfAlgebra.adjointAction_eq_hopfAdjoint x y).symm)).trans (hμ.map_act x (e' y)),
    fun x d => ?_⟩
  have h : (locallyFinitePart k U).2.1.coact (e' x) = e'.toLinearMap.lTensor U (comul x) := by
    apply CoidealSubalgebra.map_val_injective (locallyFinitePart k U).1
    refine (CoidealSubalgebra.map_coact
      CoidealSubalgebra.isCoidealSubalgebra_adLocallyFinite (e' x)).trans ?_
    change comul x = (locallyFinitePart k U).1.val.toLinearMap.lTensor U
      (e'.toLinearMap.lTensor U (comul x))
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    exact (congrFun (congrArg DFunLike.coe (LinearMap.lTensor_id U U)) (comul x)).symm
  refine (hμ.mul_eq (e' x) d).trans ?_
  rw [h, ← LinearMap.comp_apply (TensorProduct.map _ _), LinearMap.map_comp_lTensor]
  rfl

/-- Example. The double of a finite group has a quantum moment map to its algebra of quantum
differential operators. -/
theorem exists_groupDouble (k G : Type) [Field k] [Group G] [Fintype G] [DecidableEq G] :
    let 𝓡 := ofRibbonElement (DrinfeldDouble.isRibbonElement_drinfeldElement_rMatrix_group k G)
    ∃ μ : DrinfeldDouble k (MonoidAlgebra k G) →ₐ[k] 𝓡.EllipticDouble,
      IsQuantumMomentMap (regularComodule k _) (adjointModule k _) 𝓡.EllipticDouble.2.1 μ := by
  have : FiniteDimensional k (MonoidAlgebra k G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G k)
  exact exists_factorizable (DrinfeldDouble.isRibbonElement_drinfeldElement_rMatrix_group k G)
    (DrinfeldDouble.isFactorizable_rMatrix k _)

/-- Example (generic parameters). For `U_t(sl_N)` there is a quantum moment map from the locally
finite part, with the coproduct and the adjoint action, to the algebra `D_q(U)`. -/
theorem exists_slN {k : Type u} [Field k] {q : kˣ} (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) {m : ℕ}
    {𝓡 : RibbonCompletion k (QuantumGroup.SlN.Algebra m (q ^ (m + 1)))} [𝓡.LOperators]
    (h : QuantumGroup.SlN.IsStandard m q 𝓡) :
    ∃ μ : (locallyFinitePart k (QuantumGroup.SlN.Algebra m (q ^ (m + 1)))).1 →ₐ[k] 𝓡.EllipticDouble,
      IsQuantumMomentMap (locallyFinitePart k _).2.1 (locallyFinitePart k _).2.2
        𝓡.EllipticDouble.2.1 μ := by
  obtain ⟨e, he⟩ := StatementNotions.exists_rossoEquiv_slN h hq
  obtain ⟨μ, hμ, -⟩ := exists_ellipticDouble LOperators.hasEnoughModules
    ((EllipticDouble.Sanity.isRossoMap_iff 𝓡 _).2 he)
  exact ⟨μ, hμ⟩

end Double

end FurtherTheory.IsQuantumMomentMap

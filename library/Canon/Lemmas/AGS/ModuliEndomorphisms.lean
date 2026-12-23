import Canon.Lemmas.AGS.CharacterLoop
import Canon.Lemmas.AGS.LoopProjection

/-!
# The moduli algebra as the endomorphisms of the invariant vectors

When an algebra acts faithfully on `W` and the monodromy `M` by the double braiding, its q-traces
are central and multiply by the fusion rules, and the part of the invariant elements cut out by
their sum weighted by the dimensions is the algebra of endomorphisms of the maps `𝟙 ⟶ W`.

## Main results

* `AGS.moduliAlgebra_of_doubleBraidingAction`: these properties.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory MonObj TensorCat

universe w v u v'

namespace AGS

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]

omit [IsAlgClosed k] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- The operator of an invariant element is linear in it. -/
theorem isLinearMap_invariantOperator {A W : C} (act : A ⊗ W ⟶ W) :
    IsLinearMap k (invariantOperator act) where
  map_add x y := by simp [invariantOperator]
  map_smul c x := by simp [invariantOperator]

/-- **The moduli algebra is the algebra of endomorphisms of the invariant vectors** when the
loop algebra acts faithfully and the monodromy by the double braiding. -/
theorem moduliAlgebra_of_doubleBraidingAction {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) {A W : C}
    [MonObj A] {act : A ⊗ W ⟶ W} (hmul : μ[A] ▷ W ≫ act = (α_ A A W).hom ≫ A ◁ act ≫ act)
    (hfaith : IsFaithfulAction act) (M : Monodromy A)
    (hM : ∀ V : C, matrixOperator act (M V) = (β_ V W).hom ≫ (β_ W V).hom)
    {𝕍 : Type v'} [AddCommGroup 𝕍] [Module k 𝕍] (ψ : (𝟙_ C ⟶ W) ≃ₗ[k] 𝕍) :
    (∀ (a : TensorCat.SimpleClass C) (x : 𝟙_ C ⟶ A),
      invariantMul (quantumTrace θ M a.out) x =
        invariantMul x (quantumTrace θ M a.out)) ∧
    (∀ a b : TensorCat.SimpleClass C,
      invariantMul (quantumTrace θ M a.out) (quantumTrace θ M b.out) =
        ∑ᶠ c : TensorCat.SimpleClass C,
          (fusionCoeff k a.out b.out c.out : k) • quantumTrace θ M c.out) ∧
    (∀ a : TensorCat.SimpleClass C,
      invariantMul (quantumTrace θ M a.out) (traceProjection k θ M) =
        ribbonScalarDim k θ a.out • traceProjection k θ M) ∧
    IsCornerAlgebra k (traceProjection k θ M) (Module.End k 𝕍) := by
  classical
  obtain ⟨hnat, hΩ, hidem, hfix, n, p, q, hpq⟩ := exists_loopProjection h W
  let T : (𝟙_ C ⟶ A) →ₗ[k] (W ⟶ W) :=
    IsLinearMap.mk' _ (isLinearMap_invariantOperator act)
  have hT : Function.Bijective T := hfaith.bijective_invariantOperator
  have hTm : ∀ x y, T (invariantMul x y) = T y ≫ T x :=
    invariantOperator_invariantMul act hmul
  have hTc : ∀ a : C, T (quantumTrace θ M a) = loopAround θ a W :=
    fun a => invariantOperator_quantumTrace θ act M a (hM a)
  have hTP : T (traceProjection k θ M) = loopProjection k θ W := by
    simp only [traceProjection, finsum_eq_sum_of_fintype, map_smul, map_sum, hTc]
  have hcen : ∀ (a : C) (x : 𝟙_ C ⟶ A),
      invariantMul (quantumTrace θ M a) x = invariantMul x (quantumTrace θ M a) := by
    refine fun a x => hT.1 ?_
    rw [hTm, hTm, hTc]
    exact @Pivotal.encircle_naturality C _ _ _ a (aᘁ : C) _ (twistedPairing θ a) W W (T x)
  refine ⟨fun a x => hcen a.out x, fun a b => hT.1 ?_, fun a => hT.1 ?_, ?_⟩
  · rw [hTm, hTc, hTc, loop_comp_loop (k := k) h.1.2.1 a b W]
    simp only [finsum_eq_sum_of_fintype, map_sum, map_smul, hTc]
  · rw [hTm, map_smul, hTP, hTc, hΩ a]
  let e : (𝟙_ C ⟶ A) →ₗ[k] Module.End k 𝕍 :=
    { toFun := fun x => ψ.conj (Linear.rightComp k (𝟙_ C) (T x))
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
        ext f
        simp
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext f
        simp }
  have he : ∀ x v, e x v = ψ (ψ.symm v ≫ T x) := fun x v => rfl
  refine ⟨hT.1 (by rw [hTm, hTP, hidem]), fun x => hT.1 (by rw [hTm, hTm, hTP, hnat]),
    e, fun L => ?_, fun x y => ?_, ?_, fun x => ?_⟩
  · let L' : (𝟙_ C ⟶ W) →ₗ[k] (𝟙_ C ⟶ W) := ψ.symm.conj L
    obtain ⟨x, hx⟩ := hT.2 (∑ i, p i ≫ L' (q i))
    refine ⟨x, LinearMap.ext fun v => ?_⟩
    have hv : ∀ f : 𝟙_ C ⟶ W, f ≫ T x = L' f := fun f => by
      have hend : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, g = c • 𝟙 (𝟙_ C) := fun g =>
        (exists_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) g).imp fun _ h => h.symm
      choose c hc using fun i => hend (f ≫ p i)
      have hf : f = ∑ i, c i • q i := by
        conv_lhs => rw [← hfix f, hpq, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Category.assoc, hc i, Linear.smul_comp, Category.id_comp]
      rw [hx, Preadditive.comp_sum]
      conv_rhs => rw [hf, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Category.assoc, hc i, Linear.smul_comp, Category.id_comp, map_smul]
    rw [he, hv]
    simp [L', LinearEquiv.conj_apply]
  · refine LinearMap.ext fun v => ?_
    simp only [he, Module.End.mul_apply, hTm, LinearEquiv.symm_apply_apply, Category.assoc]
  · refine LinearMap.ext fun v => ?_
    rw [he, hTP, hfix]
    simp
  · constructor
    · intro hx
      refine hT.1 ?_
      rw [hTm, map_zero, hTP, hnat, hpq, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hq : ψ (q i ≫ T x) = 0 := by
        have h' := LinearMap.congr_fun hx (ψ (q i))
        rwa [he, LinearEquiv.symm_apply_apply, LinearMap.zero_apply] at h'
      rw [Category.assoc, (LinearEquiv.map_eq_zero_iff ψ).1 hq, Limits.comp_zero]
    · intro hx
      refine LinearMap.ext fun v => ?_
      have h' := congrArg T hx
      rw [hTm, map_zero, hTP, hnat] at h'
      rw [he, ← hfix (ψ.symm v), Category.assoc, h', Limits.comp_zero, map_zero,
        LinearMap.zero_apply]

end AGS

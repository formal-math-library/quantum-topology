/-
The loops on pulled back objects as algebra maps out of `O(G)`.
-/
import Canon.ChainFactorization.ClassicalCharacterVariety
import Canon.ChainFactorization.ClassicalFunctions
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.FunctionsLift
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.LoopCommutation
import Canon.Lemmas.QuantumGroup.IntegralHopfValues
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorHopf
import Canon.QuantumGroup.FrobeniusPullback

/-!
# The loops on pulled back objects

On pulled back objects the loop matrices are natural, multiplicative and central, so that their
coefficients come from algebra maps out of `O(G)`, one for each loop, and together from one out
of `O(G ^ (2 g))`.

* `ChainFactorization.exists_loopLift`: the map of a loop.
* `ChainFactorization.exists_framedMap_range_le_center`: the map out of `O(G ^ (2 g))`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup
open QuantumGroup.ReductiveDatum.envelopingAlgebra (weightSpace mem_weightSpace)

noncomputable section

namespace ChainFactorization

open ClassicalCharacterVariety

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The tensor product of `Rep_q(G)` is that of the Hopf structure of the quantum group. -/
theorem restrictedTensorRep_eq {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (ρ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ V)
    (σ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ W) :
    RestrictedUq.tensorRep G.isFiniteType ρ σ = Hopf.tensorRep ρ σ := by
  rw [RestrictedUq.tensorRep_eq_tensorRep_hopfAlgebraOfIsFiniteType]
  refine AlgHom.ext fun a => ?_
  change Module.endTensorEndAlgHom (Algebra.TensorProduct.map ρ σ _) =
    Module.endTensorEndAlgHom (Algebra.TensorProduct.map ρ σ _)
  congr 2
  have h := RestrictedUq.hopfAlgebraOfIsFiniteType_eq G.latticeDatum G.isFiniteType ℂ q
  congr!

/-- Tensor products commute with the pull-back along a map of bialgebras. -/
theorem tensorRep_comp_bialgHom {A B V W : Type*} [Ring A] [Bialgebra ℂ A] [Ring B]
    [Bialgebra ℂ B] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (F : A →ₐc[ℂ] B)
    (ρ : B →ₐ[ℂ] Module.End ℂ V) (σ : B →ₐ[ℂ] Module.End ℂ W) :
    Hopf.tensorRep (ρ.comp (F : A →ₐ[ℂ] B)) (σ.comp (F : A →ₐ[ℂ] B)) =
      (Hopf.tensorRep ρ σ).comp (F : A →ₐ[ℂ] B) := by
  refine AlgHom.ext fun a => ?_
  change Module.endTensorEndAlgHom _ = Module.endTensorEndAlgHom _
  congr 1
  change Algebra.TensorProduct.map _ _ (Coalgebra.comul a) =
    Algebra.TensorProduct.map ρ σ (Coalgebra.comul (F a))
  rw [← CoalgHomClass.map_comp_comul_apply F a, Algebra.TensorProduct.map_comp]
  rfl

variable (hq : G.IsFrobeniusOrder q)

/-- The pull-back of a representation of `G`, as an object of finite rank. -/
abbrev pullObj (M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)) (hM : isGroupRep G M) :
    FreeLusztigRep G ℂ q :=
  ⟨((ReductiveDatum.frobeniusPullback hq).obj (toClassicalRep G M hM)).obj,
    inferInstanceAs (Module.Finite ℂ M.V), Module.Free.of_divisionRing ℂ M.V⟩

/-- A pulled back object is invariant under the small quantum group. -/
theorem smallInvariants_pullObj (M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ))
    (hM : isGroupRep G M) : (pullObj hq M hM).obj.smallInvariants = ⊤ := by
  refine eq_top_iff.2 fun v _ => LusztigRep.mem_smallInvariants _ |>.2 ⟨fun i => ?_, fun i => ?_,
    fun μ => ReductiveDatum.IsQuantumFrobenius.pullback_K_apply M.ρ (G.quantumFrobenius q) μ v⟩
  · change M.ρ (G.quantumFrobenius q _) v = 0
    rw [(ReductiveDatum.isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder
        hq).map_E_of_not_dvd i fun h => absurd (Nat.le_of_dvd one_pos h) (not_le.2 hq.one_lt),
      map_zero]
    rfl
  · change M.ρ (G.quantumFrobenius q _) v = 0
    rw [(ReductiveDatum.isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder
        hq).map_F_of_not_dvd i fun h => absurd (Nat.le_of_dvd one_pos h) (not_le.2 hq.one_lt),
      map_zero]
    rfl

/-- A morphism of representations of `G`, pulled back. -/
def pullHom {M N : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)} (hM : isGroupRep G M)
    (hN : isGroupRep G N) (f : M ⟶ N) : pullObj hq M hM ⟶ pullObj hq N hN :=
  ObjectProperty.homMk ⟨f.1, fun _ => f.2 _,
    fun _ _ hv => ReductiveDatum.IsQuantumFrobenius.map_mem_pullbackWeight _ f.2 hv⟩

/-- The identity, from the product of two pull-backs to the pull-back of the product. -/
def pullTensorHom {M N : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)} (hM : isGroupRep G M)
    (hN : isGroupRep G N) :
    ModuliGenerators.tensorObj (pullObj hq M hM) (pullObj hq N hN) ⟶
      pullObj hq (M ⊗ N) (ObjectProperty.prop_tensor hM hN) :=
  ObjectProperty.homMk ⟨LinearMap.id, fun a => by
    change LinearMap.id ∘ₗ RestrictedUq.tensorRep G.isFiniteType _ _ a =
      Hopf.tensorRep M.ρ N.ρ (G.quantumFrobenius q a) ∘ₗ LinearMap.id
    rw [LinearMap.id_comp, LinearMap.comp_id]
    refine (AlgHom.congr_fun (restrictedTensorRep_eq _ _) a).trans ?_
    exact AlgHom.congr_fun (tensorRep_comp_bialgHom (G.quantumFrobenius q) M.ρ N.ρ) a,
  fun x t ht => by
    refine Submodule.tensorGrading_induction (p := fun t : M.V ⊗[ℂ] N.V =>
      t ∈ ReductiveDatum.IsQuantumFrobenius.pullbackWeight q (Hopf.tensorRep M.ρ N.ρ) x)
      (zero_mem _) ?_ (fun _ _ h h' => add_mem h h') (fun c _ h => Submodule.smul_mem _ c h) ht
    rintro a b rfl v hv w hw
    refine ReductiveDatum.IsQuantumFrobenius.pullbackWeight_induction M.ρ
      (P := (ReductiveDatum.IsQuantumFrobenius.pullbackWeight q (Hopf.tensorRep M.ρ N.ρ)
        (a + b)).comap ((TensorProduct.mk ℂ M.V N.V).flip w)) hv fun y hy v hv => ?_
    change v ⊗ₜ[ℂ] w ∈
      ReductiveDatum.IsQuantumFrobenius.pullbackWeight q (Hopf.tensorRep M.ρ N.ρ) (a + b)
    refine ReductiveDatum.IsQuantumFrobenius.pullbackWeight_induction N.ρ
      (P := (ReductiveDatum.IsQuantumFrobenius.pullbackWeight q (Hopf.tensorRep M.ρ N.ρ)
        (a + b)).comap (TensorProduct.mk ℂ M.V N.V v)) hw fun z hz w hw => ?_
    change v ⊗ₜ[ℂ] w ∈
      ReductiveDatum.IsQuantumFrobenius.pullbackWeight q (Hopf.tensorRep M.ρ N.ρ) (a + b)
    rw [← hy, ← hz, ← nsmul_add]
    refine ReductiveDatum.IsQuantumFrobenius.weightSpace_le_pullbackWeight _ (y + z)
      (mem_weightSpace.2 fun μ => ?_)
    refine (ClassicalRep.tensorRep_ι (toClassicalRep G M hM) (toClassicalRep G N hN) _ v w).trans ?_
    change M.ρ _ v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] N.ρ _ w = _
    rw [mem_weightSpace.1 hv μ, mem_weightSpace.1 hw μ, map_add, Int.cast_add, add_smul,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul]⟩

variable (D : RibbonDatum G ℂ q) (g : ℕ)

/-- The coefficients of a loop on the pull-back of a representation. -/
def loopCoef (l : SurfaceLoop g) (M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ))
    (hM : isGroupRep G M) : M.V →ₗ[ℂ] Module.Dual ℂ M.V →ₗ[ℂ] moduliAlgebra D g :=
  coefLin (loopMatrix D g l (pullObj hq M hM))

variable {D g} (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
include hq hD

/-- One algebra map out of `O(G)` for each loop. -/
theorem exists_loopLift (l : SurfaceLoop g) :
    ∃ L : ClassicalFunctions G →ₐ[ℂ] moduliAlgebra D g,
      ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
        L (ClassicalFunctions.coeff V v φ) = coef (loopMatrix D g l
          (pullObj hq ⟨V.V, V.ρ⟩ (isGroupRep_of_classicalRep G V))) v φ := by
  suffices h : ∃ L : ClassicalFunctions G →ₐ[ℂ] moduliAlgebra D g,
      ∀ M (hM : isGroupRep G M) (v : M.V) (φ : Module.Dual ℂ M.V),
        L ⟨WithConv.toConv (M.coeff v φ), Hopf.FDRep.toConv_coeff_mem_coeffSpan hM v φ⟩ =
          loopCoef hq D g l M hM v φ by
    obtain ⟨L, hL⟩ := h
    exact ⟨L, fun V _ v φ => hL ⟨V.V, V.ρ⟩ (isGroupRep_of_classicalRep G V) v φ⟩
  refine exists_algHom_classicalFunctions G (loopCoef hq D g l)
    (fun M N hM hN f v φ =>
      (intertwines_loopMatrix (D := D) l (pullHom hq hM hN f)).coef_eq v φ) ?_ ?_
  · have h : loopMatrix D g l (pullObj hq (𝟙_ (Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)))
        ((isGroupRep G).prop_unit)) = 1 := by
      refine loopMatrix_of_trivial _ (fun a v => ?_) (eq_top_iff.2 fun v _ => ?_)
      · exact (congrArg (fun c : ℂ => @HMul.hMul ℂ ℂ ℂ _ c v)
          (CoalgHomClass.counit_comp_apply (G.quantumFrobenius q) a) :)
      · revert v
        suffices h : ∀ v : ℂ, v ∈ ReductiveDatum.IsQuantumFrobenius.pullbackWeight q
            (Hopf.trivialRep ℂ (G.envelopingAlgebra ℂ)) 0 from fun v _ => h v
        intro v
        have h0 := ReductiveDatum.IsQuantumFrobenius.weightSpace_le_pullbackWeight (q := q)
          (Hopf.trivialRep ℂ (G.envelopingAlgebra ℂ)) (0 : Λ)
        rw [nsmul_zero] at h0
        refine h0 (mem_weightSpace.2 fun μ => ?_)
        rw [Hopf.trivialRep_apply, ReductiveDatum.envelopingAlgebra.counit_ι, zero_mul, map_zero,
          Int.cast_zero]
        exact (zero_smul ℂ v).symm
    refine (congrArg (fun X => coef X _ _) h).trans ?_
    exact (coef_one _ _).trans (map_one _)
  · intro M N hM hN v φ w ψ
    change coef _ _ _ = coef _ v φ * coef _ w ψ
    refine ((intertwines_loopMatrix (D := D) l (pullTensorHom hq hM hN)).coef_eq
      (v ⊗ₜ[ℂ] w) _).trans ?_
    refine (congrArg (fun X => coef X (v ⊗ₜ[ℂ] w) _)
      (loopMatrix_tensor hq hD l _ (pullObj hq N hN)
          (smallInvariants_pullObj hq M hM))).trans
      ?_
    exact coef_leftFactor_mul_rightFactor _ _ v w φ ψ

/-- The maps of `2 g` loops together are one map out of `O(G ^ (2 g))`, with central values. -/
theorem exists_framedMap_range_le_center (lp : Fin g ⊕ Fin g → SurfaceLoop g) :
    ∃ Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g,
      Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g) ∧
      ∀ (i : Fin g ⊕ Fin g) (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V)
        (φ : Module.Dual ℂ V.V),
        Fr ((universalPoint (ClassicalFunctions G) g i).hom (ClassicalFunctions.coeff V v φ)) =
          coef (loopMatrix D g (lp i)
            (pullObj hq ⟨V.V, V.ρ⟩ (isGroupRep_of_classicalRep G V))) v φ := by
  classical
  choose L hL using fun i : Fin g ⊕ Fin g => exists_loopLift hq hD (g := g) (lp i)
  have hLc : ∀ i f, L i f ∈ Subalgebra.center ℂ (moduliAlgebra D g) := by
    intro i f
    have hf : (f : Hopf.FDRep.coeffSubalgebra (isGroupRep G)).1 ∈
        Hopf.FDRep.coeffSpan (isGroupRep G) := f.2
    suffices h : ∀ (x) (hx : x ∈ Hopf.FDRep.coeffSubalgebra (isGroupRep G)),
        x ∈ Hopf.FDRep.coeffSpan (isGroupRep G) →
          L i ⟨x, hx⟩ ∈ Subalgebra.center ℂ (moduliAlgebra D g) from h _ f.2 hf
    intro x hx hx'
    induction hx' using Submodule.span_induction with
    | mem x h =>
      obtain ⟨M, hM, v, φ, rfl⟩ := h
      have : Module.Finite ℂ (toClassicalRep G M hM).V := inferInstanceAs (Module.Finite ℂ M.V)
      rw [show (⟨_, hx⟩ : ClassicalFunctions G) =
        ClassicalFunctions.coeff (toClassicalRep G M hM) v φ from rfl]
      refine (hL i (toClassicalRep G M hM) v φ).symm ▸ ?_
      exact coef_loopMatrix_mem_center_of_bicharacter hq hD _ _ (smallInvariants_pullObj hq _ _) v φ
    | zero => exact (map_zero (L i)).symm ▸ zero_mem _
    | add x y hx1 hy1 h h' =>
      exact ((map_add (L i) (⟨x, hx1⟩ : ClassicalFunctions G)
        (⟨y, hy1⟩ : ClassicalFunctions G))).symm ▸ add_mem (h hx1) (h' hy1)
    | smul c x hx1 h =>
      exact (map_smul (L i) c (⟨x, hx1⟩ : ClassicalFunctions G)).symm ▸
        Subalgebra.smul_mem _ (h hx1) c
  let Z := Subalgebra.center ℂ (moduliAlgebra D g)
  let F : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] Z :=
    framedLift fun i => AffineGroup.Points.of ((L i).codRestrict Z (hLc i))
  refine ⟨Z.val.comp F, ?_, fun i V _ v φ => (congrArg Subtype.val (DFunLike.congr_fun (congrArg
    AffineGroup.Points.hom (map_framedLift_universalPoint (fun i => AffineGroup.Points.of
      ((L i).codRestrict Z (hLc i))) i)) (ClassicalFunctions.coeff V v φ))).trans (hL i V v φ)⟩
  rintro _ ⟨f, rfl⟩
  exact (F f).2

end ChainFactorization

end

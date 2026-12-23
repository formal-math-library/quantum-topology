/-
Tensor product of graded right modules with a graded bimodule.
-/
import Canon.GradedModule.GradedBimodule
import Canon.Lemmas.GradedModule.IdemModule
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Tensor product with a graded bimodule

For `ℤ`-graded algebras `A` and `B` and a `Λ`-graded `A`-`B`-bimodule `P`, the functor
`M ↦ M ⊗_A P` from `Λ`-graded right `A`-modules to `Λ`-graded right `B`-modules. The tensor of
elements of degrees `a` and `b` has degree `a + b`.

## Main definitions

* `RightGradedModuleCat.GradedBimodule.tensor`: the functor `M ↦ M ⊗_A P`.
-/

universe u v w

open CategoryTheory MulOpposite

namespace RightGradedModuleCat

variable {k : Type w} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

namespace GradedBimodule

variable {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} {Λ : Type v}
  [AddCommGroupWithOne Λ] [DecidableEq Λ]

section

variable {P : Type u} [AddCommGroup P] [Module A P] [Module Bᵐᵒᵖ P] {M : Type u} [AddCommGroup M]
  [Module Aᵐᵒᵖ M] {X : Type*} [AddCommGroup X]

/-- Additive maps from a balanced tensor product that agree on elementary tensors are equal. -/
theorem balanced_ext {f g : BalancedTensorProduct A M P →+ X}
    (h : ∀ m p, f (BalancedTensorProduct.tmul A m p) = g (BalancedTensorProduct.tmul A m p)) :
    f = g := by
  ext x
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m p => exact h m p
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- The elementary tensor as a biadditive map. -/
noncomputable def tmulHom : M →+ P →+ BalancedTensorProduct A M P :=
  let φ := (TensorProduct.mk ℤ M P).compr₂ (BalancedTensorProduct.balancingSubmodule A M P).mkQ
  AddMonoidHom.mk' (fun m => (φ m).toAddMonoidHom) fun m n =>
    congrArg LinearMap.toAddMonoidHom (map_add φ m n)

omit [Module Bᵐᵒᵖ P] in
/-- An algebra element moves across an elementary tensor. -/
theorem tmulHom_smul (m : M) (a : A) (p : P) :
    (tmulHom (A := A) (op a • m) p : BalancedTensorProduct A M P) = tmulHom m (a • p) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(m, a, p), rfl⟩)

variable [SMulCommClass A Bᵐᵒᵖ P]

/-- An element of `B` acting on `M ⊗_A P` through `P`. -/
noncomputable def rightAct (b : Bᵐᵒᵖ) :
    BalancedTensorProduct A M P →+ BalancedTensorProduct A M P :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun m => (tmulHom m).comp (DistribSMul.toAddMonoidHom P b))
      fun m n => by ext p; simp)
    fun m a p => (tmulHom_smul m a (b • p)).trans (congrArg (tmulHom m) (smul_comm a b p))

/-- The action on an elementary tensor. -/
theorem rightAct_tmul (b : Bᵐᵒᵖ) (m : M) (p : P) :
    (rightAct b (tmulHom m p) : BalancedTensorProduct A M P) = tmulHom m (b • p) :=
  rfl

/-- `1` acts as the identity. -/
theorem rightAct_one :
    rightAct (A := A) (M := M) (P := P) (1 : Bᵐᵒᵖ) = AddMonoidHom.id _ :=
  balanced_ext fun m p => congrArg (tmulHom m) (one_smul Bᵐᵒᵖ p)

/-- A product acts as the composite. -/
theorem rightAct_mul (b c : Bᵐᵒᵖ) :
    rightAct (A := A) (M := M) (P := P) (b * c) = (rightAct b).comp (rightAct c) :=
  balanced_ext fun m p => congrArg (tmulHom m) (mul_smul b c p)

/-- A sum acts as the sum. -/
theorem rightAct_add (b c : Bᵐᵒᵖ) :
    rightAct (A := A) (M := M) (P := P) (b + c) = rightAct b + rightAct c :=
  balanced_ext fun m p => by
    show tmulHom m ((b + c) • p) = tmulHom m (b • p) + tmulHom m (c • p)
    rw [add_smul, map_add]

/-- Zero acts as zero. -/
theorem rightAct_zero : rightAct (A := A) (M := M) (P := P) (0 : Bᵐᵒᵖ) = 0 :=
  balanced_ext fun m p => by
    show tmulHom m ((0 : Bᵐᵒᵖ) • p) = 0
    rw [zero_smul, map_zero]

/-- The right `B`-module structure of `M ⊗_A P`. -/
noncomputable abbrev rightModule : Module Bᵐᵒᵖ (BalancedTensorProduct A M P) where
  smul b x := rightAct b x
  one_smul := DFunLike.congr_fun rightAct_one
  mul_smul b c := DFunLike.congr_fun (rightAct_mul b c)
  smul_zero b := map_zero (rightAct b)
  smul_add b := map_add (rightAct b)
  add_smul b c := DFunLike.congr_fun (rightAct_add b c)
  zero_smul := DFunLike.congr_fun rightAct_zero

end

variable (G : GradedBimodule 𝒜 ℬ Λ) (M : RightGradedModuleCat 𝒜 Λ)

/-- The piece of degree `z` of `M ⊗_A P`: the sums of tensors of homogeneous elements whose
degrees add up to `z`. -/
noncomputable def tensorDeg (z : Λ) : AddSubgroup (BalancedTensorProduct A M G.carrier) :=
  AddSubgroup.closure {x | ∃ a b : Λ, ∃ m ∈ M.deg a, ∃ p ∈ G.deg b,
    a + b = z ∧ x = tmulHom m p}

/-- A pair of elements as the formal sum of the tensors of their components. -/
noncomputable def componentsAux : M →+ G.carrier →+ Λ →₀ BalancedTensorProduct A M G.carrier :=
  letI := M.isInternal.chooseDecomposition
  letI := G.isInternal.chooseDecomposition
  (DirectSum.toAddMonoid fun a => AddMonoidHom.mk'
      (fun m : M.deg a => (DirectSum.toAddMonoid fun b => AddMonoidHom.mk'
          (fun p : G.deg b => Finsupp.single (a + b) (tmulHom (m : M) (p : G.carrier)))
          fun p q => by simp).comp (DirectSum.decomposeAddEquiv G.deg).toAddMonoidHom)
      fun m n => by
        refine AddMonoidHom.ext fun p => ?_
        induction p using DirectSum.Decomposition.inductionOn G.deg with
        | zero => simp
        | homogeneous p => simp
        | add p q hp hq => rw [map_add, map_add, hp, hq]).comp
    (DirectSum.decomposeAddEquiv M.deg).toAddMonoidHom

omit [GradedAlgebra 𝒜] in
/-- Homogeneous elements give their tensor in the sum of their degrees. -/
theorem componentsAux_of_mem {a b : Λ} {m : M} {p : G.carrier} (hm : m ∈ M.deg a)
    (hp : p ∈ G.deg b) :
    componentsAux G M m p = Finsupp.single (a + b) (tmulHom m p) := by
  let : DirectSum.Decomposition M.deg := M.isInternal.chooseDecomposition
  let : DirectSum.Decomposition G.deg := G.isInternal.chooseDecomposition
  simp [componentsAux, DirectSum.decompose_of_mem _ hm, DirectSum.decompose_of_mem _ hp]

/-- The components are balanced. -/
theorem componentsAux_smul (m : M) (r : A) (p : G.carrier) :
    componentsAux G M (op r • m) p = componentsAux G M m (r • p) := by
  induction r using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add r s hr hs =>
    rw [op_add, add_smul, add_smul, map_add, map_add, AddMonoidHom.add_apply, hr, hs]
  | @homogeneous n r =>
    induction m using M.induction_deg with
    | zero => simp
    | add m m' h h' =>
      rw [smul_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, h, h']
    | homogeneous a m hm =>
      let : DirectSum.Decomposition G.deg := G.isInternal.chooseDecomposition
      induction p using DirectSum.Decomposition.inductionOn G.deg with
      | zero => simp
      | add p q hp hq => rw [smul_add, map_add, map_add, hp, hq]
      | @homogeneous b p =>
        rw [componentsAux_of_mem G M (M.smul_mem r.2 hm) p.2,
          componentsAux_of_mem G M hm (G.smul_mem r.2 p.2), tmulHom_smul, add_assoc]

/-- An element of `M ⊗_A P` as the formal sum of its components. -/
noncomputable def components :
    BalancedTensorProduct A M G.carrier →+ Λ →₀ BalancedTensorProduct A M G.carrier :=
  BalancedTensorProduct.lift (componentsAux G M) (componentsAux_smul G M)

/-- An element of degree `z` is its only component. -/
theorem components_of_mem {z : Λ} {x : BalancedTensorProduct A M G.carrier}
    (hx : x ∈ tensorDeg G M z) : components G M x = Finsupp.single z x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨a, b, m, hm, p, hp, rfl, rfl⟩ := h
    exact componentsAux_of_mem G M hm hp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, Finsupp.single_add]
  | neg x _ hx => rw [map_neg, hx, Finsupp.single_neg]

/-- The components are homogeneous and add up to the element. -/
theorem components_spec (x : BalancedTensorProduct A M G.carrier) :
    (∀ z, components G M x z ∈ tensorDeg G M z) ∧ (components G M x).sum (fun _ y => y) = x := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add]
    exact ⟨fun z => add_mem (hx.1 z) (hy.1 z),
      by rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hx.2, hy.2]⟩
  | tmul m p =>
    show (∀ z, componentsAux G M m p z ∈ _) ∧
      (componentsAux G M m p).sum (fun _ y => y) = tmulHom m p
    induction m using M.induction_deg with
    | zero => simp
    | add m n hm hn =>
      simp only [map_add, AddMonoidHom.add_apply]
      exact ⟨fun z => add_mem (hm.1 z) (hn.1 z),
        by rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hm.2, hn.2]⟩
    | homogeneous a m hm =>
      let : DirectSum.Decomposition G.deg := G.isInternal.chooseDecomposition
      induction p using DirectSum.Decomposition.inductionOn G.deg with
      | zero => simp
      | add p q hp hq =>
        simp only [map_add]
        exact ⟨fun z => add_mem (hp.1 z) (hq.1 z),
          by rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hp.2, hq.2]⟩
      | @homogeneous b p =>
        rw [componentsAux_of_mem G M hm p.2]
        refine ⟨fun z => ?_, Finsupp.sum_single_index rfl⟩
        rw [Finsupp.single_apply]
        split_ifs with h
        · exact AddSubgroup.subset_closure ⟨a, b, m, hm, p, p.2, h, rfl⟩
        · exact zero_mem _

/-- `M ⊗_A P` is the internal direct sum of its pieces. -/
theorem isInternal_tensorDeg : DirectSum.IsInternal (tensorDeg G M) :=
  IdemModule.isInternal_of_proj _
    (fun z => (Finsupp.applyAddHom z).comp (components G M))
    (fun z x => (components_spec G M x).1 z)
    (fun z x hx => by
      show components G M x z = x
      rw [components_of_mem G M hx, Finsupp.single_eq_same])
    (fun i j hij x hx => by
      show components G M x j = 0
      rw [components_of_mem G M hx, Finsupp.single_eq_of_ne hij.symm])
    (fun x => ⟨(components G M x).support, (components_spec G M x).2⟩)

omit [GradedAlgebra 𝒜] in
/-- The right action of homogeneous elements of `B` adds the degrees. -/
theorem rightAct_mem {n : ℤ} {z : Λ} {c : B} {x : BalancedTensorProduct A M G.carrier}
    (hc : c ∈ ℬ n)
    (hx : x ∈ tensorDeg G M z) : rightAct (op c) x ∈ tensorDeg G M (z + (n : Λ)) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨a, b, m, hm, p, hp, rfl, rfl⟩ := h
    exact AddSubgroup.subset_closure
      ⟨a, b + (n : Λ), m, hm, op c • p, G.op_smul_mem hc hp, (add_assoc _ _ _).symm, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- The graded right `B`-module `M ⊗_A P`. -/
noncomputable def tensorObj : RightGradedModuleCat ℬ Λ where
  carrier := BalancedTensorProduct A M G.carrier
  isModule := rightModule
  deg := tensorDeg G M
  isInternal := isInternal_tensorDeg G M
  smul_mem := rightAct_mem G M

/-- The map of tensor products of a morphism of graded modules. -/
noncomputable def tensorMap {M N : RightGradedModuleCat 𝒜 Λ} (f : M ⟶ N) :
    BalancedTensorProduct A M G.carrier →+ BalancedTensorProduct A N G.carrier :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun m => tmulHom (f.1 m)) fun m n => by rw [map_add, map_add])
    fun m a p => (congrArg (tmulHom · p) (map_smul f.1 _ m)).trans (tmulHom_smul _ a p)

omit [GradedAlgebra 𝒜] in
/-- The map of a morphism on an elementary tensor. -/
theorem tensorMap_tmul {M N : RightGradedModuleCat 𝒜 Λ} (f : M ⟶ N) (m : M) (p : G.carrier) :
    tensorMap G f (tmulHom m p) = tmulHom (f.1 m) p :=
  rfl

omit [GradedAlgebra 𝒜] in
/-- The map of a morphism keeps the degrees. -/
theorem tensorMap_mem {M N : RightGradedModuleCat 𝒜 Λ} (f : M ⟶ N) (z : Λ)
    {x : BalancedTensorProduct A M G.carrier} (hx : x ∈ tensorDeg G M z) :
    tensorMap G f x ∈ tensorDeg G N z := by
  induction hx using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨a, b, m, hm, p, hp, rfl, rfl⟩ := h
    exact AddSubgroup.subset_closure ⟨a, b, f.1 m, f.2 a m hm, p, hp, rfl, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

omit [GradedAlgebra 𝒜] in
/-- The map of a morphism commutes with the right action. -/
theorem tensorMap_rightAct {M N : RightGradedModuleCat 𝒜 Λ} (f : M ⟶ N) (b : Bᵐᵒᵖ)
    (x : BalancedTensorProduct A M G.carrier) : tensorMap G f (rightAct b x) =
      rightAct b (tensorMap G f x) :=
  DFunLike.congr_fun (balanced_ext
    (f := (tensorMap G f).comp (rightAct b)) (g := (rightAct b).comp (tensorMap G f))
    fun m p => by
      show tensorMap G f (rightAct b (tmulHom m p)) = rightAct b (tensorMap G f (tmulHom m p))
      rw [rightAct_tmul, tensorMap_tmul G, tensorMap_tmul G, rightAct_tmul]) x

omit [GradedAlgebra 𝒜] in
/-- The identity goes to the identity. -/
theorem tensorMap_id (M : RightGradedModuleCat 𝒜 Λ) :
    tensorMap G (𝟙 M) = AddMonoidHom.id _ :=
  balanced_ext fun m p => tensorMap_tmul G (𝟙 M) m p

omit [GradedAlgebra 𝒜] in
/-- A composite goes to the composite. -/
theorem tensorMap_comp {M N L : RightGradedModuleCat 𝒜 Λ} (f : M ⟶ N) (g : N ⟶ L) :
    tensorMap G (f ≫ g) = (tensorMap G g).comp (tensorMap G f) :=
  balanced_ext fun m p => by
    show tensorMap G (f ≫ g) (tmulHom m p) = tensorMap G g (tensorMap G f (tmulHom m p))
    rw [tensorMap_tmul G, tensorMap_tmul G, tensorMap_tmul G]
    rfl

/-- The functor `M ↦ M ⊗_A P` from graded right `A`-modules to graded right `B`-modules, for a
graded bimodule `P`. -/
noncomputable def tensor : RightGradedModuleCat 𝒜 Λ ⥤ RightGradedModuleCat ℬ Λ where
  obj := tensorObj G
  map f := ⟨
    { toFun := tensorMap G f, map_add' := map_add _, map_smul' := tensorMap_rightAct G f },
    fun z _ hx => tensorMap_mem G f z hx⟩
  map_id M := hom_ext (DFunLike.congr_fun (tensorMap_id G M) ·)
  map_comp f g := hom_ext (DFunLike.congr_fun (tensorMap_comp G f g) ·)

instance : (tensor G).Additive where
  map_add {M N f g} := hom_ext fun x => by
    change tensorMap G (f + g) x = tensorMap G f x + tensorMap G g x
    exact DFunLike.congr_fun (balanced_ext
    (f := tensorMap G (f + g)) (g := tensorMap G f + tensorMap G g) fun m p => by
      show tmulHom ((f + g).1 m) p = tmulHom (f.1 m) p + tmulHom (g.1 m) p
      rw [← AddMonoidHom.add_apply, ← map_add]
      rfl) x

end GradedBimodule

end RightGradedModuleCat

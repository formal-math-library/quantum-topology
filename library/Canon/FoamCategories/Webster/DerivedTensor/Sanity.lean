import Canon.FoamCategories.Webster.Braiding
import Canon.FoamCategories.Webster.DerivedTensor
import Canon.FoamCategories.Webster.Braiding.Sanity
import Canon.FoamCategories.Webster.DerivedCategory.Sanity
import Canon.Lemmas.FurtherTheory.Webster.CrossingFunctors
import Canon.Lemmas.FurtherTheory.Webster.FreeCorner
import Canon.Lemmas.FoamCategories.Webster.BraidingOne
import Canon.Lemmas.FoamCategories.Webster.FreeTensor
import Canon.Lemmas.FoamCategories.Webster.TensorIdentity
import Canon.Lemmas.KLR.TensorProductModuleExamples
import Canon.Lemmas.KhovanovStudies.WebsterDerived.CrossingProjective
import Canon.Lemmas.KhovanovStudies.WebsterDerived.ProjectiveValue
import Canon.Lemmas.KhovanovStudies.WebsterDerived.TrivialTensor
import Canon.Lemmas.ShortProofs.Webster.BraidingLines
import Canon.Lemmas.ShortProofs.Webster.ProjectiveTensor
import Canon.Models.FurtherTheory.Webster.OneBlack.StrandAddition
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# Tests for tensoring with bimodules through reflections

* For the algebra over itself `M ↦ M ⊗ A` is the identity: `m ↦ m ⊗ 1` is bijective, keeps the
  degree and commutes with the left action, when the same involution reads both sides.
* In a left module over `A ⊗ B` read as a bimodule the right factor acts through its
  reflection.
* The degrees of `M ⊗ P` are sums of those of the factors.
* `M ⊗ P` has the universal property of the tensor product over the first block, read through the
  reflections.
* Every bimodule is the value of tensoring on the algebra. For the graded bimodules `B_w` of all
  permutations, of which that of a crossing is one, this is Webster's `B_w(T^λ) = B_w`, and for
  `w = 1` tensoring and derived tensoring with `B_1` are the identity. The projective of an
  idempotent `e` goes to `e B_w`, the second algebra acting on the right through the reflection.
* Tensoring the projective of an arrangement `κ` with any bimodule `P`, as with `B_w`, is
  `e(κ) P` with its degrees. So for two red strands `ω` of `sl₂` tensoring with the crossing is
  not the identity, and for three red strands two crossings in turn are their product (Lemma 6.5).
  With one black strand on the right of the two red ones its value is not zero in degree `-1`.
* Tensoring with two bimodules in turn is tensoring with their tensor product. With one black
  strand, too, a crossing and then `B_τ` is `B_w` of the product `w` (Lemma 6.5).
* The bimodule of a new black strand is projective over the second algebra, and it takes the
  projective of an arrangement to that of the arrangement with the strand added.
* For the block over itself the identity is the derived tensor product, and derived tensor
  products with one bimodule are isomorphic by a unique compatible isomorphism, so on the block
  without black strands the shift `[1]` is none with the block over itself.
* With one black strand, whose colour all red labels see, Webster's functors `B_j` and `B_w` exist.
  They compose along reduced products (Lemma 6.5), commute with drawing the black strand
  (Proposition 6.7) and shift the projective of a strand beside the crossing (Corollary 6.8).
  There every derived tensor product takes the projective of `κ` to `e(κ) P` in one homological
  degree.
* With the trivial bimodule over `k[y]/(y²)` a derived tensor product exists, is not the termwise
  functor and takes `k` to `k ⊗^L k`, not zero in every homological degree `≤ 0` and zero above.
-/

namespace FoamCat.WebsterDerivedTensorSanity

universe u v w

open CategoryTheory Limits MulOpposite KLR KLR.CupCap QuantumGroup Webster
open RightGradedModuleCat.GradedBimodule (tmulHom rightAct tmulHom_smul rightAct_tmul balanced_ext)
open WStendhalDiagram (rawOne toSpan_of)
open scoped TensorProduct

section Reflections

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- A graded algebra over itself. -/
noncomputable def regular (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] :
    RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ where
  carrier := A
  central r p := Algebra.commutes r p
  deg z := (𝒜 z).toAddSubgroup
  isInternal := DirectSum.Decomposition.isInternal 𝒜
  smul_mem {n z a p} ha hp := by
    simpa using SetLike.mul_mem_graded ha (Submodule.mem_toAddSubgroup _ |>.1 hp)
  op_smul_mem {n z b p} hb hp := by
    simpa using SetLike.mul_mem_graded (Submodule.mem_toAddSubgroup _ |>.1 hp) hb
  algebraMap_smul_mem r z p hp := by
    simpa [← Algebra.smul_def] using (𝒜 z).smul_mem r hp

variable {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] (φ : A →ₐ[k] Aᵐᵒᵖ)
  (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n) (hinv : ∀ a, unop (φ (unop (φ a))) = a)

/-- The element `m ⊗ p` of the tensor product with the algebra over itself. -/
noncomputable def pure (M : GradedModuleCatB 𝒜) (m : M) (p : A) :
    (bimoduleFunctor φ hφ φ hφ (regular 𝒜)).obj M :=
  tmulHom (M := ((toRight φ hφ).obj M : Type u)) (P := (regular 𝒜).carrier) m p

/-- An element of a left module read as a right module, as an element of the left module. -/
def asLeft {M : GradedModuleCatB 𝒜} (m : (toRight φ hφ).obj M) : M := m

/-- The map `m ⊗ p ↦ φ(p) m`. -/
noncomputable def act (M : GradedModuleCatB 𝒜) :
    (bimoduleFunctor φ hφ φ hφ (regular 𝒜)).obj M →+ M :=
  BalancedTensorProduct.lift (R := A) (M := ((toRight φ hφ).obj M : Type u))
    (N := (regular 𝒜).carrier)
    (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun p : A => unop (φ p) • asLeft φ hφ m)
      fun p q => (congrArg (· • asLeft φ hφ m)
        ((congrArg unop (map_add φ p q)).trans (unop_add _ _))).trans (add_smul _ _ _))
      fun _ _ => AddMonoidHom.ext fun _ => smul_add (A := M) _ _ _)
    fun m a p =>
      ((congrArg (· • asLeft φ hφ m) ((congrArg unop (map_mul φ a p)).trans (unop_mul _ _))).trans
        (mul_smul _ _ _)).symm

/-- Property. `m ↦ m ⊗ 1` is bijective onto `M ⊗_A A`, with the inverse `m ⊗ p ↦ φ(p) m`. -/
theorem bijective_pure_one (M : GradedModuleCatB 𝒜) :
    Function.Bijective (fun m : M => pure φ hφ M m 1) := by
  refine ⟨fun m n h => ?_, fun x => ⟨act φ hφ M x, ?_⟩⟩
  · have h1 := congrArg (act φ hφ M) h
    change unop (φ 1) • m = unop (φ 1) • n at h1
    rwa [map_one, unop_one, one_smul, one_smul] at h1
  · let F : (bimoduleFunctor φ hφ φ hφ (regular 𝒜)).obj M →+
        (bimoduleFunctor φ hφ φ hφ (regular 𝒜)).obj M :=
      (AddMonoidHom.mk' (fun m : M => pure φ hφ M m 1) fun m n => DFunLike.congr_fun
        (map_add (tmulHom (M := ((toRight φ hφ).obj M : Type u))
          (P := (regular 𝒜).carrier)) m n) _).comp (act φ hφ M)
    show F x = x
    refine DFunLike.congr_fun (balanced_ext (f := F) (g := AddMonoidHom.id _) fun m p => ?_) x
    show pure φ hφ M (unop (φ (show A from p)) • asLeft φ hφ m) 1 =
      pure φ hφ M (asLeft φ hφ m) (show A from p)
    exact (tmulHom_smul (M := ((toRight φ hφ).obj M : Type u)) (P := (regular 𝒜).carrier)
      m (show A from p) (1 : A)).trans
        (congrArg (fun c : A => pure φ hφ M (asLeft φ hφ m) c) (mul_one (show A from p)))

include hinv in
/-- Property. `m ↦ m ⊗ 1` commutes with the left action: the two reflections cancel. -/
theorem smul_pure_one (M : GradedModuleCatB 𝒜) (b : A) (m : M) :
    b • pure φ hφ M m 1 = pure φ hφ M (b • m) 1 := by
  let R : RightGradedModuleCat 𝒜 ℤ := (toRight φ hφ).obj M
  have h := tmulHom_smul (M := (R : Type u)) (P := (regular 𝒜).carrier)
    (show (R : Type u) from m) (unop (φ b)) (1 : A)
  refine Eq.trans ?_ (Eq.trans h.symm ?_)
  · exact congrArg (tmulHom (M := (R : Type u)) (P := (regular 𝒜).carrier) m)
      ((one_mul (unop (φ b))).trans (mul_one (unop (φ b))).symm)
  · exact congrArg (fun c : A => pure φ hφ M (c • m) 1) (hinv b)

/-- Property. The degrees of a tensor product add. -/
theorem pure_mem_deg (M : GradedModuleCatB 𝒜) {a b : ℤ} {m : M} (hm : m ∈ M.deg a) {p : A}
    (hp : p ∈ 𝒜 b) :
    pure φ hφ M m p ∈ ((bimoduleFunctor φ hφ φ hφ (regular 𝒜)).obj M).deg (a + b) :=
  AddSubgroup.subset_closure ⟨a, b, m, hm, p, hp, rfl, rfl⟩

include hinv in
/-- Property. The map `m ⊗ p ↦ φ(p) m` commutes with the left action. -/
theorem act_smul (M : GradedModuleCatB 𝒜) (b : A)
    (x : (bimoduleFunctor φ hφ φ hφ (regular 𝒜)).obj M) :
    act φ hφ M (b • x) = b • act φ hφ M x := by
  obtain ⟨m, rfl⟩ := (bijective_pure_one φ hφ M).2 x
  rw [smul_pure_one φ hφ hinv]
  show unop (φ 1) • b • m = b • unop (φ 1) • m
  rw [map_one, unop_one, one_smul, one_smul]

/-- Property. The map `m ⊗ p ↦ φ(p) m` keeps the degree. -/
theorem act_mem_deg (M : GradedModuleCatB 𝒜) (z : ℤ)
    (x : (bimoduleFunctor φ hφ φ hφ (regular 𝒜)).obj M)
    (hx : x ∈ ((bimoduleFunctor φ hφ φ hφ (regular 𝒜)).obj M).deg z) :
    act φ hφ M x ∈ M.deg z := by
  induction hx using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨a, b, m, hm, p, hp, rfl, rfl⟩ := h
    have h := M.smul_mem (hφ b p hp) hm
    rw [add_comm] at h
    exact h
  | zero => exact (map_zero (act φ hφ M)).symm ▸ (M.deg z).zero_mem
  | add x y _ _ hx hy => exact (map_add (act φ hφ M) x y).symm ▸ (M.deg z).add_mem hx hy
  | neg x _ hx => exact (map_neg (act φ hφ M) x).symm ▸ (M.deg z).neg_mem hx

/-- The map `m ↦ m ⊗ 1` as a homomorphism. -/
noncomputable def pureOneHom (M : GradedModuleCatB 𝒜) :
    M →ₗ[A] (bimoduleFunctor φ hφ φ hφ (regular 𝒜)).obj M where
  toFun m := pure φ hφ M m 1
  map_add' m n := DFunLike.congr_fun (map_add (tmulHom (M := ((toRight φ hφ).obj M : Type u))
    (P := (regular 𝒜).carrier)) m n) _
  map_smul' b m := (smul_pure_one φ hφ hinv M b m).symm

/-- Tensoring with the algebra over itself is the identity. -/
noncomputable def regularIso :
    bimoduleFunctor φ hφ φ hφ (regular 𝒜) ≅ 𝟭 (GradedModuleCatB 𝒜) :=
  NatIso.ofComponents (fun M =>
    { hom := ⟨{ toFun := act φ hφ M, map_add' := map_add _,
                map_smul' := act_smul φ hφ hinv M }, act_mem_deg φ hφ M⟩
      inv := ⟨pureOneHom φ hφ hinv M, fun z m hm => by
        have h := pure_mem_deg φ hφ M hm (SetLike.GradedOne.one_mem (A := 𝒜))
        rw [add_zero] at h
        exact h⟩
      hom_inv_id := Subtype.ext (LinearMap.ext fun x => by
        obtain ⟨m, rfl⟩ := (bijective_pure_one φ hφ M).2 x
        show pure φ hφ M (unop (φ 1) • m) 1 = pure φ hφ M m 1
        rw [map_one, unop_one, one_smul])
      inv_hom_id := Subtype.ext (LinearMap.ext fun m => by
        show unop (φ 1) • m = m
        rw [map_one, unop_one, one_smul]) }) fun {M N} f => by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    obtain ⟨m, rfl⟩ := (bijective_pure_one φ hφ M).2 x
    exact (map_smul f.1 _ m).symm

/-- On finite-dimensional modules, tensoring with the algebra over itself is the identity. -/
noncomputable def finiteRegularIso
    [Module.Finite k (RestrictScalars k A (regular 𝒜).carrier)] :
    finiteBimoduleFunctor φ hφ φ hφ (regular 𝒜) ≅
      𝟭 (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ ((regularIso φ hφ hinv).app M.obj))
    fun f => ObjectProperty.hom_ext _ ((regularIso φ hφ hinv).hom.naturality f.hom)

variable {B : Type u} [Ring B] [Algebra k B] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]

/-- Property. A left module over `A ⊗ B` as a bimodule: the left factor acts as itself and the
right factor through its reflection. -/
theorem bimoduleOfLeft_smul (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
    (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) (a : A) (b : B) (p : N) :
    (a • (show (bimoduleOfLeft ψ hψ N).carrier from p) : N) = (a ⊗ₜ[k] (1 : B)) • p ∧
      (op b • (show (bimoduleOfLeft ψ hψ N).carrier from p) : N) =
        ((1 : A) ⊗ₜ[k] unop (ψ b)) • p :=
  ⟨rfl, rfl⟩

end Reflections

section Derived

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- Tensoring with the block over itself is isomorphic to the identity. -/
noncomputable def tensorWithRegularIso
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
      (regular (grading C Q D ls ν)).carrier)] :
    tensorWith (C := C) (D := D) (regular (grading C Q D ls ν)) ≅ 𝟭 (Mod C Q D ls ν) :=
  finiteRegularIso (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flip_flip Q ls)

/-- Example. Tensoring a block with itself leaves every module as it is. -/
theorem nonempty_tensorWith_regular_iso
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
      (regular (grading C Q D ls ν)).carrier)] :
    Nonempty (tensorWith (C := C) (D := D) (regular (grading C Q D ls ν)) ≅
      𝟭 (Mod C Q D ls ν)) :=
  ⟨tensorWithRegularIso C Q D⟩

/-- Property. The degrees of `M ⊗ P` are sums of a degree of `M` and a degree of `P`. -/
theorem tensorWith_deg_eq_bot {l' : ℕ} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    (M : Mod C Q D ls ν) (z : ℤ)
    (h : ∀ a b : ℤ, a + b = z → M.obj.deg a = ⊥ ∨ P.deg b = ⊥) :
    ((tensorWith P).obj M).obj.deg z = ⊥ :=
  tensorDeg_eq_bot P _ z h

/-- Example. The identity of a block is the derived tensor product with the block over itself. -/
theorem isDerivedTensor_regular :
    IsDerivedTensor (C := C) (D := D) (regular (grading C Q D ls ν)) (𝟭 _) := by
  have hfin : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
      (regular (grading C Q D ls ν)).carrier) :=
    GradedModuleCatB.isFiniteDimensional_regular_iff_finite
      (𝒜 := TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν).2
      (TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) ls ν)
  refine ⟨hfin, ?_⟩
  have := hfin
  let e := tensorWithRegularIso C Q D (ls := ls) (ν := ν)
  let τ : (scaledQuasiIso C Q D ls ν).Q ⋙ 𝟭 _ ≅
      termwise (tensorWith (C := C) (D := D) (regular (grading C Q D ls ν)))
        (isDegreeBounded_tensorWith C Q D _) ⋙ (scaledQuasiIso C Q D ls ν).Q :=
    NatIso.ofComponents (fun K => (scaledQuasiIso C Q D ls ν).Q.mapIso (ObjectProperty.isoMk _
      (HomologicalComplex.Hom.isoOfComponents (fun i => (e.app (K.obj.X i)).symm)
        fun i j _ => (e.inv.naturality (K.obj.d i j)).symm))) fun {K L} g => by
      show (scaledQuasiIso C Q D ls ν).Q.map g ≫ _ = _ ≫ (scaledQuasiIso C Q D ls ν).Q.map _
      rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (scaledQuasiIso C Q D ls ν).Q.map (ObjectProperty.hom_ext _
        (HomologicalComplex.hom_ext _ _ fun i => e.inv.naturality (g.hom.f i)))
  exact ⟨τ.hom, Functor.isLeftDerivedFunctor_of_inverts _ _ τ⟩

/-- Property. Derived tensor products with one bimodule are isomorphic. -/
theorem nonempty_iso_of_isDerivedTensor {l' : ℕ} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    {K K' : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (h : IsDerivedTensor P K) (h' : IsDerivedTensor P K') : Nonempty (K ≅ K') := by
  obtain ⟨_, α, hα⟩ := h
  obtain ⟨_, α', hα'⟩ := h'
  exact ⟨Functor.leftDerivedUnique (LF := K) (LF' := K') (α := α) (α'₂ := α')
    (W := scaledQuasiIso C Q D ls ν)⟩

/-- Non-example. On the block without black strands the shift `[1]` is not the derived tensor
product with the block over itself. -/
theorem not_isDerivedTensor_regular_shift :
    ¬ IsDerivedTensor (C := C) (D := D) (regular (grading C Q D ls (0 : Multiset I)))
      (shift C Q D ls 0 0 1) := by
  intro h
  obtain ⟨e⟩ := nonempty_iso_of_isDerivedTensor C Q D _ (isDerivedTensor_regular C Q D) h
  obtain ⟨s⟩ : Nonempty (StendhalTriple ls (0 : Multiset I)) :=
    ⟨⟨⟨fun a => absurd a.isLt (by simp), rfl⟩,
      ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩⟩
  have h1 := ((cohomology C Q D ls s 0 0).mapIso (e.app ((scaledQuasiIso C Q D ls 0).Q.obj
    (WebsterDerivedSanity.single C Q D
      (TensorProductAlgebra.regularZero (form C D) (symmetrizer C D) Q ls) 0)))).isZero_iff
  simp only [Functor.id_obj] at h1
  rw [WebsterDerivedSanity.isZero_cohomology_unit_iff,
    WebsterDerivedSanity.isZero_cohomology_shift_iff] at h1
  simp at h1

end Derived

section Value

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ)

/-- Value. Tensoring the algebra gives the bimodule: `p ↦ 1 ⊗ p` is bijective. -/
theorem bijective_one_tensor (hinv : ∀ a, unop (φ (unop (φ a))) = a) :
    Function.Bijective fun p : P.carrier =>
      tensorOf φ hφ ψ hψ P (GradedModuleCatB.regular 𝒜) (show A from 1) p := by
  let back : (bimoduleFunctor φ hφ ψ hψ P).obj (GradedModuleCatB.regular 𝒜) →+ P.carrier :=
    BalancedTensorProduct.lift (R := A)
      (M := ((toRight φ hφ).obj (GradedModuleCatB.regular 𝒜) : Type u)) (N := P.carrier)
      (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun p : P.carrier =>
          unop (φ (show A from m)) • p) fun p q => smul_add _ _ _)
        fun m n => AddMonoidHom.ext fun p =>
          (congrArg (· • p) ((congrArg unop (map_add φ (show A from m) (show A from n))).trans
            (unop_add _ _))).trans (add_smul _ _ _))
      fun m a p => by
        show unop (φ (unop (φ a) * (show A from m))) • p = unop (φ (show A from m)) • a • p
        rw [map_mul, unop_mul, hinv, mul_smul]
  refine ⟨Function.LeftInverse.injective (g := back) fun p => ?_, fun x => ⟨back x, ?_⟩⟩
  · show unop (φ 1) • p = p
    rw [map_one, unop_one, one_smul]
  · refine DFunLike.congr_fun (balanced_ext
      (f := (tensorOf φ hφ ψ hψ P (GradedModuleCatB.regular 𝒜) (show A from 1)).comp back)
      (g := AddMonoidHom.id _) fun m p => ?_) x
    show tensorOf φ hφ ψ hψ P (GradedModuleCatB.regular 𝒜) (show A from 1)
        (unop (φ (show A from m)) • p) = tensorOf φ hφ ψ hψ P _ (show A from m) p
    refine (tmulHom_smul (asRight φ hφ (GradedModuleCatB.regular 𝒜) (show A from 1))
      (unop (φ (show A from m))) p).symm.trans ?_
    refine congrArg (fun c : A => tensorOf φ hφ ψ hψ P (GradedModuleCatB.regular 𝒜) c p) ?_
    show unop (φ (unop (φ (show A from m)))) * 1 = _
    rw [hinv, mul_one]

/-- The degrees of the tensor product of the algebra with the bimodule. -/
noncomputable def regularTensorDeg (z : ℤ) :
    AddSubgroup ((bimoduleFunctor φ hφ ψ hψ P).obj (GradedModuleCatB.regular 𝒜)) :=
  ((bimoduleFunctor φ hφ ψ hψ P).obj (GradedModuleCatB.regular 𝒜)).deg z

/-- Value. The map `p ↦ 1 ⊗ p` keeps the degree. -/
theorem one_tensor_mem_deg {z : ℤ} {p : P.carrier} (hp : p ∈ P.deg z) :
    tensorOf φ hφ ψ hψ P (GradedModuleCatB.regular 𝒜) (show A from 1) p ∈
      regularTensorDeg φ hφ ψ hψ P z :=
  AddSubgroup.subset_closure ⟨0, z, show A from 1, SetLike.one_mem_graded 𝒜, p, hp,
    by simp, rfl⟩

/-- Value. An element `e` fixed by the reflection satisfies `e ⊗ p = 1 ⊗ e p`, so tensoring the
projective of `e` gives `e P`, and the second algebra acts on `1 ⊗ p` by the reflection on the
right of `p`. -/
theorem tensorOf_idem (e : A) (he : unop (φ e) = e) (b : B) (p : P.carrier) :
    tensorOf φ hφ ψ hψ P (GradedModuleCatB.regular 𝒜) (show A from e) p =
        tensorOf φ hφ ψ hψ P (GradedModuleCatB.regular 𝒜) (show A from 1) (e • p) ∧
      b • tensorOf φ hφ ψ hψ P (GradedModuleCatB.regular 𝒜) (show A from 1) p =
        tensorOf φ hφ ψ hψ P (GradedModuleCatB.regular 𝒜) (show A from 1) (ψ b • p) := by
  refine ⟨?_, rightAct_tmul _ _ _⟩
  refine Eq.trans ?_ (tmulHom_smul (asRight φ hφ (GradedModuleCatB.regular 𝒜) (show A from 1)) e p)
  refine congrArg (fun c : A => tensorOf φ hφ ψ hψ P (GradedModuleCatB.regular 𝒜) c p) ?_
  show e = unop (φ e) * 1
  rw [mul_one, he]

/-- Property. `M ⊗ P` has the universal property of the tensor product over `A`, `M` being a
right module through the reflection. -/
theorem exists_universal (M : GradedModuleCatB 𝒜) :
    ∃ t : M →+ P.carrier →+ (bimoduleFunctor φ hφ ψ hψ P).obj M,
      (∀ (a : A) (m : M) (p : P.carrier), t (unop (φ a) • m) p = t m (a • p)) ∧
        (∀ (b : B) (m : M) (p : P.carrier), b • t m p = t m (ψ b • p)) ∧
        (∀ x y, ∀ m ∈ M.deg x, ∀ p ∈ P.deg y,
          t m p ∈ ((bimoduleFunctor φ hφ ψ hψ P).obj M).deg (x + y)) ∧
        ∀ (X : Type w) [AddCommGroup X] (β : M →+ P.carrier →+ X),
          (∀ (a : A) (m : M) (p : P.carrier), β (unop (φ a) • m) p = β m (a • p)) →
            ∃! f : (bimoduleFunctor φ hφ ψ hψ P).obj M →+ X, ∀ m p, f (t m p) = β m p := by
  let N : RightGradedModuleCat 𝒜 ℤ := (toRight φ hφ).obj M
  exact ⟨tmulHom (A := A) (M := (N : Type u)) (P := P.carrier),
    fun a m p => tmulHom_smul (M := (N : Type u)) m a p, fun b m p => rightAct_tmul _ _ _,
    fun x y m hm p hp => AddSubgroup.subset_closure ⟨x, y, m, hm, p, hp, rfl, rfl⟩,
    fun X _ β hβ => ⟨BalancedTensorProduct.lift (R := A) (M := (N : Type u)) (N := P.carrier)
      β fun m a p => hβ a m p, fun m p => rfl, fun f hf =>
        balanced_ext (A := A) (M := (N : Type u)) (P := P.carrier) fun m p => hf m p⟩⟩

end Value

section Braiding

variable {I : Type u} (C : CartanDatum I) (D : ℕ) [NeZero D] [Fintype I] [DecidableEq I]
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l))
  (ν : Multiset I)

/-- The graded bimodule `B_w` of a permutation `w` of the red strands, in units of `1 / D`. -/
noncomputable abbrev braidingBimodule :
    RightGradedModuleCat.GradedBimodule (grading C Q D lam ν) (grading C Q D (lam ∘ ⇑w⁻¹) ν) ℤ :=
  FloerLinks.Webster.braidingGradedBimodule C D Q lam w ν

/-- Property. The bimodule of a crossing is `B_w` for the transposition of the two strands. -/
theorem crossingBimodule_eq (i : Fin (l - 1)) :
    crossingBimodule C D Q lam i ν = braidingBimodule C D Q lam (crossingPerm i) ν :=
  rfl

/-- Value. Webster's `B_w(T^λ) = B_w`: the tensor product of the block with the graded bimodule
`B_w` of any permutation is that bimodule, degree by degree. -/
theorem bijective_one_tensor_braiding :
    (Function.Bijective fun p : (braidingBimodule C D Q lam w ν).carrier =>
      tensorOf (TensorProductAlgebra.flipHom Q lam) (unop_flipHom_mem C Q D)
        (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D) (braidingBimodule C D Q lam w ν)
        (GradedModuleCatB.regular (grading C Q D lam ν))
        (show TensorProductAlgebra Q lam ν from 1) p) ∧
      ∀ z, ∀ p ∈ (braidingBimodule C D Q lam w ν).deg z,
        tensorOf (TensorProductAlgebra.flipHom Q lam) (unop_flipHom_mem C Q D)
          (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
          (braidingBimodule C D Q lam w ν) (GradedModuleCatB.regular (grading C Q D lam ν))
          (show TensorProductAlgebra Q lam ν from 1) p ∈
        regularTensorDeg (TensorProductAlgebra.flipHom Q lam) (unop_flipHom_mem C Q D)
          (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
          (braidingBimodule C D Q lam w ν) z :=
  ⟨bijective_one_tensor _ (unop_flipHom_mem C Q D) _ (unop_flipHom_mem C Q D) _
      (TensorProductAlgebra.flip_flip Q lam),
    fun _ _ hp => one_tensor_mem_deg _ (unop_flipHom_mem C Q D) _ (unop_flipHom_mem C Q D) _ hp⟩

/-- Value. Webster's `B_w(P) = e B_w` for the projective `P` of an arrangement `s` with
idempotent `e`: `p ↦ 1 ⊗ p` is bijective and takes `e p` to `e ⊗ p`. -/
theorem tensorOf_idem_braiding (s : StendhalTriple lam ν)
    (p : (braidingBimodule C D Q lam w ν).carrier) :
    let one := fun q => tensorOf (TensorProductAlgebra.flipHom Q lam) (unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D) (braidingBimodule C D Q lam w ν)
      (GradedModuleCatB.regular (grading C Q D lam ν))
      (show TensorProductAlgebra Q lam ν from 1) q
    tensorOf (TensorProductAlgebra.flipHom Q lam) (unop_flipHom_mem C Q D)
        (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
        (braidingBimodule C D Q lam w ν) (GradedModuleCatB.regular (grading C Q D lam ν))
        (show TensorProductAlgebra Q lam ν from TensorProductAlgebra.idem Q lam s) p =
      one (TensorProductAlgebra.idem Q lam s • p) :=
  (tensorOf_idem _ _ _ _ _ _ (TensorProductAlgebra.flip_idem Q lam s) 1 p).1

/-- `B_1` as a bimodule over one block on both sides. -/
noncomputable abbrev braidingOne :
    RightGradedModuleCat.GradedBimodule (grading C Q D lam ν) (grading C Q D lam ν) ℤ :=
  braidingBimodule C D Q lam 1 ν

/-- The straight strands have degree `0`. -/
theorem braidingOneUnit_mem_deg :
    (braidingOneUnit Q lam ν : (braidingOne C D Q lam ν).carrier) ∈
      (braidingOne C D Q lam ν).deg 0 := by
  show braidingOneUnit Q lam ν ∈ BraidingBimodule.degreePiece Q lam 1 ν
    (fun x => WStendhalDiagram.pairDegree (scaledDatum C D) (redPair C D lam) x.2.2) 0
  rw [braidingOneUnit, rawOne, map_sum]
  show BraidingBimodule.mk Q lam 1 ν (LocalWQuotient.mk (∑ a, _)) ∈ _
  rw [map_sum, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hr : WStendhalDiagram.IsReducedFor (1 : Equiv.Perm (Fin l))
      ([] : List (WStendhalDiagram.Piece lam ν)) := isReducedFor_one fun _ h => by simp at h
  rw [toSpan_of (show WStendhalDiagram.IsStack [] a a from rfl) hr]
  exact Submodule.subset_span ⟨_, rfl, rfl⟩

/-- Value. Derived tensoring with `B_1` is the identity, as tensoring with it is: the case
`w = 1` of Webster's functor. -/
theorem isDerivedTensor_braidingOne :
    IsDerivedTensor (braidingOne C D Q lam ν) (𝟭 (ScaledDerivedCategory C Q D lam ν)) := by
  let P := braidingOne C D Q lam ν
  have hfin : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ν) P.carrier) := by
    have := TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) lam ν
    let u : BraidingBimodule Q lam 1 ν := braidingOneUnit Q lam ν
    exact Module.Finite.of_surjective
      ({ toFun := fun a => (a • u : BraidingBimodule Q lam 1 ν)
         map_add' := fun a b => add_smul a b u
         map_smul' := fun r a =>
           (congrArg (fun x : TensorProductAlgebra Q lam ν => x • u) (Algebra.smul_def r a)).trans
             (BraidingBimodule.top_mul_smul _ a u) } :
        TensorProductAlgebra Q lam ν →ₗ[k] RestrictScalars k (TensorProductAlgebra Q lam ν)
          P.carrier) smul_braidingOneUnit_surjective
  refine isDerivedTensor_id P (finiteFreeTensorIso (TensorProductAlgebra.flipHom Q lam)
    (unop_flipHom_mem C Q D) (TensorProductAlgebra.flip_flip Q lam) P
    (u₀ := braidingOneUnit Q lam ν) (braidingOneUnit_mem_deg C D Q lam ν)
    (braidingOneEquiv (Q := Q) (lam := lam) (ν := ν)).symm.toLinearMap
    (fun p => (braidingOneEquiv (Q := Q) (lam := lam) (ν := ν)).apply_symm_apply p) ?_
    op_smul_braidingOneUnit)
  exact (braidingOneEquiv_symm_apply _).trans braidingOneVal_unit

end Braiding

/-! ### Projectives and crossings -/

section Projective

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

/-- Value. Tensoring the projective of an arrangement `t` with a bimodule `P` gives `e(t) P`: a
bijection from `e(t) P` keeps the degrees and the sums and takes the right action, read through
the reflection, to the left one. With `P = B_w` this is Webster's `B_w(P_κ) = e(i, κ) B_w`. -/
theorem tensorWith_projective
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    (t : StendhalTriple ls ν)
    (hM : GradedModuleCatB.isFiniteDimensional k (grading C Q D ls ν)
      (TensorProductAlgebra.projModule (form C D) (symmetrizer C D) Q ls t).obj) :
    ∃ f : P.carrier → ((tensorWith P).obj ⟨_, hM⟩).obj,
      (Function.Bijective fun p : {p : P.carrier // TensorProductAlgebra.idem Q ls t • p = p} =>
          f p.1) ∧
        (∀ z, ∀ p ∈ P.deg z, f p ∈ ((tensorWith P).obj ⟨_, hM⟩).obj.deg z) ∧
        (∀ p q, f (p + q) = f p + f q) ∧
        ∀ (b : TensorProductAlgebra Q ls' ν') (p : P.carrier),
          b • f p = f (TensorProductAlgebra.flipHom Q ls' b • p) :=
  ShortProofs.Webster.bijective_tensorOf_projModule P t

/-- Property. `M ⊗ P` is the tensor product over the first block: `(m, p) ↦ m ⊗ p` is balanced, the
second block acts through `P`, the degrees add, and every balanced map to an abelian group comes
from exactly one map of the tensor product. -/
theorem tensorWith_universal
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    (M : Mod C Q D ls ν) :
    ∃ t : M.obj →+ P.carrier →+ ((tensorWith P).obj M).obj,
      (∀ (a : TensorProductAlgebra Q ls ν) (m : M.obj) (p : P.carrier),
          t (unop (TensorProductAlgebra.flipHom Q ls a) • m) p = t m (a • p)) ∧
        (∀ (b : TensorProductAlgebra Q ls' ν') (m : M.obj) (p : P.carrier),
          b • t m p = t m (TensorProductAlgebra.flipHom Q ls' b • p)) ∧
        (∀ x y, ∀ m ∈ M.obj.deg x, ∀ p ∈ P.deg y,
          t m p ∈ ((tensorWith P).obj M).obj.deg (x + y)) ∧
        ∀ (X : Type w) [AddCommGroup X] (β : M.obj →+ P.carrier →+ X),
          (∀ (a : TensorProductAlgebra Q ls ν) (m : M.obj) (p : P.carrier),
              β (unop (TensorProductAlgebra.flipHom Q ls a) • m) p = β m (a • p)) →
            ∃! f : ((tensorWith P).obj M).obj →+ X, ∀ m p, f (t m p) = β m p :=
  exists_universal _ (unop_flipHom_mem C Q D) _ (unop_flipHom_mem C Q D) P M.obj

/-- Property. Derived tensor products with one bimodule are isomorphic by exactly one natural
isomorphism compatible with the transformations to the termwise functor. -/
theorem existsUnique_iso_of_isDerivedTensor
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    {K K' : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (h : IsDerivedTensor P K) (h' : IsDerivedTensor P K') :
    ∃ (α : (scaledQuasiIso C Q D ls ν).Q ⋙ K ⟶
        termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P) ⋙
          (scaledQuasiIso C Q D ls' ν').Q)
      (α' : (scaledQuasiIso C Q D ls ν).Q ⋙ K' ⟶
        termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P) ⋙
          (scaledQuasiIso C Q D ls' ν').Q),
      ∃! e : K ≅ K', Functor.whiskerLeft (scaledQuasiIso C Q D ls ν).Q e.hom ≫ α' = α := by
  obtain ⟨_, α, hα⟩ := h
  obtain ⟨_, α', hα'⟩ := h'
  have hfac : Functor.whiskerLeft (scaledQuasiIso C Q D ls ν).Q
      (Functor.leftDerivedUnique (LF := K) (LF' := K') (α := α) (α'₂ := α')
        (W := scaledQuasiIso C Q D ls ν)).hom ≫ α' = α := by
    simp [Functor.leftDerivedNatTrans]
  refine ⟨α, α', Functor.leftDerivedUnique (LF := K) (LF' := K') (α := α) (α'₂ := α')
    (W := scaledQuasiIso C Q D ls ν), hfac, fun e he => Iso.ext ?_⟩
  exact Functor.leftDerived_ext (LF := K') (α := α') (W := scaledQuasiIso C Q D ls ν) _ _ _
    (he.trans hfac.symm)

end Projective

section Crossing

variable {k : Type} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)]

open KLR.WStendhalExamples (bare)

/-- Example. For two red strands `ω` of `sl₂` tensoring with the bimodule of their crossing is
not the identity: it moves the projective without black strands to degree `-1`. -/
theorem not_tensorWith_crossing_iso_id :
    let lam : Fin 2 → Fin 1 → ℕ := fun _ _ => 1
    let P : RightGradedModuleCat.GradedBimodule (grading (CartanDatum.typeA 1) Q 2 lam 0)
        (grading (CartanDatum.typeA 1) Q 2 lam 0) ℤ :=
      crossingBimodule (CartanDatum.typeA 1) 2 Q lam (0 : Fin (2 - 1)) 0
    ∃ _ : Module.Finite k (RestrictScalars k
        (TensorProductAlgebra Q lam (0 : Multiset (Fin 1))) P.carrier),
      ¬ Nonempty (tensorWith P ≅ 𝟭 _) := by
  intro lam P
  let x : WStendhalModule.Index lam (crossingPerm (l := 2) 0) (0 : Multiset (Fin 1)) :=
    ⟨_, _, WebsterBraidingSanity.crossing lam 0⟩
  have hfin : Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q lam (0 : Multiset (Fin 1))) P.carrier) :=
    WebsterBraidingSanity.finite_crossingBimodule (CartanDatum.typeA 1) 2 Q lam
  refine ⟨hfin, ShortProofs.Webster.not_nonempty_tensorWith_iso_id P (bare lam) (z := -1)
    (p := BraidingBimodule.mk Q lam (crossingPerm (l := 2) 0) 0
      (LocalWQuotient.mk (WStendhalModule.of x))) ?_ ?_ ?_ ?_⟩
  · rw [TensorProductAlgebra.idem_eq_one_zero]
    exact one_smul _ _
  · exact WebsterBraidingSanity.mk_of_ne_zero Q lam _ x
  · exact (WebsterBraidingSanity.mem_deg_iff (CartanDatum.typeA 1) 2 Q lam (-1) x).2 (by decide)
  · refine (AddSubgroup.eq_bot_iff_forall _).2 fun f hf => Subtype.ext (funext fun u => ?_)
    exact TensorProductAlgebra.eq_zero_of_mem_grading_zero _ _ Q lam (by norm_num) (hf u)

/-- The projective module of an arrangement of one black strand. -/
noncomputable abbrev projOne {lam : Fin 2 → Fin 1 → ℕ}
    (t : StendhalTriple lam ({0} : Multiset (Fin 1))) : Mod (CartanDatum.typeA 1) Q 2 lam {0} :=
  ⟨_, ShortProofs.Webster.isFiniteDimensional_projModule t⟩

/-- Value. For two red strands `ω` of `sl₂` and one black strand on their right, tensoring the
projective of that arrangement with the crossing gives a vector that is not zero in degree `-1`,
with the black strand still on the right. -/
theorem exists_tensorWith_crossing_one_black :
    let lam : Fin 2 → Fin 1 → ℕ := fun _ _ => 1
    let t := KLR.WStendhalExamples.last lam (0 : Fin 1)
    let P := crossingBimodule (CartanDatum.typeA 1) 2 Q lam (0 : Fin (2 - 1)) {0}
    ∃ (_ : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam {0}) P.carrier))
      (x : ((tensorWith P).obj (projOne Q t)).obj),
      x ≠ 0 ∧ x ∈ ((tensorWith P).obj (projOne Q t)).obj.deg (-1) ∧
        TensorProductAlgebra.idem Q (lam ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹)
          (t.relabel (lam ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹)) • x = x := by
  intro lam t P
  have hfin : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ({0} : Multiset _))
      P.carrier) :=
    finite_carrier_crossingBimodule Q (CartanDatum.typeA 1) 2 lam (0 : Fin (2 - 1)) {0}
  refine ⟨hfin, ?_⟩
  have h := KhovanovStudies.WebsterDerived.exists_tensorWith_crossing_projective
    (C := CartanDatum.typeA 1) (D := 2) (0 : Fin (2 - 1)) t
    (WebsterBraidingSanity.stackClass_redCross_ne_zero Q (by show 0 < 1 + 1; omega))
  rwa [show -redPair (CartanDatum.typeA 1) 2 lam (KLRAlgebra.lo (0 : Fin (2 - 1)))
      (KLRAlgebra.hi (0 : Fin (2 - 1))) = -1 by decide] at h

end Crossing

section Composite

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [NeZero D]
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] (lam : Fin 3 → I → ℕ) {i j : Fin (3 - 1)}

/-- Property (Lemma 6.5). For three red strands without black ones, tensoring with one crossing
and then with the other is tensoring with the bimodule `B_w` of the product `w` of the two
transpositions, which is not a transposition. -/
theorem tensorWith_crossing_comp (h : i ≠ j) :
    ∃ (_ : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam (0 : Multiset I))
          (crossingBimodule C D Q lam i 0).carrier))
      (_ : Module.Finite k (RestrictScalars k
          (TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) (0 : Multiset I))
          (crossingBimodule C D Q (lam ∘ ⇑(crossingPerm i)⁻¹) j 0).carrier))
      (_ : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam (0 : Multiset I))
          (braidingBimodule C D Q lam (crossingPerm j * crossingPerm i) 0).carrier)),
      Nonempty (tensorWith (crossingBimodule C D Q lam i 0) ⋙
          tensorWith (crossingBimodule C D Q (lam ∘ ⇑(crossingPerm i)⁻¹) j 0) ≅
        tensorWith (braidingBimodule C D Q lam (crossingPerm j * crossingPerm i) 0)) :=
  ShortProofs.Webster.nonempty_tensorWith_crossing_comp_iso_three lam h

end Composite

section Products

open FurtherTheory.Webster (bijective_composeBraidingTensor_crossing finite_braiding)
open FloerLinks.Webster (algebraMap_smul_braiding bimoduleIsoOfBijective braidingProductHom
  finite_tensorOver prodBimodule tensorWithCompIso tensorWithIso)
open WStendhalDiagram (inversions)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]

/-- Property. Tensoring with two bimodules in turn is tensoring with their tensor product over the
algebra in the middle, with any black strands. -/
theorem nonempty_tensorWith_comp_iso {l l' l'' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}
    {ls'' : Fin l'' → I → ℕ} {ν ν' ν'' : Multiset I}
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    (P' : RightGradedModuleCat.GradedBimodule (grading C Q D ls' ν') (grading C Q D ls'' ν'') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls' ν') P'.carrier)] :
    ∃ _ : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
        (prodBimodule P P').carrier),
      Nonempty (tensorWith P ⋙ tensorWith P' ≅ tensorWith (prodBimodule P P')) :=
  have := finite_tensorOver P P'
  ⟨this, ⟨tensorWithCompIso P P'⟩⟩

variable [Fintype I] [DecidableEq I] [NeZero D] {l : ℕ} {lam : Fin l → I → ℕ} {i : I}

/-- Property (Lemma 6.5). With one black strand, tensoring with the crossing of two neighbouring
red strands and then with `B_τ` is tensoring with the bimodule of the product, if the numbers of
crossings add. -/
theorem tensorWith_crossing_comp_one_black {j : Fin (l - 1)} {τ : Equiv.Perm (Fin l)}
    (hlen : inversions (τ * crossingPerm j) = inversions (crossingPerm j) + inversions τ) :
    ∃ (_ : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ({i} : Multiset I))
          (crossingBimodule C D Q lam j {i}).carrier))
      (_ : Module.Finite k (RestrictScalars k
          (TensorProductAlgebra Q (lam ∘ ⇑(crossingPerm j)⁻¹) ({i} : Multiset I))
          (braidingBimodule C D Q (lam ∘ ⇑(crossingPerm j)⁻¹) τ {i}).carrier))
      (_ : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ({i} : Multiset I))
          (braidingBimodule C D Q lam (τ * crossingPerm j) {i}).carrier)),
      Nonempty (tensorWith (crossingBimodule C D Q lam j {i}) ⋙
          tensorWith (braidingBimodule C D Q (lam ∘ ⇑(crossingPerm j)⁻¹) τ {i}) ≅
        tensorWith (braidingBimodule C D Q lam (τ * crossingPerm j) {i})) := by
  have hfin (μ : Fin l → I → ℕ) (w : Equiv.Perm (Fin l)) : Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q μ ({i} : Multiset I)) (braidingBimodule C D Q μ w {i}).carrier) := by
    have := finite_braiding Q μ w i
    exact Module.Finite.of_surjective
      ({ toFun := fun p => p
         map_add' := fun _ _ => rfl
         map_smul' := fun r p => (algebraMap_smul_braiding Q r p).symm } :
        BraidingBimodule Q μ w {i} →ₗ[k] RestrictScalars k
          (TensorProductAlgebra Q μ ({i} : Multiset I)) (braidingBimodule C D Q μ w {i}).carrier)
      fun p => ⟨p, rfl⟩
  have h₁ := hfin lam (crossingPerm j)
  have h₂ := hfin (lam ∘ ⇑(crossingPerm j)⁻¹) τ
  have h₃ := hfin lam (τ * crossingPerm j)
  let G := braidingBimodule C D Q lam (crossingPerm j) ({i} : Multiset I)
  let H := braidingBimodule C D Q (lam ∘ ⇑(crossingPerm j)⁻¹) τ ({i} : Multiset I)
  let e : prodBimodule G H ≅ braidingBimodule C D Q lam (τ * crossingPerm j) ({i} : Multiset I) :=
    bimoduleIsoOfBijective (braidingProductHom C D Q hlen)
      (bijective_composeBraidingTensor_crossing j hlen)
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ({i} : Multiset I))
    (prodBimodule G H).carrier) := finite_tensorOver G H
  exact ⟨h₁, h₂, h₃, ⟨tensorWithCompIso G H ≪≫ tensorWithIso e⟩⟩

end Products

/-! ### A new black strand -/

section NewStrand

open FurtherTheory.Webster (IsFreeCorner strandBimodule)
open FloerLinks.Webster (BesideStrip projObj)
open TensorProductAlgebra (addStrand addStrand_idem idem idem_mem_grading idem_mul_idem)

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The bimodule of a new black strand has finite dimension. -/
theorem finite_strandBimodule (i : I) :
    Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ν)
      (strandBimodule C D Q lam ν i).carrier) := by
  let ι := addStrand Q lam ν i
  have := TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) lam
    (ν + {i})
  exact Module.Finite.of_surjective
    ({ toFun := fun r => BesideStrip.mk (ι := ι) (ι 1 * r) (by rw [← mul_assoc, ← map_mul, one_mul])
       map_add' := fun a b => BesideStrip.ext (mul_add _ a b)
       map_smul' := fun r a => BesideStrip.ext (by
        show ι 1 * (r • a) = ι (algebraMap k _ r) * (ι 1 * a)
        rw [← mul_assoc, ← map_mul, mul_one, Algebra.algebraMap_eq_smul_one, map_smul,
          smul_mul_assoc, mul_smul_comm]) } :
      TensorProductAlgebra Q lam (ν + {i}) →ₗ[k] RestrictScalars k (TensorProductAlgebra Q lam ν)
        (strandBimodule C D Q lam ν i).carrier)
    fun y => ⟨BesideStrip.val (ι := ι) y, BesideStrip.ext (BesideStrip.one_mul_val y)⟩

/-- Value. The bimodule of a new black strand on the right of all others, which gives Webster's
functor `F_i`, is projective over the algebra with that strand, and tensoring with it takes the
projective of an arrangement to that of the arrangement with the strand added. -/
theorem nonempty_tensorWith_strand_projective_iso (t : StendhalTriple lam ν) (i : I) :
    Module.Projective (TensorProductAlgebra Q lam (ν + {i}))ᵐᵒᵖ
        (strandBimodule C D Q lam ν i).carrier ∧
      ∃ _ : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ν)
          (strandBimodule C D Q lam ν i).carrier),
        Nonempty ((tensorWith (strandBimodule C D Q lam ν i)).obj (projObj C Q D t) ≅
          projObj C Q D (t.addStrand i)) := by
  have hfin := finite_strandBimodule C Q D (lam := lam) (ν := ν) i
  let ι := addStrand Q lam ν i
  refine ⟨inferInstanceAs (Module.Projective _ (BesideStrip ι)), hfin, ?_⟩
  let e := idem Q lam (t.addStrand i)
  have hι : ι (idem Q lam t) = e := addStrand_idem Q lam i t
  have he : e * e = e := idem_mul_idem Q lam _
  let x : (strandBimodule C D Q lam ν i).carrier :=
    BesideStrip.mk (ι := ι) e (by rw [← hι, ← map_mul, one_mul])
  have hx : IsFreeCorner Q t (t.addStrand i) x :=
    { left := BesideStrip.ext ((congrArg (· * e) hι).trans he)
      right := BesideStrip.ext he
      exists_eq := fun p hp => ⟨BesideStrip.val (ι := ι) p, hp.symm.trans
        (BesideStrip.ext (congrArg (· * BesideStrip.val (ι := ι) p) hι))⟩
      idem_mul_eq_zero := fun b hb => congrArg (BesideStrip.val (ι := ι)) hb }
  obtain ⟨f⟩ := FurtherTheory.Webster.nonempty_tensorWith_projObj_iso _ hx (z := 0)
    (idem_mem_grading (form C D) (symmetrizer C D) Q lam (t.addStrand i))
  exact ⟨f.symm ≪≫ ObjectProperty.isoMk _ (GradedModuleCatB.shiftZeroIso _)⟩

end NewStrand

/-! ### One black strand -/

section OneBlack

open FloerLinks.Webster (projObj bimoduleCorner)
open KLRAlgebra (lo hi)
open KhovanovStudies.WebsterDerived (hasUpperResolutions_oneBlack)
open WebsterDerivedSanity (single)
open WStendhalDiagram (inversions)

variable {I k : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D] [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {l : ℕ}
  {lam : Fin l → I → ℕ} {i : I} (hlam : ∀ a, 1 ≤ lam a i)

variable (C D Q) in
include hlam in
/-- Example. Webster's functor `B_j` of the crossing of two neighbouring red strands exists on the
block with one black strand. -/
theorem exists_isDerivedTensor_crossing (j : Fin (l - 1)) :
    ∃ K, IsDerivedTensor (crossingBimodule C D Q lam j ({i} : Multiset I)) K := by
  have := finite_carrier_crossingBimodule Q C D lam j ({i} : Multiset I)
  exact FloerLinks.Webster.exists_isDerivedTensor C Q D (hasUpperResolutions_oneBlack i hlam) _

include hlam in
/-- Property (Proposition 6.7). The functors of a crossing commute with drawing the first black
strand on the right of all others, the functor of tensoring with the bimodule of that strand. -/
theorem nonempty_derivedTensor_strand_crossing_iso (j : Fin (l - 1))
    {F : ScaledDerivedCategory C Q D lam 0 ⥤
      ScaledDerivedCategory C Q D lam (0 + ({i} : Multiset I))}
    (hF : IsDerivedTensor (FurtherTheory.Webster.strandBimodule C D Q lam 0 i) F)
    {F' : ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm j)⁻¹) 0 ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm j)⁻¹) (0 + ({i} : Multiset I))}
    (hF' : IsDerivedTensor
      (FurtherTheory.Webster.strandBimodule C D Q (lam ∘ ⇑(crossingPerm j)⁻¹) 0 i) F')
    {K : ScaledDerivedCategory C Q D lam 0 ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm j)⁻¹) 0}
    (hK : IsDerivedTensor (crossingBimodule C D Q lam j 0) K)
    {L : ScaledDerivedCategory C Q D lam (0 + ({i} : Multiset I)) ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm j)⁻¹) (0 + ({i} : Multiset I))}
    (hL : IsDerivedTensor (crossingBimodule C D Q lam j (0 + ({i} : Multiset I))) L) :
    Nonempty (F ⋙ L ≅ K ⋙ F') :=
  FurtherTheory.Webster.nonempty_strand_crossing_iso hlam j hF hF' hK hL

omit [Fintype I] [DecidableEq I] in
include hlam in
/-- Value. A derived tensor product with a bimodule `P` takes the projective of an arrangement `t`
in homological degree `p` to `e(t) P` in degree `p` alone, piece by piece. -/
theorem finrank_cohomology_derivedTensor_projective {l' : ℕ} {ls' : Fin l' → I → ℕ}
    {ν' : Multiset I}
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D lam ({i} : Multiset I))
      (grading C Q D ls' ν') ℤ)
    {K : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsDerivedTensor P K) (t : StendhalTriple lam ({i} : Multiset I))
    (s : StendhalTriple ls' ν') (p n j : ℤ) :
    Module.finrank k ((cohomology C Q D ls' s n j).obj (K.obj
      ((scaledQuasiIso C Q D lam _).Q.obj (single C Q D (projObj C Q D t) p)))) =
      if n = p then Module.finrank k (bimoduleCorner P t s j) else 0 := by
  obtain ⟨_, -⟩ := id hK
  have hres := hasUpperResolutions_oneBlack (C := C) (Q := Q) (D := D) i hlam
  by_cases hn : n = p
  · rw [if_pos hn, hn]
    exact KhovanovStudies.WebsterDerived.finrank_cohomology_derivedTensor_projObj hres hK t s p j _
  · rw [if_neg hn]
    exact @Module.finrank_zero_of_subsingleton k _ _ _ _ _
      (ModuleCat.isZero_iff_subsingleton.1
        (KhovanovStudies.WebsterDerived.isZero_cohomology_derivedTensor_projObj hres hK t s hn j _))

variable (hD : (D : ℤ) = C.index)

variable (Q) in
include hlam hD in
/-- Example. So does the functor `B_w` of every permutation `w` of the red strands. -/
theorem exists_isDerivedTensor_braiding (w : Equiv.Perm (Fin l)) :
    ∃ K, IsDerivedTensor (braidingBimodule C D Q lam w ({i} : Multiset I)) K := by
  rw [braidingBimodule, ← FurtherTheory.Webster.braidingBimodule_eq _ _ _ hD]
  exact FurtherTheory.Webster.exists_isDerivedTensor_braiding hD Q w hlam

include hlam hD in
/-- Property (Lemma 6.5). The functor `B_σ` followed by `B_τ` is `B_(τσ)` if the numbers of
crossings add. -/
theorem nonempty_derivedTensor_braiding_comp_iso {σ τ : Equiv.Perm (Fin l)}
    (hlen : inversions (τ * σ) = inversions σ + inversions τ)
    {K₁ : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑σ⁻¹) {i}}
    (h₁ : IsDerivedTensor (braidingBimodule C D Q lam σ {i}) K₁)
    {K₂ : ScaledDerivedCategory C Q D (lam ∘ ⇑σ⁻¹) ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(τ * σ)⁻¹) {i}}
    (h₂ : IsDerivedTensor (braidingBimodule C D Q (lam ∘ ⇑σ⁻¹) τ {i}) K₂)
    {K : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(τ * σ)⁻¹) {i}}
    (h : IsDerivedTensor (braidingBimodule C D Q lam (τ * σ) {i}) K) :
    Nonempty (K₁ ⋙ K₂ ≅ K) := by
  rw [braidingBimodule, ← FurtherTheory.Webster.braidingBimodule_eq _ _ _ hD] at h₁ h₂ h
  exact FurtherTheory.Webster.nonempty_braiding_comp_iso hD hlam hlen h₁ h₂ h

include hlam hD in
/-- Value (Corollary 6.8). If the black strand of an arrangement is not between the two crossing
strands, as at the far right, the functor `B_j` takes its projective to the projective of the same
arrangement with the degrees shifted by `⟨λ_j, λ_(j + 1)⟩`. -/
theorem nonempty_derivedTensor_crossing_projective_iso {j : Fin (l - 1)}
    {K : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm j)⁻¹) {i}}
    (hK : IsDerivedTensor (crossingBimodule C D Q lam j {i}) K)
    {t : StendhalTriple lam ({i} : Multiset I)} (ht : t.kappa (lo j) = t.kappa (hi j)) (p : ℤ) :
    Nonempty (K.obj ((scaledQuasiIso C Q D lam _).Q.obj (single C Q D (projObj C Q D t) p)) ≅
      (shift C Q D _ _ (redPair C D lam (lo j) (hi j)) 0).obj ((scaledQuasiIso C Q D _ _).Q.obj
        (single C Q D (projObj C Q D (t.relabel (lam ∘ ⇑(crossingPerm j)⁻¹))) p))) := by
  rw [← FurtherTheory.Webster.braidingBimodule_crossingPerm hD] at hK
  exact FurtherTheory.Webster.nonempty_crossing_projObj_iso hD hlam ht hK
    (FurtherTheory.Webster.redPair_eq hD _ _) p

end OneBlack

/-! ### Over the dual numbers -/

section Tor

open KhovanovStudies.WebsterDerived
open TensorProductAlgebra (trivialOne)

variable {I : Type u} (C : CartanDatum I) {k : Type u} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [NeZero D] [Fact (IsParameterPolynomials C Q)]
  (lam : Fin 1 → I → ℕ) (i : I) (hlam : lam 0 i = 2)

/-- Value. Over `k[y]/(y²)` a derived tensor product with the trivial bimodule takes `k` to
`k ⊗^L k`: not zero in the bidegree `(-p, 2 d_i p)` for each `p ≥ 0` and zero in positive
homological degree. -/
theorem cohomology_derivedTensor_trivial
    {K : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D lam ({i} : Multiset I)}
    (hK : IsDerivedTensor (trivialBimodule C Q D lam i hlam) K) :
    let M := (scaledQuasiIso C Q D lam _).Q.obj (WebsterDerivedSanity.single C Q D
      (trivialOne (form C D) (symmetrizer C D) Q lam i hlam) 0)
    (∀ p : ℕ, ¬ IsZero ((cohomology C Q D lam (StendhalTriple.oneRight lam i) (-(p : ℤ))
        (2 * symmetrizer C D i * p)).obj (K.obj M))) ∧
      ∀ (n : ℤ), 0 < n → ∀ s j, IsZero ((cohomology C Q D lam s n j).obj (K.obj M)) := by
  obtain ⟨_, hK'⟩ := hK
  obtain ⟨h₁, h₂, -⟩ :=
    WebsterDerivedSanity.cohomology_leftDerived_trivialTensor C Q D lam i hlam hK'
  exact ⟨h₁, h₂⟩

include hlam in
/-- Example. A derived tensor product exists that, composed with the localisation, is not the
termwise tensor product. -/
theorem exists_isDerivedTensor_ne_termwise :
    ∃ (P : RightGradedModuleCat.GradedBimodule (grading C Q D lam ({i} : Multiset I))
        (grading C Q D lam ({i} : Multiset I)) ℤ)
      (_ : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ({i} : Multiset I))
        P.carrier))
      (K : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤
        ScaledDerivedCategory C Q D lam ({i} : Multiset I)),
      IsDerivedTensor P K ∧ IsEmpty ((scaledQuasiIso C Q D lam ({i} : Multiset I)).Q ⋙ K ≅
        termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P) ⋙
          (scaledQuasiIso C Q D lam ({i} : Multiset I)).Q) := by
  obtain ⟨K, hK⟩ := exists_isDerivedTensor_trivial C Q D lam i hlam
  refine ⟨_, inferInstance, K, hK, ⟨fun τ => ?_⟩⟩
  obtain ⟨_, hK'⟩ := hK
  obtain ⟨h₁, -, h₃⟩ :=
    WebsterDerivedSanity.cohomology_leftDerived_trivialTensor C Q D lam i hlam hK'
  refine h₁ 1 (IsZero.of_iso (h₃ (-((1 : ℕ) : ℤ)) (by norm_num)
    (StendhalTriple.oneRight lam i) (2 * symmetrizer C D i * ((1 : ℕ) : ℤ))) ?_)
  exact (cohomology C Q D lam _ _ _).mapIso (τ.app (WebsterDerivedSanity.single C Q D
    (trivialOne (form C D) (symmetrizer C D) Q lam i hlam) 0))

end Tor

end FoamCat.WebsterDerivedTensorSanity

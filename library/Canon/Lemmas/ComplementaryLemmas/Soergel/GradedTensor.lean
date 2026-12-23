import Canon.Lemmas.ComplementaryLemmas.Soergel.FiniteSums
import Canon.RepresentationTheory.Soergel.Hochschild

/-!
# Tensor products and direct sums of graded bimodules

The tensor product `N ⊗ E` of a graded bimodule with a module over the ground ring, a functor of
`E`, and the direct sum of a family of graded bimodules. For finite free modules `E z`, almost all
zero, the sum of the `b (y z) ⊗ E z` is a finite direct sum of members of the family `b`.
-/

universe u v

open CategoryTheory Limits Module TensorProduct DirectSum
open scoped GradedBimodule

namespace ComplementaryLemmas.GradedTensor

/-- A family of subgroups that span a group is an internal direct sum as soon as there are
projections: maps that fix the elements of one piece and kill those of the others. -/
theorem isInternal_of_projections {G : Type*} [AddCommGroup G] {A : ℤ → AddSubgroup G}
    (q : ℤ → G →+ G) (h₁ : ∀ i, ∀ x ∈ A i, q i x = x) (h₂ : ∀ i j, i ≠ j → ∀ x ∈ A j, q i x = 0)
    (h₃ : ⨆ i, A i = ⊤) : DirectSum.IsInternal A := by
  have key (x : ⨁ i, A i) (j : ℤ) : q j (DirectSum.coeAddMonoidHom A x) = x j := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i a =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases h : j = i
      · subst h
        rw [h₁ _ _ a.2, DirectSum.of_eq_same]
      · rw [h₂ _ _ h _ a.2, DirectSum.of_eq_of_ne _ _ _ h, ZeroMemClass.coe_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply, AddSubgroup.coe_add]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun j ↦ Subtype.ext ?_, ?_⟩
  · rw [← key, hx, map_zero]
    rfl
  · refine AddMonoidHom.range_eq_top.1 (top_le_iff.1 (h₃ ▸ iSup_le fun i x hx ↦ ?_))
    exact ⟨DirectSum.of (fun i ↦ A i) i ⟨x, hx⟩, DirectSum.coeAddMonoidHom_of A i ⟨x, hx⟩⟩

variable {k : Type*} {R : Type u} [CommRing k] [Ring R] [Algebra k R]
  {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜]

/-- The projection of a graded bimodule to one piece is linear over the ground ring. -/
theorem exists_projection (N : GradedBimodule.{u, v} 𝒜) (i : ℤ) :
    ∃ p : N.bimod →ₗ[k] N.bimod, (∀ n, p n ∈ N.grading i) ∧ (∀ n ∈ N.grading i, p n = n) ∧
      ∀ j, i ≠ j → ∀ n ∈ N.grading j, p n = 0 := by
  let := N.isGrading.isInternal.chooseDecomposition
  have hk (c : k) {j : ℤ} {n : N.bimod} (hn : n ∈ N.grading j) : c • n ∈ N.grading j := by
    have h := N.isGrading.left_mem (SetLike.algebraMap_mem_graded 𝒜 c) hn
    rwa [zero_add, ← Algebra.TensorProduct.algebraMap_apply, algebraMap_smul] at h
  refine ⟨{ toFun := fun n ↦ DirectSum.decompose N.grading n i
            map_add' := fun x y ↦ by rw [DirectSum.decompose_add]; rfl
            map_smul' := fun c n ↦ GradedBimodule.decompose_map N.grading N.grading
              (DistribSMul.toAddMonoidHom N.bimod c) (hk c) n i },
    fun n ↦ SetLike.coe_mem _, fun n hn ↦ DirectSum.decompose_of_mem_same _ hn,
    fun j hj n hn ↦ DirectSum.decompose_of_mem_ne _ hn hj.symm⟩

/-- The tensor product of a graded bimodule with a module over the ground ring is graded by the
degree of the first factor. -/
theorem isGrading_tensor (N : GradedBimodule.{u, v} 𝒜) (E : Type v) [AddCommGroup E] [Module k E] :
    Bimodule.IsGrading 𝒜 (ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (N.bimod ⊗[k] E)) fun i ↦
      AddSubgroup.closure {x | ∃ n ∈ N.grading i, ∃ e : E, n ⊗ₜ[k] e = x} where
  isInternal := by
    choose p hp h₁ h₂ using exists_projection N
    refine isInternal_of_projections (fun i ↦ ((p i).rTensor E).toAddMonoidHom)
      (fun i x hx ↦ ?_) (fun i j hij x hx ↦ ?_) ((AddSubgroup.eq_top_iff' _).2 fun x ↦ ?_)
    · induction hx using AddSubgroup.closure_induction with
      | mem x hx => obtain ⟨n, hn, e, rfl⟩ := hx; exact congrArg (· ⊗ₜ[k] e) (h₁ i n hn)
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | neg x _ hx => rw [map_neg, hx]
    · induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨n, hn, e, rfl⟩ := hx
        exact (congrArg (· ⊗ₜ[k] e) (h₂ i j hij n hn)).trans (TensorProduct.zero_tmul _ _)
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | neg x _ hx => rw [map_neg, hx, neg_zero]
    · induction x using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | add x y hx hy => exact add_mem hx hy
      | tmul n e =>
        let := N.isGrading.isInternal.chooseDecomposition
        induction n using DirectSum.Decomposition.inductionOn N.grading with
        | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
        | add m n hm hn => rw [TensorProduct.add_tmul]; exact add_mem hm hn
        | @homogeneous i n =>
          exact AddSubgroup.mem_iSup_of_mem i (AddSubgroup.subset_closure ⟨n, n.2, e, rfl⟩)
  left_mem {i j r x} hr hx := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨n, hn, e, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨_, N.isGrading.left_mem hr hn, e, rfl⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | neg x _ hx => rw [smul_neg]; exact neg_mem hx
  right_mem {i j r x} hr hx := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨n, hn, e, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨_, N.isGrading.right_mem hr hn, e, rfl⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | neg x _ hx => rw [smul_neg]; exact neg_mem hx

/-- An additive map out of a tensor product maps a graded piece into a subgroup as soon as it maps
the pure tensors there. -/
theorem map_mem_of_tmul {N : GradedBimodule.{u, v} 𝒜} {E : Type v} [AddCommGroup E] [Module k E]
    {G : Type*} [AddCommGroup G] (f : N.bimod ⊗[k] E →+ G) (H : AddSubgroup G) {i : ℤ}
    (h : ∀ n ∈ N.grading i, ∀ e : E, f (n ⊗ₜ e) ∈ H) {x : N.bimod ⊗[k] E}
    (hx : x ∈ AddSubgroup.closure {x | ∃ n ∈ N.grading i, ∃ e : E, n ⊗ₜ[k] e = x}) : f x ∈ H := by
  refine (AddSubgroup.closure_le (H.comap f)).2 ?_ hx
  rintro _ ⟨n, hn, e, rfl⟩
  exact h n hn e

/-- The direct sum of graded bimodules is graded by the families of elements of one degree. -/
theorem isGrading_directSum {I : Type v} (N : I → GradedBimodule.{u, v} 𝒜) :
    Bimodule.IsGrading 𝒜 (ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (⨁ z, (N z).bimod)) fun i ↦
      ⨅ z, ((N z).grading i).comap
        (DirectSum.component (R ⊗[k] Rᵐᵒᵖ) I (fun z ↦ (N z).bimod) z).toAddMonoidHom where
  isInternal := by
    classical
    choose p hp h₁ h₂ using fun z ↦ exists_projection (N z)
    refine isInternal_of_projections
      (fun i ↦ DFinsupp.mapRange.addMonoidHom fun z ↦ (p z i).toAddMonoidHom)
      (fun i x hx ↦ ?_) (fun i j hij x hx ↦ ?_) ((AddSubgroup.eq_top_iff' _).2 fun x ↦ ?_)
    · exact DFinsupp.ext fun z ↦ h₁ z i _ (AddSubgroup.mem_iInf.1 hx z)
    · exact DFinsupp.ext fun z ↦ h₂ z i j hij _ (AddSubgroup.mem_iInf.1 hx z)
    · induction x using DirectSum.induction_on with
      | zero => exact zero_mem _
      | add x y hx hy => exact add_mem hx hy
      | of z n =>
        let := (N z).isGrading.isInternal.chooseDecomposition
        induction n using DirectSum.Decomposition.inductionOn (N z).grading with
        | zero => rw [map_zero]; exact zero_mem _
        | add m n hm hn => rw [map_add]; exact add_mem hm hn
        | @homogeneous i n =>
          refine AddSubgroup.mem_iSup_of_mem i (AddSubgroup.mem_iInf.2 fun y ↦ ?_)
          change DirectSum.of (fun z ↦ (N z).bimod) z n.1 y ∈ (N y).grading i
          by_cases h : y = z
          · subst h
            rw [DirectSum.of_eq_same]
            exact n.2
          · rw [DirectSum.of_eq_of_ne _ _ _ h]
            exact zero_mem _
  left_mem hr hx := AddSubgroup.mem_iInf.2 fun z ↦
    (N z).isGrading.left_mem hr (AddSubgroup.mem_iInf.1 hx z)
  right_mem hr hx := AddSubgroup.mem_iInf.2 fun z ↦
    (N z).isGrading.right_mem hr (AddSubgroup.mem_iInf.1 hx z)

/-- `E ↦ N ⊗ E`: the tensor product of a graded bimodule `N` with a module `E` over the ground ring.
The bimodule acts through `N`, and `n ⊗ e` has the degree of `n`. -/
noncomputable def tensor (N : GradedBimodule.{u, v} 𝒜) :
    ModuleCat.{v} k ⥤ GradedBimodule.{u, v} 𝒜 where
  obj E :=
    { bimod := ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (N.bimod ⊗[k] E)
      grading := fun i ↦ AddSubgroup.closure {x | ∃ n ∈ N.grading i, ∃ e : E, n ⊗ₜ[k] e = x}
      isGrading := isGrading_tensor N E }
  map φ :=
    { hom := ModuleCat.ofHom (AlgebraTensorModule.map LinearMap.id φ.hom)
      map_mem := map_mem_of_tmul
        (AlgebraTensorModule.map LinearMap.id φ.hom).toAddMonoidHom _ fun n hn e ↦ by
          exact AddSubgroup.subset_closure ⟨n, hn, φ.hom e, rfl⟩ }
  map_id E := GradedBimodule.Hom.ext (ModuleCat.hom_ext AlgebraTensorModule.map_id)
  map_comp φ ψ := GradedBimodule.Hom.ext (ModuleCat.hom_ext
    (AlgebraTensorModule.map_comp (R := k) LinearMap.id LinearMap.id ψ.hom φ.hom))

/-- The direct sum of a family of graded bimodules: an element is of degree `i` if its components
are. -/
noncomputable def directSum {I : Type v} (N : I → GradedBimodule.{u, v} 𝒜) :
    GradedBimodule.{u, v} 𝒜 where
  bimod := ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (⨁ z, (N z).bimod)
  grading i := ⨅ z, ((N z).grading i).comap
    (DirectSum.component (R ⊗[k] Rᵐᵒᵖ) I (fun z ↦ (N z).bimod) z).toAddMonoidHom
  isGrading := isGrading_directSum N

/-- The direct sum of a family of functors to graded bimodules. -/
noncomputable def directSumFunctor {C : Type*} [Category C] {I : Type v}
    (F : I → C ⥤ GradedBimodule.{u, v} 𝒜) : C ⥤ GradedBimodule.{u, v} 𝒜 where
  obj X := directSum fun z ↦ (F z).obj X
  map f :=
    { hom := ModuleCat.ofHom (DirectSum.lmap fun z ↦ ((F z).map f).hom.hom)
      map_mem := fun hx ↦ AddSubgroup.mem_iInf.2 fun z ↦
        ((F z).map f).map_mem (AddSubgroup.mem_iInf.1 hx z) }
  map_id X := GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    DFinsupp.ext fun z ↦ congrArg (fun g : (F z).obj X ⟶ (F z).obj X ↦ g.hom.hom _)
      ((F z).map_id X)))
  map_comp {X _ Y} f g := GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    DFinsupp.ext fun z ↦ congrArg (fun g : (F z).obj X ⟶ (F z).obj Y ↦ g.hom.hom _)
      ((F z).map_comp f g)))

/-- Graded bimodules have finite biproducts. -/
theorem hasFiniteBiproducts : HasFiniteBiproducts (GradedBimodule.{u, v} 𝒜) :=
  HasFiniteBiproducts.of_hasFiniteProducts

attribute [local instance] hasFiniteBiproducts

/-- `N ⟶ N ⊗ E`, `n ↦ n ⊗ e`, for `e ∈ E`. -/
noncomputable def tensorIncl (N : GradedBimodule.{u, v} 𝒜) (E : ModuleCat.{v} k) :
    E →ₗ[k] (N ⟶ (tensor N).obj E) where
  toFun e :=
    { hom := ModuleCat.ofHom
        { toFun := fun n ↦ n ⊗ₜ[k] e
          map_add' := fun m n ↦ TensorProduct.add_tmul m n e
          map_smul' := fun _ _ ↦ rfl }
      map_mem := fun hn ↦ AddSubgroup.subset_closure ⟨_, hn, e, rfl⟩ }
  map_add' e e' := GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun n ↦
    TensorProduct.tmul_add n e e'))
  map_smul' c e := GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun n ↦
    (TensorProduct.tmul_smul c n e).trans (algebraMap_smul (R ⊗[k] Rᵐᵒᵖ) c (n ⊗ₜ[k] e)).symm))

/-- Maps out of `N ⊗ E` are determined on the `n ⊗ e`. -/
theorem tensor_hom_ext {N X : GradedBimodule.{u, v} 𝒜} {E : ModuleCat.{v} k}
    {f g : (tensor N).obj E ⟶ X} (h : ∀ e, tensorIncl N E e ≫ f = tensorIncl N E e ≫ g) :
    f = g :=
  GradedBimodule.Hom.ext (ModuleCat.hom_ext (AlgebraTensorModule.ext fun n e ↦
    congrArg (fun φ : N ⟶ X ↦ φ.hom.hom n) (h e)))

/-- `N ⊗ E ⟶ N`, `n ⊗ e ↦ φ(e) n`. -/
noncomputable def tensorProj (N : GradedBimodule.{u, v} 𝒜) {E : ModuleCat.{v} k} (φ : Dual k E) :
    (tensor N).obj E ⟶ N where
  hom := ModuleCat.ofHom ((AlgebraTensorModule.rid k (R ⊗[k] Rᵐᵒᵖ) N.bimod).toLinearMap ∘ₗ
    AlgebraTensorModule.map LinearMap.id φ)
  map_mem := map_mem_of_tmul
    ((AlgebraTensorModule.rid k (R ⊗[k] Rᵐᵒᵖ) N.bimod).toLinearMap ∘ₗ
      AlgebraTensorModule.map LinearMap.id φ).toAddMonoidHom _ fun n hn e ↦ by
    have h := N.isGrading.left_mem (SetLike.algebraMap_mem_graded 𝒜 (φ e)) hn
    rwa [zero_add, ← Algebra.TensorProduct.algebraMap_apply, algebraMap_smul] at h

/-- The inclusion of a summand. -/
noncomputable def sumIncl {I : Type v} [DecidableEq I] (N : I → GradedBimodule.{u, v} 𝒜) (z : I) :
    N z ⟶ directSum N where
  hom := ModuleCat.ofHom (DirectSum.lof (R ⊗[k] Rᵐᵒᵖ) I (fun z ↦ (N z).bimod) z)
  map_mem {i n} hn := AddSubgroup.mem_iInf.2 fun y ↦ by
    change DirectSum.of (fun z ↦ (N z).bimod) z n y ∈ (N y).grading i
    by_cases h : y = z
    · subst h
      rwa [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      exact zero_mem _

/-- The projection to a summand. -/
noncomputable def sumProj {I : Type v} (N : I → GradedBimodule.{u, v} 𝒜) (z : I) :
    directSum N ⟶ N z where
  hom := ModuleCat.ofHom (DirectSum.component (R ⊗[k] Rᵐᵒᵖ) I (fun z ↦ (N z).bimod) z)
  map_mem hx := AddSubgroup.mem_iInf.1 hx z

/-- Maps out of a direct sum are determined on the summands. -/
theorem directSum_hom_ext {I : Type v} [DecidableEq I] {N : I → GradedBimodule.{u, v} 𝒜}
    {X : GradedBimodule.{u, v} 𝒜} {f g : directSum N ⟶ X}
    (h : ∀ z, sumIncl N z ≫ f = sumIncl N z ≫ g) : f = g :=
  GradedBimodule.Hom.ext (ModuleCat.hom_ext (DirectSum.linearMap_ext _ fun z ↦ LinearMap.ext fun n ↦
    congrArg (fun φ : N z ⟶ X ↦ φ.hom.hom n) (h z)))

/-- The inclusion of a summand followed by the projection to it. -/
theorem sumIncl_sumProj {I : Type v} [DecidableEq I] (N : I → GradedBimodule.{u, v} 𝒜) (z : I) :
    sumIncl N z ≫ sumProj N z = 𝟙 (N z) :=
  GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun n ↦
    DirectSum.of_eq_same (β := fun z ↦ (N z).bimod) z n))

/-- The inclusion of a summand followed by the projection to another one. -/
theorem sumIncl_sumProj_ne {I : Type v} [DecidableEq I] (N : I → GradedBimodule.{u, v} 𝒜) {z y : I}
    (h : z ≠ y) : sumIncl N z ≫ sumProj N y = 0 :=
  GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun n ↦
    DirectSum.of_eq_of_ne (β := fun z ↦ (N z).bimod) z y n h.symm))

/-- `n ↦ n ⊗ e` followed by `n ⊗ e ↦ φ(e) n`. -/
theorem tensorIncl_tensorProj (N : GradedBimodule.{u, v} 𝒜) {E : ModuleCat.{v} k} (e : E)
    (φ : Dual k E) : tensorIncl N E e ≫ tensorProj N φ = φ e • 𝟙 N :=
  GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun n ↦
    (algebraMap_smul (R ⊗[k] Rᵐᵒᵖ) (φ e) n).symm))

/-- A direct sum of graded bimodules `b (y z) ⊗ E z`, with `E z` finite free and almost always zero,
is a finite direct sum of members of the family `b`. -/
theorem finiteSums_directSum {W : Type*} (b : W → GradedBimodule.{u, v} 𝒜) {X : Set W}
    {I : Type v} (y : I → W) (hy : ∀ z, y z ∈ X) (E : I → ModuleCat.{v} k)
    (h₁ : ∀ z, Module.Free k (E z)) (h₂ : ∀ z, Module.Finite k (E z))
    (h₃ : {z | Nontrivial (E z)}.Finite) :
    Soergel.finiteSums b X (directSum fun z ↦ (tensor (b (y z))).obj (E z)) := by
  classical
  have := h₃.to_subtype
  let β (z : I) := Module.Free.chooseBasis k (E z)
  let N := fun z ↦ (tensor (b (y z))).obj (E z)
  refine ComplementaryLemmas.FiniteSums.finiteSums_of_bicone b
    (J := Σ z : {z | Nontrivial (E z)}, Module.Free.ChooseBasisIndex k (E z)) (fun j ↦ y j.1)
    (fun j ↦ hy _)
    { pt := directSum N
      ι := fun j ↦ tensorIncl _ _ (β j.1 j.2) ≫ sumIncl N j.1
      π := fun j ↦ sumProj N j.1 ≫ tensorProj _ ((β j.1).coord j.2)
      ι_π := ?_ } fun f g h ↦ directSum_hom_ext fun z ↦ tensor_hom_ext fun e ↦ ?_
  · rintro ⟨z, i⟩ ⟨z', i'⟩
    rw [Category.assoc]
    by_cases hz : z = z'
    · subst hz
      rw [← Category.assoc (sumIncl N z), sumIncl_sumProj, Category.id_comp, tensorIncl_tensorProj,
        Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
      by_cases hi : i = i'
      · subst hi
        rw [if_pos rfl, dif_pos rfl, one_smul, eqToHom_refl]
      · have h : (⟨z, i⟩ : Σ z : {z | Nontrivial (E z)}, Module.Free.ChooseBasisIndex k (E z)) ≠
          ⟨z, i'⟩ := fun h ↦ hi (eq_of_heq (Sigma.mk.inj h).2)
        rw [if_neg hi, zero_smul, dif_neg h]
    · rw [dif_neg fun h ↦ hz (congrArg Sigma.fst h), ← Category.assoc (sumIncl N z),
        sumIncl_sumProj_ne N fun h ↦ hz (Subtype.ext h), zero_comp, comp_zero]
  · let F (f : directSum N ⟶ directSum N) : E z →ₗ[k] (b (y z) ⟶ directSum N) :=
      Linear.rightComp k (b (y z)) (sumIncl N z ≫ f) ∘ₗ tensorIncl (b (y z)) (E z)
    suffices F f = F g from LinearMap.congr_fun this e
    by_cases hz : Nontrivial (E z)
    · exact (β z).ext fun i ↦
        (Category.assoc _ _ _).symm.trans ((h ⟨⟨z, hz⟩, i⟩).trans (Category.assoc _ _ _))
    · have := not_nontrivial_iff_subsingleton.1 hz
      exact Subsingleton.elim _ _

/-- The direct sum of the `N z ⊗ E z` is not zero if some `N x` is not zero and some `E x` has an
element with a coordinate equal to one. -/
theorem not_isZero_directSum {I : Type v} (N : I → GradedBimodule.{u, v} 𝒜)
    (E : I → ModuleCat.{v} k) (x : I) (hN : ¬ IsZero (N x)) {e : E x} {φ : Dual k (E x)} (h : φ e = 1) :
    ¬ IsZero (directSum fun z ↦ (tensor (N z)).obj (E z)) := by
  classical
  intro h₀
  let T := fun z ↦ (tensor (N z)).obj (E z)
  have h₁ : (tensorIncl (N x) (E x) e ≫ sumIncl T x) ≫ sumProj T x ≫ tensorProj (N x) φ =
      𝟙 (N x) := by
    rw [Category.assoc, ← Category.assoc (sumIncl T x), sumIncl_sumProj, Category.id_comp,
      tensorIncl_tensorProj, h, one_smul]
  exact hN ((IsZero.iff_id_eq_zero _).2 (h₁.symm.trans
    ((congrArg (· ≫ _) (h₀.eq_of_tgt _ 0)).trans zero_comp)))

/-- If `E x` is a line and the other `E z` are zero, the direct sum of the `N z ⊗ E z` is `N x`. -/
theorem nonempty_directSum_iso {I : Type v} (N : I → GradedBimodule.{u, v} 𝒜)
    (E : I → ModuleCat.{v} k) (x : I) (e : E x ≃ₗ[k] k) (h : ∀ z, z ≠ x → Subsingleton (E z)) :
    Nonempty (directSum (fun z ↦ (tensor (N z)).obj (E z)) ≅ N x) := by
  classical
  let T := fun z ↦ (tensor (N z)).obj (E z)
  have h₁ : (tensorIncl (N x) (E x) (e.symm 1) ≫ sumIncl T x) ≫
      sumProj T x ≫ tensorProj (N x) e.toLinearMap = 𝟙 (N x) := by
    rw [Category.assoc, ← Category.assoc (sumIncl T x), sumIncl_sumProj, Category.id_comp,
      tensorIncl_tensorProj, LinearEquiv.coe_coe, e.apply_symm_apply, one_smul]
  refine ⟨⟨sumProj T x ≫ tensorProj (N x) e.toLinearMap,
    tensorIncl (N x) (E x) (e.symm 1) ≫ sumIncl T x, ?_, h₁⟩⟩
  refine directSum_hom_ext fun z ↦ tensor_hom_ext fun v ↦ ?_
  let F (f : directSum T ⟶ directSum T) : E z →ₗ[k] (N z ⟶ directSum T) :=
    Linear.rightComp k (N z) (sumIncl T z ≫ f) ∘ₗ tensorIncl (N z) (E z)
  suffices F _ = F _ from LinearMap.congr_fun this v
  by_cases hz : z = x
  · subst hz
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨c, rfl⟩ := e.symm.surjective v
    rw [← mul_one c, ← smul_eq_mul, map_smul, map_smul, map_smul]
    refine congrArg (c • ·) ?_
    change tensorIncl (N z) (E z) (e.symm 1) ≫ sumIncl T z ≫ _ =
      tensorIncl (N z) (E z) (e.symm 1) ≫ sumIncl T z ≫ 𝟙 _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc _ (sumIncl T z), h₁, Category.id_comp,
      Category.comp_id]
  · have := h z hz
    exact Subsingleton.elim _ _

end ComplementaryLemmas.GradedTensor

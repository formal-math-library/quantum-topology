import Canon.Lemmas.CategoryTheory.FibreFunctor.Elements
import Canon.Lemmas.ExteriorAlgebra.Comultiplication
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.RingTheory.Flat.Basic

/-!
# Exterior powers of an object seen through a fibre functor

Let `C` be an abelian symmetric monoidal category with a faithful, right exact, braided additive
functor `F` to vector spaces over a field of characteristic zero, and let `X` have
finite-dimensional image `V`. For every `j` there are objects `P`, `Q` of `C` that `F` takes to
`⋀ʲ V` and `⋀ʲ⁺¹ V`, with morphisms `P ⊗ X ⟶ Q` and `Q ⟶ P ⊗ X` that become multiplication by a
vector and splitting off the last vector (`exists_exteriorStage`). The next `Q` is a cokernel of
a symmetrisation.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.FibreFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Braided] {X : C} {I : Type*} [Fintype I]
  (e : Module.Basis I k (F.obj X))

/-- `(P, Q, m, d)` is a stage `j` of the exterior powers of `X`: through `a` and `b` the vector
spaces `F P` and `F Q` are `⋀ʲ V` and `⋀ʲ⁺¹ V`, `m` is multiplication by a vector on the right and
`d` splits off the last vector. -/
structure IsExteriorStage (j : ℕ) (P Q : C) (m : P ⊗ X ⟶ Q) (d : Q ⟶ P ⊗ X)
    (a : F.obj P →ₗ[k] ExteriorAlgebra k (F.obj X))
    (b : F.obj Q →ₗ[k] ExteriorAlgebra k (F.obj X)) : Prop where
  injective_left : Function.Injective a
  injective_right : Function.Injective b
  range_left : LinearMap.range a = ⋀[k]^j (F.obj X)
  range_right : LinearMap.range b = ⋀[k]^(j + 1) (F.obj X)
  map_mul : ∀ p v, b ((F.map m).hom (tensorImage F P X p v)) = a p * ExteriorAlgebra.ι k v
  map_split : ∀ q, ExteriorAlgebra.splitLast e (b q) =
    (a.rTensor (F.obj X)) (tensorSplit F P X ((F.map d).hom q))

/-- The exchange of the last two factors of `(P ⊗ X) ⊗ X`. -/
noncomputable def swapLast (P X : C) : (P ⊗ X) ⊗ X ⟶ (P ⊗ X) ⊗ X :=
  (α_ P X X).hom ≫ P ◁ (β_ X X).hom ≫ (α_ P X X).inv

/-- The image of `swapLast` exchanges the last two vectors. -/
theorem map_swapLast_tensorImage (P : C) (p : F.obj P) (u v : F.obj X) :
    (F.map (swapLast P X)).hom (tensorImage F _ X (tensorImage F P X p u) v) =
      tensorImage F _ X (tensorImage F P X p v) u := by
  simp only [swapLast, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    map_associator_tensorImage, map_whiskerLeft_tensorImage, map_braiding_tensorImage,
    map_associator_inv_tensorImage]

section Stage

variable {F e} {j : ℕ} {P Q : C} {m : P ⊗ X ⟶ Q} {d : Q ⟶ P ⊗ X}
  {a : F.obj P →ₗ[k] ExteriorAlgebra k (F.obj X)} {b : F.obj Q →ₗ[k] ExteriorAlgebra k (F.obj X)}

/-- On all of `F (P ⊗ X)` the image of `m` is multiplication by a vector. -/
theorem IsExteriorStage.map_mul_apply (h : IsExteriorStage F e j P Q m d a b)
    (t : F.obj (P ⊗ X)) :
    b ((F.map m).hom t) = ExteriorAlgebra.mulι ((a.rTensor (F.obj X)) (tensorSplit F P X t)) := by
  have h' : b ∘ₗ (F.map m).hom =
      ExteriorAlgebra.mulι ∘ₗ (a.rTensor (F.obj X)) ∘ₗ tensorSplit F P X := by
    refine linearMap_ext_tensorImage F fun p v => ?_
    simp only [LinearMap.comp_apply, tensorSplit_tensorImage, LinearMap.rTensor_tmul,
      ExteriorAlgebra.mulι_tmul, h.map_mul]
  exact LinearMap.congr_fun h' t

/-- Splitting and multiplying back is multiplication by the degree. -/
theorem IsExteriorStage.map_split_mul (h : IsExteriorStage F e j P Q m d a b) (q : F.obj Q) :
    (F.map m).hom ((F.map d).hom q) = (j + 1) • q := by
  refine h.injective_right ?_
  rw [h.map_mul_apply, ← h.map_split, map_nsmul]
  exact ExteriorAlgebra.mulι_splitLast e (h.range_right ▸ LinearMap.mem_range_self b q)

/-- Exchanging the last two vectors and multiplying the first of them in. -/
theorem IsExteriorStage.rTensor_split_swapLast (h : IsExteriorStage F e j P Q m d a b)
    (t : F.obj (P ⊗ X)) (v : F.obj X) :
    (b.rTensor (F.obj X)) (tensorSplit F Q X ((F.map (m ▷ X)).hom
      ((F.map (swapLast P X)).hom (tensorImage F _ X t v)))) =
    ((LinearMap.mulRight k (ExteriorAlgebra.ι k v)).rTensor (F.obj X))
      ((a.rTensor (F.obj X)) (tensorSplit F P X t)) := by
  have h' : (b.rTensor (F.obj X)) ∘ₗ tensorSplit F Q X ∘ₗ (F.map (m ▷ X)).hom ∘ₗ
      (F.map (swapLast P X)).hom ∘ₗ (tensorImage F (P ⊗ X) X).flip v =
    ((LinearMap.mulRight k (ExteriorAlgebra.ι k v)).rTensor (F.obj X)) ∘ₗ
      (a.rTensor (F.obj X)) ∘ₗ tensorSplit F P X := by
    refine linearMap_ext_tensorImage F fun p u => ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, map_swapLast_tensorImage,
      map_whiskerRight_tensorImage, tensorSplit_tensorImage, LinearMap.rTensor_tmul, h.map_mul,
      LinearMap.mulRight_apply]
  exact LinearMap.congr_fun h' t

/-- Multiplying a further vector in, on all of `F (Q ⊗ X)`. -/
noncomputable def mulNext (F : C ⥤ ModuleCat.{w} k) [F.Braided] {Q : C}
    (b : F.obj Q →ₗ[k] ExteriorAlgebra k (F.obj X)) :
    F.obj (Q ⊗ X) →ₗ[k] ExteriorAlgebra k (F.obj X) :=
  ExteriorAlgebra.mulι ∘ₗ (b.rTensor (F.obj X)) ∘ₗ tensorSplit F Q X

/-- `mulNext` on images of pure tensors. -/
theorem mulNext_tensorImage (b : F.obj Q →ₗ[k] ExteriorAlgebra k (F.obj X)) (q : F.obj Q)
    (v : F.obj X) : mulNext F b (tensorImage F Q X q v) = b q * ExteriorAlgebra.ι k v := by
  simp only [mulNext, LinearMap.comp_apply, tensorSplit_tensorImage, LinearMap.rTensor_tmul,
    ExteriorAlgebra.mulι_tmul]

variable [Preadditive C] [F.Additive]

/-- The endomorphism `1 - d ≫ swap ≫ m` of `Q ⊗ X` becomes splitting after multiplying. -/
theorem IsExteriorStage.map_sub_swap (h : IsExteriorStage F e j P Q m d a b)
    (z : F.obj (Q ⊗ X)) :
    (b.rTensor (F.obj X)) (tensorSplit F Q X ((F.map (𝟙 (Q ⊗ X) - d ▷ X ≫ swapLast P X ≫ m ▷ X)).hom
      z)) = ExteriorAlgebra.splitLast e (mulNext F b z) := by
  have h' : (b.rTensor (F.obj X)) ∘ₗ tensorSplit F Q X ∘ₗ
      (F.map (𝟙 (Q ⊗ X) - d ▷ X ≫ swapLast P X ≫ m ▷ X)).hom =
    ExteriorAlgebra.splitLast e ∘ₗ mulNext F b := by
    refine linearMap_ext_tensorImage F fun q v => ?_
    simp only [LinearMap.comp_apply, Functor.map_sub, CategoryTheory.Functor.map_id,
      Functor.map_comp, ModuleCat.hom_sub, ModuleCat.hom_id, ModuleCat.hom_comp,
      LinearMap.sub_apply, LinearMap.id_coe, id_eq, map_sub, map_whiskerRight_tensorImage,
      h.rTensor_split_swapLast, tensorSplit_tensorImage, LinearMap.rTensor_tmul, mulNext_tensorImage,
      ExteriorAlgebra.splitLast_mul_ι, h.map_split]
  exact LinearMap.congr_fun h' z

/-- The symmetriser whose cokernel is the next exterior power. -/
noncomputable def nextRelation (P : C) {Q : C} (m : P ⊗ X ⟶ Q) : (P ⊗ X) ⊗ X ⟶ Q ⊗ X :=
  m ▷ X + swapLast P X ≫ m ▷ X

/-- The relations of the next power lie in the kernel of multiplication. -/
theorem IsExteriorStage.mulNext_relation (h : IsExteriorStage F e j P Q m d a b)
    (t : F.obj ((P ⊗ X) ⊗ X)) :
    mulNext F b ((F.map (nextRelation P m)).hom t) = 0 := by
  have h' : mulNext F b ∘ₗ (F.map (nextRelation P m)).hom = 0 := by
    refine linearMap_ext_tensorImage₃ F fun p u v => ?_
    simp only [nextRelation, Functor.map_add, Functor.map_comp, ModuleCat.hom_add,
      ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      map_swapLast_tensorImage, map_whiskerRight_tensorImage, map_add, mulNext_tensorImage,
      h.map_mul]
    rw [mul_assoc, mul_assoc, ← mul_add, ExteriorAlgebra.ι_add_mul_swap, mul_zero]
  exact LinearMap.congr_fun h' t

/-- The relation of a split element is `j + 2` times it less `1 - d ≫ swap ≫ m` of it. -/
theorem IsExteriorStage.relation_split (h : IsExteriorStage F e j P Q m d a b)
    (z : F.obj (Q ⊗ X)) :
    (F.map (nextRelation P m)).hom ((F.map (d ▷ X)).hom z) =
      (j + 2) • z - (F.map (𝟙 (Q ⊗ X) - d ▷ X ≫ swapLast P X ≫ m ▷ X)).hom z := by
  have h' : (F.map (nextRelation P m)).hom ∘ₗ (F.map (d ▷ X)).hom =
      (j + 2) • LinearMap.id - (F.map (𝟙 (Q ⊗ X) - d ▷ X ≫ swapLast P X ≫ m ▷ X)).hom := by
    refine linearMap_ext_tensorImage F fun q v => ?_
    simp only [nextRelation, Functor.map_add, Functor.map_sub, CategoryTheory.Functor.map_id,
      Functor.map_comp, ModuleCat.hom_add, ModuleCat.hom_sub, ModuleCat.hom_id,
      ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, map_whiskerRight_tensorImage,
      h.map_split_mul, map_nsmul]
    rw [succ_nsmul (n := j + 1)]
    abel
  exact LinearMap.congr_fun h' z

end Stage

variable [Abelian C] [F.Additive] [F.Faithful] [PreservesFiniteColimits F] [CharZero k]

/-- From one stage to the next. -/
theorem IsExteriorStage.next {j : ℕ} {P Q : C} {m : P ⊗ X ⟶ Q} {d : Q ⟶ P ⊗ X}
    {a : F.obj P →ₗ[k] ExteriorAlgebra k (F.obj X)}
    {b : F.obj Q →ₗ[k] ExteriorAlgebra k (F.obj X)} (h : IsExteriorStage F e j P Q m d a b) :
    ∃ b', ∃ d', IsExteriorStage F e (j + 1) Q (cokernel (nextRelation P m))
      (cokernel.π (nextRelation P m)) d' b b' := by
  have hex : (ShortComplex.mk (nextRelation P m) (cokernel.π _) (cokernel.condition _)).map F |>.Exact :=
    (ShortComplex.exact_cokernel _).map_of_epi_of_preservesCokernel F inferInstance inferInstance
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  replace hex : LinearMap.range (F.map (nextRelation P m)).hom =
      LinearMap.ker (F.map (cokernel.π (nextRelation P m))).hom := hex
  have hsurj : Function.Surjective (F.map (cokernel.π (nextRelation P m))).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hb : Function.Injective (b.rTensor (F.obj X)) :=
    Module.Flat.rTensor_preserves_injective_linearMap b h.injective_right
  have hδ : Function.Injective (tensorSplit F Q X) := tensorSplit_injective F Q X
  have hzero : ∀ z, mulNext F b z = 0 →
      (F.map (cokernel.π (nextRelation P m))).hom z = 0 := by
    intro z hz
    have h₁ : (F.map (𝟙 (Q ⊗ X) - d ▷ X ≫ swapLast P X ≫ m ▷ X)).hom z = 0 := by
      refine hδ (hb ?_)
      rw [h.map_sub_swap, hz, map_zero, map_zero, map_zero]
    have h₂ := h.relation_split z
    rw [h₁, sub_zero] at h₂
    have h₃ : (F.map (cokernel.π (nextRelation P m))).hom ((j + 2) • z) = 0 := by
      rw [← LinearMap.mem_ker, ← hex, ← h₂]
      exact LinearMap.mem_range_self _ _
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul k] at h₃
    exact (smul_eq_zero.1 h₃).resolve_left (Nat.cast_ne_zero.2 (by omega))
  have hker : LinearMap.ker (F.map (cokernel.π (nextRelation P m))).hom ≤
      LinearMap.ker (mulNext F b) := by
    rw [← hex]
    rintro _ ⟨t, rfl⟩
    exact LinearMap.mem_ker.2 (h.mulNext_relation t)
  let b' : F.obj (cokernel (nextRelation P m)) →ₗ[k] ExteriorAlgebra k (F.obj X) :=
    ((LinearMap.ker (F.map (cokernel.π (nextRelation P m))).hom).liftQ (mulNext F b) hker) ∘ₗ
      (LinearMap.quotKerEquivOfSurjective _ hsurj).symm.toLinearMap
  have hb' : ∀ z, b' ((F.map (cokernel.π (nextRelation P m))).hom z) = mulNext F b z := by
    intro z
    have hz : (LinearMap.quotKerEquivOfSurjective _ hsurj).symm
        ((F.map (cokernel.π (nextRelation P m))).hom z) = Submodule.Quotient.mk z := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    show _ = _
    simp only [b', LinearMap.comp_apply, LinearEquiv.coe_coe, hz, Submodule.liftQ_apply]
  have hd : nextRelation P m ≫ (𝟙 (Q ⊗ X) - d ▷ X ≫ swapLast P X ≫ m ▷ X) = 0 := by
    refine F.map_injective (ModuleCat.hom_ext (LinearMap.ext fun t => hδ (hb ?_)))
    rw [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, h.map_sub_swap, h.mulNext_relation,
      map_zero, Functor.map_zero]
    simp
  refine ⟨b', cokernel.desc _ _ hd, h.injective_right, ?_, h.range_right, ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨z, rfl⟩ := hsurj y
    rw [hb'] at hy
    exact hzero z hy
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj y
      rw [hb']
      suffices h' : (⊤ : Submodule k (F.obj (Q ⊗ X))) ≤
          (⋀[k]^(j + 1 + 1) (F.obj X)).comap (mulNext F b) from h' Submodule.mem_top
      intro z _
      have h'' : ((⋀[k]^(j + 1 + 1) (F.obj X)).mkQ) ∘ₗ mulNext F b = 0 := by
        refine linearMap_ext_tensorImage F fun q v => ?_
        have hq : b q ∈ ⋀[k]^(j + 1) (F.obj X) := h.range_right ▸ LinearMap.mem_range_self b q
        rw [LinearMap.comp_apply, mulNext_tensorImage, LinearMap.zero_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, ExteriorAlgebra.exteriorPower, pow_succ]
        exact Submodule.mul_mem_mul hq (LinearMap.mem_range_self _ v)
      exact Submodule.mem_comap.2 ((Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h'' z))
    · intro x hx
      refine ExteriorAlgebra.exteriorPower_succ_induction (p := fun x => x ∈ LinearMap.range b')
        (fun y hy v => ?_) (fun _ _ => Submodule.add_mem _) hx
      rw [← h.range_right] at hy
      obtain ⟨q, rfl⟩ := hy
      exact ⟨_, (hb' (tensorImage F Q X q v)).trans (mulNext_tensorImage b q v)⟩
  · intro q v
    rw [hb', mulNext_tensorImage]
  · intro y
    obtain ⟨z, rfl⟩ := hsurj y
    rw [hb', ← LinearMap.comp_apply (F.map (cokernel.desc _ _ hd)).hom, ← ModuleCat.hom_comp,
      ← F.map_comp, cokernel.π_desc, h.map_sub_swap]

/-- Through a fibre functor, every exterior power of the image of `X` comes from `C`, with
multiplication by a vector and with splitting off a vector. -/
theorem exists_exteriorStage (j : ℕ) :
    ∃ (P Q : C) (m : P ⊗ X ⟶ Q) (d : Q ⟶ P ⊗ X)
      (a : F.obj P →ₗ[k] ExteriorAlgebra k (F.obj X))
      (b : F.obj Q →ₗ[k] ExteriorAlgebra k (F.obj X)), IsExteriorStage F e j P Q m d a b := by
  induction j with
  | succ j ih =>
    obtain ⟨P, Q, m, d, a, b, h⟩ := ih
    obtain ⟨b', d', h'⟩ := h.next
    exact ⟨Q, _, _, d', b, b', h'⟩
  | zero =>
    let a : F.obj (𝟙_ C) →ₗ[k] ExteriorAlgebra k (F.obj X) :=
      (Algebra.linearMap k _) ∘ₗ (η F).hom
    have ha : a (unitVector F) = 1 := by
      show algebraMap k _ ((η F).hom (unitVector F)) = 1
      rw [η_unitVector, map_one]
    have hinj : Function.Injective a :=
      (ExteriorAlgebra.algebraMap_leftInverse (R := k) (F.obj X)).injective.comp
        ((ModuleCat.mono_iff_injective (η F)).1 inferInstance)
    refine ⟨𝟙_ C, X, (λ_ X).hom, (λ_ X).inv, a, ExteriorAlgebra.ι k, hinj,
      (ExteriorAlgebra.ι_leftInverse (R := k) (M := F.obj X)).injective, ?_, ?_, ?_, ?_⟩
    · rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.one_eq_range, LinearMap.range_comp_of_range_eq_top]
      exact LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective _).1 inferInstance)
    · rw [ExteriorAlgebra.exteriorPower, pow_one]
    · intro p v
      rw [eq_smul_unitVector F p, map_smul, LinearMap.smul_apply, map_smul, map_smul,
        map_leftUnitor_tensorImage, map_smul, ha, smul_one_mul]
    · intro q
      have h₁ := ExteriorAlgebra.splitLast_mul_ι e (1 : ExteriorAlgebra k (F.obj X)) q
      rw [one_mul, ExteriorAlgebra.splitLast_one, map_zero, sub_zero] at h₁
      rw [h₁, map_leftUnitor_inv, tensorSplit_tensorImage, LinearMap.rTensor_tmul, ha]

end CategoryTheory.FibreFunctor

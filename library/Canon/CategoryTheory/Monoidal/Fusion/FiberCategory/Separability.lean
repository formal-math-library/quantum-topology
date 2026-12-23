import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization

noncomputable section

universe v₁ u₁ v₂ u₂ u

open CategoryTheory MonoidalCategory CategoryTheory.MonObj

attribute [local instance] Rep.regularAlgebraMonObj

namespace CategoryTheory.Separable

section Generic

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Prop. 2.53's shape: `s : A ⟶ A ⊗ A` splits `μ` and is a map of `A`-bimodules. -/
def IsSeparability (A : C) [MonObj A] (s : A ⟶ A ⊗ A) : Prop :=
  s ≫ μ[A] = 𝟙 A ∧
  μ[A] ≫ s = A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A ∧
  μ[A] ≫ s = s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal in
/-- A monoidal functor carries a separability morphism `s` of `A` to the separability morphism
`F s ≫ δ` of the image algebra `F A` (`Functor.monObjObj`). -/
theorem isSeparability_map {A : C} [MonObj A] {s : A ⟶ A ⊗ A} (hs : IsSeparability A s) :
    letI := F.monObjObj A
    IsSeparability (F.obj A) (F.map s ≫ δ F A A) := by
  let := F.monObjObj A
  have h2 := congrArg F.map hs.2.1
  have h3 := congrArg F.map hs.2.2
  simp only [F.map_comp, map_whiskerLeft, map_whiskerRight, map_associator, map_associator_inv,
    Category.assoc, μ_δ_assoc] at h2 h3
  refine ⟨?_, ?_, ?_⟩
  · change (F.map s ≫ δ F A A) ≫ Functor.LaxMonoidal.μ F A A ≫ F.map μ[A] = 𝟙 _
    rw [Category.assoc, δ_μ_assoc, ← F.map_comp, hs.1, F.map_id]
  · change (Functor.LaxMonoidal.μ F A A ≫ F.map μ[A]) ≫ F.map s ≫ δ F A A =
      F.obj A ◁ (F.map s ≫ δ F A A) ≫ (α_ _ _ _).inv ≫
        (Functor.LaxMonoidal.μ F A A ≫ F.map μ[A]) ▷ F.obj A
    rw [Category.assoc, reassoc_of% h2]
    simp only [Category.assoc, μ_δ_assoc, μ_δ, Category.comp_id,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  · change (Functor.LaxMonoidal.μ F A A ≫ F.map μ[A]) ≫ F.map s ≫ δ F A A =
      (F.map s ≫ δ F A A) ▷ F.obj A ≫ (α_ _ _ _).hom ≫ F.obj A ◁
        (Functor.LaxMonoidal.μ F A A ≫ F.map μ[A])
    rw [Category.assoc, reassoc_of% h3]
    simp only [Category.assoc, μ_δ_assoc, μ_δ, Category.comp_id,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal in
/-- A fully faithful monoidal functor reflects separability: a separability morphism `s'` of
`F X` gives `F⁻¹(s' ≫ μ)` for the pulled-back algebra `hF.monObj X`. -/
theorem isSeparability_preimage {F : C ⥤ D} [F.Monoidal] (hF : F.FullyFaithful) (X : C)
    [hX : MonObj (F.obj X)] {s' : F.obj X ⟶ F.obj X ⊗ F.obj X}
    (hs' : IsSeparability (F.obj X) s') :
    letI := hF.monObj X
    IsSeparability X (hF.preimage (s' ≫ Functor.LaxMonoidal.μ F X X)) := by
  let := hF.monObj X
  refine ⟨hF.map_injective ?_, hF.map_injective ?_, hF.map_injective ?_⟩
  · simp only [F.map_comp, hF.map_preimage, F.map_id, Functor.FullyFaithful.monObj_mul,
      Category.assoc, μ_δ_assoc, hs'.1]
  · simp only [F.map_comp, hF.map_preimage, Functor.FullyFaithful.monObj_mul, map_whiskerLeft,
      map_whiskerRight, map_associator_inv, Category.assoc, μ_δ_assoc,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, whiskerLeft_μ_δ_assoc,
      whiskerRight_μ_δ_assoc, reassoc_of% hs'.2.1]
  · simp only [F.map_comp, hF.map_preimage, Functor.FullyFaithful.monObj_mul, map_whiskerLeft,
      map_whiskerRight, map_associator, Category.assoc, μ_δ_assoc,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, whiskerLeft_μ_δ_assoc,
      whiskerRight_μ_δ_assoc, reassoc_of% hs'.2.2]

end Generic

section RepSep

open TannakaDuality.FiniteGroup

variable (k : Type u) [Field k] (G : Type u) [Fintype G] [DecidableEq G]

/-- The linear map `f ↦ Σ_g f(g) δ_g ⊗ δ_g` of `Fun(G) → Fun(G) ⊗ Fun(G)`. -/
def sepLinear : (G → k) →ₗ[k] TensorProduct k (G → k) (G → k) :=
  ∑ g : G, (LinearMap.proj g : (G → k) →ₗ[k] k).smulRight (Pi.single g 1 ⊗ₜ[k] Pi.single g 1)

/-- `sepLinear` on a vector: `Σ_g f(g) δ_g ⊗ δ_g`. -/
theorem sepLinear_apply (f : G → k) :
    sepLinear k G f = ∑ g, f g • (Pi.single g (1 : k) ⊗ₜ[k] Pi.single g (1 : k)) := by
  simp only [sepLinear, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]

/-- `sepLinear` on a basis vector: `c δ_i ↦ c δ_i ⊗ δ_i`. -/
theorem sepLinear_single (i : G) (c : k) :
    sepLinear k G (Pi.single i c) = c • (Pi.single i (1 : k) ⊗ₜ[k] Pi.single i (1 : k)) := by
  simp only [sepLinear_apply, Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

variable [Group G]

omit [Fintype G] in
/-- Left translation moves the basis: `h · δ_g = δ_{hg}`. -/
theorem leftRegular_single (h g : G) :
    leftRegular (k := k) h (Pi.single g 1) = Pi.single (h * g) 1 := by
  funext t
  simp only [leftRegular_apply, Pi.single_apply, inv_mul_eq_iff_eq_mul]

/-- The separability morphism of `Fun(G)` in `Repr(G)`: `δ_g ↦ δ_g ⊗ δ_g`, `G`-equivariant. -/
def sepRep : (Rep.regularAlgebra k G).X ⟶ (Rep.regularAlgebra k G).X ⊗ (Rep.regularAlgebra k G).X :=
  Rep.ofHom ⟨sepLinear k G, fun h => by
    ext i : 2
    simp only [LinearMap.comp_apply, LinearMap.single_apply, leftRegular_single,
      sepLinear_single, Representation.tprod_apply, map_smul, TensorProduct.map_tmul]⟩

omit [Fintype G] [DecidableEq G] in
/-- `α⁻¹` of `Repr(G)` on a pure tensor. -/
theorem rep_associator_inv_tmul {X Y Z : Rep k G} (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).inv.hom.toLinearMap (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = (x ⊗ₜ[k] y) ⊗ₜ[k] z :=
  rfl

omit [Fintype G] [DecidableEq G] in
/-- `α` of `Repr(G)` on a pure tensor. -/
theorem rep_associator_hom_tmul {X Y Z : Rep k G} (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).hom.hom.toLinearMap ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = x ⊗ₜ[k] (y ⊗ₜ[k] z) :=
  rfl

omit [Fintype G] [Group G] in
/-- `δ_i δ_j = δ_j(i) δ_i`. -/
theorem single_mul_single (i j : G) :
    (Pi.single i 1 : G → k) * (Pi.single j 1 : G → k) =
      Pi.single i ((Pi.single j 1 : G → k) i) := by
  funext t
  rw [Pi.mul_apply]
  rcases eq_or_ne t i with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same, _root_.one_mul]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, MulZeroClass.zero_mul]

omit [Fintype G] [Group G] in
/-- The closing case split: `δ_j(i) (δ_i ⊗ δ_i) = δ_i ⊗ δ_j(i) δ_i`, and `= δ_j(i) δ_i ⊗ δ_j`. -/
theorem single_case (i j : G) :
    (Pi.single j 1 : G → k) i • ((Pi.single i 1 : G → k) ⊗ₜ[k] (Pi.single i 1 : G → k)) =
        (Pi.single i 1 : G → k) ⊗ₜ[k] (Pi.single i ((Pi.single j 1 : G → k) i) : G → k) ∧
      (Pi.single j 1 : G → k) i • ((Pi.single i 1 : G → k) ⊗ₜ[k] (Pi.single i 1 : G → k)) =
        (Pi.single i ((Pi.single j 1 : G → k) i) : G → k) ⊗ₜ[k] (Pi.single j 1 : G → k) := by
  rcases eq_or_ne i j with rfl | h
  · rw [Pi.single_eq_same, one_smul]
    exact ⟨rfl, rfl⟩
  · rw [Pi.single_eq_of_ne h, zero_smul, Pi.single_zero, TensorProduct.tmul_zero,
      TensorProduct.zero_tmul]
    exact ⟨rfl, rfl⟩

omit [Group G] in
/-- Law 2 of `sepLinear` on `δ_i ⊗ δ_j`, in linear algebra: `s(δ_i δ_j) = (μ ⊗ 1)(δ_i ⊗ s(δ_j))`. -/
theorem sepLinear_law₂ (i j : G) :
    sepLinear k G (Pi.single i ((Pi.single j 1 : G → k) i)) =
      LinearMap.rTensor (G → k) (LinearMap.mul' k (G → k))
        ((TensorProduct.assoc k (G → k) (G → k) (G → k)).symm
          (LinearMap.lTensor (G → k) (sepLinear k G)
            ((Pi.single i 1 : G → k) ⊗ₜ[k] (Pi.single j 1 : G → k)))) := by
  rw [sepLinear_single, LinearMap.lTensor_tmul, sepLinear_single, one_smul,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply, single_mul_single]
  exact (single_case k G i j).2

omit [Group G] in
/-- Law 3 of `sepLinear` on `δ_i ⊗ δ_j`, in linear algebra: `s(δ_i δ_j) = (1 ⊗ μ)(s(δ_i) ⊗ δ_j)`. -/
theorem sepLinear_law₃ (i j : G) :
    sepLinear k G (Pi.single i ((Pi.single j 1 : G → k) i)) =
      LinearMap.lTensor (G → k) (LinearMap.mul' k (G → k))
        (TensorProduct.assoc k (G → k) (G → k) (G → k)
          (LinearMap.rTensor (G → k) (sepLinear k G)
            ((Pi.single i 1 : G → k) ⊗ₜ[k] (Pi.single j 1 : G → k)))) := by
  rw [sepLinear_single, LinearMap.rTensor_tmul, sepLinear_single, one_smul,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, single_mul_single]
  exact (single_case k G i j).1

omit [Group G] in
/-- Law 1 of `sepLinear` on `δ_i`, in linear algebra: `μ(s(δ_i)) = δ_i`. -/
theorem sepLinear_law₁ (i : G) :
    LinearMap.mul' k (G → k) (sepLinear k G (Pi.single i 1)) = Pi.single i 1 := by
  rw [sepLinear_single, one_smul, LinearMap.mul'_apply, single_mul_single, Pi.single_eq_same]

/-- The three laws of `sepRep`, checked on the basis `δ_i ⊗ δ_j`. -/
theorem sepRep_isSeparability : IsSeparability ((Rep.regularAlgebra k G).X) (sepRep k G) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
    ext i : 2
    exact sepLinear_law₁ k G i
  · refine Rep.hom_ext (Representation.IntertwiningMap.ext
      (TensorProduct.ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring
        (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_))))
    simp only [Rep.hom_comp, ConcreteCategory.hom_ofHom, sepRep, MonObj.mul, Rep.hom_whiskerLeft,
      Rep.hom_whiskerRight, Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_lTensor,
      Representation.IntertwiningMap.toLinearMap_rTensor, LinearMap.compr₂ₛₗ_apply,
      TensorProduct.mk_apply, LinearMap.comp_apply, LinearMap.single_apply,
      LinearMap.mul'_apply, single_mul_single]
    exact sepLinear_law₂ k G i j
  · refine Rep.hom_ext (Representation.IntertwiningMap.ext
      (TensorProduct.ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring
        (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_))))
    simp only [Rep.hom_comp, ConcreteCategory.hom_ofHom, sepRep, MonObj.mul, Rep.hom_whiskerLeft,
      Rep.hom_whiskerRight, Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_lTensor,
      Representation.IntertwiningMap.toLinearMap_rTensor, LinearMap.compr₂ₛₗ_apply,
      TensorProduct.mk_apply, LinearMap.comp_apply, LinearMap.single_apply,
      LinearMap.mul'_apply, single_mul_single]
    exact sepLinear_law₃ k G i j

end RepSep

section Props

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (T : CentralFunctor (Rep.FinDim k G) D)

/-- PROVED (Prop. 2.53 in `Rep(G)`): `δ_g ↦ δ_g ⊗ δ_g` (`sepRep`), pulled back along the fully
faithful monoidal inclusion `Rep(G) ⊂ Repr(G)`, whose pull-back is the algebra of `Fun(G)`. -/
theorem sep_rep : ∃ s, IsSeparability (Rep.FinDim.funAlgebra k G) s := by
  have := Fintype.ofFinite G
  classical
  exact ⟨_, isSeparability_preimage (Rep.finiteDimensional k G).fullyFaithfulι
    (Rep.FinDim.funAlgebra k G) (hX := (Rep.regularAlgebra k G).mon) (sepRep_isSeparability k G)⟩

/-- PROVED: the image of `sep_rep` under the monoidal functor `Rep(G) ⥤ Z(D) ⥤ D`, a separability
morphism of `A = T.algebra` for its algebra structure `Functor.monObjObj`. -/
theorem sep_D : ∃ s, IsSeparability T.algebra s := by
  obtain ⟨s, hs⟩ := sep_rep (k := k) (G := G)
  exact ⟨_, isSeparability_map (T.toFunctor ⋙ Center.forget D) hs⟩

end Props

end CategoryTheory.Separable

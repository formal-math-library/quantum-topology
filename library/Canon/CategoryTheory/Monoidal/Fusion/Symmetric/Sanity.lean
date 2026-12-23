import Canon.CategoryTheory.Monoidal.Fusion.Symmetric
import Canon.Lemmas.CategoryTheory.Monoidal.Fusion.FluxSVec
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Basic

noncomputable section

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace CategoryTheory

attribute [local instance] Rep.regularAlgebraMonObj

/-- `Rep(G) = FDRep k G` is Tannakian for a finite group `G`, via the identity. -/
theorem isTannakian_fdRep_of_finite (k : Type w) [Field k] (G : Type w) [Group G] [Finite G] :
    IsTannakian k (FDRep k G) :=
  ⟨G, inferInstance, inferInstance, Equivalence.refl, inferInstanceAs (𝟭 (FDRep k G)).Braided,
    inferInstanceAs ((𝟭 (FDRep k G)).Linear k)⟩

/-- A vector of a `ℤ/2`-graded module is the sum of its even and odd parts. -/
theorem SuperFiberFunctor.eq_decompose_zero_add_one {k : Type w} [Field k] {V : Type w}
    [AddCommGroup V] [Module k V] (𝒱 : ZMod 2 → Submodule k V) [DirectSum.Decomposition 𝒱]
    (x : V) : x = (DirectSum.decompose 𝒱 x 0 : V) + (DirectSum.decompose 𝒱 x 1 : V) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒱 x]
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
    simpa using DFinsupp.notMem_support_iff.1 hi)]
  exact Fin.sum_univ_two _

/-- Agreement with DGNO Definition 2.47 (iv): `C` is Tannakian iff for some finite group `G` there
is a braided `k`-linear tensor functor `C ⥤ Rep(G)` that is an equivalence of categories.
Catalogue: qt-def-tannakian-category. -/
theorem isTannakian_iff_exists_braided_isEquivalence (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    IsTannakian k C ↔ ∃ (G : Type w) (_ : Group G) (_ : Finite G) (F : C ⥤ FDRep k G)
      (_ : F.IsEquivalence), Nonempty F.Braided ∧ F.Linear k := by
  constructor
  · rintro ⟨G, _, _, e, hb, hl⟩
    exact ⟨G, inferInstance, inferInstance, e.functor, inferInstance, ⟨hb⟩, hl⟩
  · rintro ⟨G, _, _, F, _, ⟨hb⟩, hl⟩
    exact ⟨G, inferInstance, inferInstance, F.asEquivalence, hb, hl⟩

/-- Agreement with the source's definition (DGNO p. 19, EGNO §9.9): a super fiber functor is a
braided tensor functor `C → sVec`, i.e. `F(c_{X,Y}) ∘ μ = μ ∘ c^{sVec}` on all of `F X ⊗ F Y`,
where the braiding of `sVec` is the Koszul-signed swap
`x ⊗ y ↦ y₀ ⊗ x₀ + y₁ ⊗ x₀ + y₀ ⊗ x₁ - y₁ ⊗ x₁` (`xᵢ`, `yⱼ` the homogeneous parts).
Catalogue: qt-def-super-fiber-functor. -/
theorem superFiberFunctor_map_braiding_eq_sVec_braiding {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    (F : SuperFiberFunctor k C) (X Y : C) (x : F.toFunctor.obj X) (y : F.toFunctor.obj Y) :
    (F.toFunctor.map (β_ X Y).hom).hom ((Functor.LaxMonoidal.μ F.toFunctor X Y).hom (x ⊗ₜ y)) =
      (Functor.LaxMonoidal.μ F.toFunctor Y X).hom
        ((DirectSum.decompose (F.grading Y) y 0 : F.toFunctor.obj Y) ⊗ₜ
            (DirectSum.decompose (F.grading X) x 0 : F.toFunctor.obj X) +
          (DirectSum.decompose (F.grading Y) y 1 : F.toFunctor.obj Y) ⊗ₜ
            (DirectSum.decompose (F.grading X) x 0 : F.toFunctor.obj X) +
          (DirectSum.decompose (F.grading Y) y 0 : F.toFunctor.obj Y) ⊗ₜ
            (DirectSum.decompose (F.grading X) x 1 : F.toFunctor.obj X) -
          (DirectSum.decompose (F.grading Y) y 1 : F.toFunctor.obj Y) ⊗ₜ
            (DirectSum.decompose (F.grading X) x 1 : F.toFunctor.obj X)) := by
  have hb := F.map_braiding X Y
  have m : ∀ (Z : C) (z : F.toFunctor.obj Z) (i : ZMod 2),
      (DirectSum.decompose (F.grading Z) z i : F.toFunctor.obj Z) ∈ F.grading Z i :=
    fun Z z i => (DirectSum.decompose (F.grading Z) z i).2
  conv_lhs => rw [SuperFiberFunctor.eq_decompose_zero_add_one (F.grading X) x,
    SuperFiberFunctor.eq_decompose_zero_add_one (F.grading Y) y]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
  rw [hb 0 0 _ _ (m X x 0) (m Y y 0), hb 0 1 _ _ (m X x 0) (m Y y 1),
    hb 1 0 _ _ (m X x 1) (m Y y 0), hb 1 1 _ _ (m X x 1) (m Y y 1)]
  simp only [ZMod.val_zero, ZMod.val_one, mul_zero, mul_one, pow_zero, pow_one, one_smul,
    neg_smul, map_add, map_sub]
  abel

section SuperFiber

variable (k : Type w) [Field k] (V : Type w) [AddCommGroup V] [Module k V]

/-- The `ℤ/2`-grading of `V` concentrated in even degree. -/
def SuperFiberFunctor.evenGrading : ZMod 2 → Submodule k V := fun i => if i = 0 then ⊤ else ⊥

theorem SuperFiberFunctor.zmodTwo_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by
  revert i; decide

theorem SuperFiberFunctor.one_ne_zero_zmodTwo : (1 : ZMod 2) ≠ 0 := by decide

theorem SuperFiberFunctor.mem_evenGrading {x : V} {i : ZMod 2} :
    x ∈ SuperFiberFunctor.evenGrading k V i ↔ i = 0 ∨ x = 0 := by
  rcases SuperFiberFunctor.zmodTwo_cases i with rfl | rfl
  · simp [SuperFiberFunctor.evenGrading]
  · simp [SuperFiberFunctor.evenGrading]

/-- The even decomposition `x = x + 0`. -/
instance SuperFiberFunctor.evenDecomposition :
    DirectSum.Decomposition (SuperFiberFunctor.evenGrading k V) :=
  DirectSum.Decomposition.ofAddHom (SuperFiberFunctor.evenGrading k V)
    ((DirectSum.of (fun i => SuperFiberFunctor.evenGrading k V i) 0).comp
      { toFun := fun x => ⟨x, (SuperFiberFunctor.mem_evenGrading k V).2 (Or.inl rfl)⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl })
    (AddMonoidHom.ext fun _ => DirectSum.coeAddMonoidHom_of _ _ _)
    (DirectSum.addHom_ext fun i y => by
      rcases SuperFiberFunctor.zmodTwo_cases i with rfl | rfl
      · simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
        rfl
      · have hy : y = 0 := Subtype.ext (((SuperFiberFunctor.mem_evenGrading k V).1 y.2).resolve_left
          SuperFiberFunctor.one_ne_zero_zmodTwo)
        subst hy
        simp
        exact map_zero _)

theorem SuperFiberFunctor.evenGrading_decompose (x : V) (i : ZMod 2) :
    (DirectSum.decompose (SuperFiberFunctor.evenGrading k V) x i : V) = if i = 0 then x else 0 := by
  have hx : x ∈ SuperFiberFunctor.evenGrading k V 0 :=
    (SuperFiberFunctor.mem_evenGrading k V).2 (Or.inl rfl)
  rcases SuperFiberFunctor.zmodTwo_cases i with rfl | rfl
  · rw [if_pos rfl]; exact DirectSum.decompose_of_mem_same _ hx
  · rw [if_neg SuperFiberFunctor.one_ne_zero_zmodTwo]
    exact DirectSum.decompose_of_mem_ne _ hx (Ne.symm SuperFiberFunctor.one_ne_zero_zmodTwo)

/-- At `G = 1` (`Rep(1, 1) = Vec`): the forgetful functor `Vec → sVec`, every space purely
even, is a super fiber functor; the Koszul sign is `+1` on even vectors. -/
def SuperFiberFunctor.vec : SuperFiberFunctor k (FGModuleCat.{w} k) where
  toFunctor := (ModuleCat.isFG k).ι
  additive := inferInstanceAs (forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).Additive
  linear := inferInstanceAs ((forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).Linear k)
  preservesFiniteLimits :=
    inferInstanceAs (Limits.PreservesFiniteLimits (forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)))
  preservesFiniteColimits := inferInstanceAs
    (Limits.PreservesFiniteColimits (forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)))
  finite X := X.property
  grading X := SuperFiberFunctor.evenGrading k _
  map_decompose f x i := by
    rw [SuperFiberFunctor.evenGrading_decompose, SuperFiberFunctor.evenGrading_decompose]
    split_ifs <;> simp
  μ_mem X Y i j x y hx hy := by
    rcases (SuperFiberFunctor.mem_evenGrading k _).1 hx with rfl | rfl
    · rcases (SuperFiberFunctor.mem_evenGrading k _).1 hy with rfl | rfl
      · exact (SuperFiberFunctor.mem_evenGrading k _).2 (Or.inl (add_zero 0))
      · rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem _
    · rw [TensorProduct.zero_tmul, map_zero]; exact zero_mem _
  ε_mem := (SuperFiberFunctor.mem_evenGrading k _).2 (Or.inl rfl)
  map_braiding X Y i j x y hx hy := by
    rcases (SuperFiberFunctor.mem_evenGrading k _).1 hx with rfl | rfl
    · rcases (SuperFiberFunctor.mem_evenGrading k _).1 hy with rfl | rfl
      · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul]
        exact congrArg (fun f => f.hom (x ⊗ₜ y))
          (Functor.LaxBraided.braided (F := (ModuleCat.isFG k).ι) X Y)
      · simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, smul_zero]
    · simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, smul_zero]

end SuperFiber

/-- `⊤` is a monoidal subcategory. -/
instance ObjectProperty.isMonoidal_top_of_braided {C : Type u} [Category.{v} C]
    [MonoidalCategory C] : (⊤ : ObjectProperty C).IsMonoidal where
  prop_unit := trivial
  prop_tensor _ _ _ _ := trivial

section Maximal

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D]

/-- If `D` is Tannakian, `⊤ ⊂ D` is a Tannakian subcategory. -/
theorem ObjectProperty.isTannakianBraidedSubcategory_top (h : IsTannakian k D) :
    (⊤ : ObjectProperty D).IsTannakianBraidedSubcategory k := by
  obtain ⟨G, _, _, e, _, _⟩ := h
  exact ⟨inferInstance, G, inferInstance, inferInstance, (ObjectProperty.topEquivalence D).trans e,
    (inferInstance : ((⊤ : ObjectProperty D).ι ⋙ e.functor).Braided),
    (inferInstance : ((⊤ : ObjectProperty D).ι ⋙ e.functor).Linear k)⟩

/-- A Tannakian subcategory is symmetric: `c_{Y,X} ∘ c_{X,Y} = id` for `X, Y ∈ E`. -/
theorem ObjectProperty.IsTannakianBraidedSubcategory.braiding_comp_braiding
    {E : ObjectProperty D} (hE : E.IsTannakianBraidedSubcategory k) {X Y : D} (hX : E X)
    (hY : E Y) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  obtain ⟨_, G, _, _, e, _, _⟩ := hE
  have h : (β_ (⟨X, hX⟩ : E.FullSubcategory) ⟨Y, hY⟩).hom ≫ (β_ _ _).hom = 𝟙 _ := by
    apply e.functor.map_injective
    simp only [Functor.map_comp, Functor.map_braiding, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, SymmetricCategory.symmetry_assoc, Functor.Monoidal.δ_μ,
      Functor.map_id]
  have h' := congrArg E.ι.map h
  simp only [Functor.map_comp, Functor.map_id] at h'
  exact h'

/-- In a Tannakian `D` (e.g. `Rep(G)`), `⊤` is a maximal Tannakian subcategory. -/
theorem ObjectProperty.isMaximalTannakian_top (h : IsTannakian k D) :
    (⊤ : ObjectProperty D).IsMaximalTannakian k :=
  ⟨ObjectProperty.isTannakianBraidedSubcategory_top h, fun _ _ _ => le_top⟩

/-- In a Tannakian `D`, every maximal Tannakian subcategory is `⊤`. -/
theorem ObjectProperty.IsMaximalTannakian.eq_top (h : IsTannakian k D) {E : ObjectProperty D}
    (hE : E.IsMaximalTannakian k) : E = ⊤ :=
  le_antisymm le_top (hE.2 ⊤ (ObjectProperty.isTannakianBraidedSubcategory_top h) le_top)

/-- A maximal Tannakian subcategory contains `𝟙`. -/
theorem ObjectProperty.IsMaximalTannakian.prop_unit {E : ObjectProperty D}
    (hE : E.IsMaximalTannakian k) : E (𝟙_ D) := by
  obtain ⟨⟨_, _⟩, _⟩ := hE
  exact E.prop_unit

/-- A maximal Tannakian subcategory contains `𝟙`, in every small braided `k`-linear category:
fails if `E` itself need not be Tannakian (in a point, which has no Tannakian subcategory, `⊥`
would then be maximal). Catalogue: qt-def-maximal-tannakian-subcategory. -/
theorem ObjectProperty.IsMaximalTannakian.prop_unit_type :
    ∀ (k : Type) [Field k] (D : Type) [Category.{0} D] [Preadditive D] [Linear k D]
      [MonoidalCategory D] [BraidedCategory D] (E : ObjectProperty D),
      E.IsMaximalTannakian k → E (𝟙_ D) :=
  fun _ _ _ _ _ _ _ _ _ hE => hE.prop_unit

/-- `⊤ ⊂ Rep(G)` is a maximal Tannakian subcategory. -/
theorem ObjectProperty.isMaximalTannakian_top_fdRep (k : Type w) [Field k] (G : Type w) [Group G]
    [Finite G] : (⊤ : ObjectProperty (FDRep k G)).IsMaximalTannakian k :=
  ObjectProperty.isMaximalTannakian_top (isTannakian_fdRep_of_finite k G)

end Maximal

/-- Test in characteristic `2`: `⊤ ⊂ Rep_{𝔽₂}(ℤ/2)` is a Tannakian subcategory. Fails if
Tannakian is read as super-Tannakian (`Rep(G, u)`): when `2 = 0` the super braiding is `0`, so no
category is super-Tannakian. Catalogue: qt-def-maximal-tannakian-subcategory. -/
theorem ObjectProperty.isTannakianBraidedSubcategory_top_fdRep_zmodTwo :
    (⊤ : ObjectProperty (FDRep (ZMod 2) (Multiplicative (ZMod 2)))).IsTannakianBraidedSubcategory
      (ZMod 2) :=
  ObjectProperty.isTannakianBraidedSubcategory_top (isTannakian_fdRep_of_finite _ _)

/-- `⊤ ⊂ Rep_ℚ(ℤ/2)` is a maximal Tannakian subcategory. Fails for the minimal reading
(`E' ⊂ E → E ⊂ E'`): the trivial representations (`≃ Rep(1)`) form a smaller Tannakian
subcategory, which misses the regular representation.
Catalogue: qt-def-maximal-tannakian-subcategory. -/
theorem ObjectProperty.isMaximalTannakian_top_fdRep_rat_zmodTwo :
    (⊤ : ObjectProperty (FDRep ℚ (Multiplicative (ZMod 2)))).IsMaximalTannakian ℚ :=
  ObjectProperty.isMaximalTannakian_top_fdRep ℚ _

/-- In `Rep_ℚ(ℤ/2)` the only maximal Tannakian subcategory is `⊤`. Fails if maximality is
dropped: the trivial representations (`≃ Rep(1)`) are Tannakian but miss the regular
representation. Catalogue: qt-def-maximal-tannakian-subcategory. -/
theorem ObjectProperty.IsMaximalTannakian.eq_top_fdRep_rat_zmodTwo :
    ∀ E : ObjectProperty (FDRep ℚ (Multiplicative (ZMod 2))), E.IsMaximalTannakian ℚ → E = ⊤ :=
  fun _ hE => hE.eq_top (isTannakian_fdRep_of_finite ℚ _)

section Over

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E]

/-- A symmetric `E` is a braided category over itself, through the identity. -/
def BraidedCategoryOver.self [SymmetricCategory E] : BraidedCategoryOver k E E where
  toFunctor := 𝟭 E
  obj_mem_mugerCenter X Y := SymmetricCategory.symmetry X Y

/-- Witness: `Rep(G)` over itself. -/
def BraidedCategoryOver.fdRep (k : Type w) [Field k] (G : Type w) [Group G] :
    BraidedCategoryOver k (FDRep k G) (FDRep k G) :=
  BraidedCategoryOver.self

section Subcategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [SymmetricCategory C]

/-- A full monoidal subcategory `P` of a symmetric `C` makes `C` a braided category over `P`,
through the inclusion `P ⥤ C`. -/
def BraidedCategoryOver.ofSubcategory (P : ObjectProperty C) [P.IsMonoidal] :
    BraidedCategoryOver k P.FullSubcategory C where
  toFunctor := P.ι
  obj_mem_mugerCenter X Y := SymmetricCategory.symmetry X.obj Y

end Subcategory

/-- The trivial representations in `Rep(G)`, those on which every `g` acts by `id`. -/
def FDRep.isTrivial (k : Type w) [Field k] (G : Type w) [Group G] : ObjectProperty (FDRep k G) :=
  fun X => ∀ g, Action.ρ X g = 𝟙 X.V

/-- The trivial representations form a monoidal subcategory `Vec ⊂ Rep(G)`. -/
instance FDRep.isMonoidal_isTrivial (k : Type w) [Field k] (G : Type w) [Group G] :
    (FDRep.isTrivial k G).IsMonoidal where
  prop_unit _ := rfl
  prop_tensor X Y hX hY g := by
    rw [Action.tensor_ρ, hX g, hY g, id_tensorHom_id]
    rfl

/-- Witness: `Rep(G)` is a braided category over its subcategory `Vec` of trivial
representations, through the inclusion `Vec ⥤ Rep(G)` (DGNO §4.2: over `Vec` is no extra
structure). -/
def BraidedCategoryOver.trivialFDRep (k : Type w) [Field k] (G : Type w) [Group G] :
    BraidedCategoryOver k (FDRep.isTrivial k G).FullSubcategory (FDRep k G) :=
  BraidedCategoryOver.ofSubcategory _

/-- The representations of `G × H` on which `H` acts trivially, i.e. `Rep(G)` pulled
back along `G × H → G`. -/
def FDRep.isTrivialOnSnd (k : Type w) [Field k] (G H : Type w) [Group G] [Group H] :
    ObjectProperty (FDRep k (G × H)) :=
  fun X => ∀ h : H, Action.ρ X (1, h) = 𝟙 X.V

/-- The representations trivial on `H` form a monoidal subcategory of `Rep(G × H)`. -/
instance FDRep.isMonoidal_isTrivialOnSnd (k : Type w) [Field k] (G H : Type w) [Group G]
    [Group H] : (FDRep.isTrivialOnSnd k G H).IsMonoidal where
  prop_unit _ := rfl
  prop_tensor X Y hX hY h := by
    rw [Action.tensor_ρ, hX h, hY h, id_tensorHom_id]
    rfl

/-- Model: `Rep(G × H)` is a braided category over `E = Rep(G)`, its representations trivial on
`H`, through the inclusion `E ⥤ Rep(G × H)` (a braided functor into `Rep(G × H)′ = Rep(G × H)`).
`E` is not `Vec` once `G ≠ 1`. -/
def BraidedCategoryOver.fdRepProd (k : Type w) [Field k] (G H : Type w) [Group G] [Group H] :
    BraidedCategoryOver k (FDRep.isTrivialOnSnd k G H).FullSubcategory (FDRep k (G × H)) :=
  BraidedCategoryOver.ofSubcategory _

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

section Central

variable [SymmetricCategory E]

/-- A braided category over `E` is a tensor category over `E`: `T` followed by the embedding
`C ⥤ Z(C)`, `X ↦ (X, c_{X,-})`, is a central functor `E ⥤ Z(C)`, braided for DGNO's braiding on
`Z(C)`. Its braidedness is the Müger condition on `T(E)`: `c_{T X, T Y} = c_{T Y, T X}⁻¹`. -/
theorem BraidedCategoryOver.exists_centralFunctor (T : BraidedCategoryOver k E C) :
    ∃ F : CentralFunctor E C, F.toFunctor = T.toFunctor ⋙ Center.ofBraided C :=
  ⟨{ toFunctor := T.toFunctor ⋙ Center.ofBraided C
     braided :=
      letI : BraidedCategory (Center C) := reverseBraiding (Center C)
      { braided := fun X Y => by
          ext
          have h := Functor.Braided.braided (F := T.toFunctor) X Y
          have hT := T.obj_mem_mugerCenter X (T.toFunctor.obj Y)
          simp only [Functor.comp_obj, Functor.comp_map, Functor.LaxMonoidal.comp_μ,
            Center.comp_f, Center.ofBraided_μ_f, Center.ofBraided_map_f]
          erw [Category.id_comp, Category.id_comp, h]
          rw [(Iso.comp_hom_eq_id _).1 hT]
          congr 1
          symm
          apply Iso.inv_ext'
          change (Center.braiding ((Center.ofBraided C).obj (T.toFunctor.obj Y))
            ((Center.ofBraided C).obj (T.toFunctor.obj X))).hom.f ≫
              (Center.braiding _ _).inv.f = 𝟙 _
          rw [← Center.comp_f, Iso.hom_inv_id]
          rfl } }, rfl⟩

/-- `T(E)` lies in DGNO's `C′ = ⊤′`: `c_{T X, Y} ∘ c_{Y, T X} = id` for every `Y ∈ C`. -/
theorem BraidedCategoryOver.obj_mem_centralizer (T : BraidedCategoryOver k E C) (X : E) :
    BraidedCategory.centralizer (⊤ : ObjectProperty C) (T.toFunctor.obj X) := fun Y _ => by
  rw [(Iso.hom_comp_eq_id _).1 (T.obj_mem_mugerCenter X Y), Iso.inv_hom_id]

end Central

section Flux

open FluxSVec PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

/-- A braided category over `sVec`: the toric code times `sVec`, with
`sVec` going to the pure parities. -/
def BraidedCategoryOver.flux : BraidedCategoryOver ℂ SVecFD Flux where
  toFunctor := fermion
  braided := fermionBraided
  obj_mem_mugerCenter := mugerCenter_fermion_obj

/-- Exactly the simple objects with neither charge nor flux are transparent in `Flux`; these are
the values of `BraidedCategoryOver.flux` on simple objects. -/
theorem BraidedCategoryOver.flux_mugerCenter_iff (g : Deg) :
    BraidedCategory.mugerCenter Flux (GMat.simpleObj sign g) ↔ g.1 = 0 ∧ g.2.1 = 0 :=
  mugerCenter_simpleObj_iff g

/-- Braided is not enough: the pure charges form an image of `Rep(ℤ/2)` under a braided functor,
centralising itself, yet they do not make `Flux` a braided category over `Rep(ℤ/2)`. -/
theorem BraidedCategoryOver.not_charge :
    letI := repZ2Symmetric
    ¬ ∃ T : BraidedCategoryOver ℂ RepZ2FD Flux, T.toFunctor = charge := by
  let := repZ2Symmetric
  rintro ⟨T, hT⟩
  have h := T.obj_mem_mugerCenter RepZ2FD.odd
  rw [hT] at h
  exact not_mugerCenter_charge_odd h

/-- Landing in the Müger centre is not enough: the monoidal functor sending `Rep(ℤ/2)` to the pure
parities makes the boson a fermion, so it does not make `Flux` a braided category over
`Rep(ℤ/2)`. -/
theorem BraidedCategoryOver.not_parity :
    letI := repZ2Symmetric
    ¬ ∃ T : BraidedCategoryOver ℂ RepZ2FD Flux, T.toFunctor = parity := by
  let := repZ2Symmetric
  rintro ⟨T, hT⟩
  exact not_parity_braided.false (hT ▸ T.braided)

end Flux

variable [BraidedCategory E]

/-- A full braided subcategory `P ⊂ C` contains `P`: its inclusion (DGNO §4.4.1, a fusion
subcategory `E ⊂ D`).
-/
def BraidedCategoryContaining.ofSubcategory (P : ObjectProperty C) [P.IsMonoidal] :
    BraidedCategoryContaining k P.FullSubcategory C where
  toFunctor := P.ι

/-- The embedding `E ⥤ C` reflects isomorphism: `T X ≅ T Y` iff `X ≅ Y`. -/
theorem BraidedCategoryContaining.nonempty_iso_iff (T : BraidedCategoryContaining k E C)
    (X Y : E) : Nonempty (T.toFunctor.obj X ≅ T.toFunctor.obj Y) ↔ Nonempty (X ≅ Y) :=
  ⟨fun ⟨i⟩ => ⟨T.toFunctor.preimageIso i⟩, fun ⟨i⟩ => ⟨T.toFunctor.mapIso i⟩⟩

/-- The embedding is full, tested at `E = Rep(ℤ/2)`, `C = Vec`: there the forgetful functor is
braided, `ℚ`-linear and faithful but not full, so it must not be an embedding of `Rep(ℤ/2)`.
Fails if fullness is dropped.
Catalogue: qt-def-braided-fusion-category-containing-a-given-symmetric-fusion. -/
theorem BraidedCategoryContaining.full_forget :
    ∀ T : BraidedCategoryContaining ℚ (FDRep ℚ (Multiplicative (ZMod 2))) (FGModuleCat ℚ),
      T.toFunctor.Full :=
  fun T => T.full

/-- The embedding is braided: `T(c_{X,Y}) = μ⁻¹ ∘ c_{T X, T Y} ∘ μ`. -/
theorem BraidedCategoryContaining.map_braiding (T : BraidedCategoryContaining k E C) (X Y : E) :
    T.toFunctor.map (β_ X Y).hom = Functor.OplaxMonoidal.δ T.toFunctor X Y ≫
      (β_ (T.toFunctor.obj X) (T.toFunctor.obj Y)).hom ≫ Functor.LaxMonoidal.μ T.toFunctor Y X :=
  Functor.map_braiding T.toFunctor X Y

end Over

end CategoryTheory

import Canon.AlgebraicTopology.TQFT.ModularObject.InternalStringDiagram
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

open CategoryTheory CategoryTheory.MonoidalCategory Opposite TensorProduct Limits

universe u v w u₁ u₂ u₃

namespace Bordism

variable (k : Type v) [Field k]

section Generators

variable (S : Type w) [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S]
  [MonoidalPreadditive S] [MonoidalLinear k S]

/-- Degenerate case: if the unit `𝟙_ S` is a zero object, every object of `S` is zero
(`X ≅ X ⊗ 𝟙`), so all four generator bimodules vanish. -/
theorem internalStringDiagram_subsingleton_of_isZero (h : IsZero (𝟙_ S)) (A B C : S) :
    Subsingleton ((((internalStringDiagram k S).pants.obj C).functor.obj (op A)).obj B) ∧
    Subsingleton ((((internalStringDiagram k S).copants.obj (op B)).functor.obj (op A)).obj C) ∧
    Subsingleton (((internalStringDiagram k S).cup.functor.obj (op A)).obj (SingleObj.star k)) ∧
    Subsingleton (((internalStringDiagram k S).cap.functor.obj (op (SingleObj.star k))).obj A) := by
  have hX : ∀ X : S, IsZero X := fun X => by
    have h0 : IsZero (X ⊗ 𝟙_ S) := by
      rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, h.eq_of_src (𝟙 _) 0,
        MonoidalPreadditive.whiskerLeft_zero]
    exact h0.of_iso (ρ_ X).symm
  exact ⟨⟨fun f g => (hX A).eq_of_src (f : A ⟶ B ⊗ C) g⟩,
    ⟨fun f g => (hX C).eq_of_tgt (f : A ⊗ B ⟶ C) g⟩,
    ⟨fun f g => h.eq_of_tgt (f : A ⟶ 𝟙_ S) g⟩, ⟨fun f g => h.eq_of_src (f : 𝟙_ S ⟶ A) g⟩⟩

/-- Pants is corepresented by the tensor product (Yoneda): `𝟙_{B ⊗ C}` is a universal element of
`Z̃(pants)^{B ⊗ C}_{B,C}`, every `f : A ⟶ B ⊗ C` being its restriction along `f`. -/
theorem internalStringDiagram_pants_universal (B C : S) :
    ∃ x : (((internalStringDiagram k S).pants.obj C).functor.obj (op (B ⊗ C))).obj B,
      ∀ {A : S} (f : A ⟶ B ⊗ C),
        ((((internalStringDiagram k S).pants.obj C).functor.map f.op).app B).hom x = f :=
  ⟨𝟙 (B ⊗ C), fun f => Category.comp_id f⟩

/-- Reverse pants is represented by the tensor product: `𝟙_{A ⊗ B}` is a universal element of
`Z̃(reverse pants)^{A,B}_{A ⊗ B}`, every `g : A ⊗ B ⟶ C` being its image under `g`. -/
theorem internalStringDiagram_copants_universal (A B : S) :
    ∃ x : (((internalStringDiagram k S).copants.obj (op B)).functor.obj (op A)).obj (A ⊗ B),
      ∀ {C : S} (g : A ⊗ B ⟶ C),
        ((((internalStringDiagram k S).copants.obj (op B)).functor.obj (op A)).map g).hom x = g :=
  ⟨𝟙 (A ⊗ B), fun g => Category.id_comp g⟩

/-- Pants is additive in its curried label `C` (bilinearity of `⊗`): `g + g'` acts as the sum. -/
theorem internalStringDiagram_pants_map_add {C C' : S} (g g' : C ⟶ C') (A B : S)
    (x : (((internalStringDiagram k S).pants.obj C).functor.obj (op A)).obj B) :
    ((((internalStringDiagram k S).pants.map (g + g')).hom.app (op A)).app B).hom x =
      ((((internalStringDiagram k S).pants.map g).hom.app (op A)).app B).hom x +
        ((((internalStringDiagram k S).pants.map g').hom.app (op A)).app B).hom x :=
  (congrArg ((x : A ⟶ B ⊗ C) ≫ ·) (MonoidalPreadditive.whiskerLeft_add g g')).trans
    (Preadditive.comp_add _ _ _ _ _ _)

/-- The values (48)-(49): the cup bimodule of `Z̃` is `Z(cup)_*`, with value `Hom_S(A, 𝟙)` at the
label `A`, and the cap bimodule is `Z(cup)^*`, with value `Hom_S(𝟙, A)`. -/
theorem internalStringDiagram_cup_cap_value (A : S) :
    (internalStringDiagram k S).cup = (tensorUnitFunctor k S).toLinearProfunctor k ∧
      (internalStringDiagram k S).cap = (tensorUnitFunctor k S).toLinearProfunctorRev k ∧
      ((((internalStringDiagram k S).cup.functor.obj (op A)).obj (SingleObj.star k) : Type v) =
        (A ⟶ 𝟙_ S)) ∧
      ((((internalStringDiagram k S).cap.functor.obj (op (SingleObj.star k))).obj A : Type v) =
        (𝟙_ S ⟶ A)) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Generators

section UnitFunctor

variable (S : Type w) [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S]

/-- `Z(cup)` picks out the unit object of `S`. -/
theorem tensorUnitFunctor_obj (X : SingleObj k) : (tensorUnitFunctor k S).obj X = 𝟙_ S :=
  rfl

/-- `Z(cup)` sends the scalar `a` to `a • 𝟙` on the unit. -/
theorem tensorUnitFunctor_map (a : k) :
    (tensorUnitFunctor k S).map (X := SingleObj.star k) (Y := SingleObj.star k) a =
      a • 𝟙 (𝟙_ S) := by
  change algebraMap k (End (𝟙_ S)) a = _
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

/-- `Z(cup)` is additive on morphisms: a sum of scalars goes to the sum of their images. -/
theorem tensorUnitFunctor_map_add (a b : SingleObj.star k ⟶ SingleObj.star k) :
    (tensorUnitFunctor k S).map (a + b) =
      (tensorUnitFunctor k S).map a + (tensorUnitFunctor k S).map b := by
  rw [tensorUnitFunctor_map k S a, tensorUnitFunctor_map k S b]
  exact (tensorUnitFunctor_map k S (a + b)).trans (add_smul a b _)

/-- `Z(cup)` is `k`-linear on morphisms: `r • a` goes to `r` times the image of `a`. -/
theorem tensorUnitFunctor_map_smul (r : k) (a : SingleObj.star k ⟶ SingleObj.star k) :
    (tensorUnitFunctor k S).map (r • a) = r • (tensorUnitFunctor k S).map a := by
  rw [tensorUnitFunctor_map k S a]
  exact (tensorUnitFunctor_map k S (r * a)).trans (mul_smul r a _)

/-- A product of scalars goes to the composite of their images. -/
theorem tensorUnitFunctor_map_mul (a b : k) :
    (tensorUnitFunctor k S).map (X := SingleObj.star k) (Y := SingleObj.star k) (a * b) =
      (tensorUnitFunctor k S).map (X := SingleObj.star k) (Y := SingleObj.star k) a ≫
        (tensorUnitFunctor k S).map (X := SingleObj.star k) (Y := SingleObj.star k) b := by
  rw [tensorUnitFunctor_map, tensorUnitFunctor_map, tensorUnitFunctor_map]
  exact (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm] :
    (a * b) • 𝟙 (𝟙_ S) = (a • 𝟙 (𝟙_ S)) ≫ (b • 𝟙 (𝟙_ S)))

/-- `Z(cup)` is faithful as soon as the unit of `S` is not a zero object: distinct scalars have
distinct images. -/
theorem tensorUnitFunctor_map_injective (h : ¬ IsZero (𝟙_ S)) :
    Function.Injective fun a : k =>
      (tensorUnitFunctor k S).map (X := SingleObj.star k) (Y := SingleObj.star k) a := by
  intro a b hab
  simp only [tensorUnitFunctor_map] at hab
  by_contra hne
  have h0 : (a - b) • 𝟙 (𝟙_ S) = 0 := by rw [sub_smul, hab, sub_self]
  exact h ((IsZero.iff_id_eq_zero _).mpr ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)))

/-- Degenerate case: if the unit of `S` is a zero object, every scalar goes to zero. -/
theorem tensorUnitFunctor_map_eq_zero_of_isZero (h : IsZero (𝟙_ S)) (a : k) :
    (tensorUnitFunctor k S).map (X := SingleObj.star k) (Y := SingleObj.star k) a = 0 :=
  h.eq_of_src _ _

/-- Uniqueness: a `k`-linear functor out of the one-object category of `k` is determined by the
object it picks out, so `Z(cup)` is the only one that picks out the unit of `S`. -/
theorem eq_tensorUnitFunctor_of_obj_eq (F : SingleObj k ⥤ S) [F.Additive] [F.Linear k]
    (h : F.obj (SingleObj.star k) = 𝟙_ S) : F = tensorUnitFunctor k S := by
  refine CategoryTheory.Functor.ext (fun _ => h) fun X Y a => ?_
  have h1 : F.map (X := SingleObj.star k) (Y := SingleObj.star k) a =
      a • 𝟙 (F.obj (SingleObj.star k)) := by
    have h2 := F.map_smul (R := k) (X := SingleObj.star k) (Y := SingleObj.star k) a
      (𝟙 (SingleObj.star k))
    rw [F.map_id] at h2
    rw [← h2]
    exact congrArg (F.map (X := SingleObj.star k) (Y := SingleObj.star k)) (mul_one a).symm
  have h3 : ∀ {A B : S} (e : A = B), a • 𝟙 A = eqToHom e ≫ (a • 𝟙 B) ≫ eqToHom e.symm := by
    rintro A _ rfl
    rw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h1.trans ((h3 h).trans (congrArg (fun f : 𝟙_ S ⟶ 𝟙_ S => eqToHom h ≫ f ≫ eqToHom h.symm)
    (tensorUnitFunctor_map k S a).symm))

end UnitFunctor

section Action

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]

/-- The identity 2-morphism acts as the identity (with trivial comparison isomorphisms). -/
theorem actionOnDiagrams_refl_id (F : C ⥤ D) [F.Additive] [F.Linear k] :
    actionOnDiagrams k (Iso.refl (F.toLinearProfunctor k)) (Iso.refl _) (𝟙 F) = 𝟙 _ := by
  refine InducedCategory.Hom.ext (NatTrans.ext (funext fun d => NatTrans.ext
    (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))))
  exact Category.comp_id (x : d.unop ⟶ F.obj c)

/-- Compatibility with vertical composition: `Z̃(κ') ∘ Z̃(κ) = Z̃(κ' ∘ κ)` when the middle
comparison isomorphism is shared. -/
theorem actionOnDiagrams_comp {F G H : C ⥤ D} [F.Additive] [F.Linear k] [G.Additive]
    [G.Linear k] [H.Additive] [H.Linear k] {MS MT MU : LinearProfunctor k C D}
    (ζS : MS ≅ F.toLinearProfunctor k) (ζT : MT ≅ G.toLinearProfunctor k)
    (ζU : MU ≅ H.toLinearProfunctor k) (κ : F ⟶ G) (κ' : G ⟶ H) :
    actionOnDiagrams k ζS ζT κ ≫ actionOnDiagrams k ζT ζU κ' =
      actionOnDiagrams k ζS ζU (κ ≫ κ') := by
  have h : Functor.toLinearProfunctorMap k κ ≫ Functor.toLinearProfunctorMap k κ' =
      Functor.toLinearProfunctorMap k (κ ≫ κ') := by
    refine InducedCategory.Hom.ext (NatTrans.ext (funext fun d => NatTrans.ext
      (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))))
    exact Category.assoc (x : d.unop ⟶ F.obj c) (κ.app c) (κ'.app c)
  simp only [actionOnDiagrams, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (Functor.toLinearProfunctorMap k κ), h]

end Action

section Composite

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [DecidableEq D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  (M : LinearProfunctor k D C) (N : LinearProfunctor k E D) (c : C) (e : E)

/-- With no internal labels the space of internal string diagrams is zero. -/
theorem internalStringDiagramSpace_subsingleton [IsEmpty D] :
    Subsingleton (internalStringDiagramSpace k M N c e) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  congr 1
  exact DFinsupp.ext fun i => isEmptyElim i

/-- The zero diagram is in elementary form (as `0 ⊗ 0` in any labelled summand). -/
theorem isElementary_zero (L : D) : IsElementary k M N c e 0 :=
  ⟨L, 0, 0, by simp only [TensorProduct.tmul_zero, map_zero, Submodule.Quotient.mk_zero]⟩

/-- Elementary form is stable under scalars. -/
theorem IsElementary.smul {x : internalStringDiagramSpace k M N c e}
    (hx : IsElementary k M N c e x) (a : k) : IsElementary k M N c e (a • x) := by
  obtain ⟨L, m, n, rfl⟩ := hx
  refine ⟨L, a • m, n, ?_⟩
  rw [← TensorProduct.smul_tmul', map_smul, Submodule.Quotient.mk_smul]

end Composite

section CoendAgreement

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type v} [Category.{v} D] [Preadditive D] [Linear k D] [DecidableEq D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  (M : LinearProfunctor k D C) (N : LinearProfunctor k E D) (c : C) (e : E)

/-- Coend agreement: the internal string diagram space is `k`-linearly isomorphic to the value at
`(c, e)` of the composite bimodule `LinearProfunctor.comp N M` (the coend `∫^L N(L, e) ⊗ M(c, L)`,
with the tensor factors exchanged). -/
theorem internalStringDiagramSpace_equiv_comp
    [∀ F : Dᵒᵖ ⥤ D ⥤ ModuleCat.{v} k, HasCoend F] :
    Nonempty (internalStringDiagramSpace k M N c e ≃ₗ[k]
      ((N.comp M).functor.obj (op c)).obj e) := by
  let F := ((N.compIntegrand M).obj (op c)).obj e
  let ι : ∀ L : D, compositeSummand k M N c e L →ₗ[k] (coend F : ModuleCat.{v} k) := fun L =>
    (coend.ι F L).hom ∘ₗ (TensorProduct.comm k _ _).toLinearMap
  have hcond : ∀ {L L' : D} (f : L ⟶ L') (m : (M.functor.obj (op c)).obj L)
      (n : (N.functor.obj (op L')).obj e),
      (coend.ι F L').hom (n ⊗ₜ ((M.functor.obj (op c)).map f).hom m) =
        (coend.ι F L).hom (((N.functor.map f.op).app e).hom n ⊗ₜ m) := fun f m n =>
    (congrArg (fun φ => φ.hom (n ⊗ₜ m)) (coend.condition F f)).symm
  have hrel : compositeRel k M N c e ≤ LinearMap.ker (DirectSum.toModule k D _ ι) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L, L', f, m, n, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, DirectSum.toModule_lof]
    exact sub_eq_zero.mpr (hcond f m n)
  let φ := (compositeRel k M N c e).liftQ (DirectSum.toModule k D _ ι) hrel
  let g : ∀ L : D, (F.obj (op L)).obj L ⟶ ModuleCat.of k (internalStringDiagramSpace k M N c e) :=
    fun L => ModuleCat.ofHom ((compositeRel k M N c e).mkQ ∘ₗ
      DirectSum.lof k D (compositeSummand k M N c e) L ∘ₗ (TensorProduct.comm k _ _).toLinearMap)
  have hg : ∀ ⦃L L' : D⦄ (f : L ⟶ L'), (F.map f.op).app L ≫ g L = (F.obj (op L')).map f ≫ g L' :=
    fun L L' f => ModuleCat.MonoidalCategory.tensor_ext fun n m => by
      refine ((Submodule.Quotient.eq _).mpr ?_).symm
      exact Submodule.subset_span ⟨L, L', f, m, n, rfl⟩
  let ψ := coend.desc (F := F) g hg
  refine ⟨LinearEquiv.ofLinearMap φ ψ.hom ?_ ?_⟩
  · have h : ψ ≫ ModuleCat.ofHom φ = 𝟙 _ := coend.hom_ext fun L =>
      ModuleCat.MonoidalCategory.tensor_ext fun n m => by
        change φ ((coend.ι F L ≫ ψ).hom (n ⊗ₜ m)) = (coend.ι F L).hom (n ⊗ₜ m)
        rw [coend.ι_desc]
        change (DirectSum.toModule k D _ ι) (DirectSum.lof k D _ L (m ⊗ₜ n)) = _
        rw [DirectSum.toModule_lof]
        rfl
    exact congrArg ModuleCat.Hom.hom h
  · refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun L =>
      TensorProduct.ext' fun m n => ?_)
    change ψ.hom ((DirectSum.toModule k D _ ι) (DirectSum.lof k D _ L (m ⊗ₜ n))) = _
    rw [DirectSum.toModule_lof]
    change (coend.ι F L ≫ ψ).hom (n ⊗ₜ m) = _
    rw [coend.ι_desc]
    rfl

end CoendAgreement

end Bordism

namespace CategoryTheory

open MonoidalCategory

section Counit

variable {C : Type w} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] ComonObj.instTensorUnit in
/-- The trivial Frobenius structure on the unit has normalized counit. -/
theorem isNormalizedCounit_tensorUnit : IsNormalizedCounit (𝟙_ C) := by
  change 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.comp_id]

/-- A normalized counit splits the unit `u : 𝟙 ⟶ R`, which is therefore a monomorphism. -/
theorem IsNormalizedCounit.mono_one {R : C} [MonObj R] [ComonObj R]
    (h : IsNormalizedCounit R) : Mono (MonObj.one (X := R)) := by
  have : IsSplitMono (MonObj.one (X := R)) := IsSplitMono.mk' ⟨ComonObj.counit, h⟩
  infer_instance

end Counit

section Fusion

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type w} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- The index set of simples is finite: a fusion category has finitely many simples up to
isomorphism, and the `L_i` are pairwise non-isomorphic. -/
theorem FusionBasisData.finite_ι (B : FusionBasisData k C) : Finite B.ι := by
  obtain ⟨n, T, hT⟩ := IsMultifusionCategory.exists_simple_representatives (k := k) (C := C)
  choose f hf using fun i => hT (B.L i) (B.simple i)
  refine Finite.of_injective f fun i i' hii' => B.distinct i i' ?_
  obtain ⟨a⟩ := hf i
  obtain ⟨b⟩ := hf i'
  rw [hii'] at a
  exact ⟨a ≪≫ b.symm⟩

/-- The dual basis reads off coordinates: for `x : L_i ⊗ L_j ⟶ L_l`, `x ∘ ê^r` is the `r`-th
coordinate of `x` in the basis `e` times `id_{L_l}`. -/
theorem FusionBasisData.eHat_comp_eq_repr_smul (B : FusionBasisData k C) (i j l : B.ι)
    (r : B.R i j l) (x : B.L i ⊗ B.L j ⟶ B.L l) :
    B.eHat i j l r ≫ x = (B.e i j l).repr x r • 𝟙 (B.L l) := by
  conv_lhs => rw [← (B.e i j l).sum_repr x]
  simp only [Preadditive.comp_sum, Linear.comp_smul, B.eHat_comp_e, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Unit component: for `i = j = l` the unit, `mulComponent` is `φ ⊠ ᘁφ⁻¹` for the unitor-built
isomorphism `φ : L_u ⊗ L_u ≅ L_u`, independently of the chosen bases `e`, `ê`. -/
theorem FusionBasisData.mulComponent_unit (B : FusionBasisData k C) :
    let φ : B.L B.unitIndex ⊗ B.L B.unitIndex ≅ B.L B.unitIndex :=
      (B.unitIso ⊗ᵢ B.unitIso) ≪≫ λ_ (𝟙_ C) ≪≫ B.unitIso.symm
    B.mulComponent B.unitIndex B.unitIndex B.unitIndex = φ.hom ⊗ₜ leftAdjointMate φ.inv := by
  set u := B.unitIndex
  intro φ
  have leftAdjointMate_smul : ∀ {X Y : C} (a : k) (f : X ⟶ Y),
      leftAdjointMate (a • f) = a • leftAdjointMate f := fun a f => by
    simp only [leftAdjointMate, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul]
  have := B.simple u
  have hrank : Module.finrank k (B.L u ⊗ B.L u ⟶ B.L u) = 1 := by
    rw [← (Linear.homCongr k (φ ≪≫ B.unitIso).symm B.unitIso.symm).finrank_eq]
    exact IsFusionCategory.finrank_end_tensorUnit
  have hne : φ.hom ≠ 0 := fun h0 => id_nonzero (B.L u) (by
    rw [← φ.inv_hom_id, h0, Limits.comp_zero])
  have hcard : Fintype.card (B.R u u u) = 1 := by
    rw [← Module.finrank_eq_card_basis (B.e u u u), hrank]
  obtain ⟨r, hr⟩ := Fintype.card_eq_one_iff.mp hcard
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' φ.hom hne).mp hrank (B.e u u u r)
  have hy : B.eHat u u u r ≫ B.e u u u r = 𝟙 _ := by
    rw [B.eHat_comp_e, if_pos rfl]
  have ha0 : a ≠ 0 := fun h0 => id_nonzero (B.L u) (by
    rw [← hy, ← ha, h0, zero_smul, Limits.comp_zero])
  have hyφ : B.eHat u u u r = a⁻¹ • φ.inv := by
    have h1 : a • (B.eHat u u u r ≫ φ.hom) = 𝟙 _ := by
      rw [← Linear.comp_smul, ha, hy]
    calc B.eHat u u u r = (B.eHat u u u r ≫ φ.hom) ≫ φ.inv := by
          rw [Category.assoc, φ.hom_inv_id, Category.comp_id]
      _ = a⁻¹ • φ.inv := by
          rw [← inv_smul_smul₀ ha0 (B.eHat u u u r ≫ φ.hom), h1, Linear.smul_comp,
            Category.id_comp]
  rw [FusionBasisData.mulComponent, Fintype.sum_eq_single r fun s hs => absurd (hr s) hs, ← ha,
    hyφ, leftAdjointMate_smul, TensorProduct.smul_tmul, smul_smul, mul_inv_cancel₀ ha0, one_smul]

end Fusion

end CategoryTheory

namespace Bordism.InternalStringDiagramSanity

/-- The sign representation of `ℤˣ = {±1}` on the line `ℚ`: `u ↦ (u : ℤ) • id`. -/
def sgnRep : Representation ℚ ℤˣ ℚ :=
  (algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom.comp
    ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ))

/-- The generator `-1` acts by `-1` on the sign line. -/
theorem sgnRep_neg_one (x : ℚ) : sgnRep (-1) x = -x := by
  simp [sgnRep]

/-- Example (rank two): `Z̃` on generators for `S = Rep_ℚ(ℤˣ) ≃ Vec_{ℤ/2}`: pants
`Hom(A, B ⊗ C)`, reverse pants `Hom(A ⊗ B, C)`, cup `Hom(A, 𝟙)`, cap `Hom(𝟙, A)` as bimodules
over `S`. The source gives no example at Definition 4.1. -/
noncomputable def generatorBimodulesRepUnits : GeneratorBimodules ℚ (Rep.{0} ℚ ℤˣ) :=
  internalStringDiagram ℚ (Rep.{0} ℚ ℤˣ)

/-- Model (rank two, finite-dimensional): the same for `S = FDRep ℚ ℤˣ`.
Witness: uncited (as above). -/
noncomputable def generatorBimodulesFDRepUnits : GeneratorBimodules ℚ (FDRep ℚ ℤˣ) :=
  internalStringDiagram ℚ (FDRep ℚ ℤˣ)

/-- Every morphism from the sign line to the unit of `Rep ℚ ℤˣ` vanishes: equivariance under
`-1` gives `f(-x) = f(x)`, so `2 f(x) = 0`. -/
theorem sgn_hom_unit_apply (f : Rep.of sgnRep ⟶ 𝟙_ (Rep.{0} ℚ ℤˣ)) (x : ℚ) : f.hom x = 0 := by
  have h := Rep.hom_comm_apply f (-1) x
  simp only [Rep.tensorUnit_ρ, sgnRep_neg_one, map_neg] at h
  let φ : ℚ → ℚ := fun t => f.hom t
  have h2 : -φ x = φ x := h.trans (Representation.trivial_apply (k := ℚ) (G := ℤˣ) (-1) (f.hom x))
  show φ x = 0
  linarith

/-- Test (rank two): the cup bimodule `Z̃(cup)^{sgn} = Hom(sgn, 𝟙)` of the model vanishes on the
sign line, so the sign line is not isomorphic to the unit and `S` is not `Vec_ℚ`. -/
theorem cup_sgn_subsingleton :
    Subsingleton ((generatorBimodulesRepUnits.cup.functor.obj (op (Rep.of sgnRep))).obj
      (SingleObj.star ℚ)) :=
  ⟨fun f g => by
    show (f : Rep.of sgnRep ⟶ 𝟙_ (Rep.{0} ℚ ℤˣ)) = (g : Rep.of sgnRep ⟶ 𝟙_ (Rep.{0} ℚ ℤˣ))
    exact Rep.hom_ext (DFunLike.ext _ _ fun x =>
      (sgn_hom_unit_apply f x).trans (sgn_hom_unit_apply g x).symm)⟩

/-- Model (rank two): the generator bimodules of `S = Rep_ℚ(ℤˣ) ≃ Vec_{ℤ/2}`, i.e.
`generatorBimodulesRepUnits`. Its cup
bimodule vanishes on the sign line (`cup_sgn_subsingleton`), so `S` has two simple objects.
Catalogue: qt-def-internal-string-diagram-construction. -/
noncomputable def repGenerators : GeneratorBimodules ℚ (Rep.{0} ℚ ℤˣ) :=
  internalStringDiagram ℚ (Rep.{0} ℚ ℤˣ)

/-- The short-named model is the rank-two model `generatorBimodulesRepUnits`. -/
theorem repGenerators_eq : repGenerators = generatorBimodulesRepUnits :=
  rfl

/-- The unit of `Rep ℚ ℤˣ`, the trivial line, is not a zero object. -/
theorem unit_rep_not_isZero : ¬ IsZero (𝟙_ (Rep.{0} ℚ ℤˣ)) := fun h => by
  have h1 := congrArg (fun f : 𝟙_ (Rep.{0} ℚ ℤˣ) ⟶ 𝟙_ (Rep.{0} ℚ ℤˣ) => f.hom (1 : ℚ))
    ((IsZero.iff_id_eq_zero _).mp h)
  exact one_ne_zero (α := ℚ) h1

/-- In the model `Rep ℚ ℤˣ ≃ Vec_{ℤ/2}`, `Z(cup)` picks out the trivial line, on which the image
of the scalar `a` is multiplication by `a`. -/
theorem tensorUnitFunctor_rep_map_hom_apply (a x : ℚ) :
    ((tensorUnitFunctor ℚ (Rep.{0} ℚ ℤˣ)).map (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ)
      a).hom x = a * x := by
  rw [tensorUnitFunctor_map]
  rfl

/-- In the model `Rep ℚ ℤˣ ≃ Vec_{ℤ/2}`, `Z(cup)` is faithful: distinct scalars act differently
on the trivial line. -/
theorem tensorUnitFunctor_rep_map_injective :
    Function.Injective fun a : ℚ =>
      (tensorUnitFunctor ℚ (Rep.{0} ℚ ℤˣ)).map (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ)
        a :=
  tensorUnitFunctor_map_injective ℚ (Rep.{0} ℚ ℤˣ) unit_rep_not_isZero

end Bordism.InternalStringDiagramSanity

namespace CategoryTheory.InternalStringDiagramSanity

section Vec

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type u) [Field k]

/-- `Vec_k` is rigid: right duals, and left duals through the braiding. -/
noncomputable instance fgModuleCatRigid : RigidCategory (FGModuleCat.{u} k) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

variable {k}

/-- `Hom(𝟙, W) ≃ W` in `Vec`, `f ↦ f 1`. -/
noncomputable def vecHomUnitEquiv (W : FGModuleCat.{u} k) :
    (𝟙_ (FGModuleCat.{u} k) ⟶ W) ≃ₗ[k] W where
  toFun f := f.hom.hom 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton k W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul k _))
  right_inv w := one_smul k w

/-- `Hom(X, ⨁ S) ≃ Π i, Hom(X, S i)` as `k`-modules. -/
noncomputable def vecHomBiproductEquiv {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [HasFiniteBiproducts C] {n : ℕ} (X : C) (S : Fin n → C) :
    (X ⟶ ⨁ S) ≃ₗ[k] ((i : Fin n) → (X ⟶ S i)) where
  toFun g i := g ≫ biproduct.π S i
  map_add' f g := by funext i; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := by funext i; exact Linear.smul_comp _ _ _ _ _ _
  invFun h := biproduct.lift h
  left_inv g := biproduct.hom_ext _ _ fun i => by simp only [biproduct.lift_π]
  right_inv h := by funext i; simp only [biproduct.lift_π]

/-- A monomorphism of `Vec` is injective. -/
theorem vec_injective_of_mono {X Y : FGModuleCat.{u} k} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  let ι : FGModuleCat.of k (LinearMap.ker f.hom.hom) ⟶ Y :=
    FGModuleCat.ofHom (LinearMap.ker f.hom.hom).subtype
  have h : ι ≫ f = 0 ≫ f := by
    ext z
    simp only [ι, Limits.zero_comp]
    exact z.2
  exact congrArg (fun g => g.hom.hom ⟨y, hy⟩) ((cancel_mono f).1 h)

/-- The unit `k` of `Vec` is simple. -/
instance vec_simple_unit : Simple (𝟙_ (FGModuleCat.{u} k)) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h
      subst h
      have h1 := IsIso.inv_hom_id (0 : Y ⟶ 𝟙_ (FGModuleCat.{u} k))
      rw [Limits.comp_zero] at h1
      exact one_ne_zero (α := k) (congrArg (fun g => g.hom.hom (1 : k)) h1.symm)
    · intro hf
      have hs : Function.Surjective f.hom.hom := by
        obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ 0 := by
          by_contra! h
          exact hf (by ext y; exact h y)
        intro c
        refine ⟨(f.hom.hom y)⁻¹ • c • y, ?_⟩
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm c, ← mul_assoc,
          inv_mul_cancel₀ hy, one_mul]
      let e := LinearEquiv.ofBijective f.hom.hom ⟨vec_injective_of_mono f, hs⟩
      exact (e.toFGModuleCatIso).isIso_hom

/-- Every simple object of `Vec` is isomorphic to the unit `k`. -/
theorem vec_nonempty_iso_unit_of_simple (X : FGModuleCat.{u} k) [Simple X] :
    Nonempty (X ≅ 𝟙_ (FGModuleCat.{u} k)) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (by ext x; exact h x)
  let f : 𝟙_ (FGModuleCat.{u} k) ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton k X x)
  have : Mono f := ⟨fun g h hgh => by
    ext y
    exact smul_left_injective k hx (congrArg (fun u => u.hom.hom y) hgh)⟩
  have hf : f ≠ 0 := fun h =>
    hx ((one_smul k x).symm.trans (congrArg (fun u => u.hom.hom (1 : k)) h))
  have := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

/-- `End(𝟙) ≃ k` in `Vec`. -/
noncomputable def vecEndUnitEquiv : (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) ≃ₗ[k] k :=
  vecHomUnitEquiv (𝟙_ (FGModuleCat.{u} k))

/-- `dim ⨁_{i < n} k = n` in `Vec`. -/
theorem vec_finrank_biproduct_unit (n : ℕ) :
    Module.finrank k (⨁ fun _ : Fin n => 𝟙_ (FGModuleCat.{u} k) : FGModuleCat.{u} k) = n := by
  rw [← (vecHomUnitEquiv _).finrank_eq, (vecHomBiproductEquiv (k := k) _ _).finrank_eq,
    (LinearEquiv.piCongrRight fun _ => vecEndUnitEquiv).finrank_eq,
    Module.finrank_fin_fun]

/-- `Vec_k` is a fusion category, with the single simple object `k` (the proof of the
library's `isFusionCategory_vec`, copied, not imported). -/
instance isFusionCategory_vec : IsFusionCategory k (FGModuleCat.{u} k) where
  finiteDimensional_hom _ _ := inferInstance
  exists_iso_biproduct_simple X := by
    refine ⟨Module.finrank k X, fun _ => 𝟙_ _, fun _ => inferInstance, ⟨?_⟩⟩
    exact (LinearEquiv.ofFinrankEq X _
      (vec_finrank_biproduct_unit (Module.finrank k X)).symm).toFGModuleCatIso
  exists_simple_representatives :=
    ⟨1, fun _ => 𝟙_ _, fun X _ => ⟨0, vec_nonempty_iso_unit_of_simple X⟩⟩
  finrank_end_tensorUnit :=
    vecEndUnitEquiv.finrank_eq.trans (Module.finrank_self k)

end Vec

section RankOne

/-- A nonzero vector of a one-dimensional `k`-space is a basis indexed by `Unit`. -/
noncomputable def basisOfFinrankOne {k : Type u} [Field k] {V : Type*} [AddCommGroup V]
    [Module k V] (v : V) (hv : v ≠ 0) (h : Module.finrank k V = 1) : Module.Basis Unit k V :=
  Module.Basis.mk (v := fun _ : Unit => v) (linearIndependent_unique_iff.mpr hv) (by
    rintro w -
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp h w
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(), rfl⟩))

theorem basisOfFinrankOne_apply {k : Type u} [Field k] {V : Type*} [AddCommGroup V]
    [Module k V] (v : V) (hv : v ≠ 0) (h : Module.finrank k V = 1) (r : Unit) :
    basisOfFinrankOne v hv h r = v :=
  Module.Basis.mk_apply _ _ r

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type w} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

omit [IsAlgClosed k] in
/-- `Hom(𝟙 ⊗ 𝟙, 𝟙)` is one-dimensional in a fusion category. -/
theorem finrank_hom_tensorUnit_tensorUnit : Module.finrank k (𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C) = 1 := by
  rw [← (Linear.homCongr k (λ_ (𝟙_ C)).symm (Iso.refl (𝟙_ C))).finrank_eq]
  exact IsFusionCategory.finrank_end_tensorUnit

omit [IsAlgClosed k] in
/-- `Hom(𝟙, 𝟙 ⊗ 𝟙)` is one-dimensional in a fusion category. -/
theorem finrank_hom_tensorUnit_tensorUnit' : Module.finrank k (𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) = 1 := by
  rw [← (Linear.homCongr k (Iso.refl (𝟙_ C)) (λ_ (𝟙_ C)).symm).finrank_eq]
  exact IsFusionCategory.finrank_end_tensorUnit

omit [MonoidalPreadditive C] [RigidCategory C] in
/-- The unitor `λ : 𝟙 ⊗ 𝟙 ≅ 𝟙` is nonzero when `𝟙` is simple. -/
theorem leftUnitor_hom_ne_zero [Simple (𝟙_ C)] : (λ_ (𝟙_ C)).hom ≠ 0 := fun h =>
  id_nonzero (𝟙_ C) (by rw [← (λ_ (𝟙_ C)).inv_hom_id, h, Limits.comp_zero])

omit [MonoidalPreadditive C] [RigidCategory C] in
/-- The inverse unitor `λ⁻¹ : 𝟙 ≅ 𝟙 ⊗ 𝟙` is nonzero when `𝟙` is simple. -/
theorem leftUnitor_inv_ne_zero [Simple (𝟙_ C)] : (λ_ (𝟙_ C)).inv ≠ 0 := fun h =>
  id_nonzero (𝟙_ C) (by rw [← (λ_ (𝟙_ C)).inv_hom_id, h, Limits.zero_comp])

/-- The basis data of a rank-one fusion category (every simple object isomorphic to the unit):
one index, `L = 𝟙`, `I(1,1;1) = Unit`, `e = λ : 𝟙 ⊗ 𝟙 → 𝟙`, `ê = λ⁻¹`, `e ∘ ê = id`. -/
noncomputable def fusionBasisDataOfRankOne [Simple (𝟙_ C)]
    (h : ∀ (X : C) [Simple X], Nonempty (X ≅ 𝟙_ C)) : FusionBasisData k C where
  ι := Unit
  L _ := 𝟙_ C
  simple _ := inferInstance
  unitIndex := ()
  unit_eq := rfl
  exhaustive X _ := ⟨(), h X⟩
  distinct _ _ _ := Subsingleton.elim _ _
  R _ _ _ := Unit
  fintypeR _ _ _ := inferInstance
  decEqR _ _ _ := inferInstance
  e _ _ _ := basisOfFinrankOne (λ_ (𝟙_ C)).hom leftUnitor_hom_ne_zero
    finrank_hom_tensorUnit_tensorUnit
  eHat _ _ _ := basisOfFinrankOne (λ_ (𝟙_ C)).inv leftUnitor_inv_ne_zero
    finrank_hom_tensorUnit_tensorUnit'
  eHat_comp_e _ _ _ r s := by
    rw [basisOfFinrankOne_apply, basisOfFinrankOne_apply, if_pos (Subsingleton.elim r s)]
    exact (λ_ (𝟙_ C)).inv_hom_id

end RankOne

/-- Degenerate model (rank one): the basis data of `Vec_ℂ = FGModuleCat ℂ`, the single simple
object `ℂ`, `A ≅ ℂ ⊠ ℂ` with `e = λ`, `ê = λ⁻¹`. Degenerate under the rank-two rule: a single
simple object, so `mulComponent` has the one unit component only. -/
noncomputable def fusionBasisDataVecComplex : FusionBasisData ℂ (FGModuleCat.{0} ℂ) :=
  fusionBasisDataOfRankOne vec_nonempty_iso_unit_of_simple

/-- Test (honest rank one): the index set of the `Vec_ℂ` model is a point. -/
theorem fusionBasisDataVecComplex_ι : fusionBasisDataVecComplex.ι = Unit :=
  rfl

end CategoryTheory.InternalStringDiagramSanity

namespace CategoryTheory.InternalStringDiagramSanity.VecZModTwo

noncomputable section

open Module

attribute [local instance] Abelian.hasFiniteBiproducts

section Schur

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Preadditive C]
  [Linear k C] [HasKernels C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

omit [HasKernels C] in
/-- An isomorphism between simple objects is a nonzero morphism. -/
theorem iso_hom_ne_zero {X Y : C} [Simple X] (φ : X ≅ Y) : φ.hom ≠ 0 := fun h =>
  id_nonzero X (by rw [← φ.hom_inv_id, h, Limits.zero_comp])

variable (k) in
/-- The basis of `Hom(X, Y)` between simple objects indexed by `{* | p}`, where `p` holds
exactly when `X ≅ Y`: the chosen isomorphism `φ` if `p`, the empty basis of `0` otherwise. -/
def homBasis {X Y : C} [Simple X] [Simple Y] (p : Prop) [Decidable p] (φ : p → (X ≅ Y))
    (hn : ¬ p → ¬ Nonempty (X ≅ Y)) : Basis {_u : Unit // p} k (X ⟶ Y) :=
  if h : p then
    (CategoryTheory.InternalStringDiagramSanity.basisOfFinrankOne (φ h).hom
      (iso_hom_ne_zero (φ h))
      ((finrank_hom_simple_simple_eq_one_iff k X Y).2 ⟨φ h⟩)).reindex
      (Equiv.subtypeUnivEquiv (fun _ => h)).symm
  else
    haveI : IsEmpty {_u : Unit // p} := ⟨fun u => h u.2⟩
    haveI : Subsingleton (X ⟶ Y) := ⟨fun f g => by
      have h0 (f : X ⟶ Y) : f = 0 := by
        by_contra hf
        have := isIso_of_hom_simple hf
        exact hn h ⟨asIso f⟩
      rw [h0 f, h0 g]⟩
    Basis.empty _

theorem homBasis_apply {X Y : C} [Simple X] [Simple Y] (p : Prop) [Decidable p]
    (φ : p → (X ≅ Y)) (hn : ¬ p → ¬ Nonempty (X ≅ Y)) (r : {_u : Unit // p}) :
    homBasis k p φ hn r = (φ r.2).hom := by
  unfold homBasis
  rw [dif_pos r.2, Basis.reindex_apply,
    CategoryTheory.InternalStringDiagramSanity.basisOfFinrankOne_apply]

end Schur

section Rep

/-- `(⨁ S) ⊞ (⨁ T) ≅ ⨁ (S ⊔ T)`. -/
def biprodBiproductSumIso {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    [HasBinaryBiproducts C] {ι κ : Type} [Finite ι] [Finite κ] (S : ι → C) (T : κ → C) :
    (⨁ S) ⊞ (⨁ T) ≅ ⨁ Sum.elim S T where
  hom := biprod.desc (biproduct.desc (f := S) fun i => biproduct.ι (Sum.elim S T) (Sum.inl i))
    (biproduct.desc (f := T) fun j => biproduct.ι (Sum.elim S T) (Sum.inr j))
  inv := biproduct.desc fun
    | .inl i => biproduct.ι S i ≫ biprod.inl
    | .inr j => biproduct.ι T j ≫ biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext' <;> refine biproduct.hom_ext' _ _ fun i => ?_ <;>
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.comp_id] <;>
      erw [biproduct.ι_desc_assoc, biproduct.ι_desc] <;> rfl
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    rcases i with i | i <;> erw [biproduct.ι_desc_assoc, Category.comp_id]
    · change (biproduct.ι S i ≫ biprod.inl) ≫ _ = _
      rw [Category.assoc, biprod.inl_desc]
      exact biproduct.ι_desc _ _
    · change (biproduct.ι T i ≫ biprod.inr) ≫ _ = _
      rw [Category.assoc, biprod.inr_desc]
      exact biproduct.ι_desc _ _

variable {G : Type} [Group G]

/-- `Rep_ℂ(G)` is rigid: right duals, and left duals through the braiding. -/
instance fdRepRigid : RigidCategory (FDRep ℂ G) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- Isomorphic representations have the same dimension. -/
theorem fdRep_finrank_eq_of_iso {X Y : FDRep ℂ G} (e : X ≅ Y) :
    finrank ℂ X = finrank ℂ Y :=
  (FDRep.isoToLinearEquiv e).finrank_eq

/-- `dim (Y ⊞ Z) = dim Y + dim Z` in `Rep_ℂ(G)`. -/
theorem fdRep_finrank_biprod (Y Z : FDRep ℂ G) :
    finrank ℂ (Y ⊞ Z : FDRep ℂ G) = finrank ℂ Y + finrank ℂ Z := by
  let F := forget₂ (FGModuleCat ℂ) (ModuleCat ℂ)
  have := preservesBinaryBiproducts_of_preservesBiproducts (Action.forget (FGModuleCat ℂ) G)
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  let e := F.mapIso ((Action.forget (FGModuleCat ℂ) G).mapBiprod Y Z) ≪≫ F.mapBiprod _ _ ≪≫
    ModuleCat.biprodIsoProd _ _
  have h : finrank ℂ (Y ⊞ Z : FDRep ℂ G) = finrank ℂ (Y × Z) := e.toLinearEquiv.finrank_eq
  rw [h, Module.finrank_prod]

/-- A representation of dimension `0` is a zero object. -/
theorem fdRep_isZero_of_finrank_eq_zero {X : FDRep ℂ G} (h : finrank ℂ X = 0) : IsZero X := by
  have : Subsingleton X := Module.finrank_zero_iff.1 h
  rw [IsZero.iff_id_eq_zero]
  ext x
  exact Subsingleton.elim _ _

/-- The source of a nonzero morphism has positive dimension. -/
theorem fdRep_finrank_pos_of_ne_zero {X Y : FDRep ℂ G} (f : Y ⟶ X) (hf : f ≠ 0) :
    0 < finrank ℂ Y := by
  refine Nat.pos_of_ne_zero fun h => hf ?_
  exact (fdRep_isZero_of_finrank_eq_zero h).eq_of_src _ _

/-- A monomorphism of `Rep_ℂ(G)` is injective. -/
theorem fdRep_injective_of_mono {X Y : FDRep ℂ G} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom.hom :=
  vec_injective_of_mono ((Action.forget (FGModuleCat ℂ) G).map f)

/-- A monomorphism which is not an isomorphism lowers the dimension. -/
theorem fdRep_finrank_lt_of_mono {X Y : FDRep ℂ G} (f : Y ⟶ X) [Mono f] (hf : ¬ IsIso f) :
    finrank ℂ Y < finrank ℂ X := by
  have hi := fdRep_injective_of_mono f
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi) fun h => hf ?_
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hi
  let e := LinearEquiv.ofBijective f.hom.hom.hom ⟨hi, hs⟩
  have : IsIso f.hom := e.toFGModuleCatIso.isIso_hom
  exact Action.isIso_hom_mk f.hom f.comm

/-- A one-dimensional representation is simple. -/
theorem fdRep_simple_of_finrank_eq_one (X : FDRep ℂ G) (h : finrank ℂ X = 1) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro hi hf
      subst hf
      have h0 : IsZero X := by
        rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : Y ⟶ X), Limits.comp_zero]
      have : Subsingleton X := by
        refine ⟨fun x y => ?_⟩
        have e := (IsZero.iff_id_eq_zero _).1 h0
        have hx : x = 0 := congrArg (fun t => t.hom.hom.hom x) e
        have hy : y = 0 := congrArg (fun t => t.hom.hom.hom y) e
        rw [hx, hy]
      rw [finrank_zero_of_subsingleton] at h
      exact zero_ne_one h
    · intro hf
      by_contra hi
      have := fdRep_finrank_lt_of_mono f hi
      exact hf ((fdRep_isZero_of_finrank_eq_zero (by omega)).eq_of_src _ _)

/-- `dim (X ⊗ Y) = dim X · dim Y` in `Rep_ℂ(G)`. -/
theorem fdRep_finrank_tensor (X Y : FDRep ℂ G) :
    finrank ℂ (X ⊗ Y : FDRep ℂ G) = finrank ℂ X * finrank ℂ Y :=
  Module.finrank_tensorProduct (R := ℂ) (M := X) (M' := Y)

/-- `G` acts diagonally on `X ⊗ Y`. -/
theorem fdRep_tensor_ρ_tmul (X Y : FDRep ℂ G) (g : G) (x : X) (y : Y) :
    (X ⊗ Y).ρ g (x ⊗ₜ[ℂ] y) = X.ρ g x ⊗ₜ[ℂ] Y.ρ g y :=
  rfl

/-- `End(𝟙) = ℂ` in `Rep_ℂ(G)`. -/
theorem fdRep_finrank_end_unit : finrank ℂ (𝟙_ (FDRep ℂ G) ⟶ 𝟙_ (FDRep ℂ G)) = 1 := by
  apply le_antisymm
  · refine (LinearMap.finrank_le_finrank_of_injective
      (f := (forget₂ (FDRep ℂ G) (FGModuleCat ℂ)).mapLinearMap ℂ)
      (Functor.map_injective (forget₂ (FDRep ℂ G) (FGModuleCat ℂ)))).trans ?_
    exact ((vecHomUnitEquiv (k := ℂ) (𝟙_ _)).finrank_eq.trans (Module.finrank_self ℂ)).le
  · refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨𝟙 _, fun h => ?_⟩
    exact one_ne_zero (α := ℂ) (congrArg (fun f => f.hom.hom.hom (1 : ℂ)) h)

variable [Finite G]

/-- The order of a finite group is invertible in `ℂ`. -/
instance neZero_card : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩

/-- Helper (Maschke): every object of `Rep_ℂ(G)`, `G` finite, is a finite biproduct of simple
objects, by induction on the dimension (every monomorphism splits, all objects being
injective). -/
theorem fdRep_exists_iso_biproduct_simple (n : ℕ) : ∀ X : FDRep ℂ G, finrank ℂ X = n →
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → FDRep ℂ G),
      (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX
  by_cases hz : IsZero X
  · refine ⟨Empty, inferInstance, (Empty.elim : Empty → FDRep ℂ G), fun i => i.elim, ⟨hz.iso ?_⟩⟩
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ fun i => i.elim
  by_cases hs : Nonempty (Simple X)
  · exact ⟨Unit, inferInstance, fun _ => X, fun _ => hs.some,
      ⟨(biproductUniqueIso (fun _ : Unit => X)).symm⟩⟩
  obtain ⟨Y, f, _, hf⟩ : ∃ (Y : FDRep ℂ G) (f : Y ⟶ X) (_ : Mono f), ¬ (IsIso f ↔ f ≠ 0) := by
    by_contra! h
    exact hs ⟨⟨@fun Y f hm => h Y f hm⟩⟩
  have hf0 : f ≠ 0 ∧ ¬ IsIso f := by
    by_cases hi : IsIso f
    · refine absurd ?_ hz
      have h0 : f = 0 := by by_contra h; exact hf ⟨fun _ => h, fun _ => hi⟩
      subst h0
      rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : Y ⟶ X), Limits.comp_zero]
    · exact ⟨fun h => hf ⟨fun h' => absurd h' hi, fun h' => absurd h h'⟩, hi⟩
  have : IsSplitMono f := IsSplitMono.mk' ⟨Injective.factorThru (𝟙 Y) f,
    Injective.comp_factorThru _ _⟩
  let e : X ≅ Y ⊞ cokernel f :=
    biprod.uniqueUpToIso _ _ (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel f))
  have hsum := (fdRep_finrank_eq_of_iso e).trans (fdRep_finrank_biprod _ _)
  have hY := fdRep_finrank_lt_of_mono f hf0.2
  have hY0 := fdRep_finrank_pos_of_ne_zero f hf0.1
  obtain ⟨ι, _, S, hS, ⟨eY⟩⟩ := ih _ (hX ▸ hY) Y rfl
  have hZ : finrank ℂ (cokernel f).V < n := by omega
  obtain ⟨κ, _, T, hT, ⟨eZ⟩⟩ := ih _ hZ (cokernel f) rfl
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim S T, fun | .inl i => hS i | .inr j => hT j,
    ⟨e ≪≫ biprod.mapIso eY eZ ≪≫ biprodBiproductSumIso S T⟩⟩

/-- The decomposition into simples, indexed by `Fin n`. -/
theorem fdRep_exists_iso_biproduct_simple_fin (X : FDRep ℂ G) :
    ∃ (n : ℕ) (S : Fin n → FDRep ℂ G), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
  obtain ⟨ι, _, S, hS, ⟨e⟩⟩ := fdRep_exists_iso_biproduct_simple _ X rfl
  let eι := Fintype.equivFin ι
  exact ⟨Fintype.card ι, S ∘ eι.symm, fun i => hS _,
    ⟨e ≪≫ biproduct.whiskerEquiv eι fun i => eqToIso (congrArg S (eι.symm_apply_apply i))⟩⟩

end Rep

section RepZModTwo

open Multiplicative

/-- Every element of `ℤ/2` is `1` or the generator. -/
theorem zmodTwo_cases (a : Multiplicative (ZMod 2)) : a = 1 ∨ a = ofAdd 1 := by
  obtain ⟨b, rfl⟩ : ∃ b : ZMod 2, ofAdd b = a := ⟨toAdd a, rfl⟩
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The generator of `ℤ/2` is not the identity. -/
theorem zmodTwo_gen_ne_one : (ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide

/-- The generator of `ℤ/2` squares to the identity. -/
theorem zmodTwo_gen_mul_gen : (ofAdd 1 : Multiplicative (ZMod 2)) * ofAdd 1 = 1 := by decide

/-- The sign representation of `ℤ/2` on `ℂ`: the generator acts by `-1`. -/
def signRep : Representation ℂ (Multiplicative (ZMod 2)) ℂ where
  toFun a := if a = 1 then LinearMap.id else -LinearMap.id
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;>
      ext <;> simp [zmodTwo_gen_mul_gen]

/-- The trivial representation `ℂ` of `ℤ/2`. -/
abbrev trivialRepZModTwo : FDRep ℂ (Multiplicative (ZMod 2)) :=
  FDRep.of (Representation.trivial ℂ (Multiplicative (ZMod 2)) ℂ)

/-- The sign representation `ℂ_-` of `ℤ/2`. -/
abbrev signRepZModTwo : FDRep ℂ (Multiplicative (ZMod 2)) := FDRep.of signRep

/-- The morphism `ℂ_χ → X`, `c ↦ c w`, for a vector `w` on which `ℤ/2` acts by `χ`. -/
def lineHom (χ : Representation ℂ (Multiplicative (ZMod 2)) ℂ)
    (X : FDRep ℂ (Multiplicative (ZMod 2))) (w : X) (hw : ∀ a c, X.ρ a (c • w) = χ a c • w) :
    FDRep.of χ ⟶ X where
  hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ X w)
  comm a := FGModuleCat.hom_ext (LinearMap.ext fun c => (hw a c).symm)

/-- A line `ℂ_χ → X` through a nonzero vector of a simple `X` is an isomorphism. -/
theorem nonempty_iso_of_simple (χ : Representation ℂ (Multiplicative (ZMod 2)) ℂ)
    (X : FDRep ℂ (Multiplicative (ZMod 2))) [Simple X] (w : X) (h0 : w ≠ 0)
    (hw : ∀ a c, X.ρ a (c • w) = χ a c • w) : Nonempty (X ≅ FDRep.of χ) := by
  let f := lineHom χ X w hw
  have : Mono f := ⟨fun u v huv => by
    ext y
    exact smul_left_injective ℂ h0 (congrArg (fun t => t.hom.hom.hom y) huv)⟩
  have hf : f ≠ 0 := fun h =>
    h0 ((one_smul ℂ w).symm.trans (congrArg (fun t => t.hom.hom.hom (1 : ℂ)) h))
  have := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

/-- Every simple object of `Rep_ℂ(ℤ/2)` is the trivial or the sign line. -/
theorem zmodTwo_iso_of_simple (X : FDRep ℂ (Multiplicative (ZMod 2))) [Simple X] :
    Nonempty (X ≅ trivialRepZModTwo) ∨ Nonempty (X ≅ signRepZModTwo) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (by ext x; exact h x)
  have hgg (v : X) : X.ρ (ofAdd 1) (X.ρ (ofAdd 1) v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, zmodTwo_gen_mul_gen, map_one, Module.End.one_apply]
  by_cases hp : x + X.ρ (ofAdd 1) x = 0
  · right
    refine nonempty_iso_of_simple signRep X (x - X.ρ (ofAdd 1) x) (fun h => hx ?_) ?_
    · have h2 : (2 : ℂ) • x = (x + X.ρ (ofAdd 1) x) + (x - X.ρ (ofAdd 1) x) := by module
      rw [hp, h, add_zero] at h2
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    · intro a c
      rcases zmodTwo_cases a with rfl | rfl
      · simp [signRep]
      · simp only [signRep, MonoidHom.coe_mk, OneHom.coe_mk, if_neg zmodTwo_gen_ne_one,
          LinearMap.neg_apply, LinearMap.id_apply, map_smul, map_sub, hgg, neg_smul]
        module
  · left
    refine nonempty_iso_of_simple _ X (x + X.ρ (ofAdd 1) x) hp ?_
    intro a c
    rcases zmodTwo_cases a with rfl | rfl
    · simp
    · simp only [Representation.trivial, MonoidHom.one_apply, Module.End.one_apply, map_smul,
        map_add, hgg]
      module

/-- `Rep_ℂ(ℤ/2)` is a fusion category, with simple objects the trivial and sign lines
(Maschke: every object is a finite biproduct of simples). -/
instance isFusionCategory_repZModTwo :
    IsFusionCategory ℂ (FDRep ℂ (Multiplicative (ZMod 2))) where
  finiteDimensional_hom _ _ := inferInstance
  exists_iso_biproduct_simple := fdRep_exists_iso_biproduct_simple_fin
  exists_simple_representatives := by
    refine ⟨2, ![trivialRepZModTwo, signRepZModTwo], fun X _ => ?_⟩
    rcases zmodTwo_iso_of_simple X with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  finrank_end_tensorUnit := fdRep_finrank_end_unit

/-- The sign line is not isomorphic to the trivial line: the generator acts by `-1` on
one and by `1` on the other. -/
theorem not_nonempty_iso_sign_trivial :
    ¬ Nonempty (signRepZModTwo ≅ trivialRepZModTwo) := by
  rintro ⟨e⟩
  have h := congrArg (fun t => t.hom.hom (1 : ℂ)) (e.hom.comm (ofAdd 1))
  simp only [signRep, Representation.trivial] at h
  change e.hom.hom.hom (-(1 : ℂ)) = e.hom.hom.hom 1 at h
  rw [map_neg, neg_eq_iff_add_eq_zero, ← two_mul, mul_eq_zero] at h
  have h1 : e.hom.hom.hom (1 : ℂ) = 0 := h.resolve_left two_ne_zero
  have h2 := congrArg (fun t => t.hom.hom.hom (1 : ℂ)) e.hom_inv_id
  simp only at h2
  change e.inv.hom.hom.hom (e.hom.hom.hom 1) = 1 at h2
  rw [h1, map_zero] at h2
  exact zero_ne_one h2

/-- The simple objects of `Rep_ℂ(ℤ/2)`, indexed by `ℤ/2`: `L_0` the trivial line (the unit),
`L_1` the sign line. -/
def lineObj (i : ZMod 2) : FDRep ℂ (Multiplicative (ZMod 2)) :=
  (![trivialRepZModTwo, signRepZModTwo] : Fin 2 → FDRep ℂ (Multiplicative (ZMod 2))) i

/-- The trivial line is the monoidal unit. -/
def trivialUnitIso : trivialRepZModTwo ≅ 𝟙_ (FDRep ℂ (Multiplicative (ZMod 2))) :=
  Action.mkIso (Iso.refl _) (fun _ => rfl)

/-- The vector `1 ⊗ 1` of `ℂ ⊗ ℂ` is nonzero. -/
theorem one_tmul_one_ne_zero : (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) ≠ 0 := fun h => one_ne_zero (α := ℂ) (by
  simpa using congrArg (TensorProduct.lid ℂ ℂ) h)

/-- The tensor product of two lines `ℂ_χ ⊗ ℂ_ψ` is the line `ℂ_θ` when `χ ψ = θ`. -/
theorem line_tensor_iso (χ ψ θ : Representation ℂ (Multiplicative (ZMod 2)) ℂ)
    (h : ∀ a, χ a 1 * ψ a 1 = θ a 1) : Nonempty (FDRep.of χ ⊗ FDRep.of ψ ≅ FDRep.of θ) := by
  have : Simple (FDRep.of χ ⊗ FDRep.of ψ) := fdRep_simple_of_finrank_eq_one _ (by
    rw [fdRep_finrank_tensor]
    exact (congrArg₂ (· * ·) (Module.finrank_self ℂ) (Module.finrank_self ℂ)).trans (one_mul 1))
  refine nonempty_iso_of_simple θ _ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) one_tmul_one_ne_zero ?_
  intro a c
  rw [map_smul]
  erw [fdRep_tensor_ρ_tmul]
  show c • ((χ a 1) ⊗ₜ[ℂ] (ψ a 1) : ℂ ⊗[ℂ] ℂ) = θ a c • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
  have hx : (χ a 1) ⊗ₜ[ℂ] (ψ a 1) = (χ a 1 * ψ a 1) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
    rw [← smul_tmul_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have hθ : θ a c = c * θ a 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hx, h, hθ, smul_smul]

/-- `1 ⊗ 1 ≅ 1`. -/
theorem trivial_tensor_trivial :
    Nonempty (trivialRepZModTwo ⊗ trivialRepZModTwo ≅ trivialRepZModTwo) :=
  line_tensor_iso _ _ _ fun _ => by simp

/-- `1 ⊗ sgn ≅ sgn`. -/
theorem trivial_tensor_sign : Nonempty (trivialRepZModTwo ⊗ signRepZModTwo ≅ signRepZModTwo) :=
  line_tensor_iso _ _ _ fun _ => by simp

/-- `sgn ⊗ 1 ≅ sgn`. -/
theorem sign_tensor_trivial : Nonempty (signRepZModTwo ⊗ trivialRepZModTwo ≅ signRepZModTwo) :=
  line_tensor_iso _ _ _ fun _ => by simp

/-- `sgn ⊗ sgn ≅ 1`. -/
theorem sign_tensor_sign : Nonempty (signRepZModTwo ⊗ signRepZModTwo ≅ trivialRepZModTwo) :=
  line_tensor_iso _ _ _ fun a => by
    rcases zmodTwo_cases a with rfl | rfl
    · simp [signRep]
    · simp [signRep]

/-- Each line `L_i` is one-dimensional. -/
theorem finrank_lineObj (i : ZMod 2) : finrank ℂ (lineObj i) = 1 := by
  fin_cases i <;> exact Module.finrank_self ℂ

instance simple_lineObj (i : ZMod 2) : Simple (lineObj i) :=
  fdRep_simple_of_finrank_eq_one _ (finrank_lineObj i)

/-- Each tensor product `L_i ⊗ L_j` is one-dimensional. -/
theorem finrank_lineObj_tensor (i j : ZMod 2) :
    finrank ℂ (lineObj i ⊗ lineObj j : FDRep ℂ (Multiplicative (ZMod 2))) = 1 := by
  rw [fdRep_finrank_tensor, finrank_lineObj, finrank_lineObj]

instance simple_lineObj_tensor (i j : ZMod 2) : Simple (lineObj i ⊗ lineObj j) :=
  fdRep_simple_of_finrank_eq_one _ (finrank_lineObj_tensor i j)

/-- Distinct indices give non-isomorphic lines. -/
theorem lineObj_distinct (i j : ZMod 2) (h : Nonempty (lineObj i ≅ lineObj j)) : i = j := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd ⟨h.some.symm⟩ not_nonempty_iso_sign_trivial
  · exact absurd h not_nonempty_iso_sign_trivial
  · rfl

/-- The fusion rule `L_i ⊗ L_j ≅ L_{i+j}`. -/
theorem lineObj_tensor_iso (i j : ZMod 2) :
    Nonempty (lineObj i ⊗ lineObj j ≅ lineObj (i + j)) := by
  fin_cases i <;> fin_cases j
  · exact trivial_tensor_trivial
  · exact trivial_tensor_sign
  · exact sign_tensor_trivial
  · exact sign_tensor_sign

/-- The chosen isomorphism `L_i ⊗ L_j ≅ L_l` when `i + j = l`. -/
def lineTensorIso (i j l : ZMod 2) (h : i + j = l) : lineObj i ⊗ lineObj j ≅ lineObj l :=
  (lineObj_tensor_iso i j).some ≪≫ eqToIso (congrArg lineObj h)

/-- `L_i ⊗ L_j ≇ L_l` when `i + j ≠ l`. -/
theorem not_nonempty_lineTensorIso (i j l : ZMod 2) (h : ¬ i + j = l) :
    ¬ Nonempty (lineObj i ⊗ lineObj j ≅ lineObj l) := fun ⟨φ⟩ =>
  h (lineObj_distinct _ _ ⟨(lineObj_tensor_iso i j).some.symm ≪≫ φ⟩)

/-- `L_l ≇ L_i ⊗ L_j` when `i + j ≠ l`. -/
theorem not_nonempty_lineTensorIso' (i j l : ZMod 2) (h : ¬ i + j = l) :
    ¬ Nonempty (lineObj l ≅ lineObj i ⊗ lineObj j) := fun ⟨φ⟩ =>
  not_nonempty_lineTensorIso i j l h ⟨φ.symm⟩

end RepZModTwo

end

end CategoryTheory.InternalStringDiagramSanity.VecZModTwo

namespace CategoryTheory

open InternalStringDiagramSanity.VecZModTwo

/-- Model (DSPS, Dualizable tensor categories, §2.6.2, p. 53): the basis data of the rank-two
fusion category `Vec_{ℤ/2} ≃ Rep_ℂ(ℤ/2)` over `ℂ`. Simple objects `L_0 = 1` (the trivial line,
the unit) and `L_1 = sgn` (the sign line), indexed by `ℤ/2`; `I(i,j;l)` a point iff
`i + j = l` and empty otherwise; `e` the chosen isomorphism `L_i ⊗ L_j ≅ L_{i+j}` and `ê` its
inverse, so `e ∘ ê = id`.
Catalogue: qt-con-explicit-basis-description-of-the-algebra-a-hom-c-c-mp-1-c-1. -/
noncomputable def vecZModTwoBasisData_prepWitness :
    FusionBasisData ℂ (FDRep ℂ (Multiplicative (ZMod 2))) where
  ι := ZMod 2
  L := lineObj
  simple := simple_lineObj
  unitIndex := 0
  unit_eq := rfl
  exhaustive X _ := by
    rcases zmodTwo_iso_of_simple X with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  distinct := lineObj_distinct
  R i j l := {_u : Unit // i + j = l}
  e i j l := homBasis ℂ (i + j = l) (lineTensorIso i j l) (not_nonempty_lineTensorIso i j l)
  eHat i j l := homBasis ℂ (i + j = l) (fun h => (lineTensorIso i j l h).symm)
    (not_nonempty_lineTensorIso' i j l)
  eHat_comp_e i j l r s := by
    rw [homBasis_apply, homBasis_apply, if_pos (Subsingleton.elim r s)]
    exact Iso.inv_hom_id _

/-- Test (rank two): the two simple objects `L_0 = 1` and `L_1 = sgn` of the model are not
isomorphic. -/
theorem vecZModTwoBasisData_prepWitness_rank_two :
    ¬ Nonempty (vecZModTwoBasisData_prepWitness.L (0 : ZMod 2) ≅
      vecZModTwoBasisData_prepWitness.L (1 : ZMod 2)) := fun h =>
  zero_ne_one (lineObj_distinct 0 1 h)

/-- Test (fusion rule `sgn ⊗ sgn = 1`): the multiplicity space `I(1,1;0)` is a point. -/
theorem vecZModTwoBasisData_prepWitness_R_one_one_zero :
    Nonempty (vecZModTwoBasisData_prepWitness.R (1 : ZMod 2) (1 : ZMod 2) (0 : ZMod 2)) :=
  ⟨⟨(), rfl⟩⟩

/-- The multiplicity space `I(1,1;1)` is empty (`sgn ⊗ sgn ≇ sgn`). -/
theorem vecZModTwoBasisData_prepWitness_R_one_one_one :
    IsEmpty (vecZModTwoBasisData_prepWitness.R (1 : ZMod 2) (1 : ZMod 2) (1 : ZMod 2)) :=
  ⟨fun r => absurd r.2 (by decide)⟩

end CategoryTheory

namespace Bordism.InternalStringDiagramValues

open CategoryTheory CategoryTheory.MonoidalCategory Opposite TensorProduct Limits

/-- The unit `ℚ` of `ModuleCat ℚ` is not a zero object. -/
theorem unit_not_isZero : ¬ IsZero (𝟙_ (ModuleCat.{0} ℚ)) := fun h =>
  not_subsingleton ℚ (ModuleCat.isZero_iff_subsingleton.mp h)

set_option quotPrecheck false in
local notation "𝒮" => ModuleCat.{0} ℚ

/-- The one-object category `SingleObj ℚ` has decidable equality of objects. -/
instance singleObjDecidableEq : DecidableEq (SingleObj ℚ) :=
  inferInstanceAs (DecidableEq Unit)

/-- `Z(cup)` sends the scalar `2` to `2 • 𝟙` on the unit `ℚ` of `ModuleCat ℚ` (not the identity
and not the zero map). Catalogue: qt-def-internal-string-diagram-construction. -/
theorem tensorUnitFunctor_map_two :
    (tensorUnitFunctor ℚ 𝒮).map (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ) (2 : ℚ) =
      (2 : ℚ) • 𝟙 (𝟙_ 𝒮) := by
  change algebraMap ℚ (End (𝟙_ 𝒮)) 2 = _
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

/-- In `ModuleCat ℚ` the image of the scalar `a` under `Z(cup)` is multiplication by `a` on the
unit line `ℚ`. -/
theorem tensorUnitFunctor_map_hom_apply (a x : ℚ) :
    ((tensorUnitFunctor ℚ 𝒮).map (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ) a).hom x =
      a * x := by
  rw [tensorUnitFunctor_map]
  rfl

/-- `Z(cup)` is full on `ModuleCat ℚ`: every endomorphism of the unit line `ℚ` is the image of a
scalar, namely of its value at `1`. -/
theorem tensorUnitFunctor_map_surjective :
    Function.Surjective fun a : ℚ =>
      (tensorUnitFunctor ℚ 𝒮).map (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ) a := by
  intro f
  let φ : ℚ →ₗ[ℚ] ℚ := (f : 𝟙_ 𝒮 ⟶ 𝟙_ 𝒮).hom
  refine ⟨φ 1, ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  refine (tensorUnitFunctor_map_hom_apply (φ 1) x).trans ?_
  have h : ∀ y : ℚ, φ 1 * y = φ y := fun y => by
    have h1 := φ.map_smul y 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at h1
    rw [h1, mul_comm]
  exact h x

/-- `Z(cup)` on `ModuleCat ℚ` is faithful: distinct scalars have distinct images. -/
theorem tensorUnitFunctor_map_injective_moduleCat :
    Function.Injective fun a : ℚ =>
      (tensorUnitFunctor ℚ 𝒮).map (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ) a :=
  tensorUnitFunctor_map_injective ℚ 𝒮 unit_not_isZero

/-- `Z(cup)` is not the constant functor at the unit, which sends every scalar to the identity:
the scalar `0` goes to the zero map. -/
theorem tensorUnitFunctor_ne_const :
    tensorUnitFunctor ℚ 𝒮 ≠ (Functor.const (SingleObj ℚ)).obj (𝟙_ 𝒮) := fun h => by
  have h1 : (tensorUnitFunctor ℚ 𝒮).map (X := SingleObj.star ℚ) (Y := SingleObj.star ℚ) 0 =
      𝟙 (𝟙_ 𝒮) := by
    rw [CategoryTheory.Functor.congr_hom h]
    simp
    rfl
  rw [tensorUnitFunctor_map, zero_smul] at h1
  exact unit_not_isZero ((IsZero.iff_id_eq_zero _).mpr h1.symm)

/-- The action of `κ = 𝟙 + 𝟙 : Z(cup) ⟹ Z(cup)` (trivial comparisons) sends the diagram
`𝟙 : 𝟙_ ⟶ 𝟙_` to `𝟙 + 𝟙`, not to `𝟙` (identity action) nor to `0` (zero action).
Catalogue: qt-con-action-of-a-2-morphism-on-internal-string-diagrams. -/
theorem actionOnDiagrams_two_apply_id :
    ((((actionOnDiagrams ℚ (Iso.refl ((tensorUnitFunctor ℚ 𝒮).toLinearProfunctor ℚ))
      (Iso.refl ((tensorUnitFunctor ℚ 𝒮).toLinearProfunctor ℚ))
      (𝟙 (tensorUnitFunctor ℚ 𝒮) + 𝟙 (tensorUnitFunctor ℚ 𝒮))).hom.app (op (𝟙_ 𝒮))).app
        (SingleObj.star ℚ)).hom (𝟙 (𝟙_ 𝒮)) : 𝟙_ 𝒮 ⟶ 𝟙_ 𝒮) = 𝟙 (𝟙_ 𝒮) + 𝟙 (𝟙_ 𝒮) := by
  change 𝟙 (𝟙_ 𝒮) ≫ (𝟙 (tensorUnitFunctor ℚ 𝒮) + 𝟙 (tensorUnitFunctor ℚ 𝒮)).app
    (SingleObj.star ℚ) = _
  simp only [NatTrans.app_add, NatTrans.id_app, Category.id_comp]
  rfl

/-- The cup bimodule `Z̃(cup)^{𝟙} = Hom(𝟙, 𝟙) ≅ ℚ` of `Z̃` over `ModuleCat ℚ` is nontrivial, so `Z̃`
is not the zero bimodule on generators (the sign line kills it: `cup_sgn_subsingleton`).
Catalogue: qt-def-internal-string-diagram-construction. -/
theorem internalStringDiagram_cup_unit_nontrivial :
    Nontrivial (((internalStringDiagram ℚ 𝒮).cup.functor.obj (op (𝟙_ 𝒮))).obj
      (SingleObj.star ℚ)) :=
  ⟨⟨(𝟙 (𝟙_ 𝒮) : 𝟙_ 𝒮 ⟶ 𝟙_ 𝒮), 0, fun h =>
    unit_not_isZero ((IsZero.iff_id_eq_zero _).mpr h)⟩⟩

/-- The composition pairing `m ⊗ n ↦ m ≫ n` on cup-then-cap diagrams of `ModuleCat ℚ`. -/
noncomputable def cupCapPairing (c e : 𝒮) :
    DirectSum (SingleObj ℚ) (compositeSummand ℚ (internalStringDiagram ℚ 𝒮).cup
      (internalStringDiagram ℚ 𝒮).cap c e) →ₗ[ℚ] (c ⟶ e) :=
  DirectSum.toModule ℚ (SingleObj ℚ) (c ⟶ e) fun _ =>
    TensorProduct.lift (Linear.comp (S := ℚ) c (𝟙_ 𝒮) e)

/-- The pairing evaluates a labelled elementary tensor to the composite. -/
theorem cupCapPairing_lof (c e : 𝒮) (m : c ⟶ 𝟙_ 𝒮) (n : 𝟙_ 𝒮 ⟶ e) :
    cupCapPairing c e (DirectSum.lof ℚ (SingleObj ℚ) _ (SingleObj.star ℚ) (m ⊗ₜ n)) = m ≫ n := by
  simp only [cupCapPairing, DirectSum.toModule_lof, TensorProduct.lift.tmul]
  rfl

/-- The congruence (52) of cup-then-cap diagrams lies in the kernel of the composition pairing. -/
theorem compositeRel_le_ker_cupCapPairing (c e : 𝒮) :
    compositeRel ℚ (internalStringDiagram ℚ 𝒮).cup (internalStringDiagram ℚ 𝒮).cap c e ≤
      LinearMap.ker (cupCapPairing c e) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, L', f, m, n, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, cupCapPairing, DirectSum.toModule_lof,
    TensorProduct.lift.tmul]
  exact sub_eq_zero.mpr (Category.assoc (m : c ⟶ 𝟙_ 𝒮) ((tensorUnitFunctor ℚ 𝒮).map f)
    (n : 𝟙_ 𝒮 ⟶ e))

/-- Test object: the cup-then-cap diagram `𝟙 ⊗ 𝟙` with internal label the point, in
`⊕_L Z̃(cup)^{𝟙}_L ⊗ Z̃(cap)^L_{𝟙}` over `ModuleCat ℚ`. -/
noncomputable def idTensor : DirectSum (SingleObj ℚ) (compositeSummand ℚ
    (internalStringDiagram ℚ 𝒮).cup (internalStringDiagram ℚ 𝒮).cap (𝟙_ 𝒮) (𝟙_ 𝒮)) :=
  DirectSum.lof ℚ (SingleObj ℚ) _ (SingleObj.star ℚ)
    ((𝟙 (𝟙_ 𝒮) : 𝟙_ 𝒮 ⟶ 𝟙_ 𝒮) ⊗ₜ (𝟙 (𝟙_ 𝒮) : 𝟙_ 𝒮 ⟶ 𝟙_ 𝒮))

/-- Catalogue: qt-def-internal-string-diagram-vector-space. -/
theorem compositeSummand_nontrivial :
    Nontrivial (compositeSummand ℚ (internalStringDiagram ℚ 𝒮).cup
      (internalStringDiagram ℚ 𝒮).cap (𝟙_ 𝒮) (𝟙_ 𝒮) (SingleObj.star ℚ)) := by
  refine ⟨⟨(𝟙 (𝟙_ 𝒮) : 𝟙_ 𝒮 ⟶ 𝟙_ 𝒮) ⊗ₜ (𝟙 (𝟙_ 𝒮) : 𝟙_ 𝒮 ⟶ 𝟙_ 𝒮), 0, fun h => ?_⟩⟩
  have h1 := congrArg (fun t => cupCapPairing (𝟙_ 𝒮) (𝟙_ 𝒮)
    (DirectSum.lof ℚ (SingleObj ℚ) _ (SingleObj.star ℚ) t)) h
  simp only [map_zero, cupCapPairing_lof, Category.comp_id] at h1
  exact unit_not_isZero ((IsZero.iff_id_eq_zero _).mpr h1)

/-- The diagram `idTensor` is not in the congruence (52), so `compositeRel` is not `⊤` here.
Catalogue: qt-def-internal-string-diagram-vector-space. -/
theorem idTensor_not_mem_compositeRel :
    idTensor ∉ compositeRel ℚ (internalStringDiagram ℚ 𝒮).cup (internalStringDiagram ℚ 𝒮).cap
      (𝟙_ 𝒮) (𝟙_ 𝒮) := fun h => by
  have h1 := compositeRel_le_ker_cupCapPairing _ _ h
  rw [LinearMap.mem_ker, idTensor, cupCapPairing_lof, Category.comp_id] at h1
  exact unit_not_isZero ((IsZero.iff_id_eq_zero _).mpr h1)

/-- The class of `idTensor` is a nonzero internal string diagram, so the space
`Z̃(cap ∘ cup)^{𝟙}_{𝟙}` over `ModuleCat ℚ` is nontrivial (not the empty or one-point type).
Catalogue: qt-def-internal-string-diagram-vector-space. -/
theorem internalStringDiagramSpace_nontrivial :
    Nontrivial (internalStringDiagramSpace ℚ (internalStringDiagram ℚ 𝒮).cup
      (internalStringDiagram ℚ 𝒮).cap (𝟙_ 𝒮) (𝟙_ 𝒮)) :=
  ⟨⟨Submodule.Quotient.mk idTensor, 0, fun h =>
    idTensor_not_mem_compositeRel ((Submodule.Quotient.mk_eq_zero _).mp h)⟩⟩

/-- The nonzero diagram `[𝟙 ⊗ 𝟙]` of `Z̃(cap ∘ cup)^{𝟙}_{𝟙}` over `ModuleCat ℚ` is in elementary
form (rules out the constant-`False` predicate).
Catalogue: qt-def-elementary-form-internal-string-diagram. -/
theorem isElementary_idTensor :
    IsElementary ℚ (internalStringDiagram ℚ 𝒮).cup (internalStringDiagram ℚ 𝒮).cap (𝟙_ 𝒮)
        (𝟙_ 𝒮) (Submodule.Quotient.mk idTensor) ∧
      (Submodule.Quotient.mk idTensor : internalStringDiagramSpace ℚ
        (internalStringDiagram ℚ 𝒮).cup (internalStringDiagram ℚ 𝒮).cap (𝟙_ 𝒮) (𝟙_ 𝒮)) ≠ 0 :=
  ⟨⟨SingleObj.star ℚ, 𝟙 (𝟙_ 𝒮), 𝟙 (𝟙_ 𝒮), rfl⟩, fun h =>
    idTensor_not_mem_compositeRel ((Submodule.Quotient.mk_eq_zero _).mp h)⟩

end Bordism.InternalStringDiagramValues

namespace CategoryTheory.InternalStringDiagramValues

open MonoidalCategory

set_option quotPrecheck false in
local notation "𝒮" => ModuleCat.{0} ℚ

/-- Test object: the comonoid on the unit `ℚ` of `ModuleCat ℚ` with counit `2 • 𝟙` and
comultiplication `2⁻¹ • λ⁻¹`, a genuine comonoid whose counit is not normalized. -/
noncomputable def scaledUnitComon : ComonObj (𝟙_ 𝒮) where
  counit := (2 : ℚ) • 𝟙 _
  comul := (2⁻¹ : ℚ) • (λ_ (𝟙_ 𝒮)).inv
  counit_comul := by
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul,
      id_whiskerRight, Category.comp_id]
    norm_num
  comul_counit := by
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      MonoidalCategory.whiskerLeft_id, Category.comp_id, unitors_inv_equal]
    norm_num
  comul_assoc := by
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, smul_smul]
    exact congrArg (((2⁻¹ : ℚ) * 2⁻¹) • ·)
      (ComonObj.comul_assoc (self := ComonObj.instTensorUnit 𝒮) (𝟙_ 𝒮))

/-- Both directions on explicit comonoids on the unit of `ModuleCat ℚ`: the trivial counit `𝟙` is
normalized (not constantly `False`), the counit `2 • 𝟙` is not (not constantly `True`).
Catalogue: qt-def-normalized-counit. -/
theorem isNormalizedCounit_unit_iff_scaled :
    @IsNormalizedCounit 𝒮 _ _ (𝟙_ 𝒮) _ (ComonObj.instTensorUnit 𝒮) ∧
      ¬ @IsNormalizedCounit 𝒮 _ _ (𝟙_ 𝒮) _ scaledUnitComon := by
  refine ⟨isNormalizedCounit_tensorUnit, fun h => Bordism.InternalStringDiagramValues.unit_not_isZero ?_⟩
  change 𝟙 (𝟙_ 𝒮) ≫ ((2 : ℚ) • 𝟙 (𝟙_ 𝒮)) = 𝟙 (𝟙_ 𝒮) at h
  rw [Category.id_comp] at h
  have h1 : (1 : ℚ) • 𝟙 (𝟙_ 𝒮) = 0 := by
    rw [show (1 : ℚ) = 2 - 1 by norm_num, sub_smul, h, one_smul, sub_self]
  rw [one_smul] at h1
  exact (IsZero.iff_id_eq_zero _).mpr h1

end CategoryTheory.InternalStringDiagramValues

namespace Bordism.InternalStringDiagramSanity

open CategoryTheory CategoryTheory.MonoidalCategory Opposite

/-- Probe: in every generator record over `ModuleCat ℚ` the pants bimodule sends the zero
morphism in its curried label to the zero map (linearity in that label). A record whose pants is
constant at one bimodule (so that `0` acts as the identity) is excluded.
Catalogue: qt-def-internal-string-diagram-construction. -/
theorem generatorBimodules_pants_map_zero :
    ∀ (G : GeneratorBimodules ℚ (ModuleCat.{0} ℚ)) (C C' A B : ModuleCat.{0} ℚ)
      (x : ((G.pants.obj C).functor.obj (op A)).obj B),
      (((G.pants.map (0 : C ⟶ C')).hom.app (op A)).app B).hom x = 0 := by
  intro G C C' A B x
  have h := G.pants_map_smul (0 : ℚ) (0 : C ⟶ C') A B x
  rwa [zero_smul, zero_smul] at h

/-- Probe: in every generator record over `ModuleCat ℚ` the reverse-pants bimodule sends the zero
morphism in its curried label to the zero map (linearity in that label).
Catalogue: qt-def-internal-string-diagram-construction. -/
theorem generatorBimodules_copants_map_zero :
    ∀ (G : GeneratorBimodules ℚ (ModuleCat.{0} ℚ)) (B B' A C : ModuleCat.{0} ℚ)
      (x : ((G.copants.obj (op B')).functor.obj (op A)).obj C),
      (((G.copants.map (0 : B ⟶ B').op).hom.app (op A)).app C).hom x = 0 := by
  intro G B B' A C x
  have h := G.copants_map_smul (0 : ℚ) (0 : B ⟶ B') A C x
  rwa [zero_smul, zero_smul] at h

/-- The currying of pants: its value at the curried label `C` and the labels `(A; B)` is
`Hom_S(A, B ⊗ C)`, the curried leg being the second lower label.
Catalogue: qt-def-internal-string-diagram-construction. -/
theorem internalStringDiagram_pants_curried_value (k : Type) [Field k] (S : Type 1)
    [Category.{0} S] [Preadditive S] [Linear k S] [MonoidalCategory S] [MonoidalPreadditive S]
    [MonoidalLinear k S] (A B C : S) :
    ((((internalStringDiagram k S).pants.obj C).functor.obj (op A)).obj B : Type) =
      (A ⟶ B ⊗ C) :=
  rfl

end Bordism.InternalStringDiagramSanity

namespace CategoryTheory.InternalStringDiagramSanity

open MonoidalCategory

/-- Probe: there is a fusion category over `ℂ` carrying basis data in which, for every basis
data `B`, the isomorphism `L_1 ≅ 𝟙` is the identification `eqToIso` of an equality `L_1 = 𝟙`:
the unit's representative is the unit object itself, with no free rescaling of `L_1 ≅ 𝟙`.
Catalogue: qt-con-explicit-basis-description-of-the-algebra-a-hom-c-c-mp-1-c-1. -/
theorem fusionBasisData_exists_unitIso_eqToIso :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C)
      (_ : RigidCategory C) (_ : IsFusionCategory ℂ C),
      Nonempty (FusionBasisData ℂ C) ∧
        ∀ B : FusionBasisData ℂ C, ∃ h : B.L B.unitIndex = 𝟙_ C, B.unitIso = eqToIso h :=
  ⟨FGModuleCat.{0} ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⟨fusionBasisDataVecComplex⟩,
    fun B => ⟨B.unit_eq, rfl⟩⟩

/-- The derived isomorphism `L_1 ≅ 𝟙` of the rank-one model `Vec_ℂ` is the identity.
Catalogue: qt-con-explicit-basis-description-of-the-algebra-a-hom-c-c-mp-1-c-1. -/
theorem fusionBasisDataVecComplex_unitIso :
    fusionBasisDataVecComplex.unitIso = Iso.refl (𝟙_ (FGModuleCat.{0} ℂ)) :=
  rfl

end CategoryTheory.InternalStringDiagramSanity

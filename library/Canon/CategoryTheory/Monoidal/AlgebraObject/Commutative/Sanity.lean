import Canon.CategoryTheory.Monoidal.AlgebraObject.Commutative
import Canon.CategoryTheory.Monoidal.Fusion.Gauging
import Canon.Lemmas.TensorCat.ToricRep
import Canon.TensorCat.LocalModule
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.GroupTheory.Perm.Basic

noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory MonObj Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Haploid

variable (k : Type w) [Field k] [BraidedCategory C] [Preadditive C] [Linear k C]

/-- The trivial algebra `(𝟙, μ = λ, ι = id)` is a C-algebra when `dim_k End(𝟙) = 1`. -/
theorem HaploidCommMon.exists_trivial (h : multiplicityPairing k (𝟙_ C) (𝟙_ C) = 1) :
    ∃ A : HaploidCommMon k C, A.toCommMon = CommMon.trivial C :=
  ⟨⟨CommMon.trivial C, h⟩, rfl⟩

variable {k} in
/-- Degenerate: the zero algebra is not a C-algebra (`Hom(𝟙, 0) = 0`). -/
theorem HaploidCommMon.not_isZero (A : HaploidCommMon k C) : ¬ IsZero A.X := by
  intro hA
  have h := A.multiplicityPairing_unit
  have : Subsingleton (𝟙_ C ⟶ A.X) := ⟨fun f g => hA.eq_of_tgt f g⟩
  rw [multiplicityPairing, Module.finrank_zero_of_subsingleton] at h
  exact zero_ne_one h

end Haploid

namespace MonObj

variable {A : C} [MonObj A]

/-- Characterisation: `A` itself (the subobject `⊤`) is an ideal. -/
theorem isIdeal_top : IsIdeal (⊤ : Subobject A) :=
  ⟨Subobject.top_factors _, Subobject.top_factors _⟩

/-- Degenerate: the zero subobject `⊥` is an ideal. -/
theorem isIdeal_bot [Preadditive C] [MonoidalPreadditive C] [HasZeroObject C] :
    IsIdeal (⊥ : Subobject A) := by
  simp only [IsIdeal, Subobject.bot_arrow, MonoidalPreadditive.whiskerLeft_zero, zero_comp,
    Subobject.bot_factors_iff_zero, MonoidalPreadditive.zero_whiskerRight, and_self]

/-- Non-instance: an ideal through which the unit `ι_A` factors is all of `A` (`⊤`). -/
theorem IsIdeal.eq_top_of_factors_one {I : Subobject A} (hI : IsIdeal I)
    (h1 : I.Factors η[A]) : I = ⊤ := by
  have hid : I.Factors (𝟙 A) := by
    have e : 𝟙 A = (λ_ A).inv ≫ I.factorThru η[A] h1 ▷ A ≫ I.arrow ▷ A ≫ μ := by
      rw [← comp_whiskerRight_assoc, Subobject.factorThru_arrow, MonObj.one_mul,
        Iso.inv_hom_id]
    rw [e]
    exact Subobject.factors_of_factors_right _ (Subobject.factors_of_factors_right _ hI.2)
  have : IsSplitEpi I.arrow := ⟨⟨I.factorThru (𝟙 A) hid, Subobject.factorThru_arrow _ _ _⟩⟩
  have : IsIso I.arrow := isIso_of_mono_of_isSplitEpi _
  exact Subobject.eq_top_of_isIso_arrow I

/-- Non-instance: `⊥` is not a subalgebra when `ι_A ≠ 0` (it misses the unit). -/
theorem not_isSubalgebra_bot [HasZeroMorphisms C] [HasZeroObject C] (h : η[A] ≠ 0) :
    ¬ IsSubalgebra (⊥ : Subobject A) := fun hS =>
  h ((Subobject.bot_factors_iff_zero _).1 hS.1)

/-- Characterisation: the image `𝟙 ↪ A` of a monic unit is a subalgebra. -/
theorem isSubalgebra_mk_one [Mono η[A]] : IsSubalgebra (Subobject.mk η[A]) := by
  refine ⟨Subobject.mk_factors_self _, (Subobject.mk_factors_iff _ _).2
    ⟨((Subobject.underlyingIso η[A]).hom ⊗ₘ (Subobject.underlyingIso η[A]).hom) ≫
      (λ_ (𝟙_ C)).hom, ?_⟩⟩
  simp only [← Subobject.underlyingIso_hom_comp_eq_mk, ← tensorHom_comp_tensorHom,
    Category.assoc, one_mul_hom]
  exact Category.assoc _ _ _

/-- Degenerate: `A` with `π = 𝟙` is a quotient of `A` by `⊥`. -/
theorem nonempty_quotientAlgebra_bot [HasZeroMorphisms C] [HasZeroObject C] :
    Nonempty (QuotientAlgebra (⊥ : Subobject A)) :=
  ⟨{ X := A, π := 𝟙 A, condition := by simp only [Subobject.bot_arrow, Category.comp_id]
     isCokernel := CokernelCofork.IsColimit.ofId _ Subobject.bot_arrow }⟩

/-- Characterisation: every quotient of `A` by `⊥` is `A` (`π` is an isomorphism). -/
theorem QuotientAlgebra.isIso_π_bot [HasZeroMorphisms C] [HasZeroObject C]
    (Q : QuotientAlgebra (⊥ : Subobject A)) : IsIso Q.π :=
  CokernelCofork.IsColimit.isIso_π _ Q.isCokernel Subobject.bot_arrow

/-- Degenerate: the quotient of `A` by `⊤` is the zero algebra. -/
theorem QuotientAlgebra.isZero_top [HasZeroMorphisms C]
    (Q : QuotientAlgebra (⊤ : Subobject A)) : IsZero Q.X :=
  CokernelCofork.IsColimit.isZero_of_epi Q.isCokernel

/-- Characterisation: `ε_A ∘ ι_A = id_𝟙` whenever `ι_A` has exactly one retraction. -/
theorem one_augmentation [HasZeroMorphisms C] (h : ∃! f : A ⟶ 𝟙_ C, η[A] ≫ f = 𝟙 (𝟙_ C)) :
    η[A] ≫ augmentation A = 𝟙 (𝟙_ C) := by
  rw [augmentation, dif_pos h]
  exact h.exists.choose_spec

/-- Characterisation: `ε_A` is the retraction of `ι_A`, so no choice enters it. -/
theorem augmentation_eq_of_unique [HasZeroMorphisms C] (h : ∃! f : A ⟶ 𝟙_ C,
    η[A] ≫ f = 𝟙 (𝟙_ C)) {f : A ⟶ 𝟙_ C} (hf : η[A] ≫ f = 𝟙 (𝟙_ C)) : augmentation A = f :=
  h.unique (one_augmentation h) hf

/-- Where `ι_A` has two retractions neither is preferred: `ε_A` is then `0`. -/
theorem augmentation_eq_zero_of_two [HasZeroMorphisms C] {f g : A ⟶ 𝟙_ C}
    (hf : η[A] ≫ f = 𝟙 (𝟙_ C)) (hg : η[A] ≫ g = 𝟙 (𝟙_ C)) (hne : f ≠ g) :
    augmentation A = 0 := by
  rw [augmentation, dif_neg fun h => hne (h.unique hf hg)]

/-- The counit of the trivial algebra `𝟙` is `id_𝟙`. -/
theorem augmentation_unit [HasZeroMorphisms C] : augmentation (𝟙_ C) = 𝟙 (𝟙_ C) := by
  have h := one_augmentation (A := 𝟙_ C)
    ⟨𝟙 _, Category.comp_id _, fun f hf => (Category.id_comp f).symm.trans hf⟩
  change 𝟙 _ ≫ _ = _ at h
  rwa [Category.id_comp] at h

end MonObj

namespace MonoidalCategory

/-- Agreement: the evaluation `ev : V ⊗ W → 𝟙` of an exact pairing is non-degenerate. -/
theorem isNondegeneratePairing_evaluation {V W : C} [ExactPairing W V] :
    IsNondegeneratePairing (ε_ W V) :=
  ⟨inferInstance, rfl⟩

/-- Non-instance: the zero pairing `𝟙 ⊗ 𝟙 → 𝟙` is degenerate when `𝟙` is not a zero object. -/
theorem not_isNondegeneratePairing_zero [Preadditive C] [MonoidalPreadditive C]
    (h : 𝟙 (𝟙_ C) ≠ 0) : ¬ IsNondegeneratePairing (0 : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C) := by
  rintro ⟨P, hP⟩
  have e := @ExactPairing.evaluation_coevaluation C _ _ (𝟙_ C) (𝟙_ C) P
  rw [hP, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at e
  have : (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv) ≫ (ρ_ (𝟙_ C)).hom =
      𝟙 (𝟙_ C) := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← e, zero_comp, comp_zero] at this
  exact h this.symm

end MonoidalCategory

section Braided

variable [BraidedCategory C]

/-- Characterisation: the regular module of a commutative algebra is local. -/
theorem Mod.regular_mem_localModules (A : C) [MonObj A] [IsCommMonObj A] :
    Mod.localModules A (Mod.regular A) := by
  change (β_ A A).hom ≫ (β_ A A).hom ≫ μ[A] = μ[A]
  rw [IsCommMonObj.mul_comm A, IsCommMonObj.mul_comm A]

/-- The trivial algebra `𝟙` is transparent. -/
theorem CommMon.isTransparent_trivial : (CommMon.trivial C).IsTransparent := by
  intro V
  change (β_ (𝟙_ C) V).hom ≫ (β_ V (𝟙_ C)).hom = 𝟙 _
  simp only [braiding_tensorUnit_left, braiding_tensorUnit_right, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- Characterisation: over a transparent algebra every module is local (`Rep⁰ A = Rep A`). -/
theorem CommMon.IsTransparent.mem_localModules {A : CommMon C} (hA : A.IsTransparent)
    (M : Mod C A.X) : Mod.localModules A.X M := by
  change (β_ A.X M.X).hom ≫ (β_ M.X A.X).hom ≫ _ = _
  rw [← Category.assoc, hA M.X, Category.id_comp]

/-- Non-instance: if every `A`-module is local then `A` is transparent, so over a
non-transparent algebra some module (a free module `A ⊗ V`) is not local. -/
theorem CommMon.isTransparent_of_forall_mem_localModules (A : CommMon C)
    (h : ∀ M : Mod C A.X, Mod.localModules A.X M) : A.IsTransparent := by
  intro V
  let : ModObj A.X (A.X ⊗ V) :=
    { smul := (α_ A.X A.X V).inv ≫ μ ▷ V
      one_smul := by
        change η ▷ (A.X ⊗ V) ≫ (α_ A.X A.X V).inv ≫ μ ▷ V = (λ_ (A.X ⊗ V)).hom
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
        monoidal
      mul_smul := by
        change μ ▷ (A.X ⊗ V) ≫ (α_ A.X A.X V).inv ≫ μ ▷ V =
          (α_ A.X A.X (A.X ⊗ V)).hom ≫ A.X ◁ ((α_ A.X A.X V).inv ≫ μ ▷ V) ≫
            (α_ A.X A.X V).inv ≫ μ ▷ V
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc,
          whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
          ← comp_whiskerRight]
        monoidal }
  have hV := h ⟨A.X ⊗ V⟩
  change (β_ A.X (A.X ⊗ V)).hom ≫ (β_ (A.X ⊗ V) A.X).hom ≫ (α_ A.X A.X V).inv ≫ μ ▷ V =
    (α_ A.X A.X V).inv ≫ μ ▷ V at hV
  have hu : A.X ◁ ((λ_ V).inv ≫ η[A.X] ▷ V) ≫ (α_ A.X A.X V).inv ≫ μ ▷ V = 𝟙 _ := by
    rw [whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      MonObj.mul_one]
    monoidal
  have := A.X ◁ ((λ_ V).inv ≫ η[A.X] ▷ V) ≫= hV
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc, hu, Category.comp_id] at this
  exact this

/-- Agreement: `Mod.localModules` is the library's `Mod.IsLocal` (`Fusion.Gauging`). -/
theorem Mod.localModules_iff_isLocal {A : C} [MonObj A] (M : Mod C A) :
    Mod.localModules A M ↔ Mod.IsLocal M :=
  Iff.rfl

/-- Property: the action of a local module is unchanged by the double braiding with the
algebra, `μ_V ∘ R_{V,A} ∘ R_{A,V} = μ_V`. -/
theorem LocalMod.braiding_braiding_smul {A : C} [MonObj A] (L : LocalMod A) :
    (β_ A L.obj.X).hom ≫ (β_ L.obj.X A).hom ≫ ModObj.smul (M := A) (X := L.obj.X) =
      ModObj.smul (M := A) (X := L.obj.X) :=
  L.property

/-- Characterisation: a module underlies a local module exactly when the braiding `R_{V,A}` and
the inverse of the braiding `R_{A,V}` turn its action into the same morphism `V ⊗ A ⟶ V`. -/
theorem LocalMod.exists_obj_eq_iff {A : C} [MonObj A] (M : Mod C A) :
    (∃ L : LocalMod A, L.obj = M) ↔
      (β_ M.X A).hom ≫ ModObj.smul (M := A) (X := M.X) =
        (β_ A M.X).inv ≫ ModObj.smul (M := A) (X := M.X) := by
  constructor
  · rintro ⟨L, rfl⟩
    rw [Iso.eq_inv_comp]
    exact L.property
  · intro h
    refine ⟨⟨M, ?_⟩, rfl⟩
    change (β_ A M.X).hom ≫ (β_ M.X A).hom ≫ _ = _
    rw [h, Iso.hom_inv_id_assoc]

/-- Property: the local modules are a full subcategory of the modules: the morphisms of two
local modules are the morphisms of the underlying modules. -/
theorem LocalMod.hom_bijective {A : C} [MonObj A] (L L' : LocalMod A) :
    Function.Bijective (fun f : L ⟶ L' => (f.hom : L.obj ⟶ L'.obj)) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩

/-- Property: a morphism of local modules commutes with the actions,
`μ_W ∘ (id ⊗ φ) = φ ∘ μ_V`. -/
theorem LocalMod.smul_hom {A : C} [MonObj A] {L L' : LocalMod A} (f : L ⟶ L') :
    ModObj.smul (M := A) (X := L.obj.X) ≫ f.hom.hom =
      A ◁ f.hom.hom ≫ ModObj.smul (M := A) (X := L'.obj.X) :=
  IsModHom.smul_hom

/-- Example: the regular module of a commutative algebra is a local module. -/
theorem LocalMod.exists_obj_eq_regular (A : C) [MonObj A] [IsCommMonObj A] :
    ∃ L : LocalMod A, L.obj = Mod.regular A :=
  ⟨⟨Mod.regular A, Mod.regular_mem_localModules A⟩, rfl⟩

/-- Value: over the unit algebra every module is a local module, `Rep⁰ 𝟙 = Rep 𝟙`. -/
theorem LocalMod.exists_obj_eq_of_unit (M : Mod C (𝟙_ C)) :
    ∃ L : LocalMod (𝟙_ C), L.obj = M :=
  ⟨⟨M, CommMon.isTransparent_trivial.mem_localModules M⟩, rfl⟩

/-- Value: over a transparent algebra every module is a local module, `Rep⁰ A = Rep A`. -/
theorem LocalMod.exists_obj_eq_of_isTransparent {A : CommMon C} (hA : A.IsTransparent)
    (M : Mod C A.X) : ∃ L : LocalMod A.X, L.obj = M :=
  ⟨⟨M, hA.mem_localModules M⟩, rfl⟩

/-- Non-instance: if every module over a commutative algebra `A` underlies a local module,
then `A` is transparent; over an algebra that is not, some module is not local. -/
theorem CommMon.isTransparent_of_forall_exists_localMod (A : CommMon C)
    (h : ∀ M : Mod C A.X, ∃ L : LocalMod A.X, L.obj = M) : A.IsTransparent :=
  A.isTransparent_of_forall_mem_localModules fun M => by
    obtain ⟨L, rfl⟩ := h M
    exact L.property

/-- Agreement: a module underlies a local module exactly when it is local in the sense
`Mod.IsLocal` of `Fusion.Gauging`. -/
theorem LocalMod.exists_obj_eq_iff_isLocal {A : C} [MonObj A] (M : Mod C A) :
    (∃ L : LocalMod A, L.obj = M) ↔ Mod.IsLocal M :=
  ⟨fun ⟨L, h⟩ => h ▸ L.property, fun h => ⟨⟨M, h⟩, rfl⟩⟩

/-- Agreement with the local right modules `TensorCat.LocalMod`: over a commutative algebra a
local module `(V, μ_V)` is a local right module, with the action `μ_V ∘ R_{V,A} : V ⊗ A ⟶ V`. -/
def LocalMod.toRight {A : C} [MonObj A] [IsCommMonObj A] (L : LocalMod A) :
    TensorCat.LocalMod A where
  X := L.obj.X
  act := (β_ L.obj.X A).hom ≫ ModObj.smul (M := A) (X := L.obj.X)
  act_one := by
    have h1 : η[A] ▷ L.obj.X ≫ ModObj.smul (M := A) (X := L.obj.X) = (λ_ L.obj.X).hom := ModObj.one_smul (M := A) L.obj.X
    rw [BraidedCategory.braiding_naturality_right_assoc, h1, braiding_tensorUnit_right,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  act_mul := by
    have hm : μ[A] ▷ L.obj.X ≫ ModObj.smul (M := A) (X := L.obj.X) =
        (α_ A A L.obj.X).hom ≫ A ◁ ModObj.smul (M := A) (X := L.obj.X) ≫ ModObj.smul (M := A) (X := L.obj.X) := ModObj.mul_smul (M := A) L.obj.X
    have h1 : (β_ L.obj.X (A ⊗ A)).hom ≫ (α_ A A L.obj.X).hom =
        (α_ L.obj.X A A).inv ≫ (β_ L.obj.X A).hom ▷ A ≫ (α_ A L.obj.X A).hom ≫
          A ◁ (β_ L.obj.X A).hom := by
      rw [← BraidedCategory.hexagon_forward, Iso.inv_hom_id_assoc]
    have h2 : (β_ (A ⊗ L.obj.X) A).hom = (α_ A L.obj.X A).hom ≫ A ◁ (β_ L.obj.X A).hom ≫
        (α_ A A L.obj.X).inv ≫ (β_ A A).hom ▷ L.obj.X ≫ (α_ A A L.obj.X).hom := by
      have := BraidedCategory.hexagon_reverse A L.obj.X A
      rw [← cancel_epi (α_ A L.obj.X A).inv, ← cancel_mono (α_ A A L.obj.X).inv]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
      exact this
    rw [BraidedCategory.braiding_naturality_right_assoc, hm, reassoc_of% h1, comp_whiskerRight,
      Category.assoc, BraidedCategory.braiding_naturality_left_assoc, h2]
    simp only [Category.assoc]
    rw [← hm, ← comp_whiskerRight_assoc, IsCommMonObj.mul_comm, hm, Iso.inv_hom_id_assoc]
  act_local := by
    have h : (β_ A L.obj.X).hom ≫ (β_ L.obj.X A).hom ≫ ModObj.smul (M := A) (X := L.obj.X) = ModObj.smul (M := A) (X := L.obj.X) := L.property
    rw [h]

theorem LocalMod.toRight_X {A : C} [MonObj A] [IsCommMonObj A] (L : LocalMod A) :
    L.toRight.X = L.obj.X :=
  rfl

theorem LocalMod.toRight_act {A : C} [MonObj A] [IsCommMonObj A] (L : LocalMod A) :
    L.toRight.act = (β_ L.obj.X A).hom ≫ ModObj.smul (M := A) (X := L.obj.X) :=
  rfl

end Braided

/-- Agreement: the unit algebra is semisimple when every monomorphism of `C` splits
(`Rep 𝟙 ≃ C`). -/
theorem MonObj.isSemisimple_unit
    (hC : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono f → IsSplitMono f) : IsSemisimple (𝟙_ C) := by
  have hM (P : Mod C (𝟙_ C)) : P.mod.smul = (λ_ P.X).hom := by
    have h1 := ModObj.one_smul (M := 𝟙_ C) (X := P.X) (self := P.mod)
    change 𝟙 (𝟙_ C) ▷ P.X ≫ P.mod.smul = (λ_ P.X).hom at h1
    rwa [id_whiskerRight, Category.id_comp] at h1
  intro M N f hf
  have := hC f.hom hf
  refine ⟨⟨⟨Mod.Hom.mk' (retraction f.hom) ?_, ?_⟩⟩⟩
  · change N.mod.smul ≫ _ = 𝟙_ C ◁ _ ≫ M.mod.smul
    rw [hM N, hM M]
    exact (leftUnitor_naturality _).symm
  · ext
    exact IsSplitMono.id f.hom

/-- Characterisation (converse): if the unit algebra is semisimple, every monomorphism of `C`
splits. -/
theorem MonObj.isSplitMono_of_isSemisimple_unit (h : IsSemisimple (𝟙_ C)) {X Y : C}
    (f : X ⟶ Y) [Mono f] : IsSplitMono f := by
  have : IsModHom (𝟙_ C) f := ⟨(leftUnitor_naturality f).symm⟩
  let F : (⟨X⟩ : Mod C (𝟙_ C)) ⟶ ⟨Y⟩ := Mod.Hom.mk f
  have := h F (inferInstanceAs (Mono f))
  exact IsSplitMono.mk' ⟨(retraction F).hom, congrArg Mod.Hom.hom (IsSplitMono.id F)⟩

/-- Symmetric `C` has `Rep⁰ A = Rep A`: every module is local. -/
theorem Mod.mem_localModules_of_symmetric [SymmetricCategory C] {A : C} [MonObj A]
    (M : Mod C A) : Mod.localModules A M := by
  simp only [Mod.localModules, SymmetricCategory.symmetry_assoc]

/-- Value: in a symmetric category every module is a local module, `Rep⁰ A = Rep A`. -/
theorem LocalMod.exists_obj_eq_of_symmetric [SymmetricCategory C] {A : C} [MonObj A]
    (M : Mod C A) : ∃ L : LocalMod A, L.obj = M :=
  ⟨⟨M, Mod.mem_localModules_of_symmetric M⟩, rfl⟩

namespace MonObj

variable [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] [Preadditive C]

/-- The trivial algebra is rigid (`e_𝟙 = id`), given `dim 𝟙 ≠ 0`. -/
theorem isRigid_unit (hd : RibbonCategory.dim (𝟙_ C) ≠ 0) : IsRigid (𝟙_ C) := by
  refine ⟨⟨exactPairingUnit, ?_⟩, hd⟩
  change (ρ_ (𝟙_ C)).hom = μ[𝟙_ C] ≫ augmentation (𝟙_ C)
  rw [augmentation_unit, Category.comp_id]
  exact unitors_equal.symm

/-- Degenerate: the zero algebra is not rigid (its dimension is `0`). -/
theorem not_isRigid_of_isZero [MonoidalPreadditive C] {A : C} [MonObj A] (hA : IsZero A) :
    ¬ IsRigid A := by
  have hT : IsZero (A ⊗ Aᘁ) := by
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hA.eq_of_src (𝟙 A) 0,
      MonoidalPreadditive.zero_whiskerRight]
  intro h
  apply h.2
  rw [RibbonCategory.dim, hT.eq_of_tgt (η_ A Aᘁ) 0, zero_comp]

/-- Characterisation: cup and cap satisfy the zig-zag `(e_A ⊗ A)(A ⊗ i_A) = id_A`. -/
theorem IsRigid.copairing_pairing {A : C} [MonObj A] (h : IsRigid A) :
    A ◁ h.copairing ≫ (α_ A A A).inv ≫ pairing A ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
  have hs : @ExactPairing.evaluation C _ _ A A h.exactPairing = pairing A :=
    Classical.choose_spec h.1
  have e := @ExactPairing.coevaluation_evaluation C _ _ A A h.exactPairing
  rw [hs] at e
  exact e

/-- Characterisation: `A ≅ A*` carries `ev_A` to `e_A`: `ev_A ∘ (φ ⊗ A) = e_A`. -/
theorem IsRigid.selfDualIso_hom_evaluation {A : C} [MonObj A] (h : IsRigid A) :
    h.selfDualIso.hom ▷ A ≫ ε_ A Aᘁ = pairing A := by
  have hs : @ExactPairing.evaluation C _ _ A A h.exactPairing = pairing A :=
    Classical.choose_spec h.1
  have e := @rightAdjointMate_comp_evaluation C _ _ A A ⟨Aᘁ⟩
    (@HasRightDual.mk C _ _ A A h.exactPairing) (𝟙 A)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at e
  exact e.trans hs

end MonObj

end CategoryTheory

open CategoryTheory MonoidalCategory MonObj Limits

namespace CategoryTheory.HaploidCommMon

section FunAlgebra

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- The representation of `G` on `Fun(G) = G → k` by left translation, `(s • f)(t) = f(s⁻¹t)`. -/
def funRep : Representation k G (G → k) where
  toFun s :=
  { toFun f t := f (s⁻¹ * t)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by
    ext
    simp only [inv_one, _root_.one_mul, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
  map_mul' _ _ := by
    ext
    simp only [mul_inv_rev, _root_.mul_assoc, LinearMap.coe_mk, AddHom.coe_mk,
      Module.End.mul_apply]

@[simp]
lemma funRep_apply (s t : G) (f : G → k) : funRep k G s f t = f (s⁻¹ * t) := rfl

/-- `Fun(G)` as an object of `Rep k G`. -/
abbrev funObj : Rep.{u} k G := Rep.of (funRep k G)

/-- The unit `k → Fun(G)`, `c ↦ const c`, is `G`-equivariant. -/
def funOne : 𝟙_ (Rep.{u} k G) ⟶ funObj k G :=
  Rep.ofHom ⟨Algebra.linearMap k (G → k), fun g => by
    ext
    simp only [Representation.trivial, MonoidHom.one_apply, LinearMap.coe_comp,
      Function.comp_apply, Module.End.one_apply, Algebra.linearMap_apply, Pi.algebraMap_apply,
      Algebra.algebraMap_self, map_one, funRep_apply, Pi.one_apply]⟩

/-- The pointwise multiplication `Fun(G) ⊗ Fun(G) → Fun(G)` is `G`-equivariant. -/
def funMul : funObj k G ⊗ funObj k G ⟶ funObj k G :=
  Rep.ofHom ⟨LinearMap.mul' k (G → k), fun g => by
    ext x y t
    simp only [Representation.tprod_apply, TensorProduct.AlgebraTensorModule.curry_apply,
      LinearMap.restrictScalars_self, TensorProduct.curry_apply, LinearMap.coe_comp,
      Function.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, Pi.mul_apply,
      funRep_apply]⟩

instance funMonObj : MonObj (funObj k G) where
  one := funOne k G
  mul := funMul k G
  one_mul := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_))
    funext t
    simp only [Rep.tensorUnit_V, Rep.tensor_V, Rep.tensor_ρ, Rep.tensorUnit_ρ, funOne, funMul,
      Rep.hom_comp, ConcreteCategory.hom_ofHom, Rep.hom_whiskerRight,
      Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_rTensor, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.rTensor_tmul, Algebra.linearMap_apply, LinearMap.mul'_apply, Pi.mul_apply,
      Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Rep.hom_hom_leftUnitor,
      Representation.TensorProduct.toLinearMap_lid, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
      Pi.smul_apply, smul_eq_mul]
  mul_one := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_))
    funext t
    simp only [Rep.tensorUnit_V, Rep.tensor_V, Rep.tensor_ρ, Rep.tensorUnit_ρ, funOne, funMul,
      Rep.hom_comp, ConcreteCategory.hom_ofHom, Rep.hom_whiskerLeft,
      Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_lTensor, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.lTensor_tmul, Algebra.linearMap_apply, LinearMap.mul'_apply, Pi.mul_apply,
      Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, _root_.mul_comm,
      Rep.hom_hom_rightUnitor, Representation.TensorProduct.toLinearMap_rid, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, Pi.smul_apply, smul_eq_mul]
  mul_assoc := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext
      (TensorProduct.ext_threefold fun x y z => ?_))
    funext t
    simp only [Rep.tensor_V, Rep.tensor_ρ, funMul, Rep.hom_comp, ConcreteCategory.hom_ofHom,
      Rep.hom_whiskerRight, Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_rTensor, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.rTensor_tmul, LinearMap.mul'_apply, Pi.mul_apply, _root_.mul_assoc,
      Rep.hom_whiskerLeft, Rep.hom_hom_associator,
      Representation.IntertwiningMap.toLinearMap_lTensor,
      Representation.TensorProduct.toLinearMap_assoc, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]

instance funIsCommMonObj : IsCommMonObj (funObj k G) where
  mul_comm := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_))
    funext t
    simp only [Rep.tensor_V, Rep.tensor_ρ, MonObj.mul, funMul, Rep.hom_comp,
      ConcreteCategory.hom_ofHom, Rep.hom_braiding, Representation.IntertwiningMap.comp_toLinearMap,
      Representation.TensorProduct.toLinearMap_comm, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, TensorProduct.comm_tmul, LinearMap.mul'_apply, Pi.mul_apply,
      _root_.mul_comm]

/-- `Fun(G)` is a C-algebra in `Rep k G`: `Hom(𝟙, Fun(G))` is the line of constant functions. -/
def ofFun : HaploidCommMon k (Rep.{u} k G) where
  X := funObj k G
  multiplicityPairing_unit := by
    have hv : η[funObj k G] ≠ 0 := by
      intro h
      have := congrArg (fun f : 𝟙_ (Rep.{u} k G) ⟶ funObj k G => f.hom (1 : k) (1 : G)) h
      simp only [Rep.tensorUnit_V, Rep.tensorUnit_ρ, MonObj.one, funOne,
        ConcreteCategory.hom_ofHom, Representation.IntertwiningMap.coe_mk,
        Algebra.linearMap_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Rep.zero_hom, Representation.IntertwiningMap.coe_zero, Pi.zero_apply] at this
      exact one_ne_zero this
    rw [multiplicityPairing, finrank_eq_one_iff_of_nonzero' _ hv]
    intro w
    refine ⟨w.hom (1 : k) (1 : G), ?_⟩
    refine Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext_ring (funext fun t => ?_)))
    have h := congrFun (Rep.hom_comm_apply w t⁻¹ (1 : k)) (1 : G)
    simp only [Rep.tensorUnit_V, Rep.tensorUnit_ρ, Representation.trivial, MonoidHom.one_apply,
      Module.End.one_apply, funRep_apply, inv_inv, _root_.mul_one] at h
    simp only [Rep.tensorUnit_V, Rep.tensorUnit_ρ, MonObj.one, funOne, Rep.smul_hom,
      ConcreteCategory.hom_ofHom, Representation.IntertwiningMap.toLinearMap_smul,
      LinearMap.smul_apply, Algebra.linearMap_apply, map_one, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, _root_.mul_one, Representation.IntertwiningMap.coe_toLinearMap]
    exact h

end FunAlgebra

/-- Example: the function algebra `Fun(S₃)` in `Rep ℚ S₃` is a C-algebra
(`Hom(𝟙, Fun(S₃)) = ℚ`). -/
def funPermThree : HaploidCommMon ℚ (Rep.{0} ℚ (Equiv.Perm (Fin 3))) :=
  ofFun ℚ (Equiv.Perm (Fin 3))

end CategoryTheory.HaploidCommMon

namespace CategoryTheory.MonObj.QuotientAlgebra

section Quotient

open ModuleCat.MonModuleEquivalenceAlgebra

variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- A `ℚ`-algebra as a monoid object of `ModuleCat ℚ`. -/
@[instance_reducible]
def algMonObj : MonObj (ModuleCat.of ℚ R) := inverseObj (AlgCat.of ℚ R)

attribute [local instance] algMonObj

variable {R} (J : Ideal R)

/-- The inclusion `J ↪ R` of an ideal in `ModuleCat ℚ`. -/
def idealInclusion : ModuleCat.of ℚ (J.restrictScalars ℚ) ⟶ ModuleCat.of ℚ R :=
  ModuleCat.ofHom (J.restrictScalars ℚ).subtype

instance : Mono (idealInclusion J) :=
  (ModuleCat.mono_iff_injective _).2 Subtype.val_injective

/-- The ideal `J` as a subobject of `R` in `ModuleCat ℚ`. -/
abbrev idealSubobject : Subobject (ModuleCat.of ℚ R) := Subobject.mk (idealInclusion J)

/-- The projection `R → R ⧸ J` in `ModuleCat ℚ`. -/
def idealProj : ModuleCat.of ℚ R ⟶ ModuleCat.of ℚ (R ⧸ J) :=
  ModuleCat.ofHom (Ideal.Quotient.mkₐ ℚ J).toLinearMap

lemma idealSubobject_arrow :
    (Subobject.underlyingIso (idealInclusion J)).inv ≫ (idealSubobject J).arrow =
      idealInclusion J := by
  rw [Iso.inv_comp_eq]
  exact (Subobject.underlyingIso_hom_comp_eq_mk _).symm

instance : IsMonHom (idealProj J) :=
  (inverse.map (AlgCat.ofHom (Ideal.Quotient.mkₐ ℚ J))).isMonHom_hom

lemma idealInclusion_idealProj : idealInclusion J ≫ idealProj J = 0 := by
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem.2 x.2

lemma idealSubobject_arrow_idealProj : (idealSubobject J).arrow ≫ idealProj J = 0 := by
  rw [idealSubobject, ← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc,
    idealInclusion_idealProj, comp_zero]

/-- `R ⧸ J` is the quotient algebra of `R` by the ideal `J`. -/
def ofIdeal : QuotientAlgebra (idealSubobject J) where
  X := ModuleCat.of ℚ (R ⧸ J)
  π := idealProj J
  condition := idealSubobject_arrow_idealProj J
  isCokernel := by
    let S := ShortComplex.mk _ _ (idealSubobject_arrow_idealProj J)
    have : Epi S.g := (ModuleCat.epi_iff_surjective _).2 Ideal.Quotient.mk_surjective
    have hS : S.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have hx : x ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hx
      refine ⟨(Subobject.underlyingIso (idealInclusion J)).inv ⟨x, hx⟩, ?_⟩
      exact congrArg (fun f : ModuleCat.of ℚ (J.restrictScalars ℚ) ⟶ ModuleCat.of ℚ R =>
        f ⟨x, hx⟩) (idealSubobject_arrow J)
    exact hS.gIsCokernel

end Quotient

attribute [local instance] algMonObj in
open Polynomial in
/-- Example: the quotient `ℚ[X] ⧸ (X² + 1)` of the polynomial algebra by the ideal `(X² + 1)`. -/
def gaussian :
    QuotientAlgebra (idealSubobject (Ideal.span {(Polynomial.X ^ 2 + 1 : ℚ[X])})) :=
  ofIdeal _

end CategoryTheory.MonObj.QuotientAlgebra

attribute [local instance] MonObj.QuotientAlgebra.algMonObj in
/-- Non-instance: on the algebra `ℚ × ℚ` of `ModuleCat ℚ`, the zero map commutes with the
multiplication but is not a morphism of algebras: it does not send the unit to the unit.
Catalogue: qt-def-morphism-of-algebra-objects. -/
theorem CategoryTheory.MonObj.not_isMonHom_zero_prod :
    μ[ModuleCat.of ℚ (ℚ × ℚ)] ≫ (0 : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ)) =
        ((0 : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ)) ⊗ₘ 0) ≫
          μ[ModuleCat.of ℚ (ℚ × ℚ)] ∧
      ¬ IsMonHom (0 : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ)) := by
  refine ⟨by rw [comp_zero, MonoidalPreadditive.zero_tensor, zero_comp], fun h => ?_⟩
  have e := congrArg (fun g : 𝟙_ (ModuleCat ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ) => g.hom (1 : ℚ))
    h.one_hom
  change (0 : ℚ × ℚ) = algebraMap ℚ (ℚ × ℚ) 1 at e
  simp [Prod.ext_iff] at e

attribute [local instance] MonObj.QuotientAlgebra.algMonObj in
/-- Non-instance: on the algebra `ℚ × ℚ` of `ModuleCat ℚ`, the linear map
`(a, b) ↦ (a, 2a - b)` sends the unit `(1, 1)` to itself but is not a morphism of algebras:
it sends `(1, 0) = (1, 0) * (1, 0)` to `(1, 2)`, whose square is `(1, 4)`.
Catalogue: qt-def-morphism-of-algebra-objects. -/
theorem CategoryTheory.MonObj.not_isMonHom_fst_prod_twoFstSubSnd
    (f : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ))
    (hf : f = ModuleCat.ofHom ((LinearMap.fst ℚ ℚ ℚ).prod
      (2 • LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ))) :
    η[ModuleCat.of ℚ (ℚ × ℚ)] ≫ f = η[ModuleCat.of ℚ (ℚ × ℚ)] ∧ ¬ IsMonHom f := by
  subst hf
  refine ⟨ModuleCat.hom_ext (LinearMap.ext_ring ?_), fun h => ?_⟩
  · change ((LinearMap.fst ℚ ℚ ℚ).prod (2 • LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ))
      (algebraMap ℚ (ℚ × ℚ) 1) = algebraMap ℚ (ℚ × ℚ) 1
    norm_num [Prod.ext_iff]
  · have e := congrArg (fun g : ModuleCat.of ℚ (ℚ × ℚ) ⊗ ModuleCat.of ℚ (ℚ × ℚ) ⟶
      ModuleCat.of ℚ (ℚ × ℚ) => g.hom (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ))) h.mul_hom
    change ((LinearMap.fst ℚ ℚ ℚ).prod (2 • LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ))
        (LinearMap.mul' ℚ (ℚ × ℚ) (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ))) =
      LinearMap.mul' ℚ (ℚ × ℚ)
        (((LinearMap.fst ℚ ℚ ℚ).prod (2 • LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ)) (1, 0) ⊗ₜ[ℚ]
          ((LinearMap.fst ℚ ℚ ℚ).prod (2 • LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ)) (1, 0))
      at e
    norm_num [Prod.ext_iff] at e

attribute [local instance] MonObj.QuotientAlgebra.algMonObj in
/-- Characterisation: on the algebra `ℚ × ℚ` of `ModuleCat ℚ`, the diagonal of the first
projection, `(a, b) ↦ (a, a)`, is a morphism of algebras that is not an isomorphism (it sends
`(0, 1)` to `0`).
Catalogue: qt-def-morphism-of-algebra-objects. -/
theorem CategoryTheory.MonObj.isMonHom_fst_prod_fst
    (f : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ))
    (hf : f = ModuleCat.ofHom ((LinearMap.fst ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ))) :
    IsMonHom f ∧ ¬ IsIso f := by
  subst hf
  refine ⟨⟨ModuleCat.hom_ext (LinearMap.ext_ring ?_),
    ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)⟩, fun h => ?_⟩
  · change ((LinearMap.fst ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)) (algebraMap ℚ (ℚ × ℚ) 1) =
      algebraMap ℚ (ℚ × ℚ) 1
    simp
  · change ((LinearMap.fst ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ))
        (LinearMap.mul' ℚ (ℚ × ℚ) (x ⊗ₜ[ℚ] y)) =
      LinearMap.mul' ℚ (ℚ × ℚ) (((LinearMap.fst ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)) x ⊗ₜ[ℚ]
        ((LinearMap.fst ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)) y)
    simp
  · have hi := (ModuleCat.mono_iff_injective
      (ModuleCat.ofHom ((LinearMap.fst ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)))).1 inferInstance
    have e := @hi (0, 1) 0 (by simp)
    simp at e

/-! ### Local modules in the toric code -/

namespace CategoryTheory.LocalModSanity

open MonoidalCategory MonObj TensorCat TensorCat.ToricRep
open scoped TensorProduct

/-- The augmentation `a + b ε ↦ a` of the dual numbers, as a morphism of representations to
the trivial representation. -/
def dualAugRep : Rep.of dualRep ⟶ 𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) :=
  Rep.ofHom ⟨(TrivSqZeroExt.fstHom ℂ ℂ ℂ).toLinearMap, fun g => by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      TrivSqZeroExt.fstHom_apply, dualRep_apply]
    split_ifs
    · rfl
    · simp [dualConj]⟩

theorem dualAugRep_apply (x : DualNumber ℂ) : dualAugRep.hom x = x.fst :=
  rfl

theorem repOne_comp_dualAugRep :
    repOne dualRep dualRep_one ≫ dualAugRep = 𝟙 (𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ))) := by
  ext
  change TrivSqZeroExt.fst (algebraMap ℂ (DualNumber ℂ) (1 : ℂ)) = (1 : ℂ)
  rw [map_one, TrivSqZeroExt.fst_one]

theorem repMul_comp_dualAugRep :
    repMul dualRep dualRep dualRep dualRep_mul ≫ dualAugRep =
      (dualAugRep ⊗ₘ dualAugRep) ≫ (λ_ (𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)))).hom := by
  ext : 2
  refine TensorProduct.ext' fun x y => ?_
  simp
  rw [repMul_apply, dualAugRep_apply, dualAugRep_apply, dualAugRep_apply, TrivSqZeroExt.fst_mul]

/-- The augmentation of the dual numbers, as a morphism of the toric code from the algebra
`dualAlg` to the unit object. -/
def dualAug : dualAlg ⟶ 𝟙_ ToricRep :=
  dualAugRep

instance : IsMonHom dualAug :=
  ⟨repOne_comp_dualAugRep, repMul_comp_dualAugRep⟩

/-- The magnetic line `m` as a module over the dual numbers `dualAlg`, the nilpotent acting by
zero: the action is the augmentation followed by the action of the unit object. -/
def augModule : Mod ToricRep dualAlg :=
  { X := m
    mod := Mod.scalarRestriction dualAug m }

theorem augModule_smul :
    ModObj.smul (M := dualAlg) (X := augModule.X) = dualAug ▷ m ≫ (λ_ m).hom :=
  rfl

theorem charge_unit : actHom (-1, 1) (𝟙_ ToricRep) = 𝟙 (𝟙_ ToricRep) :=
  applyAsHom_eq_id (𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ))) _ fun _ => rfl

/-- The double braiding of the dual numbers with the magnetic line is the charge operator of
the dual numbers. -/
theorem braiding_dualAlg_m :
    (β_ dualAlg m).hom ≫ (β_ m dualAlg).hom = charge dualAlg ▷ m := by
  rw [braiding_hom_of_flux_eq_neg_id dualAlg flux_m, braiding_hom_of_flux_eq_id m flux_dualAlg,
    Category.assoc, swap_hom_comp_swap_hom, Category.comp_id]

theorem augModule_mem_localModules : Mod.localModules dualAlg augModule := by
  show (β_ dualAlg m).hom ≫ (β_ m dualAlg).hom ≫ dualAug ▷ m ≫ (λ_ m).hom =
    dualAug ▷ m ≫ (λ_ m).hom
  rw [← Category.assoc, braiding_dualAlg_m, ← comp_whiskerRight_assoc, actHom_naturality,
    charge_unit, Category.comp_id]

/-- The double braiding of the dual numbers with the magnetic line is not the identity: it
is `-1` on `ε ⊗ 1`. -/
theorem braiding_dualAlg_m_ne :
    (β_ dualAlg m).hom ≫ (β_ m dualAlg).hom ≠ 𝟙 (dualAlg ⊗ m) := by
  rw [braiding_dualAlg_m]
  intro h
  have h1 := congrArg (fun f : (Rep.of dualRep ⊗ Rep.of (scalarRep chi₂ ℂ) :
      Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ Rep.of dualRep ⊗ Rep.of (scalarRep chi₂ ℂ) =>
    f.hom ((DualNumber.eps : DualNumber ℂ) ⊗ₜ[ℂ] (1 : ℂ))) h
  have h2 : dualRep (-1, 1) (DualNumber.eps : DualNumber ℂ) ⊗ₜ[ℂ] (1 : ℂ) =
      (DualNumber.eps : DualNumber ℂ) ⊗ₜ[ℂ] (1 : ℂ) := h1
  rw [dualRep_apply, if_neg (by decide)] at h2
  have h3 := congrArg (fun t => ((TensorProduct.rid ℂ (DualNumber ℂ)) t).snd) h2
  simp [dualConj] at h3
  norm_num at h3

/-- A local module need not have trivial double braiding with the algebra: over the dual
numbers `𝟙 ⊕ e` of the toric code, with nilpotent of charge `-1`, the magnetic line with the
nilpotent acting by zero is local, and its double braiding with the algebra is `-1` on
`e ⊗ m`. -/
theorem LocalMod.exists_braiding_comp_braiding_ne_id :
    ∃ M : LocalMod (C := ToricRep) dualAlg,
      (β_ dualAlg M.obj.X).hom ≫ (β_ M.obj.X dualAlg).hom ≠ 𝟙 (dualAlg ⊗ M.obj.X) :=
  ⟨⟨augModule, augModule_mem_localModules⟩, braiding_dualAlg_m_ne⟩

/-- Not every module over the dual numbers of the toric code is local: the algebra is not
transparent, its double braiding with the magnetic line being `-1` on `e ⊗ m`. -/
theorem LocalMod.exists_not_mem_localModules :
    ∃ M : Mod ToricRep dualAlg, ¬ Mod.localModules dualAlg M := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact braiding_dualAlg_m_ne
    (CommMon.isTransparent_of_forall_mem_localModules (C := ToricRep) { X := dualAlg } h m)

/-- Non-instance: over the dual numbers of the toric code some module underlies no local
module, so the local modules are a proper part of the modules. -/
theorem LocalMod.exists_forall_obj_ne :
    ∃ M : Mod ToricRep dualAlg, ∀ L : LocalMod (C := ToricRep) dualAlg, L.obj ≠ M := by
  obtain ⟨M, hM⟩ := LocalMod.exists_not_mem_localModules
  exact ⟨M, fun L h => hM (h ▸ L.property)⟩

end CategoryTheory.LocalModSanity

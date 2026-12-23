import Canon.Lemmas.DerivedGeometry.ClassifyingStack.DerivedCofree
import Canon.Lemmas.Comodule.Comonadic
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Functors out of the derived category of comodules that are equivalences

Let `Φ` be an additive functor from the derived category of comodules to a pretriangulated
category `S`, and `U` an additive functor from `S` to the derived category of vector spaces that
forgets after `Φ`.  If maps into the images of cofree objects are maps of values, triangles give
exact sequences of maps into their images, the images commute with the shift by one and `U`
detects isomorphisms, then `Φ` is fully faithful, by the five lemma along resolutions by cofree
objects.  It is essentially surjective, by descending induction on the injective dimension of the
comodules that an object defines through its first two cofree objects.

## Main results

* `Comod.bijective_map_of_cofree`: full faithfulness.
* `Comod.isEquivalence_of_cofree`: the criterion.
-/

open CategoryTheory Limits Pretriangulated

universe w v' u' u

noncomputable section

namespace Comod

variable {k : Type u} [Field k] {A : Type u} [AddCommMonoid A] [Module k A] [Coalgebra k A]
  [HasDerivedCategory.{w} (Comod.{u, u, u} k A)] [HasDerivedCategory.{w} (ModuleCat.{u} k)]
  {S : Type u'} [Category.{v'} S] (Φ : DerivedCategory (Comod.{u, u, u} k A) ⥤ S)

/-- A map of left exact sequences that is an isomorphism in the middle and a monomorphism at the
end is an isomorphism at the start. -/
theorem isIso_τ₁ {C : Type*} [Category C] [Abelian C] {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂)
    (h₁ : S₁.Exact) [Mono S₁.f] [Mono S₂.f] [IsIso φ.τ₂] [Mono φ.τ₃] :
    IsIso φ.τ₁ := by
  obtain ⟨l, hl⟩ : ∃ l, l ≫ S₁.f = S₂.f ≫ inv φ.τ₂ := ⟨_, h₁.lift_f (S₂.f ≫ inv φ.τ₂) (by
    rw [← cancel_mono φ.τ₃, zero_comp, Category.assoc, Category.assoc, ← φ.comm₂₃,
      IsIso.inv_hom_id_assoc, S₂.zero])⟩
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_mono S₁.f, Category.assoc, hl, reassoc_of% φ.comm₁₂, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono S₂.f, Category.assoc, φ.comm₁₂, reassoc_of% hl, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]

/-- The kernel of a map and the image in the next kernel of an exact pair. -/
private theorem shortExact_kernelLift {C : Type*} [Category C] [Abelian C] {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk (kernel.ι f) (kernel.lift g f w) ((cancel_mono (kernel.ι g)).1 (by
      rw [Category.assoc, kernel.lift_ι, kernel.condition, zero_comp]))).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun u hu => kernel.lift _ u (by
      rw [← kernel.lift_ι g f w, reassoc_of% (show u ≫ kernel.lift g f w = 0 from hu), zero_comp]))
    (fun _ _ => kernel.lift_ι _ _ _)
    fun _ _ _ hm => (cancel_mono (kernel.ι _)).1 (hm.trans (kernel.lift_ι _ _ _).symm))
  mono_f := inferInstanceAs (Mono (kernel.ι f))
  epi_g := h.epi_kernelLift

private theorem comp_comp_eq_comp_comp {C : Type*} [Category C] {X X' Y Y' Z Z' : C}
    {f : X ⟶ X'} {e : X ⟶ Y} {e' : X' ⟶ Y'} {g : Y ⟶ Y'} {i : Y ⟶ Z} {i' : Y' ⟶ Z'} {r : Z ⟶ Z'}
    (h : f ≫ e' = e ≫ g) (h' : g ≫ i' = i ≫ r) : f ≫ e' ≫ i' = (e ≫ i) ≫ r := by
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

/-- The homology of a complex with zero differential. -/
def homologyZeroDifferentialIso (M : GradedObject ℤ (Comod.{u, u, u} k A)) (n : ℤ) :
    (DerivedCategory.homologyFunctor (Comod.{u, u, u} k A) n).obj
      (DerivedCategory.Q.obj (HomologicalComplex.zeroDifferential (ComplexShape.up ℤ) M)) ≅ M n :=
  let Z := HomologicalComplex.zeroDifferential (ComplexShape.up ℤ) M
  (DerivedCategory.homologyFunctorFactors _ n).app Z ≪≫
    (Z.isoHomologyπ _ n rfl rfl).symm ≪≫ Z.iCyclesIso n _ rfl rfl

omit [HasDerivedCategory.{w} (ModuleCat.{u} k)] in
/-- The homology of a complex with zero differential is natural. -/
theorem homologyZeroDifferentialIso_naturality {M M' : GradedObject ℤ (Comod.{u, u, u} k A)}
    (r : M ⟶ M') (n : ℤ) :
    (DerivedCategory.homologyFunctor (Comod.{u, u, u} k A) n).map (DerivedCategory.Q.map
        (HomologicalComplex.zeroDifferentialMap (c := ComplexShape.up ℤ) r)) ≫
      (homologyZeroDifferentialIso M' n).hom = (homologyZeroDifferentialIso M n).hom ≫ r n := by
  let Z := HomologicalComplex.zeroDifferential (ComplexShape.up ℤ) M
  let Z' := HomologicalComplex.zeroDifferential (ComplexShape.up ℤ) M'
  let φ : Z ⟶ Z' := HomologicalComplex.zeroDifferentialMap r
  have h := (DerivedCategory.homologyFunctorFactors (Comod.{u, u, u} k A) n).hom.naturality φ
  have h₁ : HomologicalComplex.homologyMap φ n ≫ (Z'.isoHomologyπ _ n rfl rfl).inv ≫
      Z'.iCycles n = (Z.isoHomologyπ _ n rfl rfl).inv ≫ Z.iCycles n ≫ φ.f n := by
    rw [← cancel_epi (Z.homologyπ n), HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.isoHomologyπ_hom_inv_id_assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.isoHomologyπ_hom_inv_id_assoc]
  change (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor _ n).map φ ≫
    ((DerivedCategory.homologyFunctorFactors _ n).hom.app Z' ≫
      (Z'.isoHomologyπ _ n rfl rfl).inv ≫ Z'.iCycles n) =
    ((DerivedCategory.homologyFunctorFactors _ n).hom.app Z ≫
      (Z.isoHomologyπ _ n rfl rfl).inv ≫ Z.iCycles n) ≫ φ.f n
  exact comp_comp_eq_comp_comp h h₁

omit [HasDerivedCategory.{w} (ModuleCat.{u} k)] in
/-- Bijectivity on maps is kept by isomorphisms of the target. -/
theorem bijective_map_of_targetIso {Y X X' : DerivedCategory (Comod.{u, u, u} k A)} (e : X ≅ X')
    (h : Function.Bijective (Φ.map : (Y ⟶ X) → _)) :
    Function.Bijective (Φ.map : (Y ⟶ X') → _) :=
  ⟨fun f g hfg => (cancel_mono e.inv).1 (h.1 (by rw [Φ.map_comp, Φ.map_comp, hfg])), fun φ => by
    obtain ⟨f, hf⟩ := h.2 (φ ≫ Φ.map e.inv)
    exact ⟨f ≫ e.hom, by rw [Φ.map_comp, hf, Category.assoc, ← Φ.map_comp, e.inv_hom_id,
      Φ.map_id, Category.comp_id]⟩⟩

variable {U : S ⥤ DerivedCategory (ModuleCat.{u} k)} (α : Φ ⋙ U ≅ forgetDerived k A)

/-- The value of a map into the image of a cofree object, followed by the counit. -/
def valueAtCofree {X : S} {W : DerivedCategory (ModuleCat.{u} k)}
    (f : X ⟶ Φ.obj ((cofreeDerived k A).obj W)) : U.obj X ⟶ W :=
  U.map f ≫ α.hom.app _ ≫ (derivedAdjunction k A).counit.app W

theorem valueAtCofree_map {Y : DerivedCategory (Comod.{u, u, u} k A)}
    {W : DerivedCategory (ModuleCat.{u} k)} (f : Y ⟶ (cofreeDerived k A).obj W) :
    valueAtCofree Φ α (Φ.map f) =
      α.hom.app Y ≫ ((derivedAdjunction k A).homEquiv Y W).symm f := by
  have h : U.map (Φ.map f) ≫ α.hom.app _ = α.hom.app Y ≫ (forgetDerived k A).map f :=
    α.hom.naturality f
  rw [valueAtCofree, Adjunction.homEquiv_counit, reassoc_of% h]

theorem valueAtCofree_comp {X X' : S} {W : DerivedCategory (ModuleCat.{u} k)} (g : X' ⟶ X)
    (f : X ⟶ Φ.obj ((cofreeDerived k A).obj W)) :
    valueAtCofree Φ α (g ≫ f) = U.map g ≫ valueAtCofree Φ α f := by
  rw [valueAtCofree, valueAtCofree, U.map_comp, Category.assoc]

variable {Φ} {α}
  (hP : ∀ (X : S) (W : DerivedCategory (ModuleCat.{u} k)),
    Function.Bijective (valueAtCofree Φ α : (X ⟶ Φ.obj ((cofreeDerived k A).obj W)) → _))

include hP in
/-- Bijectivity on maps into cofree objects. -/
theorem bijective_map_cofree (Y : DerivedCategory (Comod.{u, u, u} k A))
    (W : DerivedCategory (ModuleCat.{u} k)) :
    Function.Bijective (Φ.map : (Y ⟶ (cofreeDerived k A).obj W) → _) := by
  refine (Function.Bijective.of_comp_iff' (hP (Φ.obj Y) W) _).1 ?_
  rw [show (valueAtCofree Φ α : (Φ.obj Y ⟶ _) → _) ∘
      (Φ.map : (Y ⟶ (cofreeDerived k A).obj W) → _) =
    (fun g => α.hom.app Y ≫ g) ∘ ((derivedAdjunction k A).homEquiv Y W).symm from
    funext (valueAtCofree_map Φ α)]
  exact Function.Bijective.comp ⟨fun _ _ h => (cancel_epi (α.hom.app Y)).1 h,
      fun b => ⟨α.inv.app Y ≫ b, α.hom_inv_id_app_assoc Y b⟩⟩
    ((derivedAdjunction k A).homEquiv Y W).symm.bijective

variable [Preadditive S] [Φ.Additive]
  (hexact : ∀ (T : Triangle (DerivedCategory (Comod.{u, u, u} k A))), T ∈ distTriang _ →
    ∀ (X : S) (f : X ⟶ Φ.obj T.obj₂), f ≫ Φ.map T.mor₂ = 0 → ∃ g, g ≫ Φ.map T.mor₁ = f)

include hexact in
omit [HasDerivedCategory.{w} (ModuleCat.{u} k)] in
/-- The five lemma, from exactness of maps into the image of a triangle. -/
theorem bijective_map_of_exact (Y : DerivedCategory (Comod.{u, u, u} k A))
    (T : Triangle (DerivedCategory (Comod.{u, u, u} k A))) (hT : T ∈ distTriang _)
    (h₁ : Function.Bijective (Φ.map : (Y ⟶ T.obj₁) → _))
    (h₃ : Function.Bijective (Φ.map : (Y ⟶ T.obj₃) → _))
    (h₁' : Function.Injective (Φ.map : (Y ⟶ T.obj₁⟦(1 : ℤ)⟧) → _))
    (h₃' : Function.Surjective (Φ.map : (Y ⟶ T.obj₃⟦(-1 : ℤ)⟧) → _)) :
    Function.Bijective (Φ.map : (Y ⟶ T.obj₂) → _) := by
  constructor
  · refine (injective_iff_map_eq_zero (Φ.mapAddHom : (Y ⟶ T.obj₂) →+ _)).2 fun f hf => ?_
    replace hf : Φ.map f = 0 := hf
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ T hT f (h₃.1 (by simp [hf]))
    have hrot := inv_rot_of_distTriang _ hT
    obtain ⟨d, hd⟩ := hexact _ hrot (Φ.obj Y) (Φ.map g) (by
      change Φ.map g ≫ Φ.map T.mor₁ = 0
      rw [← Φ.map_comp, hf])
    obtain ⟨e, rfl⟩ := h₃' d
    have : g = e ≫ T.invRotate.mor₁ := h₁.1 (hd.symm.trans (Φ.map_comp e T.invRotate.mor₁).symm)
    subst this
    exact (Category.assoc _ _ _).trans
      ((congrArg (e ≫ ·) (comp_distTriang_mor_zero₁₂ _ hrot)).trans comp_zero)
  · intro φ
    obtain ⟨ψ, hψ⟩ := h₃.2 (φ ≫ Φ.map T.mor₂)
    have h₀ : ψ ≫ T.mor₃ = 0 := h₁' (by
      rw [Φ.map_zero, Φ.map_comp, hψ, Category.assoc, ← Φ.map_comp,
        comp_distTriang_mor_zero₂₃ _ hT, Φ.map_zero, comp_zero])
    obtain ⟨f, rfl⟩ := Triangle.coyoneda_exact₃ T hT ψ h₀
    obtain ⟨d, hd⟩ := hexact T hT _ (φ - Φ.map f) (by
      rw [Preadditive.sub_comp, ← Φ.map_comp, ← hψ, sub_self])
    obtain ⟨e, rfl⟩ := h₁.2 d
    refine ⟨f + e ≫ T.mor₁, ?_⟩
    rw [Φ.map_add, Φ.map_comp, hd]
    abel

variable (N : ℕ) (hdim : ∀ M : Comod.{u, u, u} k A, HasInjectiveDimensionLT M (N + 1))

include hP hexact hdim in
/-- The functor is fully faithful. -/
theorem bijective_map_of_cofree (Y Z : DerivedCategory (Comod.{u, u, u} k A)) :
    Function.Bijective (Φ.map : (Y ⟶ Z) → _) := by
  have key : ∀ (X : PUnit.{1} → DerivedCategory (Comod.{u, u, u} k A)) (n : ℤ) (Y),
      Function.Bijective (Φ.map : (Y ⟶ (X PUnit.unit)⟦n⟧) → _) :=
    prop_of_cofree (fun X => ∀ (n : ℤ) Y, Function.Bijective (Φ.map : (Y ⟶ (X PUnit.unit)⟦n⟧) → _))
      (fun T hT h₁ h₃ n Y => by
        refine bijective_map_of_exact hexact Y
          ((Triangle.shiftFunctor _ n).obj (T PUnit.unit))
          (Triangle.shiftFunctor_eq (DerivedCategory (Comod.{u, u, u} k A)) n ▸
            Triangle.shift_distinguished _ (hT PUnit.unit) n)
          (h₁ n Y) (h₃ n Y) ?_ ?_
        · exact (bijective_map_of_targetIso Φ ((shiftFunctorAdd' _ n 1 _ rfl).app (T PUnit.unit).obj₁)
            (h₁ (n + 1) Y)).1
        · exact (bijective_map_of_targetIso Φ ((shiftFunctorAdd' _ n (-1) _ rfl).app (T PUnit.unit).obj₃)
            (h₃ (n + -1) Y)).2)
      (fun X X' hr h n Y => by
        obtain ⟨r⟩ := hr PUnit.unit
        have r' := r.map (shiftFunctor _ n)
        refine ⟨fun f g hfg => ?_, fun φ => ?_⟩
        · have e := (h n Y).1 (show Φ.map (f ≫ r'.i) = Φ.map (g ≫ r'.i) by
            rw [Φ.map_comp, Φ.map_comp, hfg])
          simpa using congrArg (· ≫ r'.r) e
        · obtain ⟨f, hf⟩ := (h n Y).2 (φ ≫ Φ.map r'.i)
          exact ⟨f ≫ r'.r, by rw [Φ.map_comp, hf, Category.assoc, ← Φ.map_comp, r'.retract,
            Φ.map_id, Category.comp_id]⟩)
      (fun W n Y => bijective_map_of_targetIso Φ
        (((cofreeDerived k A).commShiftIso n).app (W PUnit.unit))
        (bijective_map_cofree hP Y ((W PUnit.unit)⟦n⟧)))
      N hdim
  exact bijective_map_of_targetIso Φ ((shiftFunctorZero _ ℤ).app Z) (key (fun _ => Z) 0 Y)

section EssSurj

variable [U.PreservesZeroMorphisms] [HasZeroObject S] [HasShift S ℤ]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]
  (hshift : ∀ Y : DerivedCategory (Comod.{u, u, u} k A),
    Nonempty ((Φ.obj (Y⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ ≅ Φ.obj Y))

include hP hshift in
omit [Φ.Additive] in
/-- The map to the cofree object on the value extends to a triangle whose values are split. -/
theorem exists_step (X : S) :
    ∃ (η : X ⟶ Φ.obj ((cofreeDerived k A).obj (U.obj X))) (C : S)
      (q : Φ.obj ((cofreeDerived k A).obj (U.obj X)) ⟶ C) (w : η ≫ q = 0),
      Nonempty (ShortComplex.mk (U.map η) (U.map q)
        (by rw [← U.map_comp, w, U.map_zero])).Splitting := by
  obtain ⟨η, hη⟩ := (hP X (U.obj X)).2 (𝟙 _)
  obtain ⟨C, q, δ, hC⟩ := distinguished_cocone_triangle η
  have w : η ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hC
  let r : U.obj (Φ.obj ((cofreeDerived k A).obj (U.obj X))) ⟶ U.obj X :=
    α.hom.app ((cofreeDerived k A).obj (U.obj X)) ≫ (derivedAdjunction k A).counit.app (U.obj X)
  have hr : U.map η ≫ r = 𝟙 _ := hη
  have vzero : ∀ (Y : S) (W : DerivedCategory (ModuleCat.{u} k)),
      valueAtCofree Φ α (0 : Y ⟶ Φ.obj ((cofreeDerived k A).obj W)) = 0 := fun Y W => by
    rw [valueAtCofree, U.map_zero, zero_comp]
  -- the value of `q` is an epimorphism
  have hepi : ∀ {W} (u : U.obj C ⟶ W), U.map q ≫ u = 0 → u = 0 := by
    intro W u hu
    obtain ⟨f, hf⟩ := (hP C W).2 u
    have hqf : q ≫ f = 0 := (hP _ W).1 (by rw [valueAtCofree_comp, hf, hu, vzero])
    obtain ⟨g, hg⟩ : ∃ g : X⟦(1 : ℤ)⟧ ⟶ Φ.obj ((cofreeDerived k A).obj W), f = δ ≫ g :=
      Triangle.yoneda_exact₃ _ hC f hqf
    have w₃ : δ ≫ η⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hC
    let e := (hshift ((cofreeDerived k A).obj W)).some
    let e' : Φ.obj ((cofreeDerived k A).obj (W⟦(-1 : ℤ)⟧)) ≅
        Φ.obj (((cofreeDerived k A).obj W)⟦(-1 : ℤ)⟧) :=
      Φ.mapIso (((cofreeDerived k A).commShiftIso (-1 : ℤ)).app W)
    obtain ⟨g', hg'⟩ : ∃ g' : X ⟶ Φ.obj (((cofreeDerived k A).obj W)⟦(-1 : ℤ)⟧),
        g'⟦(1 : ℤ)⟧' = g ≫ e.inv := (shiftFunctor S (1 : ℤ)).map_surjective _
    -- every map out of `X` into the image of a cofree object factors through `η`
    obtain ⟨m, hm⟩ : ∃ m, η ≫ m = g' ≫ e'.inv := by
      refine ⟨Φ.map ((cofreeDerived k A).map (valueAtCofree Φ α (g' ≫ e'.inv))), (hP X _).1 ?_⟩
      rw [valueAtCofree_comp, valueAtCofree_map, Adjunction.homEquiv_counit,
        (derivedAdjunction k A).counit_naturality]
      change U.map η ≫ α.hom.app _ ≫ (derivedAdjunction k A).counit.app _ ≫ _ = _
      rw [← Category.assoc (α.hom.app _)]
      exact (reassoc_of% hr) _
    have hge : g = η⟦(1 : ℤ)⟧' ≫ m⟦(1 : ℤ)⟧' ≫ e'.hom⟦(1 : ℤ)⟧' ≫ e.hom := by
      rw [← Functor.map_comp_assoc, hm, ← Functor.map_comp_assoc, Category.assoc,
        e'.inv_hom_id, Category.comp_id, hg', Category.assoc, e.inv_hom_id, Category.comp_id]
    rw [← hf, hg, hge, reassoc_of% w₃, zero_comp]
    exact vzero C W
  -- and a weak cokernel of the value of `η`
  have hcok : ∀ {W} (u : U.obj (Φ.obj ((cofreeDerived k A).obj (U.obj X))) ⟶ W),
      U.map η ≫ u = 0 → ∃ s, U.map q ≫ s = u := by
    intro W u hu
    obtain ⟨f, hf⟩ := (hP _ W).2 u
    have hf0 : η ≫ f = 0 := (hP X W).1 (by rw [valueAtCofree_comp, hf, hu, vzero])
    obtain ⟨f', hf'⟩ : ∃ f' : C ⟶ Φ.obj ((cofreeDerived k A).obj W), f = q ≫ f' :=
      Triangle.yoneda_exact₂ _ hC f hf0
    exact ⟨valueAtCofree Φ α f', by rw [← valueAtCofree_comp, ← hf, hf']⟩
  obtain ⟨s, hs⟩ := hcok
    (𝟙 (U.obj (Φ.obj ((cofreeDerived k A).obj (U.obj X)))) - r ≫ U.map η) (by
    rw [Preadditive.comp_sub, Category.comp_id, reassoc_of% hr, sub_self])
  refine ⟨η, C, q, w, ⟨{ r := r, s := s, f_r := hr, s_g := ?_, id := ?_ }⟩⟩
  · change s ≫ U.map q = 𝟙 (U.obj C)
    have wU : U.map η ≫ U.map q = 0 := by rw [← U.map_comp, w, U.map_zero]
    refine sub_eq_zero.1 (hepi _ ?_)
    rw [Preadditive.comp_sub, reassoc_of% hs, Category.comp_id, Preadditive.sub_comp,
      Category.id_comp, Category.assoc, wU, comp_zero, sub_zero, sub_self]
  · change r ≫ U.map η + U.map q ≫ s = 𝟙 _
    rw [hs, add_sub_cancel]

variable (Φ α) in
/-- On images the homology of values is that of comodules. -/
def homologyValueIso (n : ℤ) :
    Φ ⋙ U ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} k) n ≅
      DerivedCategory.homologyFunctor (Comod.{u, u, u} k A) n ⋙ forget k A :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α _ ≪≫
    (forget k A).mapDerivedHomologyIso n

include hP hexact hdim hshift in
/-- If the values detect isomorphisms the functor is essentially surjective. -/
theorem essSurj_of_cofree
    (hcons : ∀ {X Y : S} (f : X ⟶ Y), IsIso (U.map f) → IsIso f) : Φ.EssSurj := by
  have hFF := bijective_map_of_cofree hP hexact N hdim
  choose η C q w hsp using exists_step hP hshift
  let F : ℤ → S ⥤ ModuleCat.{u} k := fun n => U ⋙ DerivedCategory.homologyFunctor _ n
  let H : ℤ → DerivedCategory (Comod.{u, u, u} k A) ⥤ Comod.{u, u, u} k A := fun n =>
    DerivedCategory.homologyFunctor _ n
  let θ := homologyValueIso Φ α
  have wF : ∀ n X, (F n).map (η X) ≫ (F n).map (q X) = 0 := fun n X => by
    rw [← Functor.map_comp, w, Functor.map_zero]
  have hex : ∀ n X, (ShortComplex.mk _ _ (wF n X)).ShortExact := fun n X =>
    ((hsp X).some.map (DerivedCategory.homologyFunctor (ModuleCat.{u} k) n)).shortExact
  -- maps between consecutive cofree objects
  choose p hp using fun X => (hFF _ _).2 (q X ≫ η (C X))
  have hpp : ∀ X, p X ≫ p (C X) = 0 := fun X => (hFF _ _).1 (by
    rw [Φ.map_comp, hp, hp, Φ.map_zero, Category.assoc, reassoc_of% (w (C X)), zero_comp,
      comp_zero])
  have hFp : ∀ n X, (F n).map (Φ.map (p X)) = (F n).map (q X) ≫ (F n).map (η (C X)) := fun n X => by
    rw [hp, Functor.map_comp]
  -- exactness of the comodules of these maps, read on values
  have hGexact : ∀ n X, (ShortComplex.mk ((H n).map (p X)) ((H n).map (p (C X)))
      (by rw [← Functor.map_comp, hpp, Functor.map_zero])).Exact := fun n X => by
    have hS : (ShortComplex.mk ((F n).map (Φ.map (p X))) ((F n).map (Φ.map (p (C X))))
        (by rw [← Functor.map_comp, ← Φ.map_comp, hpp, Φ.map_zero, Functor.map_zero])).Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      simp only [hFp, ModuleCat.comp_apply] at hy ⊢
      have hy' : (F n).map (q (C X)) y = 0 := by
        apply (ModuleCat.mono_iff_injective _).1 (hex n (C (C X))).mono_f
        rw [hy, map_zero]
      obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hex n (C X)).exact y hy'
      obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 (hex n X).epi_g x
      exact ⟨z, hx⟩
    rw [← ShortComplex.exact_map_iff_of_faithful _ (forget k A)]
    exact ShortComplex.exact_of_iso (ShortComplex.isoMk ((θ n).app _) ((θ n).app _) ((θ n).app _)
      ((θ n).hom.naturality (p X)).symm ((θ n).hom.naturality (p (C X))).symm) hS
  -- the comodules that an object defines
  let K : ℤ → S → Comod.{u, u, u} k A := fun n X => kernel ((H n).map (p X))
  have hstep : ∀ n X m, HasInjectiveDimensionLT (K n X) (m + 2) →
      HasInjectiveDimensionLT (K n (C X)) (m + 1) := fun n X m hm =>
    ((shortExact_kernelLift _ _ _ (hGexact n X)).hasInjectiveDimensionLT_X₃_iff m
      (injective_homology_cofreeDerived _ n)).2 hm
  -- their underlying spaces are the homology of the values
  have hμ : ∀ n X, ∃ μ : (F n).obj X ⟶ (forget k A).obj (K n X), IsIso μ ∧
      μ ≫ (forget k A).map (kernel.ι ((H n).map (p X))) = (F n).map (η X) ≫ (θ n).hom.app _ := by
    intro n X
    let S₁ := ShortComplex.mk ((F n).map (η X)) ((F n).map (Φ.map (p X))) (by
      rw [hFp, reassoc_of% (wF n X), zero_comp])
    have hS₁ : S₁.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      simp only [S₁, hFp, ModuleCat.comp_apply] at hy ⊢
      refine (ShortComplex.moduleCat_exact_iff _).1 (hex n X).exact y ?_
      apply (ModuleCat.mono_iff_injective _).1 (hex n (C X)).mono_f
      rw [hy, map_zero]
    have : Mono S₁.f := (hex n X).mono_f
    let T := (ShortComplex.mk (kernel.ι ((H n).map (p X))) _ (kernel.condition _)).map (forget k A)
    have hT : T.Exact :=
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)).map (forget k A)
    have : Mono T.f := inferInstanceAs (Mono ((forget k A).map (kernel.ι _)))
    have nat : (F n).map (Φ.map (p X)) ≫ (θ n).hom.app _ =
        (θ n).hom.app _ ≫ (forget k A).map ((H n).map (p X)) := (θ n).hom.naturality (p X)
    let φ : S₁ ⟶ T :=
      { τ₁ := hT.lift (S₁.f ≫ (θ n).hom.app _) (by
          change ((F n).map (η X) ≫ (θ n).hom.app _) ≫ (forget k A).map ((H n).map (p X)) = 0
          rw [Category.assoc, ← nat, reassoc_of% S₁.zero, zero_comp])
        τ₂ := (θ n).hom.app _
        τ₃ := (θ n).hom.app _
        comm₁₂ := hT.lift_f _ _
        comm₂₃ := nat.symm }
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso ((θ n).hom.app _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono ((θ n).hom.app _))
    exact ⟨φ.τ₁, isIso_τ₁ φ hS₁, φ.comm₁₂⟩
  suffices key : ∀ (m : ℕ) X, (∀ n, HasInjectiveDimensionLT (K n X) (m + 1)) →
      ∃ Y, Nonempty (Φ.obj Y ≅ X) from ⟨fun X => key N X fun n => hdim _⟩
  intro m
  induction m with
  | zero =>
    intro X hX
    let P₀ := DerivedCategory.Q.objPreimage ((cofreeDerived k A).obj (U.obj X))
    let e := DerivedCategory.Q.objObjPreimageIso ((cofreeDerived k A).obj (U.obj X))
    have : ∀ n, Injective (P₀.homology n) := fun n => Injective.of_iso
      (((H n).mapIso e).symm ≪≫ (DerivedCategory.homologyFunctorFactors _ n).app P₀)
      (injective_homology_cofreeDerived _ n)
    have := P₀.quasiIso_toInjectiveHomology
    let e₀ := e.symm ≪≫ asIso (DerivedCategory.Q.map P₀.toInjectiveHomology)
    let Z : GradedObject ℤ (Comod.{u, u, u} k A) := P₀.homologyObjects
    let M : GradedObject ℤ (Comod.{u, u, u} k A) := fun n => K n X
    let j := fun n => homologyZeroDifferentialIso (k := k) (A := A) Z n
    let ι' : M ⟶ Z := fun n => kernel.ι ((H n).map (p X)) ≫ (H n).map e₀.hom ≫ (j n).hom
    have hι : ∀ n, Mono (ι' n) := fun n =>
      inferInstanceAs (Mono (kernel.ι ((H n).map (p X)) ≫ (H n).map e₀.hom ≫ (j n).hom))
    have hM : ∀ n, Injective (M n) := fun n =>
      injective_iff_hasInjectiveDimensionLT_one.2 (hX n)
    let r : Z ⟶ M := fun n => Injective.factorThru (𝟙 (M n)) (ι' n)
    let R := e₀.hom ≫ DerivedCategory.Q.map
      (HomologicalComplex.zeroDifferentialMap (c := ComplexShape.up ℤ) r)
    refine ⟨_, ⟨(@asIso _ _ _ _ (η X ≫ Φ.map R) (hcons _ ?_)).symm⟩⟩
    rw [DerivedCategory.isIso_iff]
    intro n
    obtain ⟨μ, hμi, hμ'⟩ := hμ n X
    have hR : kernel.ι ((H n).map (p X)) ≫ (H n).map R =
        (homologyZeroDifferentialIso (k := k) (A := A) M n).inv := by
      rw [← cancel_mono (homologyZeroDifferentialIso (k := k) (A := A) M n).hom,
        Category.assoc, Iso.inv_hom_id]
      have nat := homologyZeroDifferentialIso_naturality (k := k) (A := A) r n
      simp only [R, (H n).map_comp, Category.assoc]
      refine ((congrArg (fun t => kernel.ι ((H n).map (p X)) ≫ (H n).map e₀.hom ≫ t) nat).trans ?_)
      exact ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm).trans
        (Injective.comp_factorThru (𝟙 (M n)) (ι' n))
    have nat : (F n).map (Φ.map R) ≫ (θ n).hom.app _ =
        (θ n).hom.app _ ≫ (forget k A).map ((H n).map R) := (θ n).hom.naturality R
    have h₂ : (F n).map (η X ≫ Φ.map R) ≫ (θ n).hom.app _ = μ ≫ (forget k A).map
        (homologyZeroDifferentialIso (k := k) (A := A) M n).inv := by
      rw [Functor.map_comp, Category.assoc, nat, ← reassoc_of% hμ', ← hR]
      exact congrArg (μ ≫ ·) ((forget k A).map_comp _ _).symm
    exact IsIso.of_isIso_fac_right h₂
  | succ m ih =>
    intro X hX
    obtain ⟨Y, ⟨e⟩⟩ := ih (C X) fun n => hstep n X m (hX n)
    obtain ⟨f, hf⟩ := (hFF _ _).2 (q X ≫ e.inv)
    obtain ⟨A', i, δ, hT⟩ := distinguished_cocone_triangle₁ f
    obtain ⟨g, hg⟩ := hexact _ hT X (η X) (by
      change η X ≫ Φ.map f = 0
      rw [hf, reassoc_of% (w X), zero_comp])
    change g ≫ Φ.map i = η X at hg
    refine ⟨A', ⟨(@asIso _ _ _ _ g (hcons _ ?_)).symm⟩⟩
    rw [DerivedCategory.isIso_iff]
    intro n
    have nat : ∀ {a b} (v : a ⟶ b), (F n).map (Φ.map v) ≫ (θ n).hom.app b =
        (θ n).hom.app a ≫ (forget k A).map ((H n).map v) := fun v => (θ n).hom.naturality v
    have hFf : (F n).map (Φ.map f) = (F n).map (q X) ≫ (F n).map e.inv := by
      rw [hf, Functor.map_comp]
    have hepi : ∀ l, Epi ((H l).map f) := fun l => (forget k A).epi_of_epi_map (by
      have := (hex l X).epi_g
      have : Epi ((F l).map (Φ.map f)) := by
        rw [hf, Functor.map_comp]
        exact epi_comp _ _
      have h : (forget k A).map ((H l).map f) =
          (θ l).inv.app _ ≫ (F l).map (Φ.map f) ≫ (θ l).hom.app _ := by
        rw [show (F l).map (Φ.map f) ≫ (θ l).hom.app _ = (θ l).hom.app _ ≫ (forget k A).map
          ((H l).map f) from (θ l).hom.naturality f]
        exact ((θ l).inv_hom_id_app_assoc _ _).symm
      rw [h]
      infer_instance)
    have hmono : Mono ((H n).map i) := by
      refine (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (n - 1) n
        (by omega)).2 ?_
      exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT (n - 1) n
        (by omega)).1 (hepi _)
    let S₁ := ShortComplex.mk ((F n).map (η X)) ((F n).map (Φ.map f)) (by
      rw [hFf, reassoc_of% (wF n X), zero_comp])
    have hS₁ : S₁.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      simp only [S₁, hFf, ModuleCat.comp_apply] at hy ⊢
      refine (ShortComplex.moduleCat_exact_iff _).1 (hex n X).exact y ?_
      apply (ModuleCat.mono_iff_injective ((F n).map e.inv)).1 inferInstance
      rw [hy, map_zero]
    have : Mono S₁.f := (hex n X).mono_f
    let T₂ := (ShortComplex.mk ((H n).map i) ((H n).map f) (by
      rw [← Functor.map_comp, show i ≫ f = 0 from comp_distTriang_mor_zero₁₂ _ hT,
        Functor.map_zero])).map (forget k A)
    have hT₂ : T₂.Exact :=
      (DerivedCategory.HomologySequence.exact₂ _ hT n).map (forget k A)
    have : Mono T₂.f := (forget k A).map_mono ((H n).map i)
    let φ : S₁ ⟶ T₂ :=
      { τ₁ := (F n).map g ≫ (θ n).hom.app A'
        τ₂ := (θ n).hom.app _
        τ₃ := (θ n).hom.app _
        comm₁₂ := by
          change ((F n).map g ≫ _) ≫ (forget k A).map ((H n).map i) = (F n).map (η X) ≫ _
          exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (nat i).symm).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
              (((F n).map_comp _ _).symm.trans (congrArg (F n).map hg)))))
        comm₂₃ := (nat f).symm }
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso ((θ n).hom.app _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono ((θ n).hom.app _))
    have hτ : IsIso φ.τ₁ := isIso_τ₁ φ hS₁
    have hθ : IsIso ((θ n).hom.app A') := inferInstance
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ ((F n).map g) _ hθ hτ

include hP hexact hdim hshift in
/-- The criterion: the functor is an equivalence. -/
theorem isEquivalence_of_cofree
    (hcons : ∀ {X Y : S} (f : X ⟶ Y), IsIso (U.map f) → IsIso f) : Φ.IsEquivalence where
  faithful := ⟨fun {Y Z} _ _ h => (bijective_map_of_cofree hP hexact N hdim Y Z).1 h⟩
  full := ⟨fun {Y Z} g => (bijective_map_of_cofree hP hexact N hdim Y Z).2 g⟩
  essSurj := essSurj_of_cofree hP hexact N hdim hshift hcons

end EssSurj

end Comod

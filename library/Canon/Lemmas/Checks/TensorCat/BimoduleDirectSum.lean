/-
Indecomposable bimodule categories and direct sums of bimodule categories.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.IdentityRetracts
import Canon.Lemmas.TensorCat.IndecomposableModule
import Canon.TensorCat.TC.Indecomposable
import Mathlib.CategoryTheory.Abelian.Subcategory

/-!
# Direct sums of bimodule categories

`TensorCat.FinBimodCat.IsIndecomposable` reads a decomposition of a bimodule category inside it, as
two classes of objects stable under both actions. It agrees with the decomposition into a direct
sum of two bimodule categories, that is, with the product category on which both sides act
componentwise. The summands are again finite: an idempotent endomorphism of the identity bimodule
functor cuts out a finite bimodule category, and this holds without semisimplicity.

## Main statements

* `Checks.BimoduleDirectSum.isFiniteAbelian_fixed`: the objects on which a natural endomorphism of
  the identity functor is the identity form a finite abelian category.
* `Checks.BimoduleDirectSum.isEquivalence_projectionHom`: two complementary idempotents of the
  identity decompose a bimodule category.
* `Checks.BimoduleDirectSum.isIndecomposable_iff`: a finite bimodule category is indecomposable
  exactly when it is not zero and is no direct sum of two nonzero ones.
-/

namespace Checks.BimoduleDirectSum

open CategoryTheory Limits TensorCat HigherFusion MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Fixed

variable {A : Type u} [Category.{v} A] (t : 𝟭 A ⟶ 𝟭 A)

/-- The objects on which a natural endomorphism of the identity functor is the identity. -/
def fixed : ObjectProperty A := fun x => t.app x = 𝟙 x

variable {t}

/-- A subobject of a fixed object is fixed. -/
theorem fixed_of_mono {a b : A} (i : a ⟶ b) [Mono i] (hb : fixed t b) : fixed t a := by
  have h := t.naturality i
  rw [hb] at h
  change t.app a = 𝟙 a
  rw [← cancel_mono i]
  exact h.symm.trans ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A quotient of a fixed object is fixed. -/
theorem fixed_of_epi {a b : A} (q : a ⟶ b) [Epi q] (ha : fixed t a) : fixed t b := by
  have h := t.naturality q
  rw [ha] at h
  change t.app b = 𝟙 b
  rw [← cancel_epi q]
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _).symm)

variable (t)

instance isClosedUnderLimitsOfShape_fixed (J : Type*) [Category J] :
    (fixed t).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    refine h.isLimit.hom_ext fun j => ?_
    have e := t.naturality (h.π.app j)
    exact e.symm.trans ((congrArg (h.π.app j ≫ ·) (h.prop_diag_obj j)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))

instance isClosedUnderColimitsOfShape_fixed (J : Type*) [Category J] :
    (fixed t).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    refine h.isColimit.hom_ext fun j => ?_
    have e := t.naturality (h.ι.app j)
    exact e.trans ((congrArg (· ≫ h.ι.app j) (h.prop_diag_obj j)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))

instance isClosedUnderKernels_fixed [HasZeroMorphisms A] : (fixed t).IsClosedUnderKernels where
  kernels_le := by
    rintro X ⟨f, c, hc, hf⟩
    have : Mono c.ι := mono_of_isLimit_fork hc
    exact fixed_of_mono c.ι hf.1

instance isClosedUnderCokernels_fixed [HasZeroMorphisms A] :
    (fixed t).IsClosedUnderCokernels where
  cokernels_le := by
    rintro X ⟨f, c, hc, hf⟩
    have : Epi c.π := epi_of_isColimit_cofork hc
    exact fixed_of_epi c.π hf.2

instance containsZero_fixed [HasZeroMorphisms A] [HasZeroObject A] : (fixed t).ContainsZero where
  exists_zero := by
    open ZeroObject in
    exact ⟨0, isZero_zero A, (isZero_zero A).eq_of_src _ _⟩

instance isClosedUnderFiniteProducts_fixed : (fixed t).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := inferInstance

section Abelian

variable [Abelian A]

/-- The inclusion of the fixed objects of an abelian category preserves finite limits. -/
theorem preservesFiniteLimits_ι_fixed : PreservesFiniteLimits (fixed t).ι :=
  ⟨fun _ => inferInstance⟩

/-- The inclusion of the fixed objects of an abelian category preserves finite colimits. -/
theorem preservesFiniteColimits_ι_fixed : PreservesFiniteColimits (fixed t).ι :=
  ⟨fun _ => inferInstance⟩

/-- A fixed object is simple exactly when it is simple in the subcategory of fixed objects. -/
theorem simple_fixed_iff (X : (fixed t).FullSubcategory) : Simple X ↔ Simple X.obj := by
  have := preservesFiniteLimits_ι_fixed t
  constructor
  · intro hX
    refine { mono_isIso_iff_nonzero := fun {W} f hf => ?_ }
    let W' : (fixed t).FullSubcategory := ⟨W, fixed_of_mono f X.property⟩
    let f' : W' ⟶ X := ObjectProperty.homMk f
    have : Mono f' := (fixed t).ι.mono_of_mono_map hf
    have h := Simple.mono_isIso_iff_nonzero f'
    rw [← isIso_iff_of_reflects_iso f' (fixed t).ι] at h
    exact h.trans ⟨fun h h0 => h (by ext; exact h0), fun h h0 => h (congrArg (·.hom) h0)⟩
  · intro hX
    refine { mono_isIso_iff_nonzero := fun {W} f hf => ?_ }
    have : Mono f.hom := (fixed t).ι.map_mono f
    rw [← isIso_iff_of_reflects_iso f (fixed t).ι]
    exact (Simple.mono_isIso_iff_nonzero f.hom).trans
      ⟨fun h hf0 => h (by rw [hf0]; rfl), fun h hf0 => h (by ext; exact hf0)⟩

end Abelian

variable (k : Type w) [Field k] [Preadditive A] [Linear k A]

/-- The fixed objects of a finite abelian category form a finite abelian category. -/
theorem isFiniteAbelian_fixed [IsFiniteAbelian k A] :
    IsFiniteAbelian k (fixed t).FullSubcategory := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  subst ha
  have := preservesFiniteLimits_ι_fixed t
  have := preservesFiniteColimits_ι_fixed t
  refine
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun X Y =>
        have := IsLocallyFinite.finite_hom (k := k) X.obj Y.obj
        Module.Finite.equiv (InducedCategory.homLinearEquiv (R := k) (X := X) (Y := Y)).symm
      hasFiniteLength := fun X => ?_
      enoughProjectives := ⟨fun X => ?_⟩
      finite_simples := ?_ }
  · suffices ∀ Y : A, HasFiniteLength Y → ∀ hY : fixed t Y,
        HasFiniteLength (⟨Y, hY⟩ : (fixed t).FullSubcategory) from
      this X.obj (IsLocallyFinite.hasFiniteLength (k := k) X.obj) X.property
    intro Y hlen
    induction hlen with
    | zero Z hZ =>
      exact fun hY => HasFiniteLength.zero _ (SemisimpleAbelian.isZero_fullSubcategory _ hZ)
    | @step B Y Z i π w hi hp hB hZ ih =>
      intro hY
      obtain ⟨hp⟩ := hp
      have : Epi π := epi_of_isColimit_cofork hp
      have hB' : fixed t B := fixed_of_mono i hY
      have hZ' : fixed t Z := fixed_of_epi π hY
      refine HasFiniteLength.step (X := ⟨B, hB'⟩) (Z := ⟨Z, hZ'⟩) (ObjectProperty.homMk i)
        (ObjectProperty.homMk π) (by ext; exact w) ?_ ?_ (ih hB') ((simple_fixed_iff t _).2 hZ)
      · exact (fixed t).ι.mono_of_mono_map hi
      · exact ⟨isColimitOfReflects (fixed t).ι
          ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm hp)⟩
  · have := IsFiniteAbelian.enoughProjectives (k := k) (C := A)
    let P := Projective.over X.obj
    let τ : P ⟶ P := t.app P
    let q : P ⟶ cokernel (τ - 𝟙 P) := cokernel.π _
    have hq : τ ≫ q = q := by
      have h := cokernel.condition (τ - 𝟙 P)
      rw [Preadditive.sub_comp] at h
      exact (sub_eq_zero.1 h).trans (Category.id_comp _)
    have hfix : fixed t (cokernel (τ - 𝟙 P)) := by
      have h := t.naturality q
      change t.app _ = 𝟙 _
      rw [← cancel_epi q]
      exact h.trans (hq.trans (Category.comp_id _).symm)
    have lift : ∀ {Y : A} (_ : fixed t Y) (f : P ⟶ Y), (τ - 𝟙 P) ≫ f = 0 := by
      intro Y hY f
      have h := t.naturality f
      rw [hY] at h
      rw [Preadditive.sub_comp, sub_eq_zero]
      exact h.symm.trans ((Category.comp_id _).trans (Category.id_comp _).symm)
    refine ⟨{ p := ⟨_, hfix⟩
              projective := ⟨fun {E Y} f e he => ?_⟩
              f := ObjectProperty.homMk (cokernel.desc _ (Projective.π X.obj) (lift X.property _))
              epi := ?_ }⟩
    · have : Epi e.hom := (fixed t).ι.map_epi e
      refine ⟨ObjectProperty.homMk (cokernel.desc _ (Projective.factorThru (q ≫ f.hom) e.hom)
        (lift E.property _)), ?_⟩
      apply ObjectProperty.hom_ext
      change cokernel.desc _ _ _ ≫ e.hom = f.hom
      rw [← cancel_epi q]
      exact (cokernel.π_desc_assoc _ _ _ _).trans (Projective.factorThru_comp _ _)
    · apply (fixed t).ι.epi_of_epi_map
      have h : q ≫ cokernel.desc _ (Projective.π X.obj) (lift X.property _) = Projective.π X.obj :=
        cokernel.π_desc _ _ _
      have := Projective.π_epi X.obj
      exact epi_of_epi_fac h
  · classical
    obtain ⟨n, S, hS, hall⟩ := IsFiniteAbelian.finite_simples (k := k) (C := A)
    obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty ({j : Fin n // fixed t (S j)} ≃ Fin m) :=
      ⟨_, ⟨Fintype.equivFin _⟩⟩
    refine ⟨m, fun i => ⟨S (e.symm i).1, (e.symm i).2⟩,
      fun i => (simple_fixed_iff t _).2 (hS _), fun X hX => ?_⟩
    obtain ⟨j, ⟨φ⟩⟩ := hall X.obj ((simple_fixed_iff t X).1 hX)
    have hj : fixed t (S j) := fixed_of_mono φ.inv X.property
    refine ⟨e ⟨j, hj⟩, ⟨(fixed t).isoMk (φ ≪≫ eqToIso ?_)⟩⟩
    change S j = S (e.symm (e ⟨j, hj⟩)).1
    rw [Equiv.symm_apply_apply]

end Fixed

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {N : FinBimodCat k C D}

section Summand

variable (p : (𝟙 N : N ⟶ N) ⟶ 𝟙 N)

/-- The fixed objects of an endomorphism of the identity of a bimodule category form a finite
abelian category. -/
theorem isFiniteAbelian_fixedObjects : IsFiniteAbelian k (fixedObjects p).FullSubcategory :=
  isFiniteAbelian_fixed p.1 k

/-- The inclusion of the fixed objects is right exact linear. -/
theorem isRightExactLinear_ι_fixedObjects : IsRightExactLinear k (fixedObjects p).ι := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := N.carrier)
  exact preservesFiniteColimits_ι_fixed (A := N.carrier) p.1

/-- The bimodule category of the fixed objects of an endomorphism of the identity. -/
abbrev summand : FinBimodCat k C D where
  carrier := (fixedObjects p).FullSubcategory
  isFiniteAbelian := isFiniteAbelian_fixedObjects p
  leftAction_bilinear :=
    ⟨fun c => isRightExactLinear_toFixedObjects p
        ((isRightExactLinear_ι_fixedObjects p).comp (N.leftAction_bilinear.1 c)),
      fun m => isRightExactLinear_toFixedObjects p (N.leftAction_bilinear.2 m.obj)⟩
  rightAction_bilinear :=
    ⟨fun d => isRightExactLinear_toFixedObjects p
        ((isRightExactLinear_ι_fixedObjects p).comp (N.rightAction_bilinear.1 d)),
      fun m => isRightExactLinear_toFixedObjects p (N.rightAction_bilinear.2 m.obj)⟩

end Summand

section Projection

variable {p : (𝟙 N : N ⟶ N) ⟶ 𝟙 N} (hp : p ≫ p = p)

include hp in
/-- An idempotent endomorphism of the identity of a bimodule category splits. -/
theorem exists_split (m : N.carrier) :
    ∃ (y : N.carrier) (i : y ⟶ m) (r : m ⟶ y), i ≫ r = 𝟙 y ∧ r ≫ i = idEndApp p m := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := N.carrier)
  exact IsIdempotentComplete.idempotents_split m (idEndApp p m) (congrArg (fun t => t.1.app m) hp)

/-- A splitting of the idempotent at an object gives a fixed object. -/
theorem fixedObjects_of_split {y m : N.carrier} (i : y ⟶ m) (r : m ⟶ y) (h₁ : i ≫ r = 𝟙 y)
    (h₂ : r ≫ i = idEndApp p m) : fixedObjects p y := by
  have : IsSplitMono i := IsSplitMono.mk' ⟨r, h₁⟩
  rw [fixedObjects, ← cancel_mono i, ← idEndApp_naturality, ← h₂, reassoc_of% h₁,
    Category.id_comp]

/-- The projection onto the fixed objects of an idempotent endomorphism of the identity. -/
noncomputable def projection :
    ModuleProjection (fixedObjects p) (fixedObjects_actionLeft p) :=
  have h₁ := fun m => (exists_split hp m).choose_spec.choose_spec.choose_spec.1
  have h₂ := fun m => (exists_split hp m).choose_spec.choose_spec.choose_spec.2
  { obj := fun m => (exists_split hp m).choose
    i := fun m => (exists_split hp m).choose_spec.choose
    r := fun m => (exists_split hp m).choose_spec.choose_spec.choose
    retract := h₁
    prop := fun m => fixedObjects_of_split _ _ (h₁ m) (h₂ m)
    factor_from := fun {x m} hx g => by
      rw [h₂ m, idEndApp_naturality, hx, Category.id_comp]
    factor_to := fun {x m} hx g => by
      rw [reassoc_of% (h₂ m), ← idEndApp_naturality, hx, Category.comp_id]
    action := fun c m => by rw [h₂, h₂, idEndApp_actionLeft] }

/-- The idempotent of the projection. -/
theorem projection_r_i (m : N.carrier) :
    (projection hp).r m ≫ (projection hp).i m = idEndApp p m :=
  (exists_split hp m).choose_spec.choose_spec.choose_spec.2

variable (e : ModuleProjection (fixedObjects p) (fixedObjects_actionLeft p))

attribute [local simp] ModuleProjection.retract ModuleProjection.retract_comp

/-- The functor of a projection onto the fixed objects commutes with the right action. -/
@[instance_reducible]
def projectionRightLinear
    (h : ∀ (m : N.carrier) (d : D.carrier),
      e.r (m ⊙ᵣ d) ≫ e.i (m ⊙ᵣ d) = (e.r m ≫ e.i m) ⊵ᵣ d) :
    e.functor.RightLinear D.carrier where
  μᵣ m d := ObjectProperty.homMk (e.i m ⊵ᵣ d ≫ e.r (m ⊙ᵣ d))
  δᵣ m d := ObjectProperty.homMk (e.i (m ⊙ᵣ d) ≫ e.r m ⊵ᵣ d)
  μᵣ_naturality_right m d d' f := ObjectProperty.hom_ext _ (by
    change e.obj m ⊴ᵣ f ≫ e.i m ⊵ᵣ d' ≫ e.r (m ⊙ᵣ d') =
      (e.i m ⊵ᵣ d ≫ e.r (m ⊙ᵣ d)) ≫ e.i _ ≫ m ⊴ᵣ f ≫ e.r _
    rw [MonoidalRightAction.action_exchange_assoc, Category.assoc,
      ← reassoc_of% (e.naturality (m ⊴ᵣ f))]
    simp)
  μᵣ_naturality_left {m n} f d := ObjectProperty.hom_ext _ (by
    change (e.i m ≫ f ≫ e.r n) ⊵ᵣ d ≫ e.i n ⊵ᵣ d ≫ e.r (n ⊙ᵣ d) =
      (e.i m ⊵ᵣ d ≫ e.r (m ⊙ᵣ d)) ≫ e.i _ ≫ f ⊵ᵣ d ≫ e.r _
    have h := e.factor_from (e.prop m) (e.i m ≫ f)
    simp only [Category.assoc] at h
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, Category.assoc, h,
      MonoidalRightAction.comp_actionHomLeft]
    simp only [Category.assoc]
    rw [← reassoc_of% (e.naturality (f ⊵ᵣ d))]
    simp)
  μᵣ_associativity m d d' := ObjectProperty.hom_ext _ (by
    change (e.i m ⊵ᵣ (d ⊗ d') ≫ e.r _) ≫ e.i _ ≫ (αᵣ m d d').hom ≫ e.r _ =
      (αᵣ (e.obj m) d d').hom ≫ (e.i m ⊵ᵣ d ≫ e.r _) ⊵ᵣ d' ≫ e.i _ ⊵ᵣ d' ≫ e.r _
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, Category.assoc, h m d,
      ← MonoidalRightAction.comp_actionHomLeft, ← reassoc_of% (e.naturality (αᵣ m d d').hom)]
    simp only [reassoc_of% (e.retract m)]
    simp)
  μᵣ_unitality m := ObjectProperty.hom_ext _ (by
    change (ρᵣ[D.carrier] (e.obj m)).hom =
      (e.i m ⊵ᵣ 𝟙_ D.carrier ≫ e.r _) ≫ e.i _ ≫ (ρᵣ[D.carrier] m).hom ≫ e.r m
    rw [Category.assoc, ← reassoc_of% (e.naturality (ρᵣ[D.carrier] m).hom)]
    simp)
  δᵣ_naturality_right m d d' f := ObjectProperty.hom_ext _ (by
    change (e.i _ ≫ m ⊴ᵣ f ≫ e.r _) ≫ e.i _ ≫ e.r m ⊵ᵣ d' =
      (e.i _ ≫ e.r m ⊵ᵣ d) ≫ e.obj m ⊴ᵣ f
    simp only [Category.assoc]
    rw [reassoc_of% (e.naturality (m ⊴ᵣ f)), ← MonoidalRightAction.action_exchange]
    simp)
  δᵣ_naturality_left {m n} f d := ObjectProperty.hom_ext _ (by
    change (e.i _ ≫ f ⊵ᵣ d ≫ e.r _) ≫ e.i _ ≫ e.r n ⊵ᵣ d =
      (e.i _ ≫ e.r m ⊵ᵣ d) ≫ (e.i m ≫ f ≫ e.r n) ⊵ᵣ d
    simp only [Category.assoc]
    rw [reassoc_of% (e.naturality (f ⊵ᵣ d)), ← MonoidalRightAction.comp_actionHomLeft,
      ← MonoidalRightAction.comp_actionHomLeft, e.factor_to (e.prop n) (f ≫ e.r n)]
    simp)
  δᵣ_associativity m d d' := ObjectProperty.hom_ext _ (by
    change (e.i _ ≫ e.r m ⊵ᵣ (d ⊗ d')) ≫ (αᵣ (e.obj m) d d').hom =
      (e.i _ ≫ (αᵣ m d d').hom ≫ e.r _) ≫ (e.i _ ≫ e.r _ ⊵ᵣ d') ≫
        (e.i _ ≫ e.r m ⊵ᵣ d) ⊵ᵣ d'
    simp only [Category.assoc]
    rw [← MonoidalRightAction.comp_actionHomLeft, reassoc_of% (h m d),
      ← MonoidalRightAction.comp_actionHomLeft, reassoc_of% (e.naturality (αᵣ m d d').hom)]
    simp)
  δᵣ_unitality_inv m := ObjectProperty.hom_ext _ (by
    change (ρᵣ[D.carrier] (e.obj m)).inv =
      (e.i m ≫ (ρᵣ[D.carrier] m).inv ≫ e.r _) ≫ e.i _ ≫ e.r m ⊵ᵣ 𝟙_ D.carrier
    simp only [Category.assoc]
    rw [reassoc_of% (e.naturality (ρᵣ[D.carrier] m).inv)]
    simp)
  μᵣ_comp_δᵣ m d := ObjectProperty.hom_ext _ (by
    change (e.i m ⊵ᵣ d ≫ e.r _) ≫ e.i _ ≫ e.r m ⊵ᵣ d = 𝟙 (e.obj m ⊙ᵣ d)
    rw [Category.assoc, reassoc_of% (h m d)]
    simp only [← MonoidalRightAction.comp_actionHomLeft]
    simp)
  δᵣ_comp_μᵣ m d := ObjectProperty.hom_ext _ (by
    change (e.i _ ≫ e.r m ⊵ᵣ d) ≫ e.i m ⊵ᵣ d ≫ e.r _ = 𝟙 (e.obj _)
    rw [Category.assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc, ← h]
    simp)

/-- The functor of a projection onto the fixed objects is left adjoint to the inclusion. -/
def projectionAdjunction : e.functor ⊣ (fixedObjects p).ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun m x =>
        { toFun := fun g => e.r m ≫ g.hom
          invFun := fun f => ObjectProperty.homMk (e.i m ≫ f)
          left_inv := fun g => ObjectProperty.hom_ext _ (e.retract_comp g.hom)
          right_inv := fun f => e.factor_to x.property f }
      homEquiv_naturality_left_symm := fun {m m' x} f g => ObjectProperty.hom_ext _ (by
        change e.i m ≫ f ≫ g = (e.i m ≫ f ≫ e.r m') ≫ e.i m' ≫ g
        have h := e.factor_to x.property g
        simp only [Category.assoc, h])
      homEquiv_naturality_right := fun f g => (Category.assoc _ _ _).symm }

/-- The functor of a projection onto the fixed objects is right exact linear. -/
theorem isRightExactLinear_projection : IsRightExactLinear k e.functor :=
  ⟨⟨fun {m n f g} => ObjectProperty.hom_ext _ (by
      change e.i m ≫ (f + g) ≫ e.r n = e.i m ≫ f ≫ e.r n + e.i m ≫ g ≫ e.r n
      rw [Preadditive.add_comp, Preadditive.comp_add])⟩,
    ⟨fun {m n} f a => ObjectProperty.hom_ext _ (by
      change e.i m ≫ (a • f) ≫ e.r n = a • (e.i m ≫ f ≫ e.r n)
      rw [Linear.smul_comp, Linear.comp_smul])⟩,
    have : PreservesColimitsOfSize.{0, 0} e.functor :=
      (projectionAdjunction e).leftAdjoint_preservesColimits
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} e.functor⟩

/-- The bimodule functor of the projection onto the fixed objects of an idempotent. -/
noncomputable def projectionHom (hp : p ≫ p = p) : N ⟶ summand p :=
  let e := projection hp
  have h : ∀ (m : N.carrier) (d : D.carrier),
      e.r (m ⊙ᵣ d) ≫ e.i (m ⊙ᵣ d) = (e.r m ≫ e.i m) ⊵ᵣ d := fun m d => by
    rw [projection_r_i, projection_r_i, idEndApp_actionRight]
  { toFunctor := e.functor
    leftLinear := e.leftLinear
    rightLinear := projectionRightLinear e h
    isRightExactLinear := isRightExactLinear_projection e
    middle := fun c m d => ObjectProperty.hom_ext _ (by
      change (e.i _ ≫ (BimoduleCategory.middleAssocIso c m d).hom ≫ e.r _) ≫
          (e.i _ ≫ c ⊴ₗ e.r (m ⊙ᵣ d)) ≫ c ⊴ₗ (e.i _ ≫ e.r m ⊵ᵣ d) =
        (e.i _ ≫ e.r (c ⊙ₗ m) ⊵ᵣ d) ≫ (e.i _ ≫ c ⊴ₗ e.r m) ⊵ᵣ d ≫
          (BimoduleCategory.middleAssocIso c (e.obj m) d).hom
      have nat : (c ⊴ₗ e.r m) ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c (e.obj m) d).hom =
          (BimoduleCategory.middleAssocIso c m d).hom ≫ c ⊴ₗ (e.r m ⊵ᵣ d) := by
        simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (e.r m) (𝟙 d)
      have h₁ : e.r (m ⊙ᵣ d) ≫ e.i (m ⊙ᵣ d) ≫ e.r m ⊵ᵣ d = e.r m ⊵ᵣ d := by
        rw [reassoc_of% (h m d), ← MonoidalRightAction.comp_actionHomLeft, Category.assoc,
          e.retract, Category.comp_id]
      have h₂ : e.r (c ⊙ₗ m) ≫ e.i (c ⊙ₗ m) ≫ c ⊴ₗ e.r m = c ⊴ₗ e.r m := by
        rw [reassoc_of% (e.action c m), ← MonoidalLeftAction.actionHomRight_comp, Category.assoc,
          e.retract, Category.comp_id]
      simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, h₁]
      rw [reassoc_of% (e.action c (m ⊙ᵣ d)), ← MonoidalLeftAction.actionHomRight_comp,
        Category.assoc, h₁, ← nat, ← MonoidalRightAction.comp_actionHomLeft_assoc, h₂]) }

end Projection

section Equivalence

variable {p q : (𝟙 N : N ⟶ N) ⟶ 𝟙 N}

/-- Two complementary idempotents of the identity of a bimodule category decompose it into the
direct sum of their fixed objects. -/
theorem isEquivalence_projectionHom (hp : p ≫ p = p) (hq : q ≫ q = q)
    (hpq : ∀ m : N.carrier, idEndApp p m + idEndApp q m = 𝟙 m) :
    ((projectionHom hp).toFunctor.prod' (projectionHom hq).toFunctor).IsEquivalence := by
  have : HasBinaryBiproducts N.carrier := by
    have := IsLocallyFinite.hasFiniteBiproducts k N.carrier
    exact hasBinaryBiproducts_of_finite_biproducts _
  let e₁ := projection hp
  let e₂ := projection hq
  have t₁ : ∀ m, e₁.r m ≫ e₁.i m = idEndApp p m := projection_r_i hp
  have t₂ : ∀ m, e₂.r m ≫ e₂.i m = idEndApp q m := projection_r_i hq
  have tot : ∀ m, e₁.r m ≫ e₁.i m + e₂.r m ≫ e₂.i m = 𝟙 m := fun m => by
    rw [t₁, t₂, hpq]
  have z₁ : ∀ m, e₁.i m ≫ e₂.r m = 0 := fun m => by
    have h := congrArg (fun t => e₁.i m ≫ t ≫ e₂.r m) (tot m)
    simpa [Preadditive.add_comp, Preadditive.comp_add, e₁.retract, e₂.retract, e₁.retract_comp]
      using h
  have z₂ : ∀ m, e₂.i m ≫ e₁.r m = 0 := fun m => by
    have h := congrArg (fun t => e₂.i m ≫ t ≫ e₁.r m) (tot m)
    simpa [Preadditive.add_comp, Preadditive.comp_add, e₁.retract, e₂.retract, e₂.retract_comp]
      using h
  have o : ∀ {x : N.carrier}, fixedObjects q x → idEndApp p x = 0 := fun {x} hx => by
    have h := hpq x
    rwa [hx, add_eq_right] at h
  have o' : ∀ {x : N.carrier}, fixedObjects p x → idEndApp q x = 0 := fun {x} hx => by
    have h := hpq x
    rwa [hx, add_eq_left] at h
  let F := (projectionHom hp).toFunctor.prod' (projectionHom hq).toFunctor
  have : F.Faithful := ⟨fun {m n} f g hfg => by
    have a : e₁.i m ≫ f ≫ e₁.r n = e₁.i m ≫ g ≫ e₁.r n :=
      congrArg (fun φ : F.obj m ⟶ F.obj n => φ.1.hom) hfg
    have b : e₂.i m ≫ f ≫ e₂.r n = e₂.i m ≫ g ≫ e₂.r n :=
      congrArg (fun φ : F.obj m ⟶ F.obj n => φ.2.hom) hfg
    have key : ∀ t : m ⟶ n, t = e₁.r m ≫ (e₁.i m ≫ t ≫ e₁.r n) ≫ e₁.i n +
        e₂.r m ≫ (e₂.i m ≫ t ≫ e₂.r n) ≫ e₂.i n := fun t => by
      simp only [Category.assoc, e₁.naturality t, e₂.naturality t, e₁.retract_comp,
        e₂.retract_comp]
      rw [← Category.assoc (e₁.r m), ← Category.assoc (e₂.r m), ← Preadditive.add_comp, tot,
        Category.id_comp]
    rw [key f, key g, a, b]⟩
  have : F.Full := ⟨fun {m n} φ =>
    let s : e₁.obj m ⟶ e₁.obj n := φ.1.hom
    let t : e₂.obj m ⟶ e₂.obj n := φ.2.hom
    ⟨e₁.r m ≫ s ≫ e₁.i n + e₂.r m ≫ t ≫ e₂.i n, by
      refine Prod.hom_ext (ObjectProperty.hom_ext _ ?_) (ObjectProperty.hom_ext _ ?_)
      · change e₁.i m ≫ (e₁.r m ≫ s ≫ e₁.i n + e₂.r m ≫ t ≫ e₂.i n) ≫ e₁.r n = s
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
          reassoc_of% (z₁ m), zero_comp, add_zero, e₁.retract_comp, e₁.retract]
        exact Category.comp_id _
      · change e₂.i m ≫ (e₁.r m ≫ s ≫ e₁.i n + e₂.r m ≫ t ≫ e₂.i n) ≫ e₂.r n = t
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
          reassoc_of% (z₂ m), zero_comp, zero_add, e₂.retract_comp, e₂.retract]
        exact Category.comp_id _⟩⟩
  have : F.EssSurj := ⟨fun x => ⟨x.1.obj ⊞ x.2.obj, ⟨Iso.prod
    (ObjectProperty.isoMk _ (show e₁.obj (x.1.obj ⊞ x.2.obj) ≅ x.1.obj from
      { hom := e₁.i _ ≫ biprod.fst
        inv := biprod.inl ≫ e₁.r _
        hom_inv_id := by
          have t := congrArg (fun t => e₁.i _ ≫ t ≫ e₁.r _)
            (biprod.total (X := x.1.obj) (Y := x.2.obj))
          have h : e₁.i (x.1.obj ⊞ x.2.obj) ≫ biprod.snd = 0 := by
            rw [← e₁.factor_from (e₁.prop _) (e₁.i (x.1.obj ⊞ x.2.obj) ≫ biprod.snd), t₁,
              o x.2.property, comp_zero]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            Category.id_comp, reassoc_of% h, zero_comp, add_zero] at t
          rw [Category.assoc, t]
          exact e₁.retract _
        inv_hom_id := by
          have u : biprod.inl ≫ e₁.r (x.1.obj ⊞ x.2.obj) ≫ e₁.i (x.1.obj ⊞ x.2.obj) = biprod.inl :=
            e₁.factor_from x.1.property biprod.inl
          rw [Category.assoc, reassoc_of% u, biprod.inl_fst] }))
    (ObjectProperty.isoMk _ (show e₂.obj (x.1.obj ⊞ x.2.obj) ≅ x.2.obj from
      { hom := e₂.i _ ≫ biprod.snd
        inv := biprod.inr ≫ e₂.r _
        hom_inv_id := by
          have t := congrArg (fun t => e₂.i _ ≫ t ≫ e₂.r _)
            (biprod.total (X := x.1.obj) (Y := x.2.obj))
          have h : e₂.i (x.1.obj ⊞ x.2.obj) ≫ biprod.fst = 0 := by
            rw [← e₂.factor_from (e₂.prop _) (e₂.i (x.1.obj ⊞ x.2.obj) ≫ biprod.fst), t₂,
              o' x.1.property, comp_zero]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            Category.id_comp, reassoc_of% h, zero_comp, zero_add] at t
          rw [Category.assoc, t]
          exact e₂.retract _
        inv_hom_id := by
          have u : biprod.inr ≫ e₂.r (x.1.obj ⊞ x.2.obj) ≫ e₂.i (x.1.obj ⊞ x.2.obj) = biprod.inr :=
            e₂.factor_from x.2.property biprod.inr
          rw [Category.assoc, reassoc_of% u, biprod.inr_snd] }))⟩⟩⟩
  exact { }

end Equivalence

section Classes

variable {P Q : ObjectProperty N.carrier}

/-- With no nonzero morphisms between two classes of objects, the idempotents of splittings of two
objects over these classes are natural. -/
theorem splitting_naturality (z₁ : ∀ p q : N.carrier, P p → Q q → ∀ f : p ⟶ q, f = 0)
    (z₂ : ∀ p q : N.carrier, P p → Q q → ∀ f : q ⟶ p, f = 0) {m n a b a' b' : N.carrier}
    (ha : P a) (hb : Q b) (ha' : P a') (hb' : Q b') {i : a ⟶ m} {r : m ⟶ a} {j : b ⟶ m}
    {s : m ⟶ b} {i' : a' ⟶ n} {r' : n ⟶ a'} {j' : b' ⟶ n} {s' : n ⟶ b'}
    (h : r ≫ i + s ≫ j = 𝟙 m) (h' : r' ≫ i' + s' ≫ j' = 𝟙 n) (f : m ⟶ n) :
    f ≫ r' ≫ i' = (r ≫ i) ≫ f := by
  have e₁ : (r ≫ i) ≫ f = r ≫ i ≫ f ≫ r' ≫ i' := by
    conv_lhs => rw [← Category.comp_id f, ← h']
    have := z₁ _ _ ha hb' (i ≫ f ≫ s')
    simp only [Category.assoc, Preadditive.comp_add]
    rw [reassoc_of% this, zero_comp, comp_zero, add_zero]
  have e₂ : f ≫ r' ≫ i' = r ≫ i ≫ f ≫ r' ≫ i' := by
    conv_lhs => rw [← Category.id_comp f, ← h]
    have := z₂ _ _ ha' hb (j ≫ f ≫ r')
    simp only [Category.assoc, Preadditive.add_comp]
    rw [reassoc_of% this, zero_comp, comp_zero, add_zero]
  exact e₂.trans e₁.symm

/-- A right exact linear functor preserves splittings. -/
theorem map_splitting {T : N.carrier ⥤ N.carrier} (hT : IsRightExactLinear k T) {m a b : N.carrier}
    {i : a ⟶ m} {r : m ⟶ a} {j : b ⟶ m} {s : m ⟶ b} (h : r ≫ i + s ≫ j = 𝟙 m) :
    T.map r ≫ T.map i + T.map s ≫ T.map j = 𝟙 (T.obj m) := by
  have := hT.1
  rw [← T.map_comp, ← T.map_comp, ← T.map_add, h, T.map_id]

/-- A splitting of every object over two stable classes without nonzero morphisms between them is
given by an idempotent endomorphism of the identity, which is the identity on the first class. -/
theorem exists_idempotent (hPl : ∀ (c : C.carrier) (m : N.carrier), P m → P (c ⊙ₗ m))
    (hPr : ∀ (m : N.carrier) (d : D.carrier), P m → P (m ⊙ᵣ d))
    (hQl : ∀ (c : C.carrier) (m : N.carrier), Q m → Q (c ⊙ₗ m))
    (hQr : ∀ (m : N.carrier) (d : D.carrier), Q m → Q (m ⊙ᵣ d))
    (z₁ : ∀ p q : N.carrier, P p → Q q → ∀ f : p ⟶ q, f = 0)
    (z₂ : ∀ p q : N.carrier, P p → Q q → ∀ f : q ⟶ p, f = 0)
    {a b : N.carrier → N.carrier} (ha : ∀ m, P (a m)) (hb : ∀ m, Q (b m)) {i : ∀ m, a m ⟶ m}
    {r : ∀ m, m ⟶ a m} {j : ∀ m, b m ⟶ m} {s : ∀ m, m ⟶ b m} (hir : ∀ m, i m ≫ r m = 𝟙 (a m))
    (h : ∀ m, r m ≫ i m + s m ≫ j m = 𝟙 m) :
    ∃ p : (𝟙 N : N ⟶ N) ⟶ 𝟙 N, p ≫ p = p ∧ (∀ m, idEndApp p m = r m ≫ i m) ∧
      ∀ m, P m → idEndApp p m = 𝟙 m := by
  have nat : ∀ {m n : N.carrier} (f : m ⟶ n), f ≫ r n ≫ i n = (r m ≫ i m) ≫ f := fun f =>
    splitting_naturality z₁ z₂ (ha _) (hb _) (ha _) (hb _) (h _) (h _) f
  have left : ∀ (c : C.carrier) (m : N.carrier),
      r (c ⊙ₗ m) ≫ i (c ⊙ₗ m) = c ⊴ₗ (r m ≫ i m) := fun c m => by
    have := splitting_naturality z₁ z₂ (hPl c _ (ha m)) (hQl c _ (hb m)) (ha (c ⊙ₗ m))
      (hb (c ⊙ₗ m)) (i := c ⊴ₗ i m) (r := c ⊴ₗ r m) (j := c ⊴ₗ j m) (s := c ⊴ₗ s m)
      (map_splitting (N.leftAction_bilinear.1 c) (h m)) (h _) (𝟙 _)
    simpa using this
  have right : ∀ (m : N.carrier) (d : D.carrier),
      r (m ⊙ᵣ d) ≫ i (m ⊙ᵣ d) = (r m ≫ i m) ⊵ᵣ d := fun m d => by
    have := splitting_naturality z₁ z₂ (hPr _ d (ha m)) (hQr _ d (hb m)) (ha (m ⊙ᵣ d))
      (hb (m ⊙ᵣ d)) (i := i m ⊵ᵣ d) (r := r m ⊵ᵣ d) (j := j m ⊵ᵣ d) (s := s m ⊵ᵣ d)
      (map_splitting (N.rightAction_bilinear.1 d) (h m)) (h _) (𝟙 _)
    simpa using this
  refine ⟨⟨{ app := fun m => r m ≫ i m, naturality := fun _ _ f => nat f }, fun c m => ?_,
    fun m d => ?_⟩, ?_, fun m => rfl, fun m hm => ?_⟩
  · exact (Category.id_comp _).trans ((left c m).symm.trans (Category.comp_id _).symm)
  · exact (Category.id_comp _).trans ((right m d).symm.trans (Category.comp_id _).symm)
  · refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => ?_))
    change (r m ≫ i m) ≫ r m ≫ i m = r m ≫ i m
    rw [Category.assoc, reassoc_of% (hir m)]
  · change r m ≫ i m = 𝟙 m
    rw [← h m, z₁ _ _ hm (hb m) (s m), zero_comp, add_zero]

end Classes

/-- A right exact linear functor preserves zero objects. -/
theorem isZero_obj {A B : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [Category.{v} B]
    [Preadditive B] [Linear k B] {T : A ⥤ B} (hT : IsRightExactLinear k T) {m : A}
    (hm : IsZero m) : IsZero (T.obj m) := by
  have := hT.1
  exact T.map_isZero hm

/-- A finite bimodule category is indecomposable exactly when it is not zero and is not equivalent
to a direct sum of two nonzero finite bimodule categories: whenever two bimodule functors to `M₁`
and `M₂` make it equivalent to the product category `M₁ × M₂`, one of `M₁` and `M₂` is zero. -/
theorem isIndecomposable_iff (M : FinBimodCat k C D) :
    M.IsIndecomposable ↔ (∃ m : M.carrier, ¬ IsZero m) ∧
      ∀ (M₁ M₂ : FinBimodCat k C D) (F₁ : M ⟶ M₁) (F₂ : M ⟶ M₂),
        (F₁.toFunctor.prod' F₂.toFunctor).IsEquivalence →
          (∀ m : M₁.carrier, IsZero m) ∨ ∀ m : M₂.carrier, IsZero m := by
  constructor
  · refine fun h => ⟨h.1, fun M₁ M₂ F₁ F₂ hF => ?_⟩
    let F := F₁.toFunctor.prod' F₂.toFunctor
    obtain ⟨z, hz⟩ : ∃ z : M.carrier, IsZero z := by
      have := IsLocallyFinite.hasFiniteBiproducts k M.carrier
      have := hasZeroObject_of_hasFiniteBiproducts M.carrier
      exact ⟨_, (HasZeroObject.zero (C := M.carrier)).choose_spec⟩
    have hFz := isZero_fst_snd_of_isEquivalence F hz
    have left : ∀ {M' : FinBimodCat k C D} (G : M ⟶ M') (c : C.carrier) (m : M.carrier),
        IsZero (G.toFunctor.obj m) → IsZero (G.toFunctor.obj (c ⊙ₗ m)) := fun {M'} G c m hm =>
      (isZero_obj (M'.leftAction_bilinear.1 c) hm).of_iso
        (Functor.LeftLinear.μₗIso G.toFunctor c m).symm
    have right : ∀ {M' : FinBimodCat k C D} (G : M ⟶ M') (m : M.carrier) (d : D.carrier),
        IsZero (G.toFunctor.obj m) → IsZero (G.toFunctor.obj (m ⊙ᵣ d)) := fun {M'} G m d hm =>
      (isZero_obj (M'.rightAction_bilinear.1 d) hm).of_iso
        (Functor.RightLinear.μᵣIso G.toFunctor m d).symm
    rcases h.2 (fun m => IsZero (F₂.toFunctor.obj m)) (fun m => IsZero (F₁.toFunctor.obj m))
      (left F₂) (right F₂) (left F₁) (right F₁) (fun m => exists_splitting F hFz m)
      (fun p q hp hq f => F.map_injective (Prod.hom_ext (hq.eq_of_tgt _ _) (hp.eq_of_src _ _)))
      (fun p q hp hq f => F.map_injective (Prod.hom_ext (hq.eq_of_src _ _) (hp.eq_of_tgt _ _)))
      with hP | hQ
    · left
      intro x
      have e := F.objObjPreimageIso ((x, (F.obj z).2) : M₁.carrier × M₂.carrier)
      exact (isZero_fst_snd_of_isEquivalence F (hP _
        (hFz.2.of_iso ((CategoryTheory.Prod.snd _ _).mapIso e)))).1.of_iso
          ((CategoryTheory.Prod.fst _ _).mapIso e).symm
    · right
      intro x
      have e := F.objObjPreimageIso (((F.obj z).1, x) : M₁.carrier × M₂.carrier)
      exact (isZero_fst_snd_of_isEquivalence F (hQ _
        (hFz.1.of_iso ((CategoryTheory.Prod.fst _ _).mapIso e)))).2.of_iso
          ((CategoryTheory.Prod.snd _ _).mapIso e).symm
  · refine fun h => ⟨h.1, fun P Q hPl hPr hQl hQr hdec z₁ z₂ => ?_⟩
    choose a b t ha hb ht hiso using hdec
    let ψ := fun m => (hiso m).some
    let i := fun m => (t m).inl ≫ (ψ m).inv
    let r := fun m => (ψ m).hom ≫ (t m).fst
    let j := fun m => (t m).inr ≫ (ψ m).inv
    let s := fun m => (ψ m).hom ≫ (t m).snd
    have tot : ∀ m, r m ≫ i m + s m ≫ j m = 𝟙 m := by
      intro m
      have h := congrArg (fun x => (ψ m).hom ≫ x ≫ (ψ m).inv) (IsBilimit.binary_total (ht m).some)
      simpa [i, r, j, s, Preadditive.comp_add, Preadditive.add_comp] using h
    obtain ⟨p, hp, hpa, hP⟩ := exists_idempotent hPl hPr hQl hQr z₁ z₂ ha hb
      (i := i) (r := r) (j := j) (s := s) (fun m => by simp [i, r]) tot
    obtain ⟨q, hq, hqa, hQ⟩ := exists_idempotent hQl hQr hPl hPr (fun x y hx hy => z₂ y x hy hx)
      (fun x y hx hy => z₁ y x hy hx) hb ha (i := j) (r := s) (j := i) (s := r)
      (fun m => by simp [j, s]) (fun m => by rw [add_comm, tot m])
    have conv : ∀ {u : (𝟙 M : M ⟶ M) ⟶ 𝟙 M} {R : ObjectProperty M.carrier}
        (_ : ∀ m, R m → idEndApp u m = 𝟙 m) (_ : ∀ m : (summand u).carrier, IsZero m)
        (m : M.carrier),
        R m → IsZero m := fun hR hu m hm =>
      (IsZero.iff_id_eq_zero m).2
        (congrArg InducedCategory.Hom.hom ((hu ⟨m, hR m hm⟩).eq_of_src (𝟙 _)
          (ObjectProperty.homMk 0)))
    exact (h.2 _ _ _ _ (isEquivalence_projectionHom hp hq fun m => by rw [hpa, hqa, tot])).imp
      (conv hP) (conv hQ)

end Checks.BimoduleDirectSum

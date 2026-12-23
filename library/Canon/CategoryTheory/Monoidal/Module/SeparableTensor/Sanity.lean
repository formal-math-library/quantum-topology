import Canon.CategoryTheory.Monoidal.Module.SeparableTensor
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.Sanity
import Canon.Lemmas.CategoryTheory.Monoidal.InternalEndConstructions
import Canon.Lemmas.FieldTheory.RatFuncImperfect
import Canon.Lemmas.InternalEnd.Basic
import Canon.Lemmas.DrinfeldCenter.RegularSeparable
import Canon.Lemmas.TensorCat.Dual.CanonicalSection
import Canon.Lemmas.TensorCat.Dual.CenterCoendSection
import Canon.Lemmas.TensorCat.Dual.EnvelopingCanonical
import Canon.Lemmas.TensorCat.TCSep.CenterAverage
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.SemisimpleCategory
import Canon.Models.RepZModTwoRat
import Canon.TensorCat.Separable.Sanity
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Tests for separable tensor categories

* A separable tensor category is a finite semisimple tensor category over a perfect field;
  separability of the canonical algebra does not depend on the canonical algebra chosen.
* A finite semisimple tensor category that is separable in the sense of
  `TensorCat.IsSeparable`, that is, whose Drinfeld centre is semisimple over a perfect field,
  has a separable canonical algebra: it is a separable tensor category.
* Conversely, if for some enveloping category, action and canonical algebra that algebra is
  separable, then the Drinfeld centre is semisimple. So the two notions agree and the choices
  in the definition are harmless.
* Examples: the vector spaces graded by a finite group whose order is not zero in the perfect
  field, with any associator, in particular those graded by the group of order two over the
  rationals and over the field with three elements; the zero category, whose unit
  object is neither simple nor non-zero.
* Non-examples: the representations of the group of order two in characteristic two, which are
  not semisimple; the finite-dimensional vector spaces over a field that is not perfect; the
  vector spaces graded by the group of order two over the field with two elements, which are
  finite semisimple and have a canonical algebra that is not separable.
-/

universe w v u v₁ u₁ v₂ u₂

namespace CategoryTheory

open MonoidalCategory Limits ZeroObject
open _root_.CategoryTheory.MonObj

namespace SeparableTensorSanity

/-- Separability passes along an isomorphism of algebras. -/
theorem isSeparable_of_iso {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {A B : Mon D}
    (i : A ≅ B) (h : MonObj.IsSeparable A.X) : MonObj.IsSeparable B.X := by
  obtain ⟨s, h₁, h₂, h₃⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : B.X ⟶ A.X, f = i.inv.hom := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : A.X ⟶ B.X, g = i.hom.hom := ⟨_, rfl⟩
  have hfg : f ≫ g = 𝟙 B.X := by rw [hf, hg]; exact congrArg Mon.Hom.hom i.inv_hom_id
  have mg : μ[A.X] ≫ g = (g ⊗ₘ g) ≫ μ[B.X] := by rw [hg]; exact IsMonHom.mul_hom _
  have mf : μ[B.X] ≫ f = (f ⊗ₘ f) ≫ μ[A.X] := by rw [hf]; exact IsMonHom.mul_hom _
  refine ⟨f ≫ s ≫ (g ⊗ₘ g), ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← mg, reassoc_of% h₁, hfg]
  · have e : B.X ◁ (f ≫ s ≫ (g ⊗ₘ g)) ≫ (α_ B.X B.X B.X).inv ≫ μ[B.X] ▷ B.X =
        (f ⊗ₘ f) ≫ (A.X ◁ s ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫ (g ⊗ₘ g) := by
      have h : (μ[A.X] ▷ A.X) ≫ (g ⊗ₘ g) = ((g ⊗ₘ g) ⊗ₘ g) ≫ μ[B.X] ▷ B.X := by
        simp only [← tensorHom_id, tensorHom_comp_tensorHom, mg, Category.id_comp, Category.comp_id]
      simp only [Category.assoc, h, ← associator_inv_naturality_assoc]
      simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, hfg]
    rw [e, h₂, Category.assoc, ← reassoc_of% mf]
  · have e : (f ≫ s ≫ (g ⊗ₘ g)) ▷ B.X ≫ (α_ B.X B.X B.X).hom ≫ B.X ◁ μ[B.X] =
        (f ⊗ₘ f) ≫ (s ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫ (g ⊗ₘ g) := by
      have h : (A.X ◁ μ[A.X]) ≫ (g ⊗ₘ g) = (g ⊗ₘ (g ⊗ₘ g)) ≫ B.X ◁ μ[B.X] := by
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, mg, Category.id_comp, Category.comp_id]
      simp only [Category.assoc, h, ← associator_naturality_assoc]
      simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, hfg]
    rw [e, h₃, Category.assoc, ← reassoc_of% mf]

section General

variable {k : Type w} [Field k] {T : Type u} [Category.{v} T] [Abelian T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]

/-- A separable tensor category is a finite semisimple tensor category over a perfect field. -/
theorem isSemisimpleCategory_of_isSeparableTensorCategory (h : IsSeparableTensorCategory k T) :
    PerfectField k ∧ IsFiniteTensorCategory k T ∧ IsSemisimpleCategory T :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Separability of the canonical algebra does not depend on the canonical algebra chosen. -/
theorem isSeparable_iff_of_isCanonicalAlgebra {P : Type u} [Category.{v} P] [Abelian P]
    [Linear k P] [MonoidalCategory P] [MonoidalPreadditive P] [MonoidalLinear k P]
    {E : EnvelopingCategory k T P} [MonoidalLeftAction P T] {A B : Mon P}
    (hA : E.IsCanonicalAlgebra A) (hB : E.IsCanonicalAlgebra B) :
    MonObj.IsSeparable A.X ↔ MonObj.IsSeparable B.X := by
  obtain ⟨-, H, rfl⟩ := hA
  obtain ⟨-, H', rfl⟩ := hB
  obtain ⟨i, -⟩ := H.exists_mon_iso H'
  exact ⟨isSeparable_of_iso i, isSeparable_of_iso i.symm⟩

end General

section Link

variable {k : Type w} [Field k] {T : Type (w + 1)} [Category.{w} T] [Abelian T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]

/-- A finite semisimple tensor category that is separable in the sense of
`TensorCat.IsSeparable` is a separable tensor category: its canonical algebra is separable. -/
theorem isSeparableTensorCategory_of_isSeparable [IsFiniteTensorCategory k T]
    (hT : IsSemisimpleCategory T) (h : TensorCat.IsSeparable k T) :
    IsSeparableTensorCategory k T := by
  have : PerfectField k := h.1
  obtain ⟨hfin, hrig⟩ := (IsFiniteTensorCategory.iff_isFiniteAbelian_and_rigid k T).mp ‹_›
  obtain ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, i₇, V, A, hA, hsep, -⟩ :=
    TensorCat.FinTensorCat.exists_isCanonicalAlgebra
      ({ carrier := T, isFiniteAbelian := hfin, rigid := hrig
         tensor_bilinear := TensorCat.isRightExactBilinear_curriedTensor_of_rigid k T hrig } :
        TensorCat.FinTensorCat.{w, w, w + 1} k)
  exact ⟨h.1, ‹_›, hT, P, i₁, i₂, i₃, i₄, i₅, i₆, V, i₇, A, hA, hsep h⟩

end Link

section Graded

open TensorCat

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The graded vector spaces of a finite group form an abelian category. -/
local instance vecGAbelianCategory : Abelian (VecG k ω) := IsLocallyFinite.toAbelian k (VecG k ω)

/-- The graded vector spaces of a finite group form a finite tensor category. -/
theorem isFiniteTensorCategory_vecG : IsFiniteTensorCategory k (VecG k ω) :=
  (IsFiniteTensorCategory.iff_isFiniteAbelian_and_rigid k (VecG k ω)).mpr
    ⟨(FinTensorCat.vecG k ω).isFiniteAbelian, (FinTensorCat.vecG k ω).rigid⟩

/-- The vector spaces graded by a finite group whose order is not zero in the perfect field `k`
are a separable tensor category, for every associator. -/
theorem isSeparableTensorCategory_vecG [PerfectField k] [Fintype G]
    (hG : (Fintype.card G : k) ≠ 0) : IsSeparableTensorCategory k (VecG k ω) :=
  haveI := isFiniteTensorCategory_vecG ω
  isSeparableTensorCategory_of_isSeparable (VecG.isSemisimpleCategory ω)
    (TensorCat.isSeparable_vecG_of_card_ne_zero ω hG)

/-- Example. The rational vector spaces graded by the group of order two are a separable tensor
category. -/
theorem isSeparableTensorCategory_vecG_two :
    IsSeparableTensorCategory ℚ (VecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)) :=
  isSeparableTensorCategory_vecG _ (by simp)

/-- Example. Over the field with three elements too, the vector spaces graded by the group of
order two are a separable tensor category. -/
theorem isSeparableTensorCategory_vecG_two_zmod_three :
    IsSeparableTensorCategory (ZMod 3)
      (VecG (ZMod 3) (1 : groupCohomology.mulCocycles₃ ℤˣ (ZMod 3)ˣ)) :=
  isSeparableTensorCategory_vecG _ (by simp; decide)

end Graded

section Parity

open MonoidalLeftAction MonoidalOpposite

variable {k : Type w} [Field k] {T : Type u} [Category.{v} T] [Abelian T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] [MonoidalLeftAction P T]

omit [Abelian T] [MonoidalPreadditive T] [Abelian P] [MonoidalPreadditive P] in
/-- A separable algebra of internal endomorphisms of the unit object gives a section of the
evaluation that commutes with the action of the algebra. -/
theorem exists_equivariant_section (H : TensorCat.InternalEnd P (𝟙_ T))
    (hs : MonObj.IsSeparable H.obj) :
    ∃ q : 𝟙_ T ⟶ H.obj ⊙ₗ 𝟙_ T, q ≫ H.ev = 𝟙 _ ∧
      H.ev ≫ q = H.obj ⊴ₗ q ≫ (αₗ H.obj H.obj (𝟙_ T)).inv ≫ μ[H.obj] ⊵ₗ 𝟙_ T := by
  obtain ⟨s, h₁, h₂, h₃⟩ := hs
  obtain ⟨t, ht⟩ : ∃ t : 𝟙_ P ⟶ H.obj ⊗ H.obj, t = η[H.obj] ≫ s := ⟨_, rfl⟩
  have hl : s = (λ_ H.obj).inv ≫ t ▷ H.obj ≫ (α_ _ _ _).hom ≫ H.obj ◁ μ[H.obj] := by
    rw [ht, comp_whiskerRight, Category.assoc, h₃, ← Category.assoc (η[H.obj] ▷ H.obj),
      MonObj.one_mul, Iso.inv_hom_id_assoc]
  have hr : s = (ρ_ H.obj).inv ≫ H.obj ◁ t ≫ (α_ _ _ _).inv ≫ μ[H.obj] ▷ H.obj := by
    rw [ht, MonoidalCategory.whiskerLeft_comp, Category.assoc, h₂,
      ← Category.assoc (H.obj ◁ η[H.obj]), MonObj.mul_one, Iso.inv_hom_id_assoc]
  refine ⟨(λₗ (𝟙_ T)).inv ≫ t ⊵ₗ 𝟙_ T ≫ (αₗ _ _ _).hom ≫ H.obj ⊴ₗ H.ev, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, ← H.mul_ev, ← comp_actionHomLeft_assoc,
      ht, Category.assoc, h₁, Category.comp_id, H.one_ev, Iso.inv_hom_id]
  · have S₁ : s ⊵ₗ 𝟙_ T ≫ (αₗ _ _ _).hom ≫ H.obj ⊴ₗ H.ev =
        H.ev ≫ (λₗ (𝟙_ T)).inv ≫ t ⊵ₗ 𝟙_ T ≫ (αₗ _ _ _).hom ≫ H.obj ⊴ₗ H.ev := by
      conv_lhs => rw [hl]
      rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc, tensor_actionHomRight]
      have e : (λ_ H.obj).inv ⊵ₗ 𝟙_ T =
          (λₗ (H.obj ⊙ₗ 𝟙_ T)).inv ≫ (αₗ (𝟙_ P) H.obj (𝟙_ T)).inv := by
        rw [← cancel_mono ((λ_ H.obj).hom ⊵ₗ 𝟙_ T), ← comp_actionHomLeft, Iso.inv_hom_id,
          id_actionHomLeft, leftUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id]
      simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc,
        Iso.inv_hom_id_assoc,
        ← actionHomRight_comp, H.mul_ev]
      simp [e]
    have S₂ : s ⊵ₗ 𝟙_ T ≫ (αₗ _ _ _).hom ≫ H.obj ⊴ₗ H.ev =
        H.obj ⊴ₗ ((λₗ (𝟙_ T)).inv ≫ t ⊵ₗ 𝟙_ T ≫ (αₗ _ _ _).hom ≫ H.obj ⊴ₗ H.ev) ≫
          (αₗ H.obj H.obj (𝟙_ T)).inv ≫ μ[H.obj] ⊵ₗ 𝟙_ T := by
      have e : (ρ_ H.obj).inv ⊵ₗ 𝟙_ T ≫ (αₗ H.obj (𝟙_ P) (𝟙_ T)).hom =
          H.obj ⊴ₗ (λₗ (𝟙_ T)).inv := by
        rw [← cancel_mono (H.obj ⊴ₗ (λₗ (𝟙_ T)).hom), Category.assoc, ← rightUnitor_actionHom,
          ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft, ← actionHomRight_comp,
          Iso.inv_hom_id, actionHomRight_id]
      have e' : (α_ H.obj H.obj H.obj).inv ⊵ₗ 𝟙_ T ≫ (αₗ (H.obj ⊗ H.obj) H.obj (𝟙_ T)).hom ≫
          (αₗ H.obj H.obj (H.obj ⊙ₗ 𝟙_ T)).hom =
            (αₗ H.obj (H.obj ⊗ H.obj) (𝟙_ T)).hom ≫ H.obj ⊴ₗ (αₗ H.obj H.obj (𝟙_ T)).hom := by
        rw [← associator_actionHom, ← comp_actionHomLeft_assoc, Iso.inv_hom_id, id_actionHomLeft,
          Category.id_comp]
      have e'' : (μ[H.obj] ▷ H.obj) ⊵ₗ 𝟙_ T ≫ (αₗ H.obj H.obj (𝟙_ T)).hom ≫ H.obj ⊴ₗ H.ev =
          (αₗ (H.obj ⊗ H.obj) H.obj (𝟙_ T)).hom ≫ (αₗ H.obj H.obj (H.obj ⊙ₗ 𝟙_ T)).hom ≫
            H.obj ⊴ₗ H.obj ⊴ₗ H.ev ≫ (αₗ H.obj H.obj (𝟙_ T)).inv ≫ μ[H.obj] ⊵ₗ 𝟙_ T := by
        rw [whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
          ← action_exchange, tensor_actionHomRight, Category.assoc, Category.assoc]
      conv_lhs => rw [hr]
      simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc, reassoc_of% e,
        actionHomRight_comp, e'']
      rw [reassoc_of% e', Iso.inv_hom_id_assoc]
    rw [← S₁, S₂]

/-- **An algebra of internal endomorphisms of the unit object is not separable in characteristic
two when `T` has a parity.** -/
theorem not_isSeparable_of_parity {E : EnvelopingCategory k T P} {A : Mon P}
    (hA : E.IsCanonicalAlgebra A) {X : T} (g : X ⊗ X ≅ 𝟙_ T) (h1 : 𝟙 (𝟙_ T) ≠ 0)
    (h2 : (2 : k) = 0) (hend : ∀ f : 𝟙_ T ⟶ 𝟙_ T, ∃ c : k, f = c • 𝟙 (𝟙_ T))
    (d : ∀ V : T, V ⟶ V) (hnat : ∀ {V W : T} (a : V ⟶ W), a ≫ d W = d V ≫ a)
    (hd : ∀ V : T, d (X ⊗ V) + X ◁ d V = 𝟙 _) :
    ¬ MonObj.IsSeparable A.X := by
  obtain ⟨⟨hlin, φ, hφ, -⟩, H, rfl⟩ := hA
  intro hs
  let := E.tensorMonoidal
  obtain ⟨q, hq, hqA⟩ := exists_equivariant_section H hs
  obtain ⟨f, hfV, hfX, hfY, hφ'⟩ :
      ∃ f : ∀ Y Z V : T, (E.tensor.obj Y).obj Z ⊙ₗ V ≅ (Y ⊗ V) ⊗ Z,
      (∀ (Y Z : T) {V V' : T} (a : V ⟶ V'),
        ((E.tensor.obj Y).obj Z) ⊴ₗ a ≫ (f Y Z V').hom = (f Y Z V).hom ≫ (Y ◁ a) ▷ Z) ∧
      (∀ {Y Y' : T} (a : Y ⟶ Y') (Z V : T),
        (E.tensor.map a).app Z ⊵ₗ V ≫ (f Y' Z V).hom = (f Y Z V).hom ≫ a ▷ V ▷ Z) ∧
      (∀ (Y : T) {Z Z' : T} (a : Z ⟶ Z') (V : T),
        (E.tensor.obj Y).map a ⊵ₗ V ≫ (f Y Z' V).hom = (f Y Z V).hom ≫ (Y ⊗ V) ◁ a) ∧
      ∀ X Y X' Y' V : T, Functor.LaxMonoidal.μ
            (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
              (X, mop Y) (X', mop Y') ⊵ₗ V ≫
            (f (X ⊗ X') (Y' ⊗ Y) V).hom ≫ (α_ ((X ⊗ X') ⊗ V) Y' Y).inv ≫
              ((α_ X X' V).hom ▷ Y' ≫ (α_ X (X' ⊗ V) Y').hom) ▷ Y =
          (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') V).hom ≫
            (E.tensor.obj X).obj Y ⊴ₗ (f X' Y' V).hom ≫
            (f X Y ((X' ⊗ V) ⊗ Y')).hom :=
    ⟨fun Y Z V => ((φ.app Y).app Z).app V, fun Y Z _ _ a => ((φ.hom.app Y).app Z).naturality a,
      fun a Z V => congrArg (fun t => (t.app Z).app V) (φ.hom.naturality a),
      fun Y _ _ a V => congrArg (fun t => t.app V) ((φ.hom.app Y).naturality a), hφ⟩
  -- the parity on the objects `p ⊙ₗ 𝟙`
  let F := actionRight P (𝟙_ T)
  have hF : F.IsRightExactLinear k := hlin _
  have nY : ∀ (Y : T) {Z Z' : T} (a : Z ⟶ Z'),
      (E.tensor.obj Y).map a ⊵ₗ 𝟙_ T ≫ (f Y Z' (𝟙_ T)).hom ≫ d Y ▷ 𝟙_ T ▷ Z' ≫
          (f Y Z' (𝟙_ T)).inv =
        ((f Y Z (𝟙_ T)).hom ≫ d Y ▷ 𝟙_ T ▷ Z ≫ (f Y Z (𝟙_ T)).inv) ≫
          (E.tensor.obj Y).map a ⊵ₗ 𝟙_ T := fun Y Z Z' a => by
    rw [reassoc_of% (hfY Y a (𝟙_ T)), whisker_exchange_assoc,
      ← cancel_mono (f Y Z' (𝟙_ T)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hfY Y a (𝟙_ T),
      Iso.inv_hom_id_assoc]
  have nX : ∀ {Y Y' : T} (a : Y ⟶ Y') (Z : T),
      (E.tensor.map a).app Z ⊵ₗ 𝟙_ T ≫ (f Y' Z (𝟙_ T)).hom ≫ d Y' ▷ 𝟙_ T ▷ Z ≫
          (f Y' Z (𝟙_ T)).inv =
        ((f Y Z (𝟙_ T)).hom ≫ d Y ▷ 𝟙_ T ▷ Z ≫ (f Y Z (𝟙_ T)).inv) ≫
          (E.tensor.map a).app Z ⊵ₗ 𝟙_ T := fun {Y Y'} a Z => by
    rw [reassoc_of% (hfX a Z (𝟙_ T)), ← comp_whiskerRight_assoc, ← comp_whiskerRight, hnat,
      ← cancel_mono (f Y' Z (𝟙_ T)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hfX a Z (𝟙_ T),
      Iso.inv_hom_id_assoc, comp_whiskerRight]
  let τ : E.tensor ⋙ (Functor.whiskeringRight T P T).obj F ⟶
      E.tensor ⋙ (Functor.whiskeringRight T P T).obj F :=
    { app := fun Y =>
        { app := fun Z => (f Y Z (𝟙_ T)).hom ≫ d Y ▷ 𝟙_ T ▷ Z ≫ (f Y Z (𝟙_ T)).inv
          naturality := fun _ _ a => nY Y a }
      naturality := fun _ _ a => NatTrans.ext (funext fun Z => nX a Z) }
  obtain ⟨Δ, hΔ⟩ := (E.fullyFaithful T F F hF hF).2 τ
  obtain ⟨D, hD, hDnat⟩ : ∃ D : ∀ p : P, p ⊙ₗ 𝟙_ T ⟶ p ⊙ₗ 𝟙_ T,
      (∀ p, D p = Δ.app p) ∧ ∀ {p p' : P} (a : p ⟶ p'), a ⊵ₗ 𝟙_ T ≫ D p' = D p ≫ a ⊵ₗ 𝟙_ T :=
    ⟨fun p => Δ.app p, fun _ => rfl, fun a => Δ.naturality a⟩
  have hΔD : ∀ Y Z, D ((E.tensor.obj Y).obj Z) ≫ (f Y Z (𝟙_ T)).hom =
      (f Y Z (𝟙_ T)).hom ≫ d Y ▷ 𝟙_ T ▷ Z := fun Y Z => by
    have h : D ((E.tensor.obj Y).obj Z) = (f Y Z (𝟙_ T)).hom ≫ d Y ▷ 𝟙_ T ▷ Z ≫
        (f Y Z (𝟙_ T)).inv :=
      (hD _).trans (congrArg (fun t => (t.app Y).app Z) hΔ)
    rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- translation by `X ⊠ X` exchanges the parities
  let G := tensorLeft ((E.tensor.obj X).obj X) ⋙ F
  have hG : G.IsRightExactLinear k := by
    obtain ⟨_, _, _⟩ := E.tensorLeft_rightExact ((E.tensor.obj X).obj X)
    obtain ⟨_, _, _⟩ := hF
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  let Δ' : G ⟶ G :=
    { app := fun p => (αₗ ((E.tensor.obj X).obj X) p (𝟙_ T)).hom ≫
        (E.tensor.obj X).obj X ⊴ₗ D p ≫ (αₗ ((E.tensor.obj X).obj X) p (𝟙_ T)).inv
      naturality := fun p p' a =>
        show ((E.tensor.obj X).obj X ◁ a) ⊵ₗ 𝟙_ T ≫ (αₗ ((E.tensor.obj X).obj X) p' (𝟙_ T)).hom ≫
            (E.tensor.obj X).obj X ⊴ₗ D p' ≫ (αₗ ((E.tensor.obj X).obj X) p' (𝟙_ T)).inv =
          ((αₗ ((E.tensor.obj X).obj X) p (𝟙_ T)).hom ≫ (E.tensor.obj X).obj X ⊴ₗ D p ≫
            (αₗ ((E.tensor.obj X).obj X) p (𝟙_ T)).inv) ≫
              ((E.tensor.obj X).obj X ◁ a) ⊵ₗ 𝟙_ T by
        simp only [whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc,
          ← actionHomRight_comp_assoc, hDnat a] }
  have hsum' : ∀ Y Z : T, D ((E.tensor.obj X).obj X ⊗ (E.tensor.obj Y).obj Z) +
      (αₗ ((E.tensor.obj X).obj X) ((E.tensor.obj Y).obj Z) (𝟙_ T)).hom ≫
        (E.tensor.obj X).obj X ⊴ₗ D ((E.tensor.obj Y).obj Z) ≫
          (αₗ ((E.tensor.obj X).obj X) ((E.tensor.obj Y).obj Z) (𝟙_ T)).inv = 𝟙 _ := by
    intro Y Z
    obtain ⟨M, hM⟩ : ∃ M : (E.tensor.obj X).obj X ⊗ (E.tensor.obj Y).obj Z ⟶
        (E.tensor.obj (X ⊗ Y)).obj (Z ⊗ X), M = Functor.LaxMonoidal.μ
        (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
          (X, mop X) (Y, mop Z) := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L : ((E.tensor.obj X).obj X ⊗ (E.tensor.obj Y).obj Z) ⊙ₗ 𝟙_ T ⟶
        (X ⊗ ((Y ⊗ 𝟙_ T) ⊗ Z)) ⊗ X,
        L = (αₗ ((E.tensor.obj X).obj X) ((E.tensor.obj Y).obj Z) (𝟙_ T)).hom ≫
          (E.tensor.obj X).obj X ⊴ₗ (f Y Z (𝟙_ T)).hom ≫
          (f X X ((Y ⊗ 𝟙_ T) ⊗ Z)).hom := ⟨_, rfl⟩
    have : IsIso L := by rw [hL]; infer_instance
    have hL' : M ⊵ₗ 𝟙_ T ≫ (f (X ⊗ Y) (Z ⊗ X) (𝟙_ T)).hom ≫
        (α_ ((X ⊗ Y) ⊗ 𝟙_ T) Z X).inv ≫
          ((α_ X Y (𝟙_ T)).hom ▷ Z ≫ (α_ X (Y ⊗ 𝟙_ T) Z).hom) ▷ X = L := by
      rw [hM]; exact (hφ' X X Y Z (𝟙_ T)).trans hL.symm
    rw [← cancel_mono L, Preadditive.add_comp, Category.id_comp]
    have e₁ : D (((E.tensor.obj X).obj X) ⊗ ((E.tensor.obj Y).obj Z)) ≫ L =
        M ⊵ₗ 𝟙_ T ≫ (f _ _ _).hom ≫
        d (X ⊗ Y) ▷ 𝟙_ T ▷ (Z ⊗ X) ≫ (α_ ((X ⊗ Y) ⊗ 𝟙_ T) Z X).inv ≫
          ((α_ X Y (𝟙_ T)).hom ▷ Z ≫ (α_ X (Y ⊗ 𝟙_ T) Z).hom) ▷ X := by
      rw [← hL', ← reassoc_of% (hDnat M), reassoc_of% (hΔD (X ⊗ Y) (Z ⊗ X))]
    have e₂ : ((αₗ ((E.tensor.obj X).obj X) ((E.tensor.obj Y).obj Z) (𝟙_ T)).hom ≫
        (E.tensor.obj X).obj X ⊴ₗ D ((E.tensor.obj Y).obj Z) ≫
        (αₗ ((E.tensor.obj X).obj X) ((E.tensor.obj Y).obj Z) (𝟙_ T)).inv) ≫ L =
        M ⊵ₗ 𝟙_ T ≫ (f _ _ _).hom ≫
        (X ◁ d Y) ▷ 𝟙_ T ▷ (Z ⊗ X) ≫ (α_ ((X ⊗ Y) ⊗ 𝟙_ T) Z X).inv ≫
          ((α_ X Y (𝟙_ T)).hom ▷ Z ≫ (α_ X (Y ⊗ 𝟙_ T) Z).hom) ▷ X := by
      rw [Category.assoc, Category.assoc, hL, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc,
        hΔD, actionHomRight_comp_assoc, hfV, ← reassoc_of% hL]
      rw [← hL']
      simp only [Category.assoc]
      congr 2
      monoidal
    rw [e₁, e₂, ← Preadditive.comp_add, ← Preadditive.comp_add, ← Preadditive.add_comp,
      ← MonoidalPreadditive.add_whiskerRight, ← MonoidalPreadditive.add_whiskerRight, hd,
      id_whiskerRight, id_whiskerRight, Category.id_comp, hL']
  have hsum : Functor.whiskerLeft (tensorLeft ((E.tensor.obj X).obj X)) Δ + Δ' = 𝟙 G := by
    apply (E.fullyFaithful T G G hG hG).1
    refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun Z => ?_))
    refine Eq.trans ?_ (hsum' Y Z)
    rw [hD]
    rfl
  have hsumA : D ((E.tensor.obj X).obj X ⊗ H.obj) +
      (αₗ ((E.tensor.obj X).obj X) H.obj (𝟙_ T)).hom ≫ (E.tensor.obj X).obj X ⊴ₗ D H.obj ≫
        (αₗ ((E.tensor.obj X).obj X) H.obj (𝟙_ T)).inv = 𝟙 _ :=
    (congrArg (· + _) (hD _)).trans (congrArg (fun t => t.app H.obj) hsum)
  -- the translation of the section
  let ψ : (E.tensor.obj X).obj X ⊙ₗ 𝟙_ T ≅ 𝟙_ T :=
    f X X (𝟙_ T) ≪≫ whiskerRightIso (ρ_ X) X ≪≫ g
  obtain ⟨x, hx⟩ : ∃ x : ((E.tensor.obj X).obj X) ⟶ H.obj, x ⊵ₗ 𝟙_ T ≫ H.ev = ψ.hom :=
    ⟨H.homEquiv _ ψ.hom, H.toInternalHom.homEquiv_actionHomLeft_comp_ev _⟩
  obtain ⟨m, hm⟩ : ∃ m : (E.tensor.obj X).obj X ⊗ H.obj ⟶ H.obj, m = x ▷ H.obj ≫ μ[H.obj] :=
    ⟨_, rfl⟩
  have hmev : m ⊵ₗ 𝟙_ T ≫ H.ev =
      (αₗ ((E.tensor.obj X).obj X) H.obj (𝟙_ T)).hom ≫
        (E.tensor.obj X).obj X ⊴ₗ H.ev ≫ ψ.hom := by
    rw [hm, comp_actionHomLeft, Category.assoc, H.mul_ev, whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← action_exchange_assoc, hx]
  have hqX : ψ.hom ≫ q = (E.tensor.obj X).obj X ⊴ₗ q ≫
      (αₗ ((E.tensor.obj X).obj X) H.obj (𝟙_ T)).inv ≫ m ⊵ₗ 𝟙_ T := by
    rw [← hx, Category.assoc, hqA, ← action_exchange_assoc, hm, comp_actionHomLeft,
      whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  obtain ⟨c, hc⟩ := hend (q ≫ D H.obj ≫ H.ev)
  have hψc : (E.tensor.obj X).obj X ⊴ₗ (c • 𝟙 (𝟙_ T)) ≫ ψ.hom = c • ψ.hom := by
    simp only [ψ, Iso.trans_hom]
    rw [reassoc_of% (hfV X X (c • 𝟙 (𝟙_ T))), MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  have hr : c • ψ.hom + c • ψ.hom = ψ.hom := by
    have h := congrArg (fun t => (E.tensor.obj X).obj X ⊴ₗ q ≫
      (αₗ ((E.tensor.obj X).obj X) H.obj (𝟙_ T)).inv ≫ t ≫ m ⊵ₗ 𝟙_ T ≫ H.ev) hsumA
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.assoc] at h
    rw [← reassoc_of% (hDnat m), ← reassoc_of% hqX, hc, hmev] at h
    simp only [Iso.inv_hom_id_assoc] at h
    rw [Linear.comp_smul, Category.comp_id,
      ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc, Category.assoc, hc, hψc,
      ← actionHomRight_comp_assoc, hq, actionHomRight_id, Category.id_comp] at h
    exact h
  rw [← add_smul, ← two_mul, h2, zero_mul, zero_smul] at hr
  exact h1 (by rw [← cancel_epi ψ.hom, ← hr, zero_comp, zero_comp])

end Parity

section Converse

/-- A separable tensor category is separable in the sense of `TensorCat.IsSeparable`: a separable
canonical algebra gives every morphism to the unit object in the Drinfeld centre that splits in
`T` a splitting in the centre, so the centre is semisimple. -/
theorem isSeparable_of_isSeparableTensorCategory {k : Type w} [Field k] {T : Type u}
    [Category.{v} T] [Abelian T] [Linear k T] [MonoidalCategory T] [MonoidalPreadditive T]
    [MonoidalLinear k T] (h : IsSeparableTensorCategory k T) : TensorCat.IsSeparable k T := by
  obtain ⟨hk, hfin, hss, P, i₁, i₂, i₃, i₄, i₅, i₆, E, i₇, A, hA, hsep⟩ := h
  obtain ⟨hE, H, rfl⟩ := hA
  obtain ⟨q, hq, hqA⟩ := exists_equivariant_section H hsep
  obtain ⟨hfa, hrig⟩ := (IsFiniteTensorCategory.iff_isFiniteAbelian_and_rigid k T).mp hfin
  have hss' : TensorCat.IsSemisimple T := ⟨fun X => by
    obtain ⟨n, S, b, hS, hb, ⟨i⟩⟩ := hss.toIsPresemisimple.isSemisimpleObject X
    exact ⟨n, S, b, hS, hb, ⟨i.symm⟩⟩⟩
  have hmf : TensorCat.IsMultifusion k T :=
    { hfa, hss' with
      rigid := hrig
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance }
  obtain ⟨rig⟩ := hrig
  refine hmf.isSeparable_of_regular_center fun φ => ?_
  obtain ⟨g, hg, hgs⟩ := TensorCat.IsFiniteAbelian.exists_separable_generator k T
  obtain ⟨D₀, hD₀⟩ := TensorCat.DinaturalCoend.exists_of_separable_generator (k := k) g gᘁ hg hgs
  obtain ⟨D₁, hD₁⟩ := D₀.exists_centralCoend hD₀ (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩)
    fun U => ⟨ᘁU, ⟨inferInstance⟩⟩
  subst hD₁
  have := D₁.epi_ε
  obtain ⟨⟨σ, hσ⟩⟩ := (hss'.isSplitEpi_of_epi D₁.ε).exists_splitEpi
  obtain ⟨s, hs, hsβ⟩ := E.exists_section_commutes_halfBraiding hE H q hq hqA D₁.β D₁.ε
    (fun U => D₁.ε_β U Uᘁ) σ hσ
  let D : TensorCat.AveragingDatum T := { D₁ with s := s, s_ε := hs, s_β := hsβ }
  exact TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_averagingDatum_functor (𝟭 T) D
    (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩) (fun G _ => hD₀.isUniversalFor (𝟭 T ⋙ G))
    (fun e => ⟨e, 𝟙 e, 𝟙 e, Category.comp_id _⟩)
    (fun f => TensorCat.exists_comp_comp_eq_of_isSemisimple k f) φ

/-- The separable tensor categories are the categories that are separable in the sense of
`TensorCat.IsSeparable`, a condition in which no enveloping category, action or algebra enters:
the choices in the definition are harmless. -/
theorem isSeparableTensorCategory_iff_isSeparable {k : Type w} [Field k] {T : Type (w + 1)}
    [Category.{w} T] [Abelian T] [Linear k T] [MonoidalCategory T] [MonoidalPreadditive T]
    [MonoidalLinear k T] [IsFiniteTensorCategory k T] (hT : IsSemisimpleCategory T) :
    IsSeparableTensorCategory k T ↔ TensorCat.IsSeparable k T :=
  ⟨isSeparable_of_isSeparableTensorCategory, isSeparableTensorCategory_of_isSeparable hT⟩

end Converse

section GradedTwo

open TensorCat

attribute [local instance] vecGAbelianCategory

/-- **Non-example.** Over the field with two elements the vector spaces graded by the group of
order two are a finite semisimple tensor category over a perfect field, with a canonical
algebra, and they are not a separable tensor category: that algebra is not separable. -/
theorem not_isSeparableTensorCategory_vecG_two_zmod_two :
    IsFiniteTensorCategory (ZMod 2)
        (VecG (ZMod 2) (1 : groupCohomology.mulCocycles₃ ℤˣ (ZMod 2)ˣ)) ∧
      IsSemisimpleCategory (VecG (ZMod 2) (1 : groupCohomology.mulCocycles₃ ℤˣ (ZMod 2)ˣ)) ∧
        ¬ IsSeparableTensorCategory (ZMod 2)
          (VecG (ZMod 2) (1 : groupCohomology.mulCocycles₃ ℤˣ (ZMod 2)ˣ)) := by
  refine ⟨isFiniteTensorCategory_vecG _, VecG.isSemisimpleCategory _, ?_⟩
  rintro ⟨-, -, -, P, i₁, i₂, i₃, i₄, i₅, i₆, E, i₇, A, hA, hs⟩
  let χ : ℤˣ → ZMod 2 := fun g => if g = 1 then 0 else 1
  refine not_isSeparable_of_parity hA
    (X := VecG.single (ZMod 2) (1 : groupCohomology.mulCocycles₃ ℤˣ (ZMod 2)ˣ) (-1))
    (VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => show (1 : ℤˣ) = -1 * -1 by decide) fun _ => 1)
    (fun h => ?_) rfl (fun f => ⟨VecG.mat f PUnit.unit PUnit.unit, ?_⟩)
    (VecG.degreeHom χ) (fun f => VecG.degreeHom_natural χ f) (fun V => ?_) hs
  · have := congrArg (fun f => VecG.mat f PUnit.unit PUnit.unit) h
    exact one_ne_zero (((VecG.mat_id_apply_self _ _).symm.trans this).trans
      (VecG.mat_zero_apply _ _))
  · refine VecG.hom_ext fun u v => Eq.trans ?_ (VecG.mat_smul_apply _ _ _ _).symm
    obtain rfl : v = u := Subsingleton.elim (α := PUnit) _ _
    exact (_root_.mul_one _).symm.trans (congrArg _ (VecG.mat_id_apply_self _ _).symm)
  · refine VecG.hom_ext fun p q => ?_
    rw [VecG.mat_add_apply, VecG.mat_whiskerLeft, VecG.mat_id_apply,
      VecG.mat_degreeHom_tensor, VecG.mat_degreeHom]
    have key : ∀ a : ℤˣ, χ (-1 * a) + χ a = 1 := by decide
    obtain ⟨a, i⟩ := p
    obtain ⟨b, j⟩ := q
    obtain rfl : a = b := Subsingleton.elim (α := PUnit) _ _
    by_cases h : i = j
    · subst h
      simp only [if_true]
      exact key (V.deg i)
    · have h' : ¬ (a, i) = (a, j) := fun e => h (Prod.mk.inj e).2
      simp [h, h']

end GradedTwo

section NotPerfect

/-- The finite-dimensional vector spaces over the rational functions over the field with two
elements are not a separable tensor category: the field is not perfect. -/
theorem not_isSeparableTensorCategory_fgModuleCat_ratFunc :
    ¬ IsSeparableTensorCategory (RatFunc (ZMod 2)) (FGModuleCat.{0} (RatFunc (ZMod 2))) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  fun h => RatFunc.not_perfectField_zmod 2 h.1

end NotPerfect

section Zero

/-- The zero abelian category: modules over the zero ring, every object a zero object. -/
abbrev ZeroTC : Type 1 := ModuleCat.{0} PUnit.{1}

/-- Every object of `ZeroTC` is zero. -/
theorem ZeroTC.isZero (X : ZeroTC) : IsZero X :=
  have : Subsingleton X := Module.subsingleton PUnit.{1} X
  ModuleCat.isZero_of_subsingleton X

/-- `ZeroTC` has at most one morphism between two objects. -/
local instance ZeroTC.subsingleton_hom (X Y : ZeroTC) : Subsingleton (X ⟶ Y) :=
  ⟨(ZeroTC.isZero X).eq_of_src⟩

/-- The tensor product of `ZeroTC` is `ℚ`-bilinear. -/
local instance ZeroTC.monoidalLinear : MonoidalLinear ℚ ZeroTC where
  whiskerLeft_smul _ _ _ _ _ := Subsingleton.elim _ _
  smul_whiskerRight _ _ _ _ _ := Subsingleton.elim _ _

/-- Every object of `ZeroTC` is its own dual. -/
noncomputable local instance ZeroTC.exactPairing (X : ZeroTC) : ExactPairing X X where
  coevaluation' := (ZeroTC.isZero _).to_ _
  evaluation' := (ZeroTC.isZero _).to_ _
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- Every endofunctor of `ZeroTC` is a left adjoint (of the identity). -/
theorem ZeroTC.isLeftAdjoint (F : ZeroTC ⥤ ZeroTC) : F.IsLeftAdjoint :=
  (Adjunction.mkOfHomEquiv (F := F) (G := 𝟭 ZeroTC)
    { homEquiv := fun _ _ => equivOfSubsingletonOfSubsingleton
        (fun _ => (ZeroTC.isZero _).to_ _) (fun _ => (ZeroTC.isZero _).to_ _)
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }).isLeftAdjoint

/-- `ZeroTC`, acting on itself by `⊗`, has internal Homs. -/
local instance ZeroTC.hasInternalHom : MonoidalLeftAction.HasInternalHom ZeroTC ZeroTC :=
  ⟨fun _ => ZeroTC.isLeftAdjoint _⟩

/-- `ZeroTC` is a finite tensor category (the unit need not be simple). -/
theorem ZeroTC.isFiniteTensorCategory : IsFiniteTensorCategory ℚ ZeroTC :=
  { finiteDimensional_hom := fun _ _ => by infer_instance
    isFiniteLengthObject := fun X =>
      ⟨isArtinianObject_of_isZero (ZeroTC.isZero X), isNoetherianObject_of_isZero (ZeroTC.isZero X)⟩
    enoughProjectives := ⟨fun X =>
      ⟨{ p := X, projective := (ZeroTC.isZero X).projective, f := 𝟙 X }⟩⟩
    exists_finset_simple := ⟨∅, fun X _ => absurd (ZeroTC.isZero X) (Simple.not_isZero X)⟩
    nonempty_hasLeftDual := fun X => ⟨⟨X⟩⟩
    nonempty_hasRightDual := fun X => ⟨⟨X⟩⟩ }

/-- Every object of `ZeroTC` is semisimple, the empty direct sum. -/
theorem ZeroTC.isSemisimpleObject (X : ZeroTC) : IsSemisimpleObject X :=
  ⟨0, Fin.elim0,
    { pt := X
      π := fun i => i.elim0
      ι := fun i => i.elim0
      ι_π := fun i => i.elim0 }, fun i => i.elim0,
    ⟨isBilimitOfTotal _ (by rw [Fin.sum_univ_zero]; exact (ZeroTC.isZero X).eq_of_src _ _)⟩,
    ⟨Iso.refl _⟩⟩

/-- `ZeroTC` is a semisimple category. -/
theorem ZeroTC.isSemisimpleCategory : IsSemisimpleCategory ZeroTC :=
  { toIsPresemisimple :=
      { isSemisimpleObject := ZeroTC.isSemisimpleObject
        comp_ne_zero := fun hf _ => absurd (Subsingleton.elim _ _) hf }
    toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
    toIsIdempotentComplete := inferInstance }

/-- A functor out of `ZeroTC` with zero values is right exact `ℚ`-linear. -/
theorem ZeroTC.isRightExactLinear {A : Type u₂} [Category.{v₂} A] [Preadditive A] [Linear ℚ A]
    (F : ZeroTC ⥤ A) (hF : ∀ X, IsZero (F.obj X)) : F.IsRightExactLinear ℚ := by
  have hs : ∀ (X : ZeroTC) (Y : A), Subsingleton (F.obj X ⟶ Y) := fun X _ => ⟨(hF X).eq_of_src⟩
  let adj : F ⊣ (Functor.const A).obj (ModuleCat.of PUnit.{1} PUnit.{1}) :=
    Adjunction.mkOfHomEquiv
      { homEquiv X Y := @equivOfSubsingletonOfSubsingleton _ _ (hs X Y) inferInstance
          (fun _ => (ZeroTC.isZero _).to_ _) (fun _ => (hF X).to_ _)
        homEquiv_naturality_left_symm _ _ := (hs _ _).elim _ _
        homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }
  have : F.IsLeftAdjoint := adj.isLeftAdjoint
  exact ⟨⟨fun {X _ _ _} => (hF X).eq_of_src _ _⟩,
    ⟨fun {X _} _ _ => (hF X).eq_of_src _ _⟩, inferInstance⟩

/-- `ZeroTC` is its own Deligne square: `⊠ = ⊗`. -/
noncomputable def ZeroTC.deligne : DeligneTensorProduct ℚ ZeroTC ZeroTC ZeroTC where
  tensor := curriedTensor ZeroTC
  tensor_left _ := ZeroTC.isRightExactLinear _ fun _ => ZeroTC.isZero _
  tensor_right _ := ZeroTC.isRightExactLinear _ fun _ => ZeroTC.isZero _
  essSurj A _ _ _ F hF _ := by
    have hz : ∀ X Y, IsZero ((F.obj X).obj Y) := fun X Y => by
      obtain ⟨_, -, -⟩ := hF X
      exact (F.obj X).map_isZero (ZeroTC.isZero Y)
    exact ⟨(Functor.const ZeroTC).obj 0, ZeroTC.isRightExactLinear _ fun _ => isZero_zero A,
      ⟨NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => (isZero_zero A).iso (hz X Y))
        (fun _ => (isZero_zero A).eq_of_src _ _))
        (fun _ => by ext; exact (isZero_zero A).eq_of_src _ _)⟩⟩
  fullyFaithful A _ _ _ G G' hG _ := by
    obtain ⟨_, -, -⟩ := hG
    have hz : ∀ X, IsZero (G.obj X) := fun X => G.map_isZero (ZeroTC.isZero X)
    let e₀ : G ⟶ G' :=
      { app X := (hz X).to_ _
        naturality _ _ _ := (hz _).eq_of_src _ _ }
    refine ⟨fun e e' _ => ?_, fun t => ⟨e₀, ?_⟩⟩
    · ext X; exact (hz X).eq_of_src _ _
    · ext X Y; exact (hz _).eq_of_src _ _

/-- The enveloping category `ZeroTC^e = ZeroTC`. -/
noncomputable def ZeroTC.enveloping : EnvelopingCategory ℚ ZeroTC ZeroTC where
  toDeligneTensorProduct := ZeroTC.deligne
  tensorMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := (ZeroTC.isZero _).iso (ZeroTC.isZero _)
      μIso _ _ := (ZeroTC.isZero _).iso (ZeroTC.isZero _)
      μIso_hom_natural_left _ _ := Subsingleton.elim _ _
      μIso_hom_natural_right _ _ := Subsingleton.elim _ _
      associativity _ _ _ := Subsingleton.elim _ _
      left_unitality _ := Subsingleton.elim _ _
      right_unitality _ := Subsingleton.elim _ _ }
  tensorLeft_rightExact _ := ZeroTC.isRightExactLinear _ fun _ => ZeroTC.isZero _
  tensorRight_rightExact _ := ZeroTC.isRightExactLinear _ fun _ => ZeroTC.isZero _

/-- Functors into a category with one morphism between any two objects: the morphism `F ⟶ G`
made of the given morphisms. -/
def ZeroTC.contrNatTrans {X : Type u₁} [Category.{v₁} X] {Z : Type u₂} [Category.{v₂} Z]
    (hs : ∀ z z' : Z, Subsingleton (z ⟶ z')) (t : ∀ z z' : Z, z ⟶ z') (F G : X ⥤ Z) :
    F ⟶ G where
  app _ := t _ _
  naturality _ _ _ := (hs _ _).elim _ _

/-- Functors into a category with at most one morphism between two objects have at most one
morphism between them. -/
theorem ZeroTC.contr_subsingleton {X : Type u₁} [Category.{v₁} X] {Z : Type u₂} [Category.{v₂} Z]
    (hs : ∀ z z' : Z, Subsingleton (z ⟶ z')) (F G : X ⥤ Z) : Subsingleton (F ⟶ G) :=
  ⟨fun _ _ => NatTrans.ext (funext fun _ => (hs _ _).elim _ _)⟩

/-- In a category with exactly one morphism between any two objects, any two objects are
isomorphic. -/
def ZeroTC.contrIso {X : Type u₁} [Category.{v₁} X] (hs : ∀ x y : X, Subsingleton (x ⟶ y))
    (t : ∀ x y : X, x ⟶ y) (x y : X) : x ≅ y where
  hom := t x y
  inv := t y x
  hom_inv_id := (hs _ _).elim _ _
  inv_hom_id := (hs _ _).elim _ _

/-- `ZeroTC^e = ZeroTC` acting on `ZeroTC` by `⊗` is the action by tensoring on the two sides. -/
theorem ZeroTC.isNaturalAction : ZeroTC.enveloping.IsNaturalAction := by
  have hs₀ : ∀ a b : ZeroTC, Subsingleton (a ⟶ b) := fun _ _ => inferInstance
  have t₀ : ∀ a b : ZeroTC, a ⟶ b := fun a b => (ZeroTC.isZero a).to_ b
  refine ⟨fun _ => ZeroTC.isRightExactLinear _ fun _ => ZeroTC.isZero _, ZeroTC.contrIso (X := ZeroTC ⥤ ZeroTC ⥤ ZeroTC ⥤ ZeroTC)
      (ZeroTC.contr_subsingleton (ZeroTC.contr_subsingleton (ZeroTC.contr_subsingleton hs₀)))
      (ZeroTC.contrNatTrans (ZeroTC.contr_subsingleton (ZeroTC.contr_subsingleton hs₀))
        (ZeroTC.contrNatTrans (ZeroTC.contr_subsingleton hs₀) (ZeroTC.contrNatTrans hs₀ t₀))) _ _,
    fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

/-- The zero category is a separable tensor category: the unit object of a separable tensor
category need be neither simple nor non-zero. -/
theorem isSeparableTensorCategory_zeroTC : IsSeparableTensorCategory ℚ ZeroTC :=
  ⟨inferInstance, ZeroTC.isFiniteTensorCategory, ZeroTC.isSemisimpleCategory, ZeroTC, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ZeroTC.enveloping,
    inferInstance, Mon.mk ((MonoidalLeftAction.internalHomFunctor ZeroTC (𝟙_ ZeroTC)).obj (𝟙_ ZeroTC)),
    ⟨ZeroTC.isNaturalAction, TensorCat.InternalEnd.ofHasInternalHom ZeroTC (𝟙_ ZeroTC), rfl⟩,
    (⟨(ZeroTC.isZero _).to_ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩ : MonObj.IsSeparable ((MonoidalLeftAction.internalHomFunctor ZeroTC (𝟙_ ZeroTC)).obj (𝟙_ ZeroTC)))⟩

end Zero

section RepTwo

open Canon.Models.RepZModTwoRat

/-- The action of the generator of `ℤ/2` on a representation over `𝔽₂`, a morphism of
representations since the group is abelian. -/
noncomputable def RepTwo.act (X : FDRep (ZMod 2) G2) : X ⟶ X :=
  homOfLinear (X.ρ gen) (linearMap_ext_of_gen _ fun _ => rfl)

/-- The action of the generator commutes with every morphism of representations. -/
theorem RepTwo.act_naturality {X Y : FDRep (ZMod 2) G2} (f : X ⟶ Y) :
    f ≫ RepTwo.act Y = RepTwo.act X ≫ f := by
  ext x
  change Y.ρ gen (f.hom.hom.hom x) = f.hom.hom.hom (X.ρ gen x)
  exact (hom_apply_rho f gen x).symm

/-- The generator acts trivially on the trivial representation. -/
theorem RepTwo.act_trivTwo : RepTwo.act trivTwo = 𝟙 trivTwo := by
  ext
  rfl

/-- On a finite direct sum of simple representations the generator acts trivially, since every
simple representation is the trivial one. -/
theorem RepTwo.act_eq_id_of_isSemisimpleObject {X : FDRep (ZMod 2) G2}
    (h : IsSemisimpleObject X) : RepTwo.act X = 𝟙 X := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  have hSi : ∀ i, RepTwo.act (S i) = 𝟙 _ := fun i => by
    have := hS i
    obtain ⟨e'⟩ := nonempty_iso_trivTwo_of_simple (S i)
    rw [← cancel_mono e'.hom, ← RepTwo.act_naturality, RepTwo.act_trivTwo, Category.comp_id,
      Category.id_comp]
  have hpt : RepTwo.act b.pt = 𝟙 b.pt := by
    calc RepTwo.act b.pt = (∑ i, b.π i ≫ b.ι i) ≫ RepTwo.act b.pt := by
          rw [IsBilimit.total hb, Category.id_comp]
      _ = ∑ i, b.π i ≫ b.ι i := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Category.assoc, RepTwo.act_naturality, hSi, Category.id_comp]
      _ = 𝟙 b.pt := IsBilimit.total hb
  rw [← cancel_epi e.hom, RepTwo.act_naturality, hpt, Category.id_comp, Category.comp_id]

/-- `Rep(ℤ/2)` over `𝔽₂` is not a semisimple category: the generator swaps the two factors of the
free cover of the trivial representation, so it acts on it nontrivially. -/
theorem RepTwo.not_isSemisimpleCategory : ¬ IsSemisimpleCategory (FDRep (ZMod 2) G2) := by
  intro h
  have h0 := RepTwo.act_eq_id_of_isSemisimpleObject
    (h.toIsPresemisimple.isSemisimpleObject (cover trivTwo))
  have h1 := congrArg (fun φ : cover trivTwo ⟶ cover trivTwo =>
    (φ.hom.hom.hom ((1 : ZMod 2), (0 : ZMod 2)) : ZMod 2 × ZMod 2).2) h0
  change ((cover trivTwo).ρ gen ((1 : ZMod 2), (0 : ZMod 2)) : ZMod 2 × ZMod 2).2 = 0 at h1
  erw [cover_rho_gen] at h1
  exact one_ne_zero h1

/-- `Rep(ℤ/2)` over `𝔽₂` is a finite tensor category: finite abelian, with left and right duals. -/
theorem RepTwo.isFiniteTensorCategory : IsFiniteTensorCategory (ZMod 2) (FDRep (ZMod 2) G2) :=
  { isFiniteAbelian_two with
    nonempty_hasLeftDual := nonempty_hasLeftDual
    nonempty_hasRightDual := nonempty_hasRightDual }

end RepTwo

/-- The representations of the group of order two in characteristic two, a finite tensor
category that is not semisimple, are not a separable tensor category. -/
theorem not_isSeparableTensorCategory_repTwo :
    ¬ IsSeparableTensorCategory (ZMod 2) (FDRep (ZMod 2) Canon.Models.RepZModTwoRat.G2) :=
  fun h => RepTwo.not_isSemisimpleCategory h.2.2.1

end SeparableTensorSanity

end CategoryTheory

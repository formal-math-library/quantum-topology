import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Graded vector spaces as a triangulated category

The category of graded vector spaces over a field, with a shift of the grading, is triangulated: the
distinguished triangles are those that are exact in every degree.

## Main definitions

* `ComplementaryLemmas.GradedVectorSpaces k b`: the category of vector spaces over `k` with a grading by
  the group of `b`, its shift by `b`, its tensor product and its triangles.
-/

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated ZeroObject

noncomputable section

namespace ComplementaryLemmas

/-- The category of vector spaces over `k` that are graded by the group `I`.  The shift is given by
`b`: the part of `X⟦1⟧` in degree `t` is that of `X` in degree `t + b`. -/
def GradedVectorSpaces (k : Type u) [Field k] {I : Type} [AddCommGroup I] (b : I) : Type (u + 1) :=
  GradedObjectWithShift b (ModuleCat.{u} k)

namespace GradedVectorSpaces

variable {k : Type u} [Field k] {I : Type} [AddCommGroup I] {b : I}

instance : Category (GradedVectorSpaces k b) :=
  inferInstanceAs (Category (GradedObjectWithShift b (ModuleCat.{u} k)))

instance : HasShift (GradedVectorSpaces k b) ℤ :=
  inferInstanceAs (HasShift (GradedObjectWithShift b (ModuleCat.{u} k)) ℤ)

instance : HasZeroObject (GradedVectorSpaces k b) :=
  inferInstanceAs (HasZeroObject (GradedObject I (ModuleCat.{u} k)))

instance [DecidableEq I] : MonoidalCategory (GradedVectorSpaces k b) :=
  inferInstanceAs (MonoidalCategory (GradedObject I (ModuleCat.{u} k)))

/-- The part of a graded vector space in a degree. -/
def part (X : GradedVectorSpaces k b) (t : I) : ModuleCat.{u} k := (X : GradedObject I _) t

/-- The part of a homomorphism in a degree. -/
def partMap {X Y : GradedVectorSpaces k b} (f : X ⟶ Y) (t : I) : X.part t →ₗ[k] Y.part t :=
  ((f : (X : GradedObject I (ModuleCat.{u} k)) ⟶ Y) t).hom

theorem hom_ext {X Y : GradedVectorSpaces k b} {f g : X ⟶ Y} (h : ∀ t, partMap f t = partMap g t) :
    f = g :=
  funext fun t => ModuleCat.hom_ext (h t)

/-- The homomorphism with given parts. -/
def ofParts {X Y : GradedVectorSpaces k b} (f : ∀ t, X.part t →ₗ[k] Y.part t) : X ⟶ Y :=
  fun t => ModuleCat.ofHom (f t)

theorem partMap_ofParts {X Y : GradedVectorSpaces k b} (f : ∀ t, X.part t →ₗ[k] Y.part t) (t : I) :
    partMap (ofParts f) t = f t := rfl

theorem partMap_comp {X Y Z : GradedVectorSpaces k b} (f : X ⟶ Y) (g : Y ⟶ Z) (t : I) :
    partMap (f ≫ g) t = partMap g t ∘ₗ partMap f t := rfl

theorem partMap_id (X : GradedVectorSpaces k b) (t : I) : partMap (𝟙 X) t = .id := rfl

instance : Preadditive (GradedVectorSpaces k b) where
  homGroup (X Y : GradedObject I (ModuleCat.{u} k)) :=
    inferInstanceAs (AddCommGroup (∀ t : I, X t ⟶ Y t))
  add_comp _ _ _ f g h := GradedObject.hom_ext _ _ fun t =>
    Preadditive.add_comp _ _ _ (f t) (g t) (h t)
  comp_add _ _ _ f g h := GradedObject.hom_ext _ _ fun t =>
    Preadditive.comp_add _ _ _ (f t) (g t) (h t)

theorem partMap_neg {X Y : GradedVectorSpaces k b} (f : X ⟶ Y) (t : I) :
    partMap (-f) t = -partMap f t := rfl

theorem partMap_zero (X Y : GradedVectorSpaces k b) (t : I) :
    partMap (0 : X ⟶ Y) t = 0 := rfl

theorem partMap_shift {X Y : GradedVectorSpaces k b} (f : X ⟶ Y) (n : ℤ) (t : I) :
    partMap ((shiftFunctor _ n).map f) t = partMap f (t + n • b) := rfl

instance (n : ℤ) : (shiftFunctor (GradedVectorSpaces k b) n).Additive := ⟨rfl⟩

/-- The triangle is exact in the degree `t`. -/
def IsExactAt (T : Triangle (GradedVectorSpaces k b)) (t : I) : Prop :=
  Function.Exact (partMap T.mor₁ t) (partMap T.mor₂ t) ∧
    Function.Exact (partMap T.mor₂ t) (partMap T.mor₃ t) ∧
      Function.Exact (partMap T.mor₃ t) (partMap ((shiftFunctor _ (1 : ℤ)).map T.mor₁) t)

/-- The part of an isomorphism in a degree. -/
def partEquiv {X Y : GradedVectorSpaces k b} (e : X ≅ Y) (t : I) : X.part t ≃ₗ[k] Y.part t :=
  .ofLinearMap (partMap e.hom t) (partMap e.inv t) (congrArg (partMap · t) e.inv_hom_id)
    (congrArg (partMap · t) e.hom_inv_id)

theorem IsExactAt.of_iso {T T' : Triangle (GradedVectorSpaces k b)} (e : T' ≅ T) {t : I}
    (h : IsExactAt T t) : IsExactAt T' t := by
  let e₁ := partEquiv (Triangle.π₁.mapIso e) t
  let e₂ := partEquiv (Triangle.π₂.mapIso e) t
  let e₃ := partEquiv (Triangle.π₃.mapIso e) t
  let e₁' := partEquiv ((shiftFunctor _ (1 : ℤ)).mapIso (Triangle.π₁.mapIso e)) t
  let e₂' := partEquiv ((shiftFunctor _ (1 : ℤ)).mapIso (Triangle.π₂.mapIso e)) t
  have h₁ : partMap T.mor₁ t ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ partMap T'.mor₁ t :=
    congrArg (partMap · t) e.hom.comm₁.symm
  have h₂ : partMap T.mor₂ t ∘ₗ e₂.toLinearMap = e₃.toLinearMap ∘ₗ partMap T'.mor₂ t :=
    congrArg (partMap · t) e.hom.comm₂.symm
  have h₃ : partMap T.mor₃ t ∘ₗ e₃.toLinearMap = e₁'.toLinearMap ∘ₗ partMap T'.mor₃ t :=
    congrArg (partMap · t) e.hom.comm₃.symm
  have h₄ : partMap ((shiftFunctor _ (1 : ℤ)).map T.mor₁) t ∘ₗ e₁'.toLinearMap =
      e₂'.toLinearMap ∘ₗ partMap ((shiftFunctor _ (1 : ℤ)).map T'.mor₁) t :=
    congrArg (partMap · (t + (1 : ℤ) • b)) e.hom.comm₁.symm
  exact ⟨(Function.Exact.iff_of_ladder_linearEquiv h₁ h₂).1 h.1,
    (Function.Exact.iff_of_ladder_linearEquiv h₂ h₃).1 h.2.1,
    (Function.Exact.iff_of_ladder_linearEquiv h₃ h₄).1 h.2.2⟩

section Exact

variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module k U]
  [Module k V] [Module k W] {f : U →ₗ[k] V} {g : V →ₗ[k] W}

theorem exact_neg_left : Function.Exact (-f) g ↔ Function.Exact f g := by
  rw [LinearMap.exact_iff, LinearMap.exact_iff, LinearMap.range_neg]

theorem exact_neg_right : Function.Exact f (-g) ↔ Function.Exact f g := by
  rw [LinearMap.exact_iff, LinearMap.exact_iff, LinearMap.ker_neg]

end Exact

theorem isExactAt_rotate_iff (T : Triangle (GradedVectorSpaces k b)) :
    (∀ t, IsExactAt T t) ↔ ∀ t, IsExactAt T.rotate t := by
  have h (t : I) : IsExactAt T.rotate t ↔ Function.Exact (partMap T.mor₂ t) (partMap T.mor₃ t) ∧
      Function.Exact (partMap T.mor₃ t) (partMap ((shiftFunctor _ (1 : ℤ)).map T.mor₁) t) ∧
        Function.Exact (partMap T.mor₁ (t + (1 : ℤ) • b)) (partMap T.mor₂ (t + (1 : ℤ) • b)) :=
    and_congr_right' (and_congr exact_neg_right exact_neg_left)
  refine ⟨fun hT t => (h t).2 ⟨(hT t).2.1, (hT t).2.2, (hT _).1⟩, fun hT t => ?_⟩
  have h' := ((h (t - (1 : ℤ) • b)).1 (hT _)).2.2
  rw [sub_add_cancel] at h'
  exact ⟨h', ((h t).1 (hT t)).1, ((h t).1 (hT t)).2.1⟩

/-- Four maps of two exact sequences extend to a map of the sequences. -/
theorem exists_linearMap {X Y Z X₁ Y₁ X' Y' Z' X₁' Y₁' : ModuleCat.{u} k} {f : X →ₗ[k] Y}
    {g : Y →ₗ[k] Z} {h : Z →ₗ[k] X₁} {f₁ : X₁ →ₗ[k] Y₁} {f' : X' →ₗ[k] Y'} {g' : Y' →ₗ[k] Z'}
    {h' : Z' →ₗ[k] X₁'} {f₁' : X₁' →ₗ[k] Y₁'} {a : X →ₗ[k] X'} {b : Y →ₗ[k] Y'}
    {a₁ : X₁ →ₗ[k] X₁'} {b₁ : Y₁ →ₗ[k] Y₁'} (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hhf : Function.Exact h f₁) (hfg' : Function.Exact f' g') (hgh' : Function.Exact g' h')
    (hhf' : Function.Exact h' f₁') (h₁ : b ∘ₗ f = f' ∘ₗ a) (h₂ : b₁ ∘ₗ f₁ = f₁' ∘ₗ a₁) :
    ∃ c : Z →ₗ[k] Z', c ∘ₗ g = g' ∘ₗ b ∧ a₁ ∘ₗ h = h' ∘ₗ c := by
  obtain ⟨s, hs⟩ := h'.rangeRestrict.exists_rightInverse_of_surjective h'.range_rangeRestrict
  obtain ⟨σ, hσ⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨π, hπ⟩ := (LinearMap.range g).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hmem (z : Z) : a₁ (h z) ∈ LinearMap.range h' := by
    refine (hhf' _).1 ?_
    rw [← LinearMap.comp_apply, ← h₂, LinearMap.comp_apply, hhf.apply_apply_eq_zero, map_zero]
  let c₀ : Z →ₗ[k] Z' := s ∘ₗ (a₁ ∘ₗ h).codRestrict _ hmem
  have hc₀ (z : Z) : h' (c₀ z) = a₁ (h z) :=
    congrArg Subtype.val (LinearMap.congr_fun hs ⟨a₁ (h z), hmem z⟩)
  let d : Y →ₗ[k] Z' := g' ∘ₗ b - c₀ ∘ₗ g
  have hd (y : Y) (hy : g y = 0) : d y = 0 := by
    obtain ⟨x, rfl⟩ := (hfg y).1 hy
    have hx : b (f x) = f' (a x) := LinearMap.congr_fun h₁ x
    simp [d, hy, hx, hfg'.apply_apply_eq_zero]
  have hd' (y : Y) : h' (d y) = 0 := by
    simp [d, hc₀, hgh.apply_apply_eq_zero, hgh'.apply_apply_eq_zero]
  refine ⟨c₀ + d ∘ₗ σ ∘ₗ π, LinearMap.ext fun y => ?_, LinearMap.ext fun z => ?_⟩
  · have hy : π (g y) = g.rangeRestrict y := LinearMap.congr_fun hπ (g.rangeRestrict y)
    have hy' : g (σ (g.rangeRestrict y)) = g y :=
      congrArg Subtype.val (LinearMap.congr_fun hσ (g.rangeRestrict y))
    have := hd (σ (g.rangeRestrict y) - y) (by rw [map_sub, hy', sub_self])
    rw [map_sub, sub_eq_zero] at this
    simp [hy, this, d]
  · simp [hc₀, hd']

/-- Every homomorphism is part of an exact triangle. -/
theorem exists_isExactAt {X Y : GradedVectorSpaces k b} (f : X ⟶ Y) :
    ∃ (Z : GradedVectorSpaces k b) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
      ∀ t, IsExactAt (Triangle.mk f g h) t := by
  let Z : GradedVectorSpaces k b := fun t => .of k ((Y.part t ⧸ LinearMap.range (partMap f t)) ×
    LinearMap.ker (partMap ((shiftFunctor _ (1 : ℤ)).map f) t))
  let g : Y ⟶ Z := fun t => ModuleCat.ofHom (.prod (LinearMap.range (partMap f t)).mkQ 0)
  let h : Z ⟶ X⟦(1 : ℤ)⟧ := fun t => ModuleCat.ofHom
    ((LinearMap.ker (partMap ((shiftFunctor _ (1 : ℤ)).map f) t)).subtype ∘ₗ .snd _ _ _)
  refine ⟨Z, g, h, fun t => ⟨fun y => ?_, fun z => ?_, fun x => ?_⟩⟩
  · exact (Prod.mk_eq_zero.trans (and_iff_left rfl)).trans (Submodule.Quotient.mk_eq_zero _)
  · refine ⟨fun hz => ?_, fun ⟨y, hy⟩ => hy ▸ rfl⟩
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ z.1
    exact ⟨y, Prod.ext hy (Subtype.ext hz.symm)⟩
  · exact ⟨fun hx => ⟨(0, ⟨x, hx⟩), rfl⟩, fun ⟨z, hz⟩ => hz ▸ z.2.2⟩

theorem isExactAt_contractible (X : GradedVectorSpaces k b) (t : I) :
    IsExactAt (contractibleTriangle X) t := by
  have h0 (x : (0 : GradedVectorSpaces k b).part t) : x = 0 :=
    LinearMap.congr_fun (congrArg (partMap · t) ((isZero_zero _).eq_of_src (𝟙 _) 0)) x
  refine ⟨fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => h0 _⟩,
    fun x => ⟨fun _ => ⟨0, (map_zero _).trans (h0 x).symm⟩, fun _ => rfl⟩,
    fun x => ⟨fun hx => ?_, ?_⟩⟩
  · exact ⟨0, (map_zero _).trans hx.symm⟩
  · rintro ⟨y, rfl⟩
    exact map_zero _

instance : Pretriangulated (GradedVectorSpaces k b) where
  distinguishedTriangles := {T | ∀ t, IsExactAt T t}
  isomorphic_distinguished _ h _ e t := (h t).of_iso e
  contractible_distinguished := isExactAt_contractible
  distinguished_cocone_triangle := exists_isExactAt
  rotate_distinguished_triangle := isExactAt_rotate_iff
  complete_distinguished_triangle_morphism T T' h h' a b comm := by
    choose c hc using fun t => exists_linearMap (h t).1 (h t).2.1 (h t).2.2 (h' t).1 (h' t).2.1
      (h' t).2.2 (congrArg (partMap · t) comm) (congrArg (partMap · (t + (1 : ℤ) • _)) comm)
    exact ⟨ofParts c, hom_ext fun t => (hc t).1, hom_ext fun t => (hc t).2⟩

end GradedVectorSpaces

end ComplementaryLemmas

/-
Objects that are units for the unions with their own endomorphisms.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Indexed
import Canon.Lemmas.CategoryTheory.Twisted.PathSpan
import Canon.Lemmas.CategoryTheory.Twisted.Powers
import Canon.Lemmas.CategoryTheory.Twisted.Units

/-!
# Units for endomorphisms

A unit `v` of a monoidal category is isomorphic to `v ⊗ v`, and the isomorphism turns unions of an
endomorphism with the identity into the endomorphism. This property passes to homotopy pullbacks.

## Main definitions

* `CategoryTheory.DGSymmetricMonoidalCategory.IsSelfUnit`

## Main results

* `CategoryTheory.PathSpan.exists_isSelfUnit`: units of homotopy pullbacks.
-/

universe w v u v₁ u₁ v₂ u₂

noncomputable section

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

namespace DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]

/-- The object `X` is isomorphic to its square, and the isomorphism takes the unions of an
endomorphism and the identity to the endomorphism. -/
def IsSelfUnit (X : C) : Prop :=
  ∃ e : tensorObj X X ≅ X, closedDegZero C e.hom ∧ ∀ f : X ⟶ X,
    tensorHom f (𝟙 X) ≫ e.hom = e.hom ≫ f ∧ tensorHom (𝟙 X) f ≫ e.hom = e.hom ≫ f

variable {X : C}

open StrictUnitalDGSymmetricMonoidalCategory in
theorem isSelfUnit_unit {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
    [ChainDGCategory R A] [StrictUnitalDGSymmetricMonoidalCategory R A] :
    IsSelfUnit (R := R) (unit (R := R) (C := A)) :=
  ⟨eqToIso (unit_tensor _), closedDegZero_eqToHom (unit_tensor (R := R) (unit (R := R) (C := A))),
    fun f => ⟨tensorHom_unit f, unit_tensorHom f⟩⟩

/-- The endomorphisms of a unit commute with those of degree `0`. -/
theorem IsSelfUnit.comm (h : IsSelfUnit (R := R) X) (f : X ⟶ X) {g : X ⟶ X}
    (hg : g ∈ homDeg X X 0) : f ≫ g = g ≫ f := by
  obtain ⟨e, he, h⟩ := h
  rw [← cancel_epi e.hom, ← Category.assoc, ← (h f).1, Category.assoc, ← (h g).2,
    ← Category.assoc, tensorHom_comp_of_right _ _ _ hg, ← Category.assoc e.hom, ← (h g).2,
    Category.assoc, ← (h f).1, ← Category.assoc, tensorHom_comp_of_left _ _ _ (id_mem X),
    Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]

/-- Every isomorphism of a unit with its square is natural. -/
theorem IsSelfUnit.natural (h : IsSelfUnit (R := R) X) {φ : tensorObj X X ≅ X}
    (hφ : closedDegZero C φ.hom) (f : X ⟶ X) : tensorHom f (𝟙 X) ≫ φ.hom = φ.hom ≫ f ∧
      tensorHom (𝟙 X) f ≫ φ.hom = φ.hom ≫ f := by
  obtain ⟨e, he, h'⟩ := id h
  have comm : f ≫ e.inv ≫ φ.hom = (e.inv ≫ φ.hom) ≫ f :=
    h.comm f (comp_mem_of_left (closedDegZero_iso_inv e he).1 hφ.1)
  have h₁ : φ.hom = e.hom ≫ e.inv ≫ φ.hom := (e.hom_inv_id_assoc _).symm
  rw [h₁, reassoc_of% (h' f).1, reassoc_of% (h' f).2, comm, Category.assoc, Category.assoc,
    Category.assoc]
  exact ⟨rfl, rfl⟩

/-- Two isomorphisms of a unit with its square are joined by a closed automorphism. -/
theorem IsSelfUnit.exists_iso (h : IsSelfUnit (R := R) X) {φ ψ : tensorObj X X ≅ X}
    (hφ : closedDegZero C φ.hom) (hψ : closedDegZero C ψ.hom) :
    ∃ a : X ≅ X, closedDegZero C a.hom ∧ φ.hom ≫ a.hom = tensorHom a.hom a.hom ≫ ψ.hom := by
  let a : X ≅ X := ψ.symm ≪≫ φ
  have ha : closedDegZero C a.hom :=
    (closedDegZero C).comp_mem _ _ (closedDegZero_iso_inv _ hψ) hφ
  have h₁ : tensorHom a.hom a.hom = tensorHom a.hom (𝟙 X) ≫ tensorHom (𝟙 X) a.hom := by
    rw [tensorHom_comp_of_left _ _ _ ha.1, Category.id_comp, Category.comp_id]
  refine ⟨a, ha, ?_⟩
  rw [h₁, Category.assoc, (h.natural hψ a.hom).2, reassoc_of% (h.natural hψ a.hom).1]
  simp [a]

theorem IsSelfUnit.of_closedIso {Y : C} (h : ClosedIso X Y) (hX : IsSelfUnit (R := R) X) :
    IsSelfUnit (R := R) Y := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨e, he, h⟩ := hX
  have hi' := closedDegZero_iso_inv i hi
  have := isIso_tensorHom hi' hi'
  have key (f : Y ⟶ Y) : i.inv ≫ i.hom ≫ f ≫ i.inv = f ≫ i.inv := i.inv_hom_id_assoc _
  refine ⟨asIso (tensorHom i.inv i.inv) ≪≫ e ≪≫ i, (closedDegZero C).comp_mem _ _
    (closedDegZero_tensorHom hi' hi') ((closedDegZero C).comp_mem _ _ he hi), fun f => ⟨?_, ?_⟩⟩
  · have h₁ := (h (i.hom ≫ f ≫ i.inv)).1
    show tensorHom f (𝟙 Y) ≫ tensorHom i.inv i.inv ≫ e.hom ≫ i.hom =
      (tensorHom i.inv i.inv ≫ e.hom ≫ i.hom) ≫ f
    have h₂ : tensorHom f (𝟙 Y) ≫ tensorHom i.inv i.inv =
        tensorHom i.inv i.inv ≫ tensorHom (i.hom ≫ f ≫ i.inv) (𝟙 X) := by
      rw [tensorHom_comp_of_right _ _ _ hi'.1, tensorHom_comp_of_right _ _ _ (id_mem X), key,
        Category.id_comp, Category.comp_id]
    rw [reassoc_of% h₂, reassoc_of% h₁]
    simp
  · have h₁ := (h (i.hom ≫ f ≫ i.inv)).2
    show tensorHom (𝟙 Y) f ≫ tensorHom i.inv i.inv ≫ e.hom ≫ i.hom =
      (tensorHom i.inv i.inv ≫ e.hom ≫ i.hom) ≫ f
    have h₂ : tensorHom (𝟙 Y) f ≫ tensorHom i.inv i.inv =
        tensorHom i.inv i.inv ≫ tensorHom (𝟙 X) (i.hom ≫ f ≫ i.inv) := by
      rw [tensorHom_comp_of_right _ _ _ hi'.1, tensorHom_comp_of_left _ _ _ hi'.1, key,
        Category.id_comp, Category.comp_id]
    rw [reassoc_of% h₂, reassoc_of% h₁]
    simp

/-- The image of an isomorphism of an object with its square. -/
theorem ClosedIso.map_square {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
    [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] (F : DGSymmetricMonoidalFunctor R A C)
    [∀ x y, IsIso (F.μ x y)] {a : A} {φ : tensorObj a a ≅ a} (hφ : closedDegZero A φ.hom) :
    closedDegZero C (asIso (F.μ a a) ≪≫ F.mapIso φ).hom :=
  (closedDegZero C).comp_mem _ _ (F.μ_mem a a) (F.closedDegZero_map hφ)

/-- Functors that are onto on the endomorphisms of a unit keep it. -/
theorem IsSelfUnit.map {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
    [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] (F : DGSymmetricMonoidalFunctor R A C)
    [∀ x y, IsIso (F.μ x y)] {a : A} (hF : ∀ f : F.obj a ⟶ F.obj a, ∃ g : a ⟶ a, F.map g = f)
    (h : IsSelfUnit (R := R) a) : IsSelfUnit (R := R) (F.obj a) := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨asIso (F.μ a a) ≪≫ F.mapIso e, ClosedIso.map_square F he, fun f => ?_⟩
  obtain ⟨f, rfl⟩ := hF f
  have h₁ := F.μ_natural f (𝟙 a)
  have h₂ := F.μ_natural (𝟙 a) f
  rw [F.map_id] at h₁ h₂
  show tensorHom (F.map f) (𝟙 (F.obj a)) ≫ F.μ a a ≫ F.map e.hom = (F.μ a a ≫ F.map e.hom) ≫ _ ∧
    tensorHom (𝟙 (F.obj a)) (F.map f) ≫ F.μ a a ≫ F.map e.hom = (F.μ a a ≫ F.map e.hom) ≫ _
  rw [reassoc_of% h₁, reassoc_of% h₂, ← F.map_comp, ← F.map_comp, (h f).1, (h f).2, Category.assoc,
    F.map_comp]
  exact ⟨rfl, rfl⟩

end DGSymmetricMonoidalCategory

/-- The index of a unit is a unit of the category of indices. -/
theorem ObjectFamily.isSelfUnit_index {R : Type w} [CommRing R] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]
    {S : Type u₁} {op : S → S → S} {x : ObjectFamily R C op} {s : S}
    (h : IsSelfUnit (R := R) (x.obj s)) : IsSelfUnit (R := R) (⟨s⟩ : Index x) := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨Index.isoMk (a := tensorObj ⟨s⟩ ⟨s⟩) ((x.iso s s).symm ≪≫ e),
    (closedDegZero C).comp_mem _ _ (x.inv_mem s s) he, fun f => ?_⟩
  show x.union s s s s f (𝟙 (x.obj s)) ≫ (x.iso s s).inv ≫ e.hom = ((x.iso s s).inv ≫ e.hom) ≫ f ∧
    x.union s s s s (𝟙 (x.obj s)) f ≫ (x.iso s s).inv ≫ e.hom = ((x.iso s s).inv ≫ e.hom) ≫ f
  have h₁ := h f
  simp only [x.union_apply, Category.assoc, Iso.hom_inv_id_assoc]
  exact ⟨congrArg _ h₁.1, congrArg _ h₁.2⟩

section Paths

variable {K : Type w} [Field K] [CharZero K] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear K C] [ChainDGCategory K C] [DGSymmetricMonoidalCategory K C]

open PathForm in
/-- A constant isomorphism of a unit with its square is natural for paths of endomorphisms. -/
theorem PathCategory.natural_of_isSelfUnit {X : PathCategory K C} (h : IsSelfUnit (R := K) X.obj)
    {φ : tensorObj X.obj X.obj ≅ X.obj} (hφ : closedDegZero C φ.hom) (γ : X ⟶ X) :
    tensorHom γ (𝟙 X) ≫ (constHom φ.hom : tensorObj X X ⟶ X) = constHom φ.hom ≫ γ ∧
      tensorHom (𝟙 X) γ ≫ (constHom φ.hom : tensorObj X X ⟶ X) = constHom φ.hom ≫ γ := by
  have h₁ (t : K) : value t (𝟙 X) = 𝟙 X.obj := value_id X t
  have h₂ (t : K) : value t (constHom φ.hom : tensorObj X X ⟶ X) = φ.hom := value_const t φ.hom
  have h₃ (t : K) : parity _ _ (value t (constHom φ.hom : tensorObj X X ⟶ X)) = φ.hom := by
    rw [h₂]
    exact parity_of_zero hφ.1
  refine ⟨PathForm.ext (fun t => ?_) fun t => ?_, PathForm.ext (fun t => ?_) fun t => ?_⟩
  · refine (congrArg₂ (tensorHom (value t γ) · ≫ ·) (h₁ t) (h₂ t)).trans ?_
    exact (h.natural hφ _).1.trans (congrArg (· ≫ value t γ) (h₂ t)).symm
  · show tensorHom (value t γ) (value t (𝟙 X)) ≫ (0 : _ ⟶ X.obj) +
        (tensorHom (parity _ _ (value t γ)) 0 + tensorHom (speed t γ) (value t (𝟙 X))) ≫
          parity _ _ (value t (constHom φ.hom : tensorObj X X ⟶ X)) =
      value t (constHom φ.hom : tensorObj X X ⟶ X) ≫ speed t γ + 0 ≫ parity _ _ (value t γ)
    rw [h₁, h₃, h₂, Limits.comp_zero, map_zero, zero_add, zero_add, Limits.zero_comp, add_zero]
    exact (h.natural hφ _).1
  · refine (congrArg₂ (tensorHom · (value t γ) ≫ ·) (h₁ t) (h₂ t)).trans ?_
    exact (h.natural hφ _).2.trans (congrArg (· ≫ value t γ) (h₂ t)).symm
  · show tensorHom (value t (𝟙 X)) (value t γ) ≫ (0 : _ ⟶ X.obj) +
        (tensorHom (parity _ _ (value t (𝟙 X))) (speed t γ) + tensorHom 0 (value t γ)) ≫
          parity _ _ (value t (constHom φ.hom : tensorObj X X ⟶ X)) =
      value t (constHom φ.hom : tensorObj X X ⟶ X) ≫ speed t γ + 0 ≫ parity _ _ (value t γ)
    rw [h₁, h₃, h₂, parity_of_zero (id_mem X.obj), Limits.comp_zero, map_zero,
      LinearMap.zero_apply, zero_add, add_zero, Limits.zero_comp, add_zero]
    exact (h.natural hφ _).2

end Paths

namespace PathSpan

variable {K : Type w} [Field K] [CharZero K] {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  [Linear K A] [ChainDGCategory K A] [DGSymmetricMonoidalCategory K A] {B : Type u₂}
  [Category.{v₂} B] [Preadditive B] [Linear K B] [ChainDGCategory K B]
  [DGSymmetricMonoidalCategory K B] {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]
  [ChainDGCategory K C] [DGSymmetricMonoidalCategory K C] {F : DGSymmetricMonoidalFunctor K A C}
  {G : DGSymmetricMonoidalFunctor K B C} [∀ x y, IsIso (F.μ x y)] [∀ x y, IsIso (G.μ x y)]

/-- Two units with isomorphic images underlie a unit of a homotopy pullback. -/
theorem exists_isSelfUnit {a : A} {b : B} (ha : IsSelfUnit (R := K) a) (hb : IsSelfUnit (R := K) b)
    (h : ClosedIso (F.obj a) (G.obj b)) (hu : IsSelfUnit (R := K) (G.obj b)) :
    ∃ (e : F.obj a ≅ G.obj b) (he : closedDegZero C e.hom),
      IsSelfUnit (R := K) (ofIso e he : PathSpan F G) := by
  obtain ⟨φ, hφ, ha⟩ := ha
  obtain ⟨ψ, hψ, hb⟩ := hb
  have hu' := hu.of_closedIso h.symm
  obtain ⟨e, he⟩ := h
  let φ' := asIso (F.μ a a) ≪≫ F.mapIso φ
  have hφ' : closedDegZero C φ'.hom := ClosedIso.map_square F hφ
  have he' := isIso_tensorHom he he
  let e₂ := asIso (tensorHom e.hom e.hom)
  have he₂ : closedDegZero C e₂.hom := closedDegZero_tensorHom he he
  obtain ⟨c, hc, h⟩ := hu.exists_iso (φ := e₂.symm ≪≫ φ' ≪≫ e)
    ((closedDegZero C).comp_mem _ _ (closedDegZero_iso_inv _ he₂)
      ((closedDegZero C).comp_mem _ _ hφ' he)) (ClosedIso.map_square G hψ)
  refine ⟨e ≪≫ c, (closedDegZero C).comp_mem _ _ he hc, isoMk φ' φ ψ ?_ ?_,
    closedDegZero_isoMk hφ' hφ hψ, fun f => ?_⟩
  · show (F.μ a a ≫ F.map φ.hom) ≫ 𝟙 _ = (tensorHom (𝟙 _) (𝟙 _) ≫ F.μ a a) ≫ F.map φ.hom
    rw [tensorHom_id, Category.comp_id, Category.id_comp]
  · show (F.μ a a ≫ F.map φ.hom) ≫ e.hom ≫ c.hom =
      (tensorHom (e.hom ≫ c.hom) (e.hom ≫ c.hom) ≫ G.μ b b) ≫ G.map ψ.hom
    have h' : e₂.hom ≫ (e₂.symm ≪≫ φ' ≪≫ e).hom ≫ c.hom =
        tensorHom e.hom e.hom ≫ tensorHom c.hom c.hom ≫ G.μ b b ≫ G.map ψ.hom := congrArg _ h
    rw [← tensorHom_comp_of_left _ _ _ he.1, Category.assoc, Category.assoc, Category.assoc, ← h']
    simp [φ']
  · have hm := PathCategory.natural_of_isSelfUnit hu' hφ' (midHom _ _ f)
    exact ⟨hom_ext hm.1 (ha (leftHom _ _ f)).1 (hb (rightHom _ _ f)).1,
      hom_ext hm.2 (ha (leftHom _ _ f)).2 (hb (rightHom _ _ f)).2⟩

end PathSpan

end CategoryTheory

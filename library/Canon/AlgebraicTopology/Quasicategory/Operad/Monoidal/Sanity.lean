import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal
import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.SymmetricMonoidal
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for the category of operators of a symmetric monoidal category

For sets and their products composition in `C^⊗` rearranges the coordinates, and in general an
exchange of two objects acts by the braiding. Morphisms out of `[X₁, …, Xₙ]` correspond to
morphisms out of the tensor products over the fibres, a morphism over an identity is a family of
morphisms of `C`, and the empty sequence is a terminal object. The nerve of `C^⊗` is a symmetric
monoidal ∞-category.
-/

namespace ComplementaryLemmas.SymmetricOperatorsTest

noncomputable section

universe v w

open CategoryTheory MonoidalCategory SymmetricCoherence SymmetricOperators

/-- The map `⟨3⟩ ⟶ ⟨2⟩` that sends the first and the third element to the first. -/
def outer : FinPointed.of 3 ⟶ FinPointed.of 2 := FinPointed.ofPartial ![some 0, some 1, some 0]

/-- The morphism with a given map of indices and given components. -/
def hom {C : Type w} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {n m : ℕ}
    (f : FinPointed.of n ⟶ FinPointed.of m) {X : Fin n → C} {Y : Fin m → C}
    (u : ∀ j, fibreTensor f X j ⟶ Y j) : (⟨n, X⟩ : SymmetricOperators C) ⟶ ⟨m, Y⟩ :=
  ⟨f, u⟩

/-- For sets: a map `u₀ : X₀ × X₂ → Y₀` and a map `u₁ : X₁ → Y₁`, followed by `w : Y₀ × Y₁ → Z`,
give the map `(x, y, z) ↦ w (u₀ (x, z), u₁ y)`. -/
theorem comp_types (X : Fin 3 → Type v) (Y : Fin 2 → Type v) (Z : Fin 1 → Type v)
    (u : ∀ j, fibreTensor outer X j ⟶ Y j)
    (w : ∀ j, fibreTensor (FinPointed.fold 2) Y j ⟶ Z j) (x : X 0) (y : X 1) (z : X 2) :
    (hom outer u ≫ hom (FinPointed.fold 2) w).comp 0 (x, (y, (z, PUnit.unit))) =
      w 0 (u 0 (x, (z, PUnit.unit)), (u 1 (y, PUnit.unit), PUnit.unit)) := by
  let φ : fibreTensor (outer ≫ FinPointed.fold 2) X 0 ⟶
      fibreTensor (FinPointed.fold 2) (fibreTensor outer X) 0 :=
    ↾fun p : X 0 × X 1 × X 2 × PUnit =>
      ((p.1, (p.2.2.1, PUnit.unit)), ((p.2.1, PUnit.unit), PUnit.unit))
  have h : φ = (regroup outer (FinPointed.fold 2) X 0).hom :=
    eq_regroup ⟨.cons 0 (.swap 1 2 []), by
      ext p
      rfl⟩
  exact congrArg (fun f : fibreTensor (outer ≫ FinPointed.fold 2) X 0 ⟶ _ =>
    (f ≫ listTensorMap u _ ≫ w 0) (x, (y, (z, PUnit.unit)))) h.symm

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] {n m l : ℕ}

/-- A tensor product of identities is an identity. -/
theorem listTensorMap_id {ι : Type*} (X : ι → C) (L : List ι) :
    listTensorMap (fun i => 𝟙 (X i)) L = 𝟙 (listTensor X L) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    exact (congrArg (𝟙 (X i) ⊗ₘ ·) ih).trans (id_tensorHom_id (X i) (listTensor X L))

variable [SymmetricCategory C]

/-- The morphism from `[X₁, …, Xₙ]` to the tensor products over the fibres of `f`. -/
def toFibres (f : FinPointed.of n ⟶ FinPointed.of m) (X : Fin n → C) :
    (⟨n, X⟩ : SymmetricOperators C) ⟶ ⟨m, fibreTensor f X⟩ :=
  ⟨f, fun _ => 𝟙 _⟩

/-- After the morphism to the tensor products over the fibres a morphism `⟨g, d⟩` has the
components `d`, up to the canonical isomorphisms. -/
theorem toFibres_comp (f : FinPointed.of n ⟶ FinPointed.of m)
    (g : FinPointed.of m ⟶ FinPointed.of l) (X : Fin n → C) (Z : Fin l → C)
    (d : ∀ s, fibreTensor g (fibreTensor f X) s ⟶ Z s) :
    toFibres f X ≫ (⟨g, d⟩ : (⟨m, fibreTensor f X⟩ : SymmetricOperators C) ⟶ ⟨l, Z⟩) =
      ⟨f ≫ g, fun s => (regroup f g X s).hom ≫ d s⟩ := by
  refine Hom.ext rfl (heq_of_eq (funext fun s => ?_))
  change (regroup f g X s).hom ≫ listTensorMap (fun _ => 𝟙 _) _ ≫ d s = _
  rw [listTensorMap_id, Category.id_comp]

/-- Exchanging two objects and then multiplying them is the braiding, up to unitors. -/
theorem toFibres_swap_comp (X : Fin 2 → C) :
    (toFibres FinPointed.swap X ≫ toFibres (FinPointed.fold 2) _).comp 0 =
      (X 0 ◁ (ρ_ (X 1)).hom) ≫ (β_ (X 0) (X 1)).hom ≫
        ((ρ_ (X 1)).inv ⊗ₘ ((ρ_ (X 0)).inv ≫ (ρ_ (X 0 ⊗ 𝟙_ C)).inv)) := by
  change (regroup _ _ X 0).hom ≫ listTensorMap (fun _ => 𝟙 _) _ ≫ 𝟙 _ = _
  rw [listTensorMap_id, Category.comp_id]
  exact (Category.comp_id _).trans (regroup_swap X)

/-- `C^⊗ ⥤ Fin∗` has the lifting property of a symmetric monoidal category: a morphism out of
`[X₁, …, Xₙ]` over `f ≫ g` is one over `g` out of the tensor products over the fibres of `f`. -/
theorem existsUnique_factor (f : FinPointed.of n ⟶ FinPointed.of m)
    (g : FinPointed.of m ⟶ FinPointed.of l) (X : Fin n → C) (Z : Fin l → C)
    (h : (⟨n, X⟩ : SymmetricOperators C) ⟶ ⟨l, Z⟩) (hh : h.base = f ≫ g) :
    ∃! k : (⟨m, fibreTensor f X⟩ : SymmetricOperators C) ⟶ ⟨l, Z⟩,
      k.base = g ∧ toFibres f X ≫ k = h := by
  obtain ⟨b, c⟩ := h
  obtain rfl : b = f ≫ g := hh
  refine ⟨⟨g, fun s => (regroup f g X s).inv ≫ c s⟩, ⟨rfl, ?_⟩, ?_⟩
  · rw [toFibres_comp]
    simp only [Iso.hom_inv_id_assoc]
  · rintro ⟨b', d⟩ ⟨hb, hd⟩
    obtain rfl : b' = g := hb
    rw [toFibres_comp] at hd
    have e := eq_of_heq (Hom.mk.inj hd).2
    exact Hom.ext rfl (heq_of_eq (funext fun s =>
      ((regroup f b' X s).inv_hom_id_assoc (d s)).symm.trans
        (congrArg ((regroup f b' X s).inv ≫ ·) (congrFun e s))))

/-- A morphism `[X₁, …, Xₙ] ⟶ [Y₁, …, Yₙ]` of `C^⊗` over the identity is a family of morphisms
`Xᵢ ⟶ Yᵢ` of `C`. -/
theorem bijective_overId (X Y : Fin n → C) :
    Function.Bijective fun φ : ∀ i, X i ⟶ Y i =>
      (⟨⟨𝟙 _, fun i => fibreTensorIdHom X i ≫ φ i⟩, rfl⟩ :
        {h : (⟨n, X⟩ : SymmetricOperators C) ⟶ ⟨n, Y⟩ // h.base = 𝟙 (FinPointed.of n)}) := by
  have hX (i : Fin n) : IsIso (fibreTensorIdHom X i) := by
    have h {A B D : C} (e : A = B) (f : B ≅ D) : IsIso (eqToHom e ≫ f.hom) := inferInstance
    exact h _ (ρ_ (X i))
  constructor
  · intro φ ψ h
    have e := eq_of_heq (Hom.mk.inj (congrArg Subtype.val h)).2
    exact funext fun i => (cancel_epi (fibreTensorIdHom X i)).1 (congrFun e i)
  · rintro ⟨⟨b, c⟩, hb⟩
    obtain rfl : b = 𝟙 _ := hb
    refine ⟨fun i => inv (fibreTensorIdHom X i) ≫ c i, Subtype.ext ?_⟩
    exact Hom.ext rfl (heq_of_eq (funext fun i =>
      IsIso.hom_inv_id_assoc (fibreTensorIdHom X i) (c i)))

/-- From every sequence there is exactly one morphism to the empty sequence: the one that uses none
of the objects. -/
theorem nonempty_isTerminal_nil (X : Fin 0 → C) :
    Nonempty (Limits.IsTerminal (⟨0, X⟩ : SymmetricOperators C)) := by
  refine ⟨Limits.IsTerminal.ofUniqueHom (fun _ => ⟨FinPointed.ofPartial fun _ => none, finZeroElim⟩)
    fun Y f => ?_⟩
  obtain ⟨b, c⟩ := f
  obtain rfl : b = FinPointed.ofPartial fun _ => none := InducedCategory.Hom.ext
    (Pointed.Hom.ext (funext fun _ => Subsingleton.elim (α := Option (Fin 0)) _ _))
  exact Hom.ext rfl (heq_of_eq (funext finZeroElim))

variable (C) in
/-- **The nerve of `C^⊗` is a symmetric monoidal ∞-category.** -/
theorem isSymmetricMonoidalInfinityCategory_nerve :
    SSet.IsSymmetricMonoidalInfinityCategory (OperatorNerve.projection (forget C)) :=
  OperatorNerve.isSymmetricMonoidalInfinityCategory C

end

end ComplementaryLemmas.SymmetricOperatorsTest

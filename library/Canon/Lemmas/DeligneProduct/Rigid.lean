/-
Duals in a Deligne product: the tensor product of a Deligne product of two rigid categories
is additive in each variable, and the Deligne product is rigid.
-/
import Canon.Lemmas.CategoryTheory.ExactPairingBiproduct
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.TensorCat.DeligneProductPremodular

/-!
# Duals in a Deligne product

Let `C` and `D` be rigid monoidal `k`-linear categories with finite direct sums, and let a
monoidal functor `T : C × D ⥤ E` exhibit the monoidal `k`-linear category `E` as their Deligne
product (`TensorCat.IsDeligneProduct`).  Nothing is assumed on the tensor product of `E`.

* `TensorCat.IsDeligneProduct.exists_retract`: every object of `E` is a retract of an object
  `T (X, Y)`.
* `TensorCat.IsDeligneProduct.monoidalPreadditiveB`: the tensor product of `E` is additive in
  each variable.  Tensoring with `T (X, Y)`, an object with duals, is a left adjoint, and
  tensoring with a retract of it is a retract of that functor.
* `TensorCat.IsDeligneProduct.nonempty_rigidCategory`: the category `E` is rigid.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u₁ u₂ u₃

namespace TensorCat

namespace IsDeligneProduct

section Retract

variable {E : Type u₃} [Category.{v} E] [MonoidalCategory E]

/-- Whiskering on the left by a retract `Z` of `W` is whiskering by `W` between the two
morphisms of the retraction. -/
theorem whiskerLeft_eq_of_retract {Z W : E} (p : Z ⟶ W) (q : W ⟶ Z) (h : p ≫ q = 𝟙 Z)
    {A B : E} (f : A ⟶ B) : Z ◁ f = p ▷ A ≫ W ◁ f ≫ q ▷ B := by
  rw [← whisker_exchange_assoc, ← comp_whiskerRight, h, id_whiskerRight, Category.comp_id]

/-- Whiskering on the right by a retract `Z` of `W` is whiskering by `W` between the two
morphisms of the retraction. -/
theorem whiskerRight_eq_of_retract {Z W : E} (p : Z ⟶ W) (q : W ⟶ Z) (h : p ≫ q = 𝟙 Z)
    {A B : E} (f : A ⟶ B) : f ▷ Z = A ◁ p ≫ f ▷ W ≫ B ◁ q := by
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, h,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

variable [Preadditive E] [HasBinaryBiproducts E]

/-- Tensoring on the left with an object that has a left dual is an additive functor. -/
theorem tensorLeft_additive_of_exactPairing (W' W : E) [ExactPairing W' W] :
    (tensorLeft W).Additive := by
  have : (tensorLeft W).IsLeftAdjoint := ⟨_, ⟨tensorLeftAdjunction W' W⟩⟩
  exact additive_of_isLeftAdjoint _

/-- Tensoring on the right with an object that has a right dual is an additive functor. -/
theorem tensorRight_additive_of_exactPairing (W W' : E) [ExactPairing W W'] :
    (tensorRight W).Additive := by
  have : (tensorRight W).IsLeftAdjoint := ⟨_, ⟨tensorRightAdjunction W W'⟩⟩
  exact additive_of_isLeftAdjoint _

end Retract

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

/-- A functor exhibiting a Deligne product carries a pair of morphisms whose first member is
zero to zero. -/
theorem map_zero_left (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D} (g : Y ⟶ Y') :
    T.map (Prod.mkHom (0 : X ⟶ X') g) = 0 := by
  obtain ⟨B, hB⟩ := h.exists_bilinear X X' Y Y'
  rw [← hB, map_zero, LinearMap.zero_apply]

/-- Every object of a Deligne product of two categories with finite direct sums is a retract
of an object `T (X, Y)`. -/
theorem exists_retract [HasFiniteBiproducts C] [HasFiniteBiproducts D]
    (h : IsDeligneProduct k T) (Z : E) :
    ∃ (X : C) (Y : D) (p : Z ⟶ T.obj (X, Y)) (q : T.obj (X, Y) ⟶ Z), p ≫ q = 𝟙 Z := by
  classical
  obtain ⟨n, X, Y, π, ι, hπι⟩ := h.exists_sum_comp_eq_id Z
  refine ⟨⨁ X, ⨁ Y, ∑ i, π i ≫ T.map (Prod.mkHom (biproduct.ι X i) (biproduct.ι Y i)),
    ∑ j, T.map (Prod.mkHom (biproduct.π X j) (biproduct.π Y j)) ≫ ι j, ?_⟩
  rw [Preadditive.sum_comp, ← hπι]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · have h1 : Prod.mkHom (biproduct.ι X i) (biproduct.ι Y i) ≫
        Prod.mkHom (biproduct.π X i) (biproduct.π Y i) = 𝟙 (X i, Y i) :=
      Prod.ext (biproduct.ι_π_self X i) (biproduct.ι_π_self Y i)
    rw [Category.assoc, ← T.map_comp_assoc, h1, T.map_id, Category.id_comp]
  · intro j _ hj
    have h1 : Prod.mkHom (biproduct.ι X i) (biproduct.ι Y i) ≫
        Prod.mkHom (biproduct.π X j) (biproduct.π Y j) =
        Prod.mkHom (0 : X i ⟶ X j) (biproduct.ι Y i ≫ biproduct.π Y j) :=
      Prod.ext (biproduct.ι_π_ne X (Ne.symm hj)) rfl
    rw [Category.assoc, ← T.map_comp_assoc, h1, h.map_zero_left, zero_comp, comp_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

variable [MonoidalCategory C] [RigidCategory C] [HasFiniteBiproducts C]
  [MonoidalCategory D] [RigidCategory D] [HasFiniteBiproducts D] [MonoidalCategory E]

/-- **The tensor product of a Deligne product is additive.**  Let a monoidal functor
`T : C × D ⥤ E` exhibit `E` as the Deligne product of two rigid monoidal linear categories
with finite direct sums.  Then the tensor product of `E` is additive in each variable. -/
theorem monoidalPreadditiveB [T.Monoidal] (h : IsDeligneProduct k T) : MonoidalPreadditive E := by
  have := h.hasFiniteBiproducts
  have : HasBinaryBiproducts E := hasBinaryBiproducts_of_finite_biproducts E
  have hL : ∀ (X : C) (Y : D), (tensorLeft (T.obj (X, Y))).Additive := fun X Y => by
    let _ : ExactPairing (C := C × D) ((ᘁX : C), (ᘁY : D)) (X, Y) :=
      prodExactPairing (ᘁX : C) X (ᘁY : D) Y
    let _ := Functor.Monoidal.mapExactPairing T ((ᘁX : C), (ᘁY : D)) (X, Y)
    exact tensorLeft_additive_of_exactPairing (T.obj ((ᘁX : C), (ᘁY : D))) _
  have hR : ∀ (X : C) (Y : D), (tensorRight (T.obj (X, Y))).Additive := fun X Y => by
    let _ : ExactPairing (C := C × D) (X, Y) ((Xᘁ : C), (Yᘁ : D)) :=
      prodExactPairing X (Xᘁ : C) Y (Yᘁ : D)
    let _ := Functor.Monoidal.mapExactPairing T (X, Y) ((Xᘁ : C), (Yᘁ : D))
    exact tensorRight_additive_of_exactPairing _ (T.obj ((Xᘁ : C), (Yᘁ : D)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Z A B
    obtain ⟨X, Y, p, q, hpq⟩ := h.exists_retract Z
    have := hL X Y
    rw [whiskerLeft_eq_of_retract p q hpq]
    have h0 : T.obj (X, Y) ◁ (0 : A ⟶ B) = 0 := (tensorLeft (T.obj (X, Y))).map_zero A B
    rw [h0, zero_comp, comp_zero]
  · intro Z A B
    obtain ⟨X, Y, p, q, hpq⟩ := h.exists_retract Z
    have := hR X Y
    rw [whiskerRight_eq_of_retract p q hpq]
    have h0 : (0 : A ⟶ B) ▷ T.obj (X, Y) = 0 := (tensorRight (T.obj (X, Y))).map_zero A B
    rw [h0, zero_comp, comp_zero]
  · intro Z A B f g
    obtain ⟨X, Y, p, q, hpq⟩ := h.exists_retract Z
    have := hL X Y
    rw [whiskerLeft_eq_of_retract p q hpq, whiskerLeft_eq_of_retract p q hpq f,
      whiskerLeft_eq_of_retract p q hpq g]
    have h0 : T.obj (X, Y) ◁ (f + g) = T.obj (X, Y) ◁ f + T.obj (X, Y) ◁ g :=
      (tensorLeft (T.obj (X, Y))).map_add
    rw [h0, Preadditive.add_comp, Preadditive.comp_add]
  · intro Z A B f g
    obtain ⟨X, Y, p, q, hpq⟩ := h.exists_retract Z
    have := hR X Y
    rw [whiskerRight_eq_of_retract p q hpq, whiskerRight_eq_of_retract p q hpq f,
      whiskerRight_eq_of_retract p q hpq g]
    have h0 : (f + g) ▷ T.obj (X, Y) = f ▷ T.obj (X, Y) + g ▷ T.obj (X, Y) :=
      (tensorRight (T.obj (X, Y))).map_add
    rw [h0, Preadditive.add_comp, Preadditive.comp_add]

/-- **A Deligne product of rigid categories is rigid.**  Let a monoidal functor
`T : C × D ⥤ E` exhibit `E` as the Deligne product of two rigid monoidal linear categories
with finite direct sums.  Then `E` is rigid: the objects `T (X, Y)` have the duals
`T (Xᘁ, Yᘁ)` and `T (ᘁX, ᘁY)`, and every object is a finite direct sum of such objects. -/
theorem nonempty_rigidCategory [T.Monoidal] (h : IsDeligneProduct k T) :
    Nonempty (RigidCategory E) := by
  have := h.hasFiniteBiproducts
  have := h.monoidalPreadditiveB
  refine nonempty_rigidCategory_of_decomposition (fun p : C × D => T.obj p) (fun p => ?_)
    (fun p => ?_) fun Z => ?_
  · let _ : ExactPairing (C := C × D) p ((p.1ᘁ : C), (p.2ᘁ : D)) :=
      prodExactPairing p.1 (p.1ᘁ : C) p.2 (p.2ᘁ : D)
    exact ⟨{ rightDual := T.obj ((p.1ᘁ : C), (p.2ᘁ : D))
             exact := Functor.Monoidal.mapExactPairing T p ((p.1ᘁ : C), (p.2ᘁ : D)) }⟩
  · let _ : ExactPairing (C := C × D) ((ᘁp.1 : C), (ᘁp.2 : D)) p :=
      prodExactPairing (ᘁp.1 : C) p.1 (ᘁp.2 : D) p.2
    exact ⟨{ leftDual := T.obj ((ᘁp.1 : C), (ᘁp.2 : D))
             exact := Functor.Monoidal.mapExactPairing T ((ᘁp.1 : C), (ᘁp.2 : D)) p }⟩
  · obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_biproduct Z
    refine ⟨n, fun i => (X i, Y i), fun i => b.ι i ≫ e.hom, fun i => e.inv ≫ b.π i,
      fun i => ?_, fun i j hij => ?_, ?_⟩
    · rw [Category.assoc, Iso.hom_inv_id_assoc, b.ι_π, dif_pos rfl]
      rfl
    · rw [Category.assoc, Iso.hom_inv_id_assoc, b.ι_π, dif_neg hij]
    · have h1 : ∀ i, (e.inv ≫ b.π i) ≫ b.ι i ≫ e.hom = e.inv ≫ (b.π i ≫ b.ι i) ≫ e.hom :=
        fun i => by simp only [Category.assoc]
      rw [Finset.sum_congr rfl fun i _ => h1 i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        IsBilimit.total hb, Category.id_comp, Iso.inv_hom_id]

end IsDeligneProduct

end TensorCat

import Canon.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.ObjectProperty.Shift

universe v u

namespace CategoryTheory

open Limits Pretriangulated

namespace Pretriangulated

section Exact

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]
  [Preadditive E] [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated E]

set_option backward.isDefEq.respectTransparency false in
variable (C) in
/-- The identity functor with `τ` the identity transformation is an exact pair.
Catalogue: ht-def-exact-functor-3. -/
theorem isExactPair_id :
    IsExactPair (𝟭 C) (Iso.refl (shiftFunctor C (1 : ℤ) ⋙ 𝟭 C)) := fun T hT =>
  isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by dsimp; simp only [Triangle.mk_mor₁, Category.comp_id, Category.id_comp])
      (by dsimp; simp only [Triangle.mk_mor₂, Category.comp_id, Category.id_comp])
      (by dsimp; simp only [Triangle.mk_mor₃, Category.comp_id, Functor.map_id,
        Category.id_comp]))

/-- Agreement: for a functor commuting with the shift in Mathlib's sense, `(F, F.commShiftIso 1)`
is an exact pair exactly when `F` is a triangulated functor in Mathlib's sense.
Catalogue: ht-def-exact-functor-3. -/
theorem isExactPair_commShiftIso_iff (F : C ⥤ D) [F.CommShift ℤ] :
    IsExactPair F (F.commShiftIso (1 : ℤ)) ↔ F.IsTriangulated :=
  ⟨fun h => ⟨fun T hT => h T hT⟩, fun _ T hT => F.map_distinguished T hT⟩

set_option backward.isDefEq.respectTransparency false in
/-- Characterisation: a contravariant exact pair `(F, ψ)` followed by an exact pair `(G, τ)` is a
contravariant exact pair, with `ψ'_A = G ψ_A ≫ τ_{F(ΣA)}`.
Catalogue: ht-def-contravariant-exact-functor. -/
theorem IsContravariantExactPair.comp {F : Cᵒᵖ ⥤ D}
    {ψ : F ≅ (shiftFunctor C (1 : ℤ)).op ⋙ F ⋙ shiftFunctor D (1 : ℤ)}
    (hF : IsContravariantExactPair F ψ) {G : D ⥤ E}
    {τ : shiftFunctor D (1 : ℤ) ⋙ G ≅ G ⋙ shiftFunctor E (1 : ℤ)} (hG : IsExactPair G τ) :
    IsContravariantExactPair (F ⋙ G)
      (Functor.isoWhiskerRight ψ G ≪≫
        Functor.isoWhiskerLeft ((shiftFunctor C (1 : ℤ)).op ⋙ F) τ) := by
  intro T hT
  have h := hG _ (hF T hT)
  change Triangle.mk (G.map (F.map T.mor₃.op)) (G.map (F.map T.mor₂.op))
    (G.map (F.map T.mor₁.op ≫ ψ.hom.app (Opposite.op T.obj₁)) ≫ τ.hom.app _) ∈ distTriang E at h
  rw [G.map_comp, Category.assoc] at h
  exact h

section Opposite

open Pretriangulated.Opposite

variable (C) in
/-- The natural isomorphism `op A ≅ (op (A⟦1⟧))⟦1⟧` in `Cᵒᵖ` which is the
NEGATIVE of the inverse counit of Mathlib's `opShiftFunctorEquivalence C 1`. -/
noncomputable def opNegShiftIso :
    𝟭 Cᵒᵖ ≅ (shiftFunctor C (1 : ℤ)).op ⋙ 𝟭 Cᵒᵖ ⋙ shiftFunctor Cᵒᵖ (1 : ℤ) :=
  NatIso.ofComponents (fun X =>
    { hom := -(opShiftFunctorEquivalence C 1).counitIso.inv.app X
      inv := -(opShiftFunctorEquivalence C 1).counitIso.hom.app X
      hom_inv_id := by
        simp only [Functor.id_obj, Functor.comp_obj, Functor.op_obj,
          opShiftFunctorEquivalence_inverse, opShiftFunctorEquivalence_functor,
          Preadditive.comp_neg, Preadditive.neg_comp, Iso.inv_hom_id_app, neg_neg]
      inv_hom_id := by
        simp only [Functor.id_obj, Functor.comp_obj, Functor.op_obj,
          opShiftFunctorEquivalence_inverse, opShiftFunctorEquivalence_functor,
          Preadditive.comp_neg, Preadditive.neg_comp, Iso.hom_inv_id_app, neg_neg] })
    (fun f => by
      simp only [Functor.id_map, Functor.comp_map, Preadditive.comp_neg, Preadditive.neg_comp,
        neg_inj]
      exact opShiftFunctorEquivalence_counitIso_inv_naturality 1 f)

set_option backward.isDefEq.respectTransparency false in
variable (C) in
/-- Example, sign-sensitive: the identity of `Cᵒᵖ`, viewed as a contravariant functor
from `C` to `Cᵒᵖ` with Mathlib's opposite triangulation, is a contravariant exact pair for `ψ`
the negative of the canonical isomorphism `op A ≅ (op (A⟦1⟧))⟦1⟧`.
Catalogue: ht-def-contravariant-exact-functor. -/
theorem isContravariantExactPair_id_op :
    IsContravariantExactPair (𝟭 Cᵒᵖ) (opNegShiftIso C) := by
  intro T hT
  rw [mem_distTriang_op_iff]
  change Triangle.mk T.mor₂ T.mor₃
    (((opShiftFunctorEquivalence C 1).unitIso.inv.app (Opposite.op (T.obj₁⟦(1 : ℤ)⟧))).unop ≫
      (T.mor₁.op ≫ (opNegShiftIso C).hom.app (Opposite.op T.obj₁)).unop⟦(1 : ℤ)⟧') ∈ distTriang C
  have hψ : (opNegShiftIso C).hom.app (Opposite.op T.obj₁) =
      -(opShiftFunctorEquivalence C 1).counitIso.inv.app (Opposite.op T.obj₁) := rfl
  rw [hψ, unop_comp, Quiver.Hom.unop_op, unop_neg, Preadditive.neg_comp, Functor.map_neg,
    Functor.map_comp, shift_unop_opShiftFunctorEquivalence_counitIso_inv_app,
    Preadditive.comp_neg, ← Category.assoc, ← unop_comp, Iso.hom_inv_id_app, unop_id]
  erw [Category.id_comp]
  exact rot_of_distTriang _ hT

end Opposite

end Exact

section Mate

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]

/-- Agreement: the mate of `τ : F ∘ Σ ⟶ Σ ∘ F` along `F ⊣ G` (Mathlib's `mateEquiv adj adj`) has
Schwede's components `τ̂_X = η_{Σ G X} ≫ G(τ_{G X}) ≫ G(Σ ε_X)`.
Catalogue: ht-con-adjoint-transformation-of-a-natural-transformation-f-f. -/
theorem mateEquiv_shift_app {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (τ : shiftFunctor C (1 : ℤ) ⋙ F ⟶ F ⋙ shiftFunctor D (1 : ℤ)) (X : D) :
    (mateEquiv adj adj (TwoSquare.mk _ _ _ _ τ)).natTrans.app X =
      adj.unit.app ((G.obj X)⟦(1 : ℤ)⟧) ≫ G.map (τ.app (G.obj X)) ≫
        G.map ((adj.counit.app X)⟦(1 : ℤ)⟧') := by
  simp only [Functor.comp_obj, mateEquiv_apply, NatTrans.comp_app, Functor.id_obj,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.leftUnitor_hom_app, Category.comp_id, Category.id_comp]

end Mate

end Pretriangulated

section Generators

variable {C : Type u} [Category.{v} C]

section Zero

variable [HasZeroMorphisms C] [HasShift C ℤ]

/-- Degenerate case: the empty class is a class of weak generators exactly when every object
is a zero object.
Catalogue: ht-def-weak-generator. -/
theorem ObjectProperty.isWeakGenerator_bot_iff :
    (⊥ : ObjectProperty C).IsWeakGenerator ↔ ∀ X : C, IsZero X :=
  ⟨fun h X => h X fun _ hG => (hG : False).elim, fun h X _ => h X⟩

/-- The class of all objects is a class of weak generators (test with `G = X`, `k = 0`).
Catalogue: ht-def-weak-generator. -/
theorem ObjectProperty.isWeakGenerator_top : (⊤ : ObjectProperty C).IsWeakGenerator := by
  intro X h
  have hf := h X trivial 0 ((shiftFunctorZero C ℤ).hom.app X)
  refine (IsZero.iff_id_eq_zero X).2 ?_
  calc 𝟙 X = (shiftFunctorZero C ℤ).inv.app X ≫ (shiftFunctorZero C ℤ).hom.app X := by
        simp only [Functor.id_obj, Iso.inv_hom_id_app]
    _ = 0 := by rw [hf, Limits.comp_zero]

/-- Shifts are built in: a class is a class of weak generators exactly when its closure under
shifts (and isomorphisms) is.
Catalogue: ht-def-weak-generator. -/
theorem ObjectProperty.isWeakGenerator_shiftClosure_iff (P : ObjectProperty C) :
    (P.shiftClosure ℤ).IsWeakGenerator ↔ P.IsWeakGenerator := by
  constructor
  · intro h X hX
    refine h X fun G' hG' k f => ?_
    obtain ⟨G, n, e, hG⟩ := hG'
    let e' : G'⟦k⟧ ≅ G⟦n + k⟧ :=
      (shiftFunctor C k).mapIso e ≪≫ ((shiftFunctorAdd' C n k (n + k) rfl).app G).symm
    calc f = e'.hom ≫ (e'.inv ≫ f) := by rw [Iso.hom_inv_id_assoc]
      _ = 0 := by rw [hX G hG (n + k) (e'.inv ≫ f), Limits.comp_zero]
  · intro h X hX
    exact h X fun G hG k f => hX G (P.le_shiftClosure G hG) k f

end Zero

section CompactlyGenerated

variable [Preadditive C] [HasShift C ℤ]

/-- A compactly generated category has a family of weak generators indexed by a `v`-small
type (the generators form a set, not a proper class).
Catalogue: ht-def-compactly-generated-triangulated-category. -/
theorem Pretriangulated.IsCompactlyGenerated.exists_family [IsCompactlyGenerated C] :
    ∃ (ι : Type v) (G : ι → C),
      ∀ X : C, (∀ (i : ι) (k : ℤ) (f : (G i)⟦k⟧ ⟶ X), f = 0) → IsZero X := by
  obtain ⟨P, hs, hw, -⟩ := IsCompactlyGenerated.exists_compact_weakGenerator (C := C)
  have := hs
  refine ⟨Shrink.{v} (Subtype P), fun i => ((equivShrink (Subtype P)).symm i).1,
    fun X hX => hw X fun G' hG' k f => ?_⟩
  have hi : ((equivShrink (Subtype P)).symm (equivShrink (Subtype P) ⟨G', hG'⟩)).1 = G' := by
    rw [Equiv.symm_apply_apply]
  have h := hX (equivShrink (Subtype P) ⟨G', hG'⟩) k ((shiftFunctor C k).map (eqToHom hi) ≫ f)
  rw [← cancel_epi ((shiftFunctor C k).map (eqToHom hi)), h, Limits.comp_zero]

/-- Compactness in its usable form: in a compactly generated category there is a class of weak
generators each of which maps to a coproduct only through a finite sub-sum, `f = ∑_{i ∈ s} gᵢ ≫ ιᵢ`.
Catalogue: ht-def-compactly-generated-triangulated-category. -/
theorem Pretriangulated.IsCompactlyGenerated.exists_finite_factorization
    [IsCompactlyGenerated C] :
    ∃ P : ObjectProperty C, P.IsWeakGenerator ∧ ∀ X : C, P X → ∀ (ι : Type v) (Y : ι → C)
      [HasCoproduct Y] (f : X ⟶ ∐ Y),
        ∃ (s : Finset ι) (g : ∀ i, X ⟶ Y i), f = ∑ i ∈ s, g i ≫ Sigma.ι Y i := by
  obtain ⟨P, -, hw, hc⟩ := IsCompactlyGenerated.exists_compact_weakGenerator (C := C)
  refine ⟨P, hw, fun X hX ι Y _ f => ?_⟩
  classical
  obtain ⟨d, hd⟩ := (hc X hX ι Y).2 f
  refine ⟨d.support, fun i => d i, ?_⟩
  conv_lhs => rw [← hd, ← DirectSum.sum_support_of d]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => DirectSum.toAddMonoid_of _ _ _

/-- Degenerate case: a category with all `v`-small coproducts in which every object is a zero
object is compactly generated (by the empty class of generators).
Catalogue: ht-def-compactly-generated-triangulated-category. -/
theorem Pretriangulated.IsCompactlyGenerated.of_forall_isZero
    [HasCoproducts.{v} C] (h : ∀ X : C, IsZero X) : IsCompactlyGenerated C where
  hasCoproducts := inferInstance
  exists_compact_weakGenerator :=
    ⟨⊥, ⟨PEmpty, ⟨⟨fun x => x.2.elim, fun x => x.elim, fun x => x.2.elim,
      fun x => x.elim⟩⟩⟩, fun X _ => h X, fun _ hX => hX.elim⟩

end CompactlyGenerated

end Generators

end CategoryTheory

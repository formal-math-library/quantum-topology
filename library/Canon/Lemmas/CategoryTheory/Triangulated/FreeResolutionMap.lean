import Canon.Lemmas.CategoryTheory.Triangulated.FreeCosimplicialResolution

/-!
# Functoriality of free resolutions

Maps out of translates of free objects lift along maps that split on values, and a map commuting
with the transports gives a unique map of free resolutions.

## Main results

* `CategoryTheory.Pretriangulated.SimplexTransport.IsFree.exists_lift`
* `CategoryTheory.Pretriangulated.SimplexTransport.IsFree.existsUnique_map`
* `CategoryTheory.Pretriangulated.SimplexTransport.IsFree.d_comp`
-/

universe v v' u u'

noncomputable section

open CategoryTheory Limits Simplicial

namespace CategoryTheory.Pretriangulated.SimplexTransport.IsFree

variable {S : Type u} [Category.{v} S] [Preadditive S]
  {E : ℕ → Type u'} [∀ n, Category.{v'} (E n)] [∀ n, Preadditive (E n)]
  {G : ∀ n, S ⥤ E n} {x x' : S} {A : SimplexTransport G x} {A' : SimplexTransport G x'}
  {L L' : ℕ → S} {η : ∀ n, (G n).obj x ⟶ (G n).obj (L n)}
  {η' : ∀ n, (G n).obj x' ⟶ (G n).obj (L' n)} (h : A.IsFree L η) (h' : A'.IsFree L' η')
include h

omit [Preadditive S] in
/-- **Maps out of translates of free objects lift along maps that split on values.** -/
theorem exists_lift [HasShift S ℤ] [∀ n, HasShift (E n) ℤ] [∀ n, (G n).CommShift ℤ] {n : ℕ}
    (k : ℤ) {B C : S} (f : B ⟶ C) (hf : IsSplitEpiOnValues G f)
    (b : (L n)⟦k⟧ ⟶ C) : ∃ a, a ≫ f = b := by
  obtain ⟨b₀, hb₀⟩ := (shiftFunctor S k).map_surjective (b ≫ (shiftNegShift C k).inv)
  obtain ⟨a₀, ha₀⟩ := (hf.shift G (-k)) n _ (η n ≫ (G n).map b₀)
  obtain ⟨a, rfl⟩ := (h.bijective n _).2 a₀
  refine ⟨a⟦k⟧' ≫ (shiftNegShift B k).hom, ?_⟩
  have ha : a ≫ f⟦-k⟧' = b₀ := (h.bijective n _).1 (by
    change η n ≫ (G n).map _ = η n ≫ (G n).map _
    rw [Functor.map_comp, ← Category.assoc]
    exact ha₀)
  have hn : (f⟦-k⟧' )⟦k⟧' ≫ (shiftNegShift C k).hom = (shiftNegShift B k).hom ≫ f :=
    (shiftFunctorCompIsoId S (-k) k (neg_add_cancel k)).hom.naturality f
  rw [Category.assoc, ← hn, ← Functor.map_comp_assoc, ha, hb₀, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

omit [Preadditive S] in
/-- A map of the resolved objects gives a unique map of free objects on the generators. -/
theorem existsUnique_map (g : x ⟶ x') (n : ℕ) :
    ∃! φ : L n ⟶ L' n, η n ≫ (G n).map φ = (G n).map g ≫ η' n :=
  ((Function.bijective_iff_existsUnique _).1 (h.bijective n _)) _

variable {g : x ⟶ x'}
  (hA : ∀ (n : ℕ) (i : Fin (n + 2)) (M : S) (b : (G n).obj x' ⟶ (G n).obj M),
    A.act (SimplexCategory.δ i) M ((G n).map g ≫ b) =
      (G (n + 1)).map g ≫ A'.act (SimplexCategory.δ i) M b)
  {φ : ∀ n, L n ⟶ L' n} (hφ : ∀ n, η n ≫ (G n).map (φ n) = (G n).map g ≫ η' n)
include h' hA hφ

omit [Preadditive S] in
/-- The maps of free objects commute with the differentials. -/
theorem d_comp (n : ℕ) : h.d n ≫ φ n = φ (n + 1) ≫ h'.d n :=
  (h.bijective (n + 1) _).1 (by
    change η (n + 1) ≫ (G (n + 1)).map (h.d n ≫ φ n) =
      η (n + 1) ≫ (G (n + 1)).map (φ (n + 1) ≫ h'.d n)
    rw [h.comp_map_d_comp, hφ, Functor.map_comp, reassoc_of% hφ, h'.comp_map_d]
    simp only [coboundary_apply, hA, Preadditive.comp_sum, Preadditive.comp_zsmul])

omit [Preadditive S] hA in
/-- The maps of free objects commute with the augmentations. -/
theorem e_comp : h.e ≫ g = φ 0 ≫ h'.e :=
  (h.bijective 0 _).1 (by
    change η 0 ≫ (G 0).map (h.e ≫ g) = η 0 ≫ (G 0).map (φ 0 ≫ h'.e)
    rw [h.comp_map_e_comp, Functor.map_comp, reassoc_of% hφ, h'.comp_map_e, Category.comp_id])

end CategoryTheory.Pretriangulated.SimplexTransport.IsFree

end

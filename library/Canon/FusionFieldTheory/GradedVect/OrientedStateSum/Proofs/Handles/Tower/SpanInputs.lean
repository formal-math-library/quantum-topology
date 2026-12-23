/-
The cells of two circles at the ends of a slab and at its cut.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SelectedAdjoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabPairs

/-!
# The cells of two circles and of a cut one

The slab with two circles carries the pairs of loops, which compose as pairs and span its
endomorphisms. Cut along the selected label on the first circle it becomes the slab of that label
and the second circle, and the cells into it are spanned by the loops of the second circle and
fixed by those of the first, which fix the retraction to the selected label.

* `FusionFieldTheory.Handles.Tower.nonempty_cut_iso`: the label of a cut circle.
* `FusionFieldTheory.Handles.Tower.pairCells_of_isos`: **the cells of the slab and of its cut.**
-/

open CategoryTheory Bicategory Module TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles.Tower

open TensorCat.FinTensorCat (vect)

variable {k : Type} [Field k] {Q Q₂ : FinBimodCat k (vect k) (vect k)}

/-- The cut of a label with one line of maps from the selected one is the selected one. -/
theorem nonempty_cut_iso {s : regular (vect k) ⟶ Q} {t b : Q ⟶ regular (vect k)}
    (a : Bicategory.Adjunction s t) (h : finrank k (t ⟶ b) = 1) :
    Nonempty ((t ≫ s) ≫ b ≅ t) := by
  let o : FinBimodCat k (vect k) (vect k) := regular (vect k)
  have := isEquivalence_evalUnit_vect (k := k) o
  let V : FGModuleCat.{0} k := (s ≫ b).toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k))
  have hV : finrank k V = 1 := (finrank_hom_of_adjunction a b).symm.trans h
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (R := k) (M := V) (M' := k) (hV.trans (finrank_self k).symm)
  let i : (evalUnit o).obj (s ≫ b) ≅ (evalUnit o).obj (𝟙 o) :=
    (e.toFGModuleCatIso : V ≅ MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k))
  exact ⟨α_ t s b ≪≫ Bicategory.whiskerLeftIso t ((evalUnit o).preimageIso i) ≪≫ ρ_ t⟩

variable [IsAlgClosed k] [IsSemisimple Q.carrier]
  (W : (Q ⟶ regular (vect k)) × (Q ⟶ regular (vect k)) ⥤ (Q₂ ⟶ regular (vect k)))
  (P : (Q ⟶ regular (vect k)) → (Q₂ ⟶ Q)) (c : Composite Q Q Q₂)
  (hP : ∀ x, c.IsInduced (Composite.leftUnit Q) x (𝟙 Q) (P x))
  (hW : ∀ (x y : Q ⟶ regular (vect k)) (R : Q₂ ⟶ regular (vect k)),
    c.IsInduced (Composite.leftUnit (regular (vect k))) x y R → Nonempty (W.obj (x, y) ≅ R))
  (W₀ : (regular (vect k) ⟶ regular (vect k)) × (regular (vect k) ⟶ regular (vect k)) ⥤
    (regular (vect k) ⟶ regular (vect k)))
  (ι : ∀ a u, W.obj a ≫ W₀.obj u ≅ W.obj (a.1 ≫ u.1, a.2 ≫ u.2))
  (hι : ∀ {a a'} (φ : a ⟶ a') {u u'} (ψ : u ⟶ u'),
    (W.map φ ▷ W₀.obj u ≫ W.obj a' ◁ W₀.map ψ) ≫ (ι a' u').hom =
      (ι a u).hom ≫ W.map (Prod.mkHom (φ.1 ▷ u.1 ≫ a'.1 ◁ ψ.1) (φ.2 ▷ u.2 ≫ a'.2 ◁ ψ.2)))
  (hW₀ : ∀ φ : W₀.obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))) ⟶
    W₀.obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))), ∃ a : k, φ = a • 𝟙 _)
  {G : Type} [Group G] [Fintype G] {x y : Q ⟶ regular (vect k)}
  {A : G → (x ⟶ x)} {B : G → (y ⟶ y)}
  (hA : ∀ g h, A g ≫ A h = A (g * h)) (hA₁ : A 1 = 𝟙 x)
  (hAspan : ∀ φ, ∃ a : G → k, φ = ∑ g, a g • A g)
  (hB : ∀ g h, B g ≫ B h = B (g * h)) (hB₁ : B 1 = 𝟙 y)
  (hBspan : ∀ φ, ∃ a : G → k, φ = ∑ g, a g • B g) (hcard : (Fintype.card G : k) ≠ 0)

include hP hW hι hW₀ hA hA₁ hAspan hB hB₁ hBspan hcard

/-- **The cells of the slab and of its cut.** At labels isomorphic to the slab of two circles and
to that of the selected label and a circle, the pairs of loops compose as pairs, span the cells of
the slab and, the first being trivial, those into the cut, all of which the first loops fix. -/
theorem pairCells_of_isos {t : Q ⟶ regular (vect k)} {σ : t ⟶ x} {r : x ⟶ t}
    (hr : σ ≫ r = 𝟙 t) (hfix : ∀ g, A g ≫ r = r) {b₁ e₁ e₀ : Q₂ ⟶ regular (vect k)}
    (i₁ : b₁ ≅ W.obj (x, y)) (i₂ : e₁ ≅ W.obj (x, y)) (i₀ : e₀ ≅ W.obj (t, y)) :
    let M := fun g h => i₁.hom ≫ W.map (Prod.mkHom (A g) (B h)) ≫ i₁.inv
    (∀ g h g' h', M g h ≫ M g' h' = M (g * g') (h * h')) ∧
    (∀ φ : b₁ ⟶ e₁, ∃ a : G → G → k,
      φ = ∑ g, ∑ h, a g h • (M g h ≫ (i₁ ≪≫ i₂.symm).hom)) ∧
    (∀ φ : b₁ ⟶ e₀, ∃ a : G → k,
      φ = ∑ h, a h • (M 1 h ≫ i₁.hom ≫ W.map (Prod.mkHom r (𝟙 y)) ≫ i₀.inv)) ∧
    ∀ g (φ : b₁ ⟶ e₀), M g 1 ≫ φ = φ := by
  intro M
  have hmul : ∀ g h g' h', W.map (Prod.mkHom (A g) (B h)) ≫ W.map (Prod.mkHom (A g') (B h')) =
      W.map (Prod.mkHom (A (g * g')) (B (h * h'))) := fun g h g' h' =>
    (W.map_comp _ _).symm.trans (congrArg W.map (Prod.ext (hA g g') (hB h h')))
  have cut : ∀ φ : b₁ ⟶ e₀, ∃ a : G → k,
      φ = ∑ h, a h • (M 1 h ≫ i₁.hom ≫ W.map (Prod.mkHom r (𝟙 y)) ≫ i₀.inv) := fun φ => by
    obtain ⟨a, ha⟩ := pairHom_eq_sum_comp W P c hP hW W₀ ι hι hW₀ hA hA₁ hAspan hB hB₁ hBspan
      hcard hr (fun _ => 1) (fun g => by rw [hfix g, one_smul]) (i₁.inv ≫ φ ≫ i₀.hom)
    refine ⟨a, ?_⟩
    have h := congrArg (fun f => i₁.hom ≫ f ≫ i₀.inv) ha
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at h
    rw [h]
    simp [M, Preadditive.sum_comp, Preadditive.comp_sum]
  refine ⟨fun g h g' h' => by simp [M, reassoc_of% (hmul g h g' h')], fun φ => ?_, cut,
    fun g φ => ?_⟩
  · obtain ⟨a, ha⟩ := pairHom_eq_sum W P c hP hW W₀ ι hι hW₀ hA hA₁ hAspan hB hB₁ hBspan hcard
      (i₁.inv ≫ φ ≫ i₂.hom)
    refine ⟨a, ?_⟩
    have h := congrArg (fun f => i₁.hom ≫ f ≫ i₂.inv) ha
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at h
    rw [h]
    simp [M, Preadditive.sum_comp, Preadditive.comp_sum]
  · obtain ⟨a, rfl⟩ := cut φ
    have hr' : ∀ g h, W.map (Prod.mkHom (A g) (B h)) ≫ W.map (Prod.mkHom r (𝟙 y)) =
        W.map (Prod.mkHom (A 1) (B h)) ≫ W.map (Prod.mkHom r (𝟙 y)) := fun g h => by
      rw [← W.map_comp, ← W.map_comp]
      exact congrArg W.map (Prod.ext ((hfix g).trans (hfix 1).symm) rfl)
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Linear.comp_smul]
    congr 1
    simp only [M, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% (hmul g 1 1 h), mul_one, one_mul, reassoc_of% (hr' g h)]

end FusionFieldTheory.Handles.Tower

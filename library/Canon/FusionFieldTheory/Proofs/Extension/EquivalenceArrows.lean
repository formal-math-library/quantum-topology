/-
Two different arrows under composition with invertible 1-morphisms.
-/
import Canon.FusionFieldTheory.Proofs.Extension.ClosingCells
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism

/-!
# Composition with invertible 1-morphisms

Whiskering by an invertible 1-morphism on either side keeps two different arrows between parallel
2-morphisms. So a symmetry of two different arrows to the identities, and a cyclic permutation of
composites, pass back along functors of hom categories which keep two different arrows.

## Main results

* `FusionFieldTheory.Extension.hasTwoCells_whiskerLeft_iff`, `hasTwoCells_whiskerRight_iff`:
  **composition with an invertible 1-morphism.**
* `FusionFieldTheory.Extension.IsCyclicArrows.of_functor`: back along a functor.
* `FusionFieldTheory.Extension.IsCyclicArrows.of_isInvertible`: to objects equivalent to the two.
-/

open CategoryTheory Bicategory HigherCat CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Extension

universe u

variable {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C)
  (ht : i ≫ t = 𝟙 C) {a b c : LabelBicat hC oneLabel}

/-- **Whiskering on the left** by an invertible 1-morphism keeps two different arrows. -/
theorem hasTwoCells_whiskerLeft_iff {r : a ⟶ b} (hr : IsInvertible r) {f g : b ⟶ c}
    (p q : f ⟶ g) :
    HasTwoCells hA hs ht (r ◁ p) (r ◁ q) ↔ HasTwoCells hA hs ht p q := by
  obtain ⟨g', ⟨η⟩, ⟨ε⟩⟩ := hr
  let e := Equivalence.mkOfAdjointifyCounit ε.symm η.symm
  let adj : g' ⊣ r :=
    ⟨e.unit.hom, e.counit.hom, Equivalence.left_triangle_hom e, Equivalence.right_triangle_hom e⟩
  have huniv : ∀ n : b ⟶ c, Function.Bijective fun θ : n ⟶ g ↦ r ◁ θ ≫ 𝟙 (r ≫ g) := fun n => by
    simp only [Category.comp_id]
    exact (precompEquivalenceOfIso η ε c).fullyFaithfulFunctor.map_bijective n g
  simpa using hasTwoCells_whiskerLeft_comp_iff (hA := hA) hs ht adj (𝟙 (r ≫ g)) huniv p q

/-- **Whiskering on the right** by an invertible 1-morphism keeps two different arrows. -/
theorem hasTwoCells_whiskerRight_iff {r : b ⟶ c} (hr : IsInvertible r) {f g : a ⟶ b}
    (p q : f ⟶ g) :
    HasTwoCells hA hs ht (p ▷ r) (q ▷ r) ↔ HasTwoCells hA hs ht p q := by
  obtain ⟨e, rfl⟩ := isInvertible_iff_exists_equivalence.1 hr
  let adj : e.hom ⊣ e.inv :=
    ⟨e.unit.hom, e.counit.hom, Equivalence.left_triangle_hom e, Equivalence.right_triangle_hom e⟩
  let J : g ≅ (g ≫ e.hom) ≫ e.inv :=
    (ρ_ g).symm ≪≫ whiskerLeftIso g e.unit ≪≫ (α_ g e.hom e.inv).symm
  have hJ : ∀ x : f ⟶ g, adj.homEquiv₂ (x ▷ e.hom) = (Iso.refl f).inv ≫ x ≫ J.hom := fun x => by
    rw [Adjunction.homEquiv₂_apply, ← associator_inv_naturality_left, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
    simp [J, adj]
  rw [← hasTwoCells_homEquiv₂_iff hs ht adj, hJ, hJ, hasTwoCells_conj_iff]

/-- Two different arrows to the identity are symmetric, and kept by cyclic permutation of a
composite, at the 1-morphisms in a class. -/
structure IsCyclicArrows (S : (a ⟶ b) → Prop) : Prop where
  /-- The symmetry. -/
  swap : ∀ {F : a ⟶ b}, S F → ∀ w : F ⟶ F,
    HasTwoCells hA hs ht (𝟙 F) w ↔ HasTwoCells hA hs ht w (𝟙 F)
  /-- The cyclic permutation. -/
  cyclic : ∀ {F H : a ⟶ b}, S F → S H → ∀ (v : F ⟶ H) (w : H ⟶ F),
    HasTwoCells hA hs ht (v ≫ w) (𝟙 F) ↔ HasTwoCells hA hs ht (w ≫ v) (𝟙 H)

variable {C' AR' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC' : IsSymmetricMonoidalComplete C'}
  {hA' : IsSymmetricMonoidalComplete AR'} {i' : C' ⟶ AR'} {s' t' : AR' ⟶ C'} {hs' : i' ≫ s' = 𝟙 C'}
  {ht' : i' ≫ t' = 𝟙 C'} {a' b' : LabelBicat hC' oneLabel}

/-- **Back along a functor** which keeps two different arrows. -/
theorem IsCyclicArrows.of_functor {S : (a ⟶ b) → Prop}
    (h : IsCyclicArrows (hA := hA) hs ht S) (W : (a' ⟶ b') ⥤ (a ⟶ b))
    (hW : ∀ {F H : a' ⟶ b'} (p q : F ⟶ H),
      HasTwoCells hA hs ht (W.map p) (W.map q) ↔ HasTwoCells hA' hs' ht' p q)
    {S' : (a' ⟶ b') → Prop} (hS : ∀ {F}, S' F → S (W.obj F)) :
    IsCyclicArrows (hA := hA') hs' ht' S' where
  swap hF w := by
    rw [← hW, ← hW (p := w), W.map_id]
    exact h.swap (hS hF) _
  cyclic hF hH v w := by
    rw [← hW, ← hW (p := w ≫ v), W.map_id, W.map_id, W.map_comp, W.map_comp]
    exact h.cyclic (hS hF) (hS hH) _ _

/-- **To equivalent objects**: composition with invertible 1-morphisms on both sides. -/
theorem IsCyclicArrows.of_isInvertible {d : LabelBicat hC oneLabel}
    (h : IsCyclicArrows (hA := hA) hs ht fun _ : b ⟶ c => True) {j : b ⟶ a} (hj : IsInvertible j)
    {k : d ⟶ c} (hk : IsInvertible k) :
    IsCyclicArrows (hA := hA) hs ht fun _ : a ⟶ d => True :=
  h.of_functor hs ht (Bicategory.precomp d j ⋙ Bicategory.postcomp b k)
    (fun p q => (hasTwoCells_whiskerRight_iff hs ht hk _ _).trans
      (hasTwoCells_whiskerLeft_iff hs ht hj p q)) fun _ => trivial

end FusionFieldTheory.Extension

import Canon.Lemmas.ComplementaryLemmas.DualFibration.SectionDiagram

/-!
# Maps to the diagram of coCartesian sections

A diagram of infinity-categories whose objects act naturally on the arrows out of the indices, by
coCartesian edges of a fibration, maps to the diagram of the coCartesian sections of the fibration.

## Main results

* `ComplementaryLemmas.exists_toSections`: the map.
* `ComplementaryLemmas.isEquivalence_toSections`: when it is an equivalence.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {J : Type u} [Category.{0} J] {X : SSet.{u}} {q : X ⟶ (nerve J : SSet.{u})}

/-- The family of a map to the sections on the arrows out of an object, by its values. -/
theorem uncurry_outTarget {i : J} {L : SSet.{u}}
    (h : L ⟶ (coCartesianSections q (outTarget i) : SSet.{u})) :
    MonoidalClosed.uncurry (h ≫ (coCartesianSections q (outTarget i)).ι ≫ fst _ _) =
      lift (snd _ _) (fst _ _) ≫ h ▷ nerve (Under i) ≫ outValue q i := by
  rw [MonoidalClosed.uncurry_natural_left, outValue, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext : 1 <;> simp

/-- Maps to the sections on the arrows out of an object are determined by the values. -/
theorem outValue_hom_ext {i : J} {L : SSet.{u}}
    {h h' : L ⟶ (coCartesianSections q (outTarget i) : SSet.{u})}
    (w : h ▷ nerve (Under i) ≫ outValue q i = h' ▷ nerve (Under i) ≫ outValue q i) : h = h' := by
  refine coCartesianSections_hom_ext ?_ (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _
    fun _ => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
  rw [uncurry_outTarget, uncurry_outTarget, w]

variable {G : J ⥤ CatObj.{u}} (τ : ∀ i : J, (G.obj i).carrier ⊗ nerve (Under i) ⟶ X)

/-- A natural action of the objects of a diagram on the arrows out of the indices, in which the
arrows act by coCartesian edges, is a map of diagrams to the coCartesian sections. -/
theorem exists_toSections [InnerFibration q]
    (hτq : ∀ i, τ i ≫ q = snd _ _ ≫ nerveMap (Under.forget i))
    (hτ : ∀ {i j : J} (f : i ⟶ j),
      (show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map f) ▷ nerve (Under j) ≫ τ j =
        (G.obj i).carrier ◁ nerveMap (Under.map f) ≫ τ i)
    (hτc : ∀ (i : J) (x : (G.obj i).carrier _⦋1⦌) (v : (nerve (Under i)) _⦋1⦌),
      (G.obj i).carrier.IsInvertibleEdge x → IsCoCartesianEdge q ((τ i).app _ (x, v))) :
    ∃ α : G ⟶ sectionDiagram q, ∀ i,
      (show (G.obj i).carrier ⟶ ((sectionDiagram q).obj i).carrier from α.app i) ▷
        nerve (Under i) ≫ outValue q i = τ i := by
  have h (i : J) : ∃ h : (G.obj i).carrier ⟶ (coCartesianSections q (outTarget i) : SSet.{u}),
      h ▷ nerve (Under i) ≫ outValue q i = τ i := by
    obtain ⟨h, h₁, -⟩ := exists_hom_coCartesianSections (q := q) (g := outTarget i)
      (lift (snd _ _) (fst _ _) ≫ τ i) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by
        rw [Category.assoc, hτq, lift_snd_assoc, outTarget]
        simp) fun e y => hτc i _ e ⟨(Edge.InvStruct.invStructId y).ofEq rfl⟩
    have hs : lift (snd (G.obj i).carrier (nerve (Under i))) (fst _ _) ≫
        lift (snd _ _) (fst _ _) = 𝟙 _ := by
      ext : 1 <;> simp
    refine ⟨h, ?_⟩
    rw [← Category.id_comp (τ i), ← hs, Category.assoc, ← h₁, uncurry_outTarget, reassoc_of% hs]
  choose α hα using h
  refine ⟨{ app := α, naturality := fun i j f => outValue_hom_ext ?_ }, hα⟩
  let γ : (G.obj i).carrier ⟶ (G.obj j).carrier := G.map f
  have h₁ : (γ ≫ α j) ▷ nerve (Under j) ≫ outValue q j =
      (G.obj i).carrier ◁ nerveMap (Under.map f) ≫ τ i := by
    rw [comp_whiskerRight_assoc, hα]
    exact hτ f
  have h₂ : (α i ≫ outRestrict q f) ▷ nerve (Under j) ≫ outValue q j =
      (G.obj i).carrier ◁ nerveMap (Under.map f) ≫ τ i := by
    rw [comp_whiskerRight_assoc, outValue_natural, ← whisker_exchange_assoc, hα]
  exact h₁.trans h₂.symm

variable {τ} in
/-- The map to the coCartesian sections is an equivalence on values when the action at the
identities is one onto the fibres. -/
theorem isEquivalence_toSections (hq : IsCoCartesianFibration q) {i : J}
    {h : (G.obj i).carrier ⟶ (coCartesianSections q (outTarget i) : SSet.{u})}
    (hh : h ▷ nerve (Under i) ≫ outValue q i = τ i)
    (hτi : ∃ K : (G.obj i).carrier ⟶
        (fibre q (nerveEquiv.symm i : (nerve J : SSet.{u}) _⦋0⦌) : SSet.{u}),
      IsEquivalence K ∧ K ≫ (fibre q (nerveEquiv.symm i : (nerve J : SSet.{u}) _⦋0⦌)).ι =
        lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) ≫ τ i) :
    IsEquivalence h := by
  obtain ⟨E, hE, hEv⟩ := exists_isEquivalence_outValue hq i
  obtain ⟨K, hK, hKv⟩ := hτi
  refine hE.of_comp_right ?_
  have : h ≫ E = K := by
    rw [← cancel_mono (fibre q (nerveEquiv.symm i : (nerve J : SSet.{u}) _⦋0⦌)).ι, hKv, ← hh,
      Category.assoc, hEv, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    simp only [Category.assoc, lift_snd, whiskerRight_snd]
    rfl
  rwa [this]

end ComplementaryLemmas

end

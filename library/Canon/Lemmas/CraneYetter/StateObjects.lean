/-
The sum over the states of the Crane–Yetter–Kauffman invariant does not depend on the objects
chosen in the isomorphism classes.
-/
import Canon.CraneYetter.InvariantValue
import Canon.Lemmas.CraneYetter.NetworkNatural
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# Isomorphic objects on the labels

When the objects `S a` on the labels are replaced by isomorphic objects `S' a` and the bases
of the fusion spaces are carried along the isomorphisms, the dual vectors are carried along
too, every symbol keeps its value, and the sum over the states is the same.

* `CraneYetter.IsInvariantValue.dualVector_conj`: the dual vector of a basis carried along
  isomorphisms of the source and of the target.
* `CraneYetter.IsInvariantValue.stateSum_eq_of_iso`: the sums over the states agree.
-/

namespace CraneYetter

namespace IsInvariantValue

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w v u w'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The equations of the dual vector for a basis carried along isomorphisms `e₁` of the
source and `e₂` of the target hold for a morphism exactly when the equations for the basis
hold for the morphism carried back along the isomorphisms. -/
private theorem dualVector_equations_conj (θ : 𝟭 C ≅ 𝟭 C) {X Y X' Y' : C} (e₁ : X ≅ X')
    (e₂ : Y ≅ Y') {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (b : Module.Basis ι k (X ⟶ Y)) (b' : Module.Basis ι' k (X' ⟶ Y'))
    (e : ι ≃ ι') (hb : ∀ i, b' (e i) = e₁.inv ≫ b i ≫ e₂.hom) (i : ι) (g' : Y' ⟶ X') :
    (∀ j, endScalar k (ribbonTrace θ (b' j ≫ g')) = if j = e i then 1 else 0) ↔
      ∀ j, endScalar k (ribbonTrace θ (b j ≫ e₂.hom ≫ g' ≫ e₁.inv)) = if j = i then 1 else 0 := by
  have key : ∀ j, ribbonTrace θ (b' (e j) ≫ g') = ribbonTrace θ (b j ≫ e₂.hom ≫ g' ≫ e₁.inv) := by
    intro j
    rw [hb, ← ribbonTrace_conj θ e₁ (b j ≫ e₂.hom ≫ g' ≫ e₁.inv)]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← e.forall_congr_right]
  refine forall_congr' fun j => ?_
  rw [key]
  simp only [e.apply_eq_iff_eq]

/-- The dual vectors of a basis carried along isomorphisms `e₁` of the source and `e₂` of
the target are the dual vectors of the basis, carried along the same isomorphisms. -/
theorem dualVector_conj (θ : 𝟭 C ≅ 𝟭 C) {X Y X' Y' : C} (e₁ : X ≅ X') (e₂ : Y ≅ Y')
    {ι ι' : Type*} (b : Module.Basis ι k (X ⟶ Y)) (b' : Module.Basis ι' k (X' ⟶ Y'))
    (e : ι ≃ ι') (hb : ∀ i, b' (e i) = e₁.inv ≫ b i ≫ e₂.hom) (i : ι) :
    dualVector k θ b' (e i) = e₂.inv ≫ dualVector k θ b i ≫ e₁.hom := by
  classical
  have hP := dualVector_equations_conj (k := k) θ e₁ e₂ b b' e hb i
  have hback : ∀ g : Y ⟶ X, e₂.hom ≫ (e₂.inv ≫ g ≫ e₁.hom) ≫ e₁.inv = g := fun g => by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have hforth : ∀ g' : Y' ⟶ X', e₂.inv ≫ (e₂.hom ≫ g' ≫ e₁.inv) ≫ e₁.hom = g' := fun g' => by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  unfold dualVector
  by_cases h : ∃! g : Y ⟶ X,
      ∀ j, endScalar k (ribbonTrace θ (b j ≫ g)) = if j = i then 1 else 0
  · have h' : ∃! g' : Y' ⟶ X',
        ∀ j, endScalar k (ribbonTrace θ (b' j ≫ g')) = if j = e i then 1 else 0 := by
      obtain ⟨g, hg, hu⟩ := h
      refine ⟨e₂.inv ≫ g ≫ e₁.hom, (hP _).2 (by rw [hback]; exact hg), fun g' hg' => ?_⟩
      rw [← hu _ ((hP g').1 hg'), hforth]
    rw [dif_pos h, dif_pos h']
    have h1 := (hP _).1 h'.choose_spec.1
    rw [← h.choose_spec.2 _ h1, hforth]
  · have h' : ¬ ∃! g' : Y' ⟶ X',
        ∀ j, endScalar k (ribbonTrace θ (b' j ≫ g')) = if j = e i then 1 else 0 := by
      rintro ⟨g', hg', hu⟩
      refine h ⟨e₂.hom ≫ g' ≫ e₁.inv, (hP g').1 hg', fun g hg => ?_⟩
      rw [← hu _ ((hP _).2 (by rw [hback]; exact hg)), hback]
    rw [dif_neg h, dif_neg h']
    simp only [Limits.zero_comp, Limits.comp_zero]

section Symbol

variable (θ : 𝟭 C ≅ 𝟭 C)
  {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C}
  {Y₀₃₄ Y₀₂₃ Y₀₁₂ Y₀₁₃ Y₁₂₃ Y₀₁₄ Y₁₃₄ Y₁₂₄ Y₂₃₄ Y₀₂₄ : C}

omit [Preadditive C] in
/-- The closed network of five morphisms conjugate, by isomorphisms of the ten objects, to five
given morphisms is the closed network of the given morphisms. -/
private theorem network_eq_of_conj (e₀₃₄ : X₀₃₄ ≅ Y₀₃₄) (e₀₂₃ : X₀₂₃ ≅ Y₀₂₃)
    (e₀₁₂ : X₀₁₂ ≅ Y₀₁₂) (e₀₁₃ : X₀₁₃ ≅ Y₀₁₃) (e₁₂₃ : X₁₂₃ ≅ Y₁₂₃) (e₀₁₄ : X₀₁₄ ≅ Y₀₁₄)
    (e₁₃₄ : X₁₃₄ ≅ Y₁₃₄) (e₁₂₄ : X₁₂₄ ≅ Y₁₂₄) (e₂₃₄ : X₂₃₄ ≅ Y₂₃₄) (e₀₂₄ : X₀₂₄ ≅ Y₀₂₄)
    {u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃} {u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄}
    {u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄} {g₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄}
    {g₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄}
    {u₄' : Y₀₁₂ ⊗ Y₀₂₃ ⟶ Y₀₁₃ ⊗ Y₁₂₃} {u₂' : Y₀₁₃ ⊗ Y₀₃₄ ⟶ Y₀₁₄ ⊗ Y₁₃₄}
    {u₀' : Y₁₂₃ ⊗ Y₁₃₄ ⟶ Y₁₂₄ ⊗ Y₂₃₄} {g₃' : Y₀₁₄ ⊗ Y₁₂₄ ⟶ Y₀₁₂ ⊗ Y₀₂₄}
    {g₁' : Y₀₂₄ ⊗ Y₂₃₄ ⟶ Y₀₂₃ ⊗ Y₀₃₄}
    (h₄ : u₄' = (e₀₁₂ ⊗ᵢ e₀₂₃).inv ≫ u₄ ≫ (e₀₁₃ ⊗ᵢ e₁₂₃).hom)
    (h₂ : u₂' = (e₀₁₃ ⊗ᵢ e₀₃₄).inv ≫ u₂ ≫ (e₀₁₄ ⊗ᵢ e₁₃₄).hom)
    (h₀ : u₀' = (e₁₂₃ ⊗ᵢ e₁₃₄).inv ≫ u₀ ≫ (e₁₂₄ ⊗ᵢ e₂₃₄).hom)
    (h₃ : g₃' = (e₀₁₄ ⊗ᵢ e₁₂₄).inv ≫ g₃ ≫ (e₀₁₂ ⊗ᵢ e₀₂₄).hom)
    (h₁ : g₁' = (e₀₂₄ ⊗ᵢ e₂₃₄).inv ≫ g₁ ≫ (e₀₂₃ ⊗ᵢ e₀₃₄).hom) :
    fifteenJ.network θ u₄' u₂' u₀' (g₃'ᘁ) (g₁'ᘁ) = fifteenJ.network θ u₄ u₂ u₀ (g₃ᘁ) (g₁ᘁ) := by
  subst h₄ h₂ h₀ h₃ h₁
  exact fifteenJ.network_conj θ e₀₃₄ e₀₂₃ e₀₁₂ e₀₁₃ e₁₂₃ e₀₁₄ e₁₃₄ e₁₂₄ e₂₃₄ e₀₂₄ u₄ u₂ u₀ g₃ g₁

omit [Preadditive C] in
/-- For a ribbon structure, the mirror image of the closed network of five morphisms conjugate,
by isomorphisms of the ten objects, to five given morphisms is the mirror image of the closed
network of the given morphisms. -/
private theorem networkMirror_eq_of_conj (hθ : IsRibbon θ) (e₀₃₄ : X₀₃₄ ≅ Y₀₃₄)
    (e₀₂₃ : X₀₂₃ ≅ Y₀₂₃) (e₀₁₂ : X₀₁₂ ≅ Y₀₁₂) (e₀₁₃ : X₀₁₃ ≅ Y₀₁₃) (e₁₂₃ : X₁₂₃ ≅ Y₁₂₃)
    (e₀₁₄ : X₀₁₄ ≅ Y₀₁₄) (e₁₃₄ : X₁₃₄ ≅ Y₁₃₄) (e₁₂₄ : X₁₂₄ ≅ Y₁₂₄) (e₂₃₄ : X₂₃₄ ≅ Y₂₃₄)
    (e₀₂₄ : X₀₂₄ ≅ Y₀₂₄)
    {u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄} {u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄}
    {g₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄} {g₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄}
    {g₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃}
    {u₁' : Y₀₂₃ ⊗ Y₀₃₄ ⟶ Y₀₂₄ ⊗ Y₂₃₄} {u₃' : Y₀₁₂ ⊗ Y₀₂₄ ⟶ Y₀₁₄ ⊗ Y₁₂₄}
    {g₀' : Y₁₂₄ ⊗ Y₂₃₄ ⟶ Y₁₂₃ ⊗ Y₁₃₄} {g₂' : Y₀₁₄ ⊗ Y₁₃₄ ⟶ Y₀₁₃ ⊗ Y₀₃₄}
    {g₄' : Y₀₁₃ ⊗ Y₁₂₃ ⟶ Y₀₁₂ ⊗ Y₀₂₃}
    (h₁ : u₁' = (e₀₂₃ ⊗ᵢ e₀₃₄).inv ≫ u₁ ≫ (e₀₂₄ ⊗ᵢ e₂₃₄).hom)
    (h₃ : u₃' = (e₀₁₂ ⊗ᵢ e₀₂₄).inv ≫ u₃ ≫ (e₀₁₄ ⊗ᵢ e₁₂₄).hom)
    (h₀ : g₀' = (e₁₂₄ ⊗ᵢ e₂₃₄).inv ≫ g₀ ≫ (e₁₂₃ ⊗ᵢ e₁₃₄).hom)
    (h₂ : g₂' = (e₀₁₄ ⊗ᵢ e₁₃₄).inv ≫ g₂ ≫ (e₀₁₃ ⊗ᵢ e₀₃₄).hom)
    (h₄ : g₄' = (e₀₁₃ ⊗ᵢ e₁₂₃).inv ≫ g₄ ≫ (e₀₁₂ ⊗ᵢ e₀₂₃).hom) :
    fifteenJ.networkMirror θ u₁' u₃' (g₀'ᘁ) (g₂'ᘁ) (g₄'ᘁ) =
      fifteenJ.networkMirror θ u₁ u₃ (g₀ᘁ) (g₂ᘁ) (g₄ᘁ) := by
  subst h₁ h₃ h₀ h₂ h₄
  exact fifteenJ.networkMirror_conj θ hθ e₀₃₄ e₀₂₃ e₀₁₂ e₀₁₃ e₁₂₃ e₀₁₄ e₁₃₄ e₁₂₄ e₂₃₄ e₀₂₄
    u₁ u₃ g₀ g₂ g₄

/-- For a ribbon structure, the symbol of a 4-simplex in a state is the same for isomorphic
objects on the labels and bases of the fusion spaces that correspond under the
isomorphisms. -/
theorem symbol_eq_of_iso {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {I : Type*} (S S' : I → C) (φ : ∀ a, S a ≅ S' a)
    {ι ι' : (K.OrdTriangle → I) → K.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S l τ))
    (B' : ∀ l τ, Module.Basis (ι' l τ) k (FusionSpace S' l τ))
    (e : ∀ l τ, ι l τ ≃ ι' l τ)
    (hB : ∀ l τ i, B' l τ (e l τ i) =
      (φ (l τ.face3) ⊗ᵢ φ (l τ.face1)).inv ≫ B l τ i ≫ (φ (l τ.face2) ⊗ᵢ φ (l τ.face0)).hom)
    (l : K.OrdTriangle → I) (b : ∀ τ, ι l τ) (ξ : K.OrdFourSimplex) (positive : Prop) :
    symbol k θ S' B' l (fun τ => e l τ (b τ)) ξ positive = symbol k θ S B l b ξ positive := by
  classical
  have hD : ∀ τ i, dualVector k θ (B' l τ) (e l τ i) =
      (φ (l τ.face2) ⊗ᵢ φ (l τ.face0)).inv ≫ dualVector k θ (B l τ) i ≫
        (φ (l τ.face3) ⊗ᵢ φ (l τ.face1)).hom := fun τ i =>
    dualVector_conj θ _ _ (B l τ) (B' l τ) (e l τ) (hB l τ) i
  unfold symbol
  split_ifs
  · exact congrArg (endScalar k) (network_eq_of_conj θ (φ (l ξ.face2.face1))
      (φ (l ξ.face4.face1)) (φ (l ξ.face4.face3)) (φ (l ξ.face4.face2))
      (φ (l ξ.face4.face0)) (φ (l ξ.face2.face2)) (φ (l ξ.face2.face0))
      (φ (l ξ.face0.face2)) (φ (l ξ.face0.face0)) (φ (l ξ.face3.face1))
      (hB l ξ.face4 (b ξ.face4)) (hB l ξ.face2 (b ξ.face2)) (hB l ξ.face0 (b ξ.face0))
      (hD ξ.face3 (b ξ.face3)) (hD ξ.face1 (b ξ.face1)))
  · exact congrArg (endScalar k) (networkMirror_eq_of_conj θ hθ (φ (l ξ.face2.face1))
      (φ (l ξ.face4.face1)) (φ (l ξ.face4.face3)) (φ (l ξ.face4.face2))
      (φ (l ξ.face4.face0)) (φ (l ξ.face2.face2)) (φ (l ξ.face2.face0))
      (φ (l ξ.face0.face2)) (φ (l ξ.face0.face0)) (φ (l ξ.face3.face1))
      (hB l ξ.face1 (b ξ.face1)) (hB l ξ.face3 (b ξ.face3)) (hD ξ.face0 (b ξ.face0))
      (hD ξ.face2 (b ξ.face2)) (hD ξ.face4 (b ξ.face4)))

end Symbol

variable {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}

/-- For a ribbon structure, the sum over the states is the same for isomorphic objects on the
labels and bases of the fusion spaces that correspond under the isomorphisms. -/
theorem stateSum_eq_of_iso {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {I : Type*} (S S' : I → C)
    (φ : ∀ a, S a ≅ S' a)
    {ι ι' : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S l τ))
    (B' : ∀ l τ, Module.Basis (ι' l τ) k (FusionSpace S' l τ))
    (e : ∀ l τ, ι l τ ≃ ι' l τ)
    (hB : ∀ l τ i, B' l τ (e l τ i) =
      (φ (l τ.face3) ⊗ᵢ φ (l τ.face1)).inv ≫ B l τ i ≫ (φ (l τ.face2) ⊗ᵢ φ (l τ.face0)).hom)
    (oT : T.Orientation 4) :
    stateSum k θ S' B' oT = stateSum k θ S B oT := by
  unfold stateSum
  congr 1
  · congr 1
    exact finsum_congr fun a => by rw [ribbonScalarDim_eq_of_iso k θ (φ a)]
  · rw [← finsum_comp_equiv (Equiv.sigmaCongrRight fun l => Equiv.piCongrRight (e l))]
    refine finsum_congr fun s => ?_
    congr 1
    · exact finprod_congr fun f => (ribbonScalarDim_eq_of_iso k θ (φ _)).symm
    · exact finprod_congr fun σ => symbol_eq_of_iso hθ S S' φ B B' e hB s.1 s.2 σ _

end IsInvariantValue

end CraneYetter

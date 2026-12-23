/-
Fillings paired by the pairing drawings are independent.
-/
import Canon.Homfly.GraphBasis.Proofs.Count.Genus
import Canon.Homfly.GraphBasis.Proofs.Count.PairingModular
import Canon.Homfly.GraphBasis.Proofs.Setting

/-!
# The lower bound on the space of a surface

In a theory over a modular category, let a surface have fillings with a row and a loop round each
hole and closings with the same row and a loop through each hole, glued to a fixed non-zero
multiple of the pairing drawing.  Then the vectors of the fillings of independent morphisms are
independent, so the space has at least the dimension of the weight of the row in the genus.

## Main results

* `SkeinStructure.GraphBasis.Pairing.linearIndependent_fillingVector`
* `SkeinStructure.GraphBasis.Pairing.genusWeight_le_finrank`
-/

noncomputable section

open CategoryTheory MonoidalCategory DGGPR Module RibbonGraphB

universe w v u

namespace SkeinStructure.GraphBasis.Pairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {value : DecoratedCobordism (DecoratedSurface.empty (C := C)) DecoratedSurface.empty → k}
  {ι : Type*} [Fintype ι] {V : ι → C}

omit [Preadditive C] [Linear k C] [BraidedCategory C] in
/-- A closing takes the vector of a filling to the value of their composite. -/
theorem closing_fillingVector (hfun : IsGraphFunctor obj map μ u)
    (hvalue : ∀ X, u.hom ≫ map X ≫ u.inv = value X • 𝟙 (𝟙_ (ModuleCat.{w} k)))
    {S : DecoratedSurface C} {A : DecoratedCobordism DecoratedSurface.empty S}
    {B : DecoratedCobordism S DecoratedSurface.empty} {X} (hX : A.IsGluing B X) :
    (map B ≫ u.inv).hom (fillingVector map u A) = value X := by
  have h := hvalue X
  rw [hfun.map_comp A B X hX, Category.assoc] at h
  have h' := congrArg (fun f : 𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ (ModuleCat.{w} k) => f.hom (1 : k)) h
  exact h'.trans (mul_one (value X))

/-- **The vectors of fillings of independent morphisms are independent** as soon as closings pair
them as the pairing drawings do, up to a common non-zero factor. -/
theorem linearIndependent_fillingVector (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (e : ι ≃ TensorCat.SimpleClass C)
    (he : ∀ i, Nonempty ((e i).out ≅ V i)) (hfun : IsGraphFunctor obj map μ u)
    (hvalue : ∀ X, u.hom ≫ map X ≫ u.inv = value X • 𝟙 (𝟙_ (ModuleCat.{w} k)))
    {S : DecoratedSurface C} {R : FreeMonoidalCategory (C × Bool)} {G : ℕ}
    (A : ∀ a : Fin G → ι, (𝟙_ C ⟶ RibbonDiagramB.obj R ⊗ lowerLoops G fun i => V (a i)) →
      DecoratedCobordism DecoratedSurface.empty S)
    (B : ∀ b : Fin G → ι, (RibbonDiagramB.obj R ⊗ upperLoops G (fun i => V (b i)) ⟶ 𝟙_ C) →
      DecoratedCobordism S DecoratedSurface.empty) {c : k} (hc : c ≠ 0)
    (hglue : ∀ a φ b ψ, ∃ X, (A a φ).IsGluing (B b ψ) X ∧
      value X • 𝟙 (𝟙_ C) = c • RibbonDiagramB.eval θ (pairingDiagram R
        (loopPairs G (fun i => V (a i)) fun i => V (b i))
        (φ ≫ RibbonDiagramB.obj R ◁ eqToHom (obj_lowerRow_loopPairs G _ _).symm)
        (RibbonDiagramB.obj R ◁ eqToHom (obj_upperRow_loopPairs G _ _) ≫ ψ)))
    {d : (Fin G → ι) → ℕ}
    (φ : ∀ a, Fin (d a) → (𝟙_ C ⟶ RibbonDiagramB.obj R ⊗ lowerLoops G fun i => V (a i)))
    (hφ : ∀ a, LinearIndependent k (φ a)) :
    LinearIndependent k fun p : Σ a, Fin (d a) => fillingVector map u (A p.1 (φ p.1 p.2)) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg p => ?_
  refine Fintype.linearIndependent_iff.mp (hφ p.1) (fun j => g ⟨p.1, j⟩) ?_ p.2
  refine eq_zero_of_forall_sum_eval_pairingDiagram hmod hS e he
    (fun a => ∑ j, g ⟨a, j⟩ • φ a j) (fun b ψ => ?_) p.1
  choose X hX hXv using fun q : Σ a, Fin (d a) => hglue q.1 (φ q.1 q.2) b ψ
  have h0 : ∑ q, g q * value (X q) = 0 := by
    have h := congrArg (map (B b ψ) ≫ u.inv).hom hg
    simp only [map_sum, map_smul, closing_fillingVector hfun hvalue (hX _), map_zero] at h
    exact h
  let l : ∀ a : Fin G → ι,
      (RibbonDiagramB.obj R ⊗ lowerLoops G fun i => V (a i)) ⟶ 𝟙_ C := fun a =>
    RibbonDiagramB.obj R ◁ eqToHom (obj_lowerRow_loopPairs G _ _).symm ≫
      RibbonDiagramB.obj R ◁ ringsMap (loopPairs G (fun i => V (a i)) fun i => V (b i)) ≫
        RibbonDiagramB.obj R ◁ eqToHom (obj_upperRow_loopPairs G _ _) ≫ ψ
  have hl : ∀ a f, RibbonDiagramB.eval θ (pairingDiagram R
      (loopPairs G (fun i => V (a i)) fun i => V (b i))
      (f ≫ RibbonDiagramB.obj R ◁ eqToHom (obj_lowerRow_loopPairs G _ _).symm)
      (RibbonDiagramB.obj R ◁ eqToHom (obj_upperRow_loopPairs G _ _) ≫ ψ)) = f ≫ l a := fun a f =>
    (eval_pairingDiagram θ _ _ _ _).trans (Category.assoc _ _ _)
  have hv : ∀ q, value (X q) • 𝟙 (𝟙_ C) = c • (φ q.1 q.2 ≫ l q.1) := fun q =>
    (hXv q).trans (congrArg (c • ·) (hl q.1 _))
  refine (Finset.sum_congr rfl fun a _ => hl a _).trans ((smul_eq_zero_iff_right hc).mp ?_)
  calc c • ∑ a, (∑ j, g ⟨a, j⟩ • φ a j) ≫ l a = ∑ q, (g q * value (X q)) • 𝟙 (𝟙_ C) := by
        simp only [Fintype.sum_sigma, Preadditive.sum_comp, Linear.smul_comp, Finset.smul_sum,
          mul_smul, hv, smul_comm c]
    _ = 0 := by rw [← Finset.sum_smul, h0, zero_smul]

/-- **The space has at least the dimension of the weight of the row in the genus.** -/
theorem genusWeight_le_finrank (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (e : ι ≃ TensorCat.SimpleClass C)
    (he : ∀ i, Nonempty ((e i).out ≅ V i)) {dual : ι → ι}
    (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i))) (hfun : IsGraphFunctor obj map μ u)
    (hvalue : ∀ X, u.hom ≫ map X ≫ u.inv = value X • 𝟙 (𝟙_ (ModuleCat.{w} k)))
    {S : DecoratedSurface C} [Module.Finite k (obj S)] {R : FreeMonoidalCategory (C × Bool)}
    {l : List ι} (hR : Nonempty (RibbonDiagramB.obj R ≅ tensorList (l.map V))) {G : ℕ}
    (A : ∀ a : Fin G → ι, (𝟙_ C ⟶ RibbonDiagramB.obj R ⊗ lowerLoops G fun i => V (a i)) →
      DecoratedCobordism DecoratedSurface.empty S)
    (B : ∀ b : Fin G → ι, (RibbonDiagramB.obj R ⊗ upperLoops G (fun i => V (b i)) ⟶ 𝟙_ C) →
      DecoratedCobordism S DecoratedSurface.empty) {c : k} (hc : c ≠ 0)
    (hglue : ∀ a φ b ψ, ∃ X, (A a φ).IsGluing (B b ψ) X ∧
      value X • 𝟙 (𝟙_ C) = c • RibbonDiagramB.eval θ (pairingDiagram R
        (loopPairs G (fun i => V (a i)) fun i => V (b i))
        (φ ≫ RibbonDiagramB.obj R ◁ eqToHom (obj_lowerRow_loopPairs G _ _).symm)
        (RibbonDiagramB.obj R ◁ eqToHom (obj_upperRow_loopPairs G _ _) ≫ ψ))) :
    genusWeight dual (fusionWeight k V) G l ≤ finrank k (obj S) := by
  classical
  choose φ hφ using fun a : Fin G → ι => exists_linearIndependent_of_le_finrank
    (le_refl (finrank k (𝟙_ C ⟶ RibbonDiagramB.obj R ⊗ lowerLoops G fun i => V (a i))))
  rw [← sum_finrank_lowerLoops hdual G _ l hR]
  simpa using (linearIndependent_fillingVector hmod hS e he hfun hvalue A B hc hglue φ
    hφ).fintype_card_le_finrank

end SkeinStructure.GraphBasis.Pairing

end

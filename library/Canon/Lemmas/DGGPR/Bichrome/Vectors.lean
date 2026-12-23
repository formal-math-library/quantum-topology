import Canon.Lemmas.DGGPR.Bichrome.Map
import Canon.Lemmas.DGGPR.Bichrome.Morphisms

/-!
# The vectors of fillings in the state spaces

## Main definitions

* `DGGPR.StateSpace.vector`: the vector of a filling.

## Main results

* `DGGPR.StateSpace.map_vector`: the vectors of composites.
* `DGGPR.StateSpace.hom_ext`: linear maps agree when they do on the vectors of fillings.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

universe w v u

noncomputable section

namespace DGGPR

open SkeinStructure.GraphBasis GraphCob BichromeCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {S T : DecoratedSurface C}

section Maps

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]
  (θ : 𝟭 C ≅ 𝟭 C) (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
  (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (D δ : k)

/-- The vector of a filling in the state space. -/
def StateSpace.vector (N : BichromeCobordism i DecoratedSurface.empty S) (hN : N.IsAdmissible) :
    StateSpace k θ hF Λ t D δ S :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨N, hN⟩) 1)

variable {k θ hF Λ t D δ}

/-- Diffeomorphic fillings have the same vector. -/
theorem StateSpace.vector_congr {N N' : BichromeCobordism i DecoratedSurface.empty S}
    (h : N.hom = N'.hom) (hN hN') : vector k θ hF Λ t D δ N hN = vector k θ hF Λ t D δ N' hN' :=
  congrArg (fun N => Submodule.Quotient.mk (Finsupp.single N 1))
    (Quot.sound (Quotient.exact h : N.toDecorated.IsDiffeomorphic N'.toDecorated))

/-- The vectors of composites. -/
theorem StateSpace.map_vector {M : BichromeCobordism i S T} (hM : M.IsAdmissible)
    {N : BichromeCobordism i DecoratedSurface.empty S} (hN : N.IsAdmissible)
    {X : BichromeCobordism i DecoratedSurface.empty T} (hX : X.IsAdmissible)
    (h : N.hom ≫ M.hom = X.hom) :
    map k θ hF Λ t D δ M hM (vector k θ hF Λ t D δ N hN) = vector k θ hF Λ t D δ X hX := by
  obtain ⟨Y, hY⟩ := N.exists_isGluing M
  have hYa := hN.of_isGluing hM hY
  exact (map_mk k θ hF Λ t D δ hM ⟨N, hN⟩ ⟨Y, hYa⟩ hY).trans
    (vector_congr ((hom_comp hY).symm.trans h) _ _)

/-- The vectors of fillings span. -/
theorem StateSpace.hom_ext {V : Type*} [AddCommGroup V] [Module k V]
    {f g : StateSpace k θ hF Λ t D δ S →ₗ[k] V}
    (h : ∀ N hN, f (vector k θ hF Λ t D δ N hN) = g (vector k θ hF Λ t D δ N hN)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun N => LinearMap.ext_ring (by
    obtain ⟨⟨N, hN⟩, rfl⟩ := Quot.exists_rep N
    exact h N hN))

/-- Diffeomorphic cobordisms have the same map. -/
theorem StateSpace.map_congr {M M' : BichromeCobordism i S T} (h : M.hom = M'.hom) (hM hM') :
    map k θ hF Λ t D δ M hM = map k θ hF Λ t D δ M' hM' :=
  hom_ext fun N hN => by
    obtain ⟨Y, hY⟩ := N.exists_isGluing M
    have hYa := hN.of_isGluing hM hY
    rw [map_vector hM hN hYa (hom_comp hY), map_vector hM' hN hYa (h ▸ hom_comp hY)]

/-- The maps of composites. -/
theorem StateSpace.map_comp {R : DecoratedSurface C} {M : BichromeCobordism i R S}
    {N : BichromeCobordism i S T} {X : BichromeCobordism i R T} (h : M.hom ≫ N.hom = X.hom)
    (hM hN hX) (x) : map k θ hF Λ t D δ X hX x =
      map k θ hF Λ t D δ N hN (map k θ hF Λ t D δ M hM x) := by
  refine LinearMap.congr_fun (f := map k θ hF Λ t D δ X hX)
    (g := map k θ hF Λ t D δ N hN ∘ₗ map k θ hF Λ t D δ M hM) (hom_ext fun P hP => ?_) x
  obtain ⟨Y, hY⟩ := P.exists_isGluing M
  obtain ⟨Z, hZ⟩ := Y.exists_isGluing N
  have hYa := hP.of_isGluing hM hY
  have hZa := hYa.of_isGluing hN hZ
  rw [LinearMap.comp_apply, map_vector hM hP hYa (hom_comp hY), map_vector hN hYa hZa (hom_comp hZ)]
  exact map_vector hX hP hZa (by rw [← h, ← hom_comp hZ, ← hom_comp hY, Category.assoc])

end Maps

end DGGPR

end

import Canon.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Trace


open CategoryTheory Coalgebra PrincipalBundle ModularFunctor.LabelSet
open scoped TensorProduct MatrixGroups

universe u v w

noncomputable section

/-- The comodule maps from `Q` to `P`, for two right comodules over one coalgebra.  This is the space
`Published3.comoduleHom Q P`. -/
def RightComodule.conformalBlock {R C E W : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] [AddCommMonoid E] [Module R E] [AddCommMonoid W] [Module R W]
    (P : RightComodule R C E) (Q : RightComodule R C W) : Submodule R (W →ₗ[R] E) where
  carrier := {f | P.coact ∘ₗ f = f.rTensor C ∘ₗ Q.coact}
  add_mem' {f g} hf hg := by
    have hf' : P.coact ∘ₗ f = f.rTensor C ∘ₗ Q.coact := hf
    have hg' : P.coact ∘ₗ g = g.rTensor C ∘ₗ Q.coact := hg
    show P.coact ∘ₗ (f + g) = (f + g).rTensor C ∘ₗ Q.coact
    rw [LinearMap.comp_add, LinearMap.rTensor_add, LinearMap.add_comp, hf', hg']
  zero_mem' := by
    show P.coact ∘ₗ 0 = (0 : W →ₗ[R] E).rTensor C ∘ₗ Q.coact
    rw [LinearMap.comp_zero, LinearMap.rTensor_zero, LinearMap.zero_comp]
  smul_mem' c f hf := by
    have hf' : P.coact ∘ₗ f = f.rTensor C ∘ₗ Q.coact := hf
    show P.coact ∘ₗ (c • f) = (c • f).rTensor C ∘ₗ Q.coact
    rw [LinearMap.comp_smul, LinearMap.rTensor_smul, LinearMap.smul_comp, hf']

/-- The inner product `(dim W)⁻¹ tr (f* g)` of two comodule maps `f` and `g` from `W` to `E`, for
comodules on finite-dimensional inner product spaces.

This is only the formula for the inner product of a conformal block `E(Y, λ)` of a gauge theory with
finite gauge group, not the conformal block itself.  There `E` is the space of a surface `Y`, as a
unitary comodule over the coalgebra of the boundary of `Y`, and `W` is the irreducible
corepresentation given by the labels `λ`, with an invariant inner product.  None of this is asked
here: the comodules are any two over any coalgebra, and their inner products need not be
invariant. -/
def RightComodule.conformalBlockInner {C E W : Type*} [AddCommGroup C] [Module ℂ C]
    [Coalgebra ℂ C] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (P : RightComodule ℂ C E) (Q : RightComodule ℂ C W) (f g : P.conformalBlock Q) : ℂ :=
  (Module.finrank ℂ W : ℂ)⁻¹ *
    LinearMap.trace ℂ W (LinearMap.adjoint (f : W →ₗ[ℂ] E) ∘ₗ (g : W →ₗ[ℂ] E))

/-- The *fusion coefficient* `N^l_{mn}` of a modular functor `V`: the dimension of its space on a
pair of pants `P`, whose first boundary circle is parametrised positively and labelled `l`, while
the other two are parametrised negatively and labelled `m` and `n`.  A negative circle with the
label `m` is given as a positive one with the label `dual m`.  The first argument is the upper
index: the fusion product of `m` and `n` contains `l` with this multiplicity.

See more: freed-quinn-finite-gauge-group p.27
Convention: the modular functor is any one with finitely many labels, where the source has that of a finite gauge theory. -/
def ModularFunctor.fusionCoeff {L : Type} [ModularFunctor.LabelSet L] [Finite L]
    (V : ModularFunctor L) (P : ModularFunctor.StandardSurface 3) (l m n : L) : ℕ :=
  Module.finrank ℂ ((V.space (P.labeled ![l, (dual m), (dual n)])))

namespace PrincipalBundle

variable {F : Type*} [Group F] [TopologicalSpace F] {X X' : Type u} [TopologicalSpace X]
  [TopologicalSpace X']

def mapBaseFunctor (h : X ≃ₜ X') : PrincipalBundle.{u} F X ⥤ PrincipalBundle.{u} F X' where
  obj P :=
    { E := P.E
      proj := h ∘ P.proj
      proj_smul := fun g p => congrArg h (P.proj_smul g p)
      exists_trivialization := fun b => by
        obtain ⟨e, hb, he⟩ := P.exists_trivialization (h.symm b)
        exact ⟨e.homeomorphComp h, hb, fun p hp g => he p hp g⟩ }
  map {P Q} f := Hom.mk (Hom.toFun (P := P) (Q := Q) f) (fun p => congrArg h (Hom.proj_comp f p))
    (Hom.map_smul (P := P) (Q := Q) f)
  map_id _ := rfl
  map_comp _ _ := rfl

def mapBaseSymmIso (h : X ≃ₜ X') (P : PrincipalBundle.{u} F X') :
    (mapBaseFunctor h).obj ((mapBaseFunctor h.symm).obj P) ≅ P where
  hom := Hom.mk (ContinuousMap.id P.E) (fun p => (h.apply_symm_apply (P.proj p)).symm)
    (fun _ _ => rfl)
  inv := Hom.mk (ContinuousMap.id P.E) (fun p => h.apply_symm_apply (P.proj p))
    (fun _ _ => rfl)
  hom_inv_id := rfl
  inv_hom_id := rfl

end PrincipalBundle

namespace DijkgraafWitten

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

def circleProdHomeomorph {Y : Type u} [TopologicalSpace Y] (B : Set Y) :
    ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ B : Set _) ≃ₜ AddCircle (1 : ℝ) × B :=
  (Homeomorph.Set.prod _ B).trans ((Homeomorph.Set.univ _).prodCongr (Homeomorph.refl B))

def auxiliaryPartitionFunction {Y : Type u} [TopologicalSpace Y] (B : Set Y)
    (L : Bun Γ (AddCircle (1 : ℝ) × B) ⥤ MetrizedLine.{w})
    (e : ∀ P : Bun Γ (AddCircle (1 : ℝ) × Y),
      L.obj ((mapBaseFunctor (F := Γ) (circleProdHomeomorph B)).core.obj
        ((restrictFunctor (F := Γ) (Set.univ ×ˢ B)).core.obj P)))
    (Q : Bun Γ (AddCircle (1 : ℝ) × B)) : L.obj Q :=
  (show L.obj _ ≃ₗᵢ[ℂ] L.obj Q from
    L.map (⟨mapBaseSymmIso (circleProdHomeomorph B) Q.of⟩ :
      (mapBaseFunctor (circleProdHomeomorph B)).core.obj
        ((mapBaseFunctor (circleProdHomeomorph B).symm).core.obj Q) ⟶ Q))
    (twistedRelPartitionFunction ((mapBaseFunctor (circleProdHomeomorph B)).core ⋙ L) e
      ((mapBaseFunctor (circleProdHomeomorph B).symm).core.obj Q))

end DijkgraafWitten

def Module.character (R B M : Type*) [CommRing R] [Ring B] [AddCommGroup M] [Module R M]
    [Module B M] [SMulCommClass B R M] (ξ : B) : R :=
  LinearMap.trace R M (DistribSMul.toLinearMap R M ξ)

def ModularGroup.lowerT : SL(2, ℤ) :=
  ⟨!![1, 0; 1, 1], by simp only [Matrix.det_fin_two_of, mul_one, sub_zero]⟩

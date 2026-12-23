/-
Symmetric monoidal functors from the bordism category to affine Hamiltonian schemes.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.PowerObject
import Canon.Lemmas.Bordism.Circles
import Canon.Lemmas.Bordism.ComparisonData
import Canon.Lemmas.Bordism.ComponentOrthogonal
import Canon.Lemmas.Bordism.DiffeoFunctor

/-!
# Bordisms and affine Hamiltonian schemes

A closed one-manifold goes to the power of a group indexed by its components.  An assignment of
morphisms between these powers to the classes of bordisms is a symmetric monoidal functor as soon as
it respects gluing, disjoint unions and diffeomorphisms and its values on the cylinder over the
circle and on the empty bordism are identities.

## Main definitions

* `HamiltonianCat.powComponents G M`: the power of `G` indexed by the components of `M`.
* `HamiltonianCat.diffeoFunctor G`: these powers as a functor of diffeomorphisms.
* `HamiltonianCat.IsFunctorial v`: the laws of an assignment.
* `HamiltonianCat.IsFunctorial.functor`: the functor.

## Main results

* `HamiltonianCat.IsFunctorial.exists_braided`: the functor is symmetric monoidal.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold

attribute [local instance] finite_connectedComponents isEmpty_components_empty

namespace HamiltonianCat

section Powers

variable {reduced : Prop} (G : HamiltonianCat reduced)

/-- The power of an object with the factors `ι`. -/
abbrev pow (ι : Type) [Finite ι] : HamiltonianCat reduced :=
  G.powers.obj ι

/-- The power without factors. -/
abbrev powEmpty (ι : Type) [IsEmpty ι] : 𝟙_ (HamiltonianCat reduced) ≅ G.pow ι :=
  G.powers.empty ι

variable {ι κ τ ι' κ' ρ : Type} [Finite ι] [Finite κ] [Finite τ] [Finite ι'] [Finite κ'] [Finite ρ]

/-- Powers with relabelled factors. -/
abbrev powCongr (σ : ι ≃ κ) : G.pow ι ≅ G.pow κ :=
  G.powers.congr σ

/-- The product of two powers as a power, the factors being placed along `e`. -/
abbrev powSum (e : ι ⊕ κ ≃ τ) : G.pow ι ⊗ G.pow κ ≅ G.pow τ :=
  G.powers.sum e

theorem powCongr_refl : (G.powCongr (Equiv.refl ι)).hom = 𝟙 (G.pow ι) :=
  G.powers.congr_refl

/-- Relabellings compose. -/
theorem powCongr_trans (σ : ι ≃ κ) (σ' : κ ≃ τ) :
    (G.powCongr σ).hom ≫ (G.powCongr σ').hom = (G.powCongr (σ.trans σ')).hom :=
  G.powers.congr_comp σ σ'

/-- The factors of a product of powers may be relabelled. -/
theorem powSum_comp_powCongr (e : ι ⊕ κ ≃ τ) (σ : τ ≃ ρ) :
    (G.powSum e).hom ≫ (G.powCongr σ).hom = (G.powSum (e.trans σ)).hom :=
  G.powers.sum_comp_congr e σ

/-- Relabelling the factors before multiplying. -/
theorem powCongr_tensorHom_comp_powSum (σ : ι ≃ ι') (σ' : κ ≃ κ') (e : ι' ⊕ κ' ≃ τ) :
    ((G.powCongr σ).hom ⊗ₘ (G.powCongr σ').hom) ≫ (G.powSum e).hom =
      (G.powSum ((σ.sumCongr σ').trans e)).hom :=
  G.powers.tensorHom_comp_sum σ σ' e

end Powers

variable {reduced : Prop} {G : HamiltonianCat reduced}

variable (G) in
/-- The power of `G` whose factors are the components of a closed one-manifold. -/
abbrev powComponents (M : ClosedOrientedManifold 1) : HamiltonianCat reduced :=
  G.pow (ConnectedComponents M.carrier)

variable (G) in
/-- The powers of `G` indexed by the components, as a functor of diffeomorphisms. -/
def diffeoFunctor : DiffeoFunctor (HamiltonianCat reduced) where
  obj := G.powComponents
  map d _ := (G.powCongr (componentsCongr d)).hom
  map_refl M := by
    refine (congrArg (fun e ↦ (G.powCongr e).hom) (Equiv.ext fun x ↦ ?_)).trans G.powCongr_refl
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rfl
  map_trans d _ e _ := by
    refine (congrArg (fun e ↦ (G.powCongr e).hom) (Equiv.ext fun x ↦ ?_)).trans
      (G.powCongr_trans _ _).symm
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rfl
  map_circle d _ := by
    refine (congrArg (fun e ↦ (G.powCongr e).hom) (Equiv.ext fun x ↦ ?_)).trans G.powCongr_refl
    exact circleComponent.symm.injective rfl
  sum M N := G.powSum (componentsSum M N)
  empty := G.powEmpty _
  sum_map d _ e _ := by
    refine (G.powSum_comp_powCongr _ _).trans (Eq.trans ?_
      (G.powCongr_tensorHom_comp_powSum _ _ _).symm)
    refine congrArg (fun e ↦ (G.powSum e).hom) (Equiv.ext fun x ↦ ?_)
    obtain x | x := x <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x <;> rfl
  sum_assoc M N L := by
    refine (congrArg (CategoryStruct.comp ((G.powSum (componentsSum M N)).hom ▷ G.powComponents L))
      (G.powSum_comp_powCongr _ _)).trans (G.powers.sum_assoc _ _ _ _ (Equiv.ext fun x ↦ ?_))
    obtain ((x | x) | x) := x <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x <;> rfl
  sum_comm M N := by
    refine (G.powSum_comp_powCongr _ _).trans (Eq.trans ?_ (G.powers.braiding_comp_sum _).symm)
    refine congrArg (fun e ↦ (G.powSum e).hom) (Equiv.ext fun x ↦ ?_)
    obtain x | x := x <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x <;> rfl
  sum_empty M := by
    refine (congrArg (CategoryStruct.comp (G.powComponents M ◁ (G.powEmpty _).hom))
      (G.powSum_comp_powCongr _ _)).trans ((G.powers.whiskerLeft_empty_comp_sum _).trans ?_)
    refine (congrArg (fun e ↦ CategoryStruct.comp _ (G.powCongr e).hom)
      (a₂ := Equiv.refl _) (Equiv.ext fun x ↦ ?_)).trans
        ((congrArg _ G.powCongr_refl).trans (Category.comp_id _))
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rfl

/-- An assignment of morphisms between powers of `G` to classes of bordisms respects gluing,
disjoint unions and relabellings of the incoming end, and sends the cylinder over the circle and the
empty bordism to identities. -/
structure IsFunctorial (v : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
    (G.powComponents M ⟶ G.powComponents N)) : Prop where
  map_circle : v (𝟙 circle) = 𝟙 _
  map_empty : v (𝟙 (empty 1)) = 𝟙 _
  map_comp : ∀ {M N P : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P), v (f ≫ g) = v f ≫ v g
  map_sum : ∀ {M N M' N' : ClosedOrientedManifold 1} (f : M ⟶ N) (g : M' ⟶ N'),
    (v f ⊗ₘ v g) ≫ (G.powSum (componentsSum N N')).hom =
      (G.powSum (componentsSum M M')).hom ≫ v (Hom.tensor f g)
  map_diffeo : ∀ {M M' N : ClosedOrientedManifold 1} (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier)
    (hφ : M.orientation.Preserves M'.orientation φ) (g : M' ⟶ N),
    v (Hom.ofDiffeo φ hφ ≫ g) = (G.powCongr (componentsCongr φ)).hom ≫ v g

namespace IsFunctorial

variable {v : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
  (G.powComponents M ⟶ G.powComponents N)} (h : IsFunctorial v)

include h

/-- Cylinders go to identities. -/
theorem map_id (M : ClosedOrientedManifold 1) : v (𝟙 M) = 𝟙 _ := by
  have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  refine induction_on_circles circle (P := fun M ↦ v (𝟙 M) = 𝟙 _) (fun M N φ hφ hM ↦ ?_)
    h.map_empty (fun N hN ↦ ?_) M
  · have h₁ := h.map_diffeo φ.symm hφ.diffeomorph_symm (𝟙 M)
    rw [hM, Category.comp_id, Category.comp_id] at h₁
    have h₂ := h.map_comp (𝟙 N) (Hom.ofDiffeo φ.symm hφ.diffeomorph_symm)
    rw [Category.id_comp, h₁] at h₂
    exact (cancel_mono _).1 (h₂.symm.trans (Category.id_comp _).symm)
  · have h₁ := h.map_sum (𝟙 circle) (𝟙 N)
    rw [h.map_circle, hN, id_tensorHom_id, Category.id_comp] at h₁
    exact (cancel_epi _).1 ((congrArg _ (congrArg v (Hom.id_tensor_id circle N).symm)).trans
      (h₁.symm.trans (Category.comp_id _).symm))

/-- A diffeomorphism goes to the relabelling of the factors. -/
theorem map_ofDiffeo {M N : ClosedOrientedManifold 1} (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hφ : M.orientation.Preserves N.orientation φ) :
    v (Hom.ofDiffeo φ hφ) = (G.powCongr (componentsCongr φ)).hom := by
  have h₁ := h.map_diffeo φ hφ (𝟙 N)
  rwa [h.map_id, Category.comp_id, Category.comp_id] at h₁

/-- The functor. -/
@[simps]
def functor : ClosedOrientedManifold 1 ⥤ HamiltonianCat reduced where
  obj := G.powComponents
  map := v
  map_id := h.map_id
  map_comp := h.map_comp

/-- The functor is symmetric monoidal, products of powers being powers. -/
theorem exists_braided : ∃ _ : h.functor.Braided,
    (∀ M N, Functor.Monoidal.μIso h.functor M N = G.powSum (componentsSum M N)) ∧
      Functor.Monoidal.εIso h.functor = G.powEmpty (ConnectedComponents (empty 1).carrier) := by
  refine exists_braided_of_comparison h.functor G.diffeoFunctor.sum G.diffeoFunctor.empty
    (fun f g ↦ h.map_sum f g) (fun M N P ↦ ?_) (fun M ↦ ?_) fun M N ↦ ?_
  · exact (congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _)
      (h.map_ofDiffeo _ _))).trans (G.diffeoFunctor.sum_assoc M N P)
  · exact (congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _)
      (h.map_ofDiffeo _ _))).trans (G.diffeoFunctor.sum_empty M)
  · exact (congrArg (CategoryStruct.comp _) (h.map_ofDiffeo _ _)).trans
      (G.diffeoFunctor.sum_comm M N)

end IsFunctorial

end HamiltonianCat

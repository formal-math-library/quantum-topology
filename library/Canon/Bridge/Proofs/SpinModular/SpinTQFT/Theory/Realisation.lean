/-
A spin field theory from a channel and a realisation of spin bordisms.
-/
import Canon.Bordism.SpinExtendedTQFT
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.Theory
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The spin theory of a channel

A realisation of spin bordisms in a symmetric monoidal category sends spin surfaces to objects and
spin bordisms to morphisms, compatibly with gluing, cylinders, disjoint unions and bent cylinders.
With a channel of that category it gives a spin field theory, whose spaces are the super spaces,
written in coordinates.

## Main definitions

* `Canon.SpinTQFT.Realisation`: realisations of spin bordisms.
* `Canon.SpinTQFT.Realisation.theory`: the theory.

## Main results

* `Canon.SpinTQFT.Realisation.closedValue_theory`
-/

noncomputable section

open CategoryTheory MonoidalCategory Module BordismB
open scoped TensorProduct

namespace Canon.SpinTQFT

universe v u

open scoped Manifold ContDiff in
/-- The diffeomorphisms between the manifolds of two spin bordisms. -/
abbrev BordismDiffeo {S S' T T' : ExtendedSpinSurface} (W : ExtendedSpinBordism S S') (W' : ExtendedSpinBordism T T') :=
  W.toExtendedBordismB.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
    W'.toExtendedBordismB.toBordismB.carrier

variable (𝒞 : Type u) [Category.{v} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]

/-- A realisation of spin bordisms in a symmetric monoidal category. -/
structure Realisation where
  /-- The object of a spin surface. -/
  obj : ExtendedSpinSurface → 𝒞
  /-- The morphism of a spin bordism. -/
  mor : ∀ {S T : ExtendedSpinSurface}, ExtendedSpinBordism S T → (obj S ⟶ obj T)
  /-- The object of a disjoint union. -/
  sumIso : ∀ (S S' : ExtendedSpinSurface) σ, SpinSurface.IsSum S S' σ →
    (obj S ⊗ obj S' ≅ obj ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩)
  /-- The object of the empty spin surface. -/
  unitIso : 𝟙_ 𝒞 ≅ obj ExtendedSpinSurface.empty
  mor_congr : ∀ {S S' : ExtendedSpinSurface} (W W' : ExtendedSpinBordism S S')
    (ψ : BordismDiffeo W W'),
    W.toExtendedBordismB.toBordismB.orientation.Preserves
      W'.toExtendedBordismB.toBordismB.orientation ψ →
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.toExtendedSurface.surface.carrier,
      p.1.1 0 < ε → ψ (W.toExtendedBordismB.toBordismB.inCollar p) =
        W'.toExtendedBordismB.toBordismB.inCollar p) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S'.toExtendedSurface.surface.carrier,
      p.1.1 0 < ε → ψ (W.toExtendedBordismB.toBordismB.outCollar p) =
        W'.toExtendedBordismB.toBordismB.outCollar p) →
    W.toExtendedBordismB.weight = W'.toExtendedBordismB.weight →
    W.spin.IsPullback ψ W'.spin W.toExtendedBordismB.toBordismB.endFrames → mor W = mor W'
  mor_gluing : ∀ {S S' S'' : ExtendedSpinSurface} (W₁ : ExtendedSpinBordism S S') (W₂ : ExtendedSpinBordism S' S'')
    (X : ExtendedSpinBordism S S'') j₁ j₂, W₁.IsGluing W₂ X j₁ j₂ → mor X = mor W₁ ≫ mor W₂
  exists_cylinder : ∀ S : ExtendedSpinSurface, ∃ W : ExtendedSpinBordism S S, W.IsCylinder ∧ mor W = 𝟙 _
  mor_sum : ∀ {S S' T T' : ExtendedSpinSurface} (W : ExtendedSpinBordism S T) (W' : ExtendedSpinBordism S' T')
    σ₀ (h₀ : SpinSurface.IsSum S S' σ₀) σ₁ (h₁ : SpinSurface.IsSum T T' σ₁)
    (q : Manifold.RigidSpinStructure
      (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.orientation) hin hout,
    W.spin.IsPullback
      (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
      Sum.inl q W.toExtendedBordismB.toBordismB.endFrames →
    W'.spin.IsPullback
      (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
      Sum.inr q W'.toExtendedBordismB.toBordismB.endFrames →
    (sumIso S S' σ₀ h₀).hom ≫
        mor (⟨W.toExtendedBordismB.sum W'.toExtendedBordismB, q, hin, hout⟩ :
          ExtendedSpinBordism ⟨_, σ₀⟩ ⟨_, σ₁⟩) =
      (mor W ⊗ₘ mor W') ≫ (sumIso T T' σ₁ h₁).hom
  exists_associator : ∀ (S S' S'' : ExtendedSpinSurface) σ (h : SpinSurface.IsSum S S' σ) σ' (h' : SpinSurface.IsSum S' S'' σ')
    ρ (k : SpinSurface.IsSum ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩ S'' ρ)
    ρ' (k' : SpinSurface.IsSum S ⟨S'.toExtendedSurface.sum S''.toExtendedSurface, σ'⟩ ρ'),
    ∃ W : ExtendedSpinBordism ⟨_, ρ⟩ ⟨_, ρ'⟩,
      W.IsMappingCylinder
        (ClosedOrientedManifold.sumAssoc S.toExtendedSurface.surface S'.toExtendedSurface.surface
          S''.toExtendedSurface.surface)
        (ClosedOrientedManifold.preserves_sumAssoc S.toExtendedSurface.surface
          S'.toExtendedSurface.surface S''.toExtendedSurface.surface) ∧
      ((sumIso S S' σ h).hom ▷ obj S'') ≫ (sumIso _ S'' ρ k).hom ≫ mor W =
        (α_ _ _ _).hom ≫ (obj S ◁ (sumIso S' S'' σ' h').hom) ≫ (sumIso S _ ρ' k').hom
  exists_leftUnitor : ∀ (S : ExtendedSpinSurface) σ (h : SpinSurface.IsSum ExtendedSpinSurface.empty S σ),
    ∃ W : ExtendedSpinBordism ⟨_, σ⟩ S,
      W.IsMappingCylinder (ClosedOrientedManifold.emptySum S.toExtendedSurface.surface)
        (ClosedOrientedManifold.preserves_emptySum S.toExtendedSurface.surface) ∧
      (unitIso.hom ▷ obj S) ≫ (sumIso _ S σ h).hom ≫ mor W = (λ_ _).hom
  exists_rightUnitor : ∀ (S : ExtendedSpinSurface) σ (h : SpinSurface.IsSum S ExtendedSpinSurface.empty σ),
    ∃ W : ExtendedSpinBordism ⟨_, σ⟩ S,
      W.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.toExtendedSurface.surface)
        (ClosedOrientedManifold.preserves_sumEmpty S.toExtendedSurface.surface) ∧
      (obj S ◁ unitIso.hom) ≫ (sumIso S _ σ h).hom ≫ mor W = (ρ_ _).hom
  exists_braiding : ∀ (S S' : ExtendedSpinSurface) σ (h : SpinSurface.IsSum S S' σ) σ' (h' : SpinSurface.IsSum S' S σ'),
    ∃ W : ExtendedSpinBordism ⟨_, σ⟩ ⟨_, σ'⟩,
      W.IsMappingCylinder
        (ClosedOrientedManifold.sumComm S.toExtendedSurface.surface S'.toExtendedSurface.surface)
        (ClosedOrientedManifold.preserves_sumComm S.toExtendedSurface.surface
          S'.toExtendedSurface.surface) ∧
      (sumIso S S' σ h).hom ≫ mor W = (β_ _ _).hom ≫ (sumIso S' S σ' h').hom
  exists_evaluation : ∀ S : ExtendedSpinSurface,
    ∃ (σbar : Manifold.RigidSpinStructure S.toExtendedSurface.reverse.surface.orientation)
      (σ : Manifold.RigidSpinStructure
        (S.toExtendedSurface.reverse.sum S.toExtendedSurface).surface.orientation)
      (h : SpinSurface.IsSum ⟨S.toExtendedSurface.reverse, σbar⟩ S σ)
      (q : Manifold.RigidSpinStructure (BordismB.cylinder S.toExtendedSurface.surface).orientation),
      ∃ h₀ h₁, IsProductSpin S.spin q ∧
        ∃ P : ExactPairing (obj S) (obj ⟨S.toExtendedSurface.reverse, σbar⟩),
          (sumIso _ S σ h).hom ≫ mor (S := ⟨_, σ⟩) (T := ExtendedSpinSurface.empty)
            ⟨ExtendedBordismB.evaluation S.toExtendedSurface, q, h₀, h₁⟩ ≫ unitIso.inv =
              P.evaluation'

variable {𝒞} {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → ℂ} (C : Channel τ) (R : Realisation 𝒞) {X Y : 𝒞}

namespace Channel

/-- The linear isomorphism of an isomorphism on super spaces. -/
def superIso (i : X ≅ Y) : C.Super X ≃ₗ[ℂ] C.Super Y :=
  LinearEquiv.ofLinearMap (C.superMap i.hom) (C.superMap i.inv)
    (LinearMap.ext fun p => by simp [C.superMap_superMap])
    (LinearMap.ext fun p => by simp [C.superMap_superMap])

@[simp]
theorem superIso_apply (i : X ≅ Y) (p : C.Super X) : C.superIso i p = C.superMap i.hom p :=
  rfl

/-- The maps of morphisms are even. -/
theorem superMap_parity (f : X ⟶ Y) (p : C.Super X) :
    C.superMap f (C.parity X p) = C.parity Y (C.superMap f p) := by
  refine Prod.ext ?_ (Subtype.ext ?_) <;> simp

/-- A super space in coordinates. -/
def coordinates (X : 𝒞) : C.Super X ≃ₗ[ℂ] (Fin (finrank ℂ (C.Super X)) → ℂ) :=
  have := C.finite_super X
  (Module.finBasis ℂ (C.Super X)).equivFun

end Channel

/-- Exchanged vectors of given degrees. -/
theorem Channel.mul_exchange {p : C.Super X} {q : C.Super Y} {a b : ZMod 2}
    (hp : C.parity X p = (-1 : ℂ) ^ a.val • p) (hq : C.parity Y q = (-1 : ℂ) ^ b.val • q) :
    C.mul (q.1, 0) p + C.mul (0, q.2) (C.parity X p) = (-1 : ℂ) ^ (a.val * b.val) • C.mul q p := by
  have hz : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have h1 : (1 : ZMod 2).val = 1 := rfl
  obtain ⟨v, w⟩ := q
  simp only [Channel.parity_apply, Prod.smul_mk, Prod.mk.injEq] at hq
  rcases hz b with rfl | rfl
  · obtain rfl : w = 0 := by
      have := hq.2
      simp only [ZMod.val_zero, pow_zero, one_smul] at this
      linear_combination (norm := module) (-2⁻¹ : ℂ) • this
    rw [show ((0 : Space τ Y), (0 : C.oddPart Y)) = (0 : C.Super Y) from rfl, map_zero,
      LinearMap.zero_apply, add_zero, ZMod.val_zero, mul_zero, pow_zero, one_smul]
  · obtain rfl : v = 0 := by
      have := hq.1
      simp only [h1, pow_one] at this
      linear_combination (norm := module) (2⁻¹ : ℂ) • this
    rw [show ((0 : Space τ Y), (0 : C.oddPart Y)) = (0 : C.Super Y) from rfl, map_zero,
      LinearMap.zero_apply, zero_add, hp, h1, mul_one]
    exact LinearMap.map_smul (C.mul (X := Y) (Y := X) _) _ p

/-- Bracketed products of super vectors along a commuting pentagon of morphisms. -/
theorem Channel.superMap_mul_assoc {A B D AB BD L L' : 𝒞} (i : A ⊗ B ⟶ AB) (j : AB ⊗ D ⟶ L)
    (i' : B ⊗ D ⟶ BD) (j' : A ⊗ BD ⟶ L') (W : L ⟶ L')
    (e : (i ▷ D) ≫ j ≫ W = (α_ A B D).hom ≫ (A ◁ i') ≫ j') (p : C.Super A) (q : C.Super B)
    (r : C.Super D) :
    C.superMap W (C.superMap j (C.mul (C.superMap i (C.mul p q)) r)) =
      C.superMap j' (C.mul p (C.superMap i' (C.mul q r))) := by
  rw [C.mul_superMap_left, C.mul_superMap_right, C.superMap_superMap, C.superMap_superMap,
    C.superMap_superMap, e, ← C.superMap_superMap (α_ _ _ _).hom,
    C.superMap_associator_mul]

namespace Realisation

open Channel

variable {S S' T T' : ExtendedSpinSurface}
  {σ₀ : Manifold.RigidSpinStructure (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation}
  {σ₁ : Manifold.RigidSpinStructure (T.toExtendedSurface.sum T'.toExtendedSurface).surface.orientation}

/-- The spaces of the theory, identified with the super spaces. -/
abbrev coords (S : ExtendedSpinSurface) := C.coordinates (R.obj S)

/-- The parity in coordinates. -/
def parity (S : ExtendedSpinSurface) :
    (Fin (finrank ℂ (C.Super (R.obj S))) → ℂ) →ₗ[ℂ] Fin (finrank ℂ (C.Super (R.obj S))) → ℂ :=
  (R.coords C S).toLinearMap ∘ₗ C.parity _ ∘ₗ (R.coords C S).symm.toLinearMap

/-- A vector of a degree has that sign under the parity. -/
theorem parity_eq_of_mem {a : ZMod 2} {x}
    (hx : x ∈ Module.End.involutionGrading (R.parity C S) a) :
    C.parity _ ((R.coords C S).symm x) = (-1 : ℂ) ^ a.val • (R.coords C S).symm x := by
  have h : R.parity C S x = (-1 : ℂ) ^ a.val • x := Module.End.mem_eigenspace_iff.1 hx
  rw [← map_smul, ← h]
  exact ((R.coords C S).symm_apply_apply _).symm

/-- The map of a morphism in coordinates. -/
def map (f : R.obj S ⟶ R.obj T) :
    (Fin (finrank ℂ (C.Super (R.obj S))) → ℂ) →ₗ[ℂ] Fin (finrank ℂ (C.Super (R.obj T))) → ℂ :=
  (R.coords C T).toLinearMap ∘ₗ C.superMap f ∘ₗ (R.coords C S).symm.toLinearMap

@[simp]
theorem symm_map (f : R.obj S ⟶ R.obj T) (x) :
    (R.coords C T).symm (R.map C f x) = C.superMap f ((R.coords C S).symm x) :=
  (R.coords C T).symm_apply_apply _

@[simp]
theorem symm_parity (x) :
    (R.coords C S).symm (R.parity C S x) = C.parity _ ((R.coords C S).symm x) :=
  (R.coords C S).symm_apply_apply _

/-- The product in coordinates. -/
def tensor (S S' : ExtendedSpinSurface) σ (h : SpinSurface.IsSum S S' σ) :=
  (TensorProduct.congr (R.coords C S).symm (R.coords C S').symm).trans
    ((C.mulEquiv _ _).trans ((C.superIso (R.sumIso S S' σ h)).trans
      (R.coords C ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩)))

theorem symm_tensor (σ) (h : SpinSurface.IsSum S S' σ) (x) (y) :
    (R.coords C ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩).symm
        (R.tensor C S S' σ h (x ⊗ₜ[ℂ] y)) =
      C.superMap (R.sumIso S S' σ h).hom
        (C.mul ((R.coords C S).symm x) ((R.coords C S').symm y)) :=
  (R.coords C _).symm_apply_apply _

/-- The unit in coordinates. -/
def unit : (Fin (finrank ℂ (C.Super (R.obj ExtendedSpinSurface.empty))) → ℂ) ≃ₗ[ℂ] ℂ :=
  (R.coords C _).symm.trans ((C.superIso R.unitIso.symm).trans C.superUnit)

theorem unit_apply (v) :
    R.unit C v = C.superUnit (C.superMap R.unitIso.inv ((R.coords C _).symm v)) :=
  rfl

/-- The vector of a scalar is carried from the unit. -/
theorem superMap_unit_symm (v : C.Super (R.obj ExtendedSpinSurface.empty)) :
    C.superMap R.unitIso.hom (C.superMap R.unitIso.inv v) = v :=
  (C.superIso R.unitIso).apply_symm_apply v

theorem parity_empty (x) : R.parity C ExtendedSpinSurface.empty x = x := by
  refine (R.coords C _).symm.injective ?_
  rw [symm_parity]
  conv_lhs => rw [← R.superMap_unit_symm C ((R.coords C _).symm x)]
  rw [← superMap_parity, C.parity_unit, superMap_unit_symm]

theorem map_parity (f : R.obj S ⟶ R.obj T) (x) :
    R.map C f (R.parity C S x) = R.parity C T (R.map C f x) := by
  refine (R.coords C T).symm.injective ?_
  rw [symm_map, symm_parity, symm_parity, symm_map, superMap_parity]

theorem tensor_parity (σ) (h : SpinSurface.IsSum S S' σ) (x) (y) :
    R.tensor C S S' σ h (R.parity C S x ⊗ₜ[ℂ] R.parity C S' y) =
      R.parity C ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩
        (R.tensor C S S' σ h (x ⊗ₜ[ℂ] y)) := by
  refine (R.coords C _).symm.injective ?_
  simp only [symm_tensor, symm_parity, C.parity_mul, superMap_parity]

theorem map_mul (W : R.obj ⟨_, σ₀⟩ ⟶ R.obj ⟨_, σ₁⟩) (h₀ : SpinSurface.IsSum S S' σ₀) (h₁ : SpinSurface.IsSum T T' σ₁)
    (f : R.obj S ⟶ R.obj T) (g : R.obj S' ⟶ R.obj T')
    (e : (R.sumIso S S' σ₀ h₀).hom ≫ W = (f ⊗ₘ g) ≫ (R.sumIso T T' σ₁ h₁).hom) (x) (y) :
    R.map C W (R.tensor C S S' σ₀ h₀ (x ⊗ₜ[ℂ] y)) =
      R.tensor C T T' σ₁ h₁ (R.map C f x ⊗ₜ[ℂ] R.map C g y) := by
  refine (R.coords C _).symm.injective ?_
  simp only [symm_map, symm_tensor]
  rw [C.superMap_superMap, e, ← C.superMap_superMap]
  exact congrArg (C.superMap _) (C.superMap_mul f g _ _)

theorem map_associator {S'' : ExtendedSpinSurface} {σ} (h : SpinSurface.IsSum S S' σ) {σ'} (h' : SpinSurface.IsSum S' S'' σ') {ρ}
    (k : SpinSurface.IsSum ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩ S'' ρ) {ρ'}
    (k' : SpinSurface.IsSum S ⟨S'.toExtendedSurface.sum S''.toExtendedSurface, σ'⟩ ρ')
    (W : R.obj ⟨_, ρ⟩ ⟶ R.obj ⟨_, ρ'⟩)
    (e : ((R.sumIso S S' σ h).hom ▷ R.obj S'') ≫ (R.sumIso _ S'' ρ k).hom ≫ W =
      (α_ _ _ _).hom ≫ (R.obj S ◁ (R.sumIso S' S'' σ' h').hom) ≫ (R.sumIso S _ ρ' k').hom)
    (x) (y) (z) :
    R.map C W (R.tensor C _ S'' ρ k (R.tensor C S S' σ h (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      R.tensor C S _ ρ' k' (x ⊗ₜ[ℂ] R.tensor C S' S'' σ' h' (y ⊗ₜ[ℂ] z)) := by
  refine (R.coords C _).symm.injective ?_
  have h₁ := R.symm_tensor C ρ k (R.tensor C S S' σ h (x ⊗ₜ[ℂ] y)) z
  have h₂ := R.symm_tensor C ρ' k' x (R.tensor C S' S'' σ' h' (y ⊗ₜ[ℂ] z))
  refine (R.symm_map C W _).trans (((congrArg (C.superMap W) h₁).trans ?_).trans h₂.symm)
  exact ((congrArg (fun p => C.superMap W (C.superMap _ (C.mul p _)))
      (R.symm_tensor C σ h x y)).trans (C.superMap_mul_assoc _ _ _ _ W e _ _ _)).trans
    (congrArg (fun q => C.superMap _ (C.mul _ q)) (R.symm_tensor C σ' h' y z)).symm

theorem map_leftUnitor {σ} (h : SpinSurface.IsSum ExtendedSpinSurface.empty S σ)
    (W : R.obj ⟨_, σ⟩ ⟶ R.obj S)
    (e : (R.unitIso.hom ▷ R.obj S) ≫ (R.sumIso _ S σ h).hom ≫ W = (λ_ _).hom) (v) (x) :
    R.map C W (R.tensor C _ S σ h (v ⊗ₜ[ℂ] x)) = R.unit C v • x := by
  refine (R.coords C _).symm.injective ?_
  rw [symm_map, symm_tensor, map_smul, unit_apply]
  conv_lhs => rw [← R.superMap_unit_symm C ((R.coords C _).symm v)]
  rw [C.mul_superMap_left, C.superMap_superMap, C.superMap_superMap, e,
    C.superMap_leftUnitor_mul, C.superUnit_apply]

theorem map_rightUnitor {σ} (h : SpinSurface.IsSum S ExtendedSpinSurface.empty σ) (W : R.obj ⟨_, σ⟩ ⟶ R.obj S)
    (e : (R.obj S ◁ R.unitIso.hom) ≫ (R.sumIso S _ σ h).hom ≫ W = (ρ_ _).hom) (x) (v) :
    R.map C W (R.tensor C S _ σ h (x ⊗ₜ[ℂ] v)) = R.unit C v • x := by
  refine (R.coords C _).symm.injective ?_
  rw [symm_map, symm_tensor, map_smul, unit_apply]
  conv_lhs => rw [← R.superMap_unit_symm C ((R.coords C _).symm v)]
  rw [C.mul_superMap_right, C.superMap_superMap, C.superMap_superMap, e,
    C.superMap_rightUnitor_mul, C.superUnit_apply]

theorem map_braiding {σ} (h : SpinSurface.IsSum S S' σ) {σ'} (h' : SpinSurface.IsSum S' S σ')
    (W : R.obj ⟨_, σ⟩ ⟶ R.obj ⟨_, σ'⟩)
    (e : (R.sumIso S S' σ h).hom ≫ W = (β_ _ _).hom ≫ (R.sumIso S' S σ' h').hom)
    (a b : ZMod 2) (x) (y) (hx : x ∈ Module.End.involutionGrading (R.parity C S) a)
    (hy : y ∈ Module.End.involutionGrading (R.parity C S') b) :
    R.map C W (R.tensor C S S' σ h (x ⊗ₜ[ℂ] y)) =
      (-1 : ℂ) ^ (a.val * b.val) • R.tensor C S' S σ' h' (y ⊗ₜ[ℂ] x) := by
  refine (R.coords C _).symm.injective ?_
  simp only [symm_map, symm_tensor, map_smul]
  rw [C.superMap_superMap, e, ← C.superMap_superMap (β_ _ _).hom, C.superMap_braiding_mul,
    ← map_smul]
  exact congrArg _ (C.mul_exchange (R.parity_eq_of_mem C hx) (R.parity_eq_of_mem C hy))

/-- The spin functor of a channel. -/
def spinFunctor : SpinFunctor where
  space S := Fin (finrank ℂ (C.Super (R.obj S))) → ℂ
  parity := R.parity C
  map W := R.map C (R.mor W)
  tensor := R.tensor C
  unit := R.unit C
  parity_parity S x := by
    refine (R.coords C S).symm.injective ?_
    rw [symm_parity, symm_parity, parity_apply, parity_apply, neg_neg]
  parity_empty := R.parity_empty C
  map_parity W := R.map_parity C (R.mor W)
  tensor_parity S S' σ h := R.tensor_parity C σ h
  map_congr W W' ψ h₁ h₂ h₃ h₄ h₅ := by rw [R.mor_congr W W' ψ h₁ h₂ h₃ h₄ h₅]
  map_gluing W₁ W₂ X j₁ j₂ h := LinearMap.ext fun x => by
    refine (R.coords C _).symm.injective ?_
    rw [LinearMap.comp_apply, symm_map, symm_map, symm_map, R.mor_gluing W₁ W₂ X j₁ j₂ h,
      C.superMap_superMap]
  map_cylinder S := by
    obtain ⟨W, hW, e⟩ := R.exists_cylinder S
    refine ⟨W, hW, LinearMap.ext fun x => (R.coords C S).symm.injective ?_⟩
    rw [symm_map, e, C.superMap_id, LinearMap.id_apply]
  map_sum W W' σ₀ h₀ σ₁ h₁ q hin hout h h' :=
    R.map_mul C _ h₀ h₁ _ _ (R.mor_sum W W' σ₀ h₀ σ₁ h₁ q hin hout h h')
  map_associator S S' S'' σ h σ' h' ρ k ρ' k' :=
    (R.exists_associator S S' S'' σ h σ' h' ρ k ρ' k').imp fun W hW =>
      ⟨hW.1, R.map_associator C h h' k k' _ hW.2⟩
  map_leftUnitor S σ h :=
    (R.exists_leftUnitor S σ h).imp fun W hW => ⟨hW.1, R.map_leftUnitor C h _ hW.2⟩
  map_rightUnitor S σ h :=
    (R.exists_rightUnitor S σ h).imp fun W hW => ⟨hW.1, R.map_rightUnitor C h _ hW.2⟩
  map_braiding S S' σ h σ' h' :=
    (R.exists_braiding S S' σ h σ' h').imp fun W hW => ⟨hW.1, R.map_braiding C h h' _ hW.2⟩

theorem bijective_pairing_of (Sbar : ExtendedSpinSurface) {σ} (h : SpinSurface.IsSum Sbar S σ)
    (W : R.obj ⟨_, σ⟩ ⟶ R.obj ExtendedSpinSurface.empty) (P : ExactPairing (R.obj S) (R.obj Sbar))
    (e : (R.sumIso Sbar S σ h).hom ≫ W ≫ R.unitIso.inv = P.evaluation') :
    Function.Bijective (TensorProduct.curry
      ((R.unit C).toLinearMap ∘ₗ R.map C W ∘ₗ (R.tensor C Sbar S σ h).toLinearMap)) := by
  let := P
  have hb := C.bijective_superPairing (R.obj S) (R.obj Sbar)
  have key : TensorProduct.curry
      ((R.unit C).toLinearMap ∘ₗ R.map C W ∘ₗ (R.tensor C Sbar S σ h).toLinearMap) =
      ((R.coords C S).symm.dualMap).toLinearMap ∘ₗ C.superPairing (R.obj S) (R.obj Sbar) ∘ₗ
        (R.coords C Sbar).symm.toLinearMap := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    show R.unit C (R.map C W (R.tensor C Sbar S σ h (x ⊗ₜ[ℂ] y))) =
      C.superPairing (R.obj S) (R.obj Sbar) ((R.coords C Sbar).symm x) ((R.coords C S).symm y)
    rw [unit_apply, symm_map, symm_tensor, C.superMap_superMap, C.superMap_superMap,
      e, C.superPairing_apply]
    rfl
  rw [key]
  exact ((R.coords C S).symm.dualMap).bijective.comp
    (hb.comp (R.coords C Sbar).symm.bijective)

/-- The spin theory of a channel. -/
def theory : SpinExtendedTQFT where
  toSpinFunctor := R.spinFunctor C
  finiteDimensional S := inferInstanceAs (FiniteDimensional ℂ (Fin _ → ℂ))
  isPerfPair_pairing S := by
    obtain ⟨σbar, σ, h, q, h₀, h₁, hq, P, e⟩ := R.exists_evaluation S
    have : FiniteDimensional ℂ ((R.spinFunctor C).space S) :=
      inferInstanceAs (FiniteDimensional ℂ (Fin _ → ℂ))
    exact ⟨σbar, σ, h, q, h₀, h₁, hq, LinearMap.IsPerfPair.of_bijective _
      (R.bijective_pairing_of C ⟨_, σbar⟩ h _ P e)⟩

/-- The number of a closed spin manifold is the value of its morphism. -/
theorem closedValue_theory (X : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty) :
    (R.theory C).closedValue X.toSpinBordism X.toExtendedBordismB.weight =
      τ (R.unitIso.hom ≫ R.mor X ≫ R.unitIso.inv) := by
  rw [← C.superUnit_superMap_one]
  show R.unit C (R.map C (R.mor X) ((R.unit C).symm 1)) = _
  rw [unit_apply, symm_map]
  have e : (R.coords C _).symm ((R.unit C).symm 1) =
      C.superMap R.unitIso.hom (C.superUnit.symm 1) := (R.coords C _).symm_apply_apply _
  rw [e, C.superMap_superMap, C.superMap_superMap]

end Realisation

end Canon.SpinTQFT

end

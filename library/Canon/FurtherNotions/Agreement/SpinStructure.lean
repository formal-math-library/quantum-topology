/-
Spin structures on vector bundles, as reductions of the structure group to the spin group.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.SpinConjugation
import Canon.Topology.FiberBundle.BorelConstruction
import Mathlib.LinearAlgebra.Orientation

/-!
# Spin structures on vector bundles

A spin structure on a real vector bundle `η` of rank `n` over a space `B` is a reduction of its
structure group to `Spin(n)`: a principal `Spin(n)`-bundle `P → B` with an isomorphism of `η` with
the bundle `P ×_{Spin(n)} ℝⁿ`, where an element `g` of the spin group acts on `ℝⁿ` by the rotation
`v ↦ g v g⁻¹`.  The base is any space, and no metric, orientation or smoothness is asked for.

## Main definitions

* `FurtherNotions.VectorBundleSpinStructure F E`: the spin structures on the vector bundle `E`.
* `FurtherNotions.VectorBundleSpinStructure.Equivalent σ σ'`: two of them are the same up to isomorphism
  and homotopy.
* `FurtherNotions.VectorBundleSpinStructure.Induces σ o`: the spin structure `σ` gives the orientation
  `o` of the fibres.
-/

open Bundle InnerProductSpace Module MulOpposite

universe u v

namespace FurtherNotions

/-- The action of the spin group `Spin(n)` on `ℝⁿ` through its covering of the special orthogonal
group: `g` acts by the rotation `v ↦ g v g⁻¹`. -/
noncomputable abbrev spinVectorAction (n : ℕ) :
    MulAction (spin (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)) where
  smul g v := spinAd g v
  one_smul v := HigherFusion.spinAd_apply_of_commute 1 v (Commute.one_left _)
  mul_smul g h v := HigherFusion.spinAd_mul_apply g h v

attribute [local instance] spinVectorAction

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- The map `Φ` from `P ×_{Spin(n)} ℝⁿ` to the total space of the vector bundle `E` is an
isomorphism of vector bundles: it is a homeomorphism, and for every point `p` of `P` it sends the
classes `[p, v]` to the fibre of `E` over the image of `p`, linearly in `v`. -/
def IsAssociatedIso {n : ℕ} (P : PrincipalBundle.{u} (spin (EuclideanSpace ℝ (Fin n))) B)
    (Φ : P.BorelConstruction (EuclideanSpace ℝ (Fin n)) → TotalSpace F E) : Prop :=
  IsHomeomorph Φ ∧ ∀ p : P.E, ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (P.proj p),
    ∀ v, Φ (.mk P (p, v)) = ⟨P.proj p, L v⟩

/-- A **spin structure** on the real vector bundle `E` over the space `B`, whose model fibre `F` has
dimension `n`: a reduction of its structure group to the spin group, given by a principal
`Spin(n)`-bundle `P → B` and an isomorphism of vector bundles of `P ×_{Spin(n)} ℝⁿ` with `E`.  The
spin group acts on `ℝⁿ` through its double covering of the special orthogonal group.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.227.
See more: Freed, Bordism: Old and New, Definitions 9.8(ii), 9.19; Salamon, Spin Geometry and
Seiberg-Witten Invariants, Definition 5.1; Nicolaescu, Notes on Seiberg-Witten Theory, 1.3.4
Convention: a term is one pair of a principal bundle and an isomorphism; pairs that are the same up to isomorphism and homotopy are related by `Equivalent`; `n = finrank ℝ F`, so a bundle with fibres of infinite dimension over a nonempty base has none. -/
structure VectorBundleSpinStructure (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] where
  /-- The principal `Spin(n)`-bundle `P → B`. -/
  principal : PrincipalBundle.{u} (spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) B
  /-- The map from `P ×_{Spin(n)} ℝⁿ` to the vector bundle. -/
  toBundle : principal.BorelConstruction (EuclideanSpace ℝ (Fin (finrank ℝ F))) → TotalSpace F E
  /-- The map is an isomorphism of vector bundles. -/
  isAssociatedIso : IsAssociatedIso principal toBundle

namespace VectorBundleSpinStructure

variable [FiberBundle F E] [VectorBundle ℝ F E]

/-- Two spin structures `(P, Φ)` and `(P', Φ')` on one vector bundle are the same: there is an
isomorphism `ψ : P → P'` of principal `Spin(n)`-bundles that carries `Φ'` to `Φ`, up to a homotopy
through isomorphisms of vector bundles.  As no metric is chosen, the isomorphisms with the vector
bundle need not be isometric, and the homotopy takes this freedom away. -/
def Equivalent (σ : VectorBundleSpinStructure.{u} F E) (σ' : VectorBundleSpinStructure.{v} F E) :
    Prop :=
  ∃ ψ : σ.principal.E ≃ₜ σ'.principal.E,
    (∀ p, σ'.principal.proj (ψ p) = σ.principal.proj p) ∧
    (∀ (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ F)))) (p : σ.principal.E),
      ψ (op g • p) = op g • ψ p) ∧
    ∃ H : C(unitInterval × σ.principal.BorelConstruction (EuclideanSpace ℝ (Fin (finrank ℝ F))),
        TotalSpace F E),
      (∀ t, IsAssociatedIso σ.principal fun z => H (t, z)) ∧
      (∀ p v, H (0, .mk _ (p, v)) = σ'.toBundle (.mk _ (ψ p, v))) ∧ ∀ z, H (1, z) = σ.toBundle z

/-- The spin structure `(P, Φ)` gives the orientations `o` of the fibres of the vector bundle: for
every point `p` of `P` the images `Φ [p, eᵢ]` of the standard basis of `ℝⁿ` are a positively
oriented basis. -/
def Induces (σ : VectorBundleSpinStructure.{u} F E)
    (o : ∀ x, Orientation ℝ (E x) (Fin (finrank ℝ F))) : Prop :=
  ∀ p : σ.principal.E, ∃ b : Basis (Fin (finrank ℝ F)) ℝ (E (σ.principal.proj p)),
    b.orientation = o (σ.principal.proj p) ∧
      ∀ i, σ.toBundle (.mk _ (p, EuclideanSpace.single i 1)) = ⟨σ.principal.proj p, b i⟩

end VectorBundleSpinStructure

end FurtherNotions

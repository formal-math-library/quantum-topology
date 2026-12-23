/-
The trivial affine group scheme over a field.
-/
import Canon.AlgebraicGeometry.Group.Affine.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Connected.Clopen

/-!
# The trivial affine group scheme

The trivial group functor `R ↦ 1` over a field `K` is corepresented by `K`.

* `AlgebraicGeometry.AffineGroupScheme.TrivialGroupScheme.trivialGroup`, `unitHom`: the trivial
  group and the unit morphism `1 → G`.
* `isClosedEmbedding_unitHom`: the unit morphism is a closed embedding.
* `isAlgebraicGroup_trivialGroup`, `isSmooth_trivialGroup`, `isConnected_trivialGroup`: the
  trivial group is algebraic, smooth and connected.
* `unitSeries`, `unitSeriesHom`: the groups `G, 1, 1, …` with their morphisms to `G`.
-/

universe u

open CategoryTheory TensorProduct AlgebraicGeometry.FunctorOfPoints
open AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.TrivialGroupScheme

variable (K : Type u) [Field K]

/-- The trivial group functor `R ↦ 1` over `K`. -/
def trivialGroup : CommAlgCat.{u} K ⥤ GrpCat.{u} :=
  (Functor.const _).obj (GrpCat.of PUnit.{u + 1})

/-- `Spec K` corepresents the trivial group: `Hom_K(K, R)` is a point. -/
def trivialGroupCorep :
    (trivialGroup K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K K) where
  homEquiv {Y} :=
    { toFun := fun _ => (PUnit.unit : PUnit.{u + 1})
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId K Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

/-- The trivial group functor is corepresentable as a functor to sets, by the algebra `K`. -/
instance : (trivialGroup K ⋙ forget GrpCat).IsCorepresentable :=
  (trivialGroupCorep K).isCorepresentable

/-- The unit morphism `1 → G`. -/
def unitHom (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) : trivialGroup K ⟶ G where
  app R := GrpCat.ofHom 1
  naturality _ _ _ := by ext; simp [trivialGroup]

/-- Every `K`-algebra map into `O(1) ≅ K` is surjective. -/
theorem surjective_hom_ringOfFunctions_trivialGroup {A : CommAlgCat.{u} K}
    (f : A ⟶ ringOfFunctions (trivialGroup K ⋙ forget GrpCat)) : Function.Surjective f.hom := by
  intro b
  let e := (trivialGroupCorep K).isoCoreprX
  refine ⟨algebraMap K A (e.inv.hom b), ?_⟩
  rw [AlgHom.commutes]
  conv_rhs => rw [← CommAlgCat.hom_inv_apply e b]
  exact (e.hom.hom.commutes _).symm

/-- The unit `1 → G` is a closed embedding. -/
theorem isClosedEmbedding_unitHom (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (unitHom K G) :=
  surjective_hom_ringOfFunctions_trivialGroup K _

/-- The trivial group `Spec K` is an algebraic group. -/
theorem isAlgebraicGroup_trivialGroup : IsAlgebraicGroup (trivialGroup K) :=
  Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K K))
    (CommAlgCat.algEquivOfIso (trivialGroupCorep K).isoCoreprX)

/-- The trivial group over a field is smooth. -/
theorem isSmooth_trivialGroup : IsSmooth (trivialGroup K) := by
  refine ⟨isAlgebraicGroup_trivialGroup K, ?_⟩
  have : Algebra.IsGeometricallyReduced K K := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (Algebra.TensorProduct.rid K K (AlgebraicClosure K))
      (Algebra.TensorProduct.rid K K (AlgebraicClosure K)).injective
  let e := CommAlgCat.algEquivOfIso (trivialGroupCorep K).isoCoreprX
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- The trivial group over a field is connected (`Spec K` is a point). -/
theorem isConnected_trivialGroup : IsConnected (trivialGroup K) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (trivialGroupCorep K).isoCoreprX).toRingEquiv
  have : ConnectedSpace (PrimeSpectrum K) := by
    rw [connectedSpace_iff_clopen]
    refine ⟨inferInstance, fun s _ => ?_⟩
    rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
    · exact Or.inl hs
    · exact Or.inr (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
  exact e.connectedSpace_iff.mp this

/-- The groups `G, 1, 1, …`: the terms of the derived series of a commutative group `G`. -/
def unitSeries (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) : ℕ → CommAlgCat.{u} K ⥤ GrpCat.{u}
  | 0 => G
  | _ + 1 => trivialGroup K

/-- Each of the groups `G, 1, 1, …` is corepresentable as a functor to sets when `G` is. -/
instance (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    ∀ n, (unitSeries K G n ⋙ forget GrpCat).IsCorepresentable
  | 0 => inferInstanceAs (G ⋙ forget GrpCat).IsCorepresentable
  | _ + 1 => inferInstanceAs (trivialGroup K ⋙ forget GrpCat).IsCorepresentable

/-- The morphisms of `G, 1, 1, …` to `G`: the identity, and then the unit morphism. -/
def unitSeriesHom (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) : ∀ n, unitSeries K G n ⟶ G
  | 0 => 𝟙 G
  | _ + 1 => unitHom K G

end AlgebraicGeometry.AffineGroupScheme.TrivialGroupScheme

import Canon.DerivedGeometry.AffineMorphism
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.DerivedGeometry.QCoh
import Canon.RingTheory.ReducedQuotient

/-!
# The de Rham prestack

For a prestack `Y` the de Rham prestack `Y_dR` has as points over an animated algebra `A` the
points of `Y` over the reduced quotient of `π₀(A)`.  The tuples of D-modules on `Y` are those of
quasi-coherent sheaves on `Y_dR`.

## Main definitions

* `DerivedGeometry.animatedAlgebras.reducedPiZero k`: `A ↦ (π₀ A)_red`, and
  `DerivedGeometry.animatedAlgebras.reducedPoints k`: the same as a discrete animated algebra;
* `DerivedGeometry.Prestack.deRham Y`, `DerivedGeometry.Prestack.deRhamMap f`, and
  `DerivedGeometry.Prestack.IsToDeRham η`: `η` is the natural map `Y ⟶ Y_dR`;
* `DerivedGeometry.Prestack.DModTensor Y`, with `DerivedGeometry.Prestack.dmodProj Y` to pointed
  finite sets.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet

noncomputable section

namespace DerivedGeometry

/-- The pairs of simplices with equal images form a pullback square. -/
theorem isPullback_fibreProduct {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) :
    IsPullback ((fibreProduct f g).ι ≫ fst X Z) ((fibreProduct f g).ι ≫ snd X Z) f g := by
  have w : ((fibreProduct f g).ι ≫ fst X Z) ≫ f = ((fibreProduct f g).ι ≫ snd X Z) ≫ g := by
    ext d ⟨x, hx⟩
    exact hx
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => Subfunctor.lift (lift s.fst s.snd) ?_)
    (fun s => by rw [Subfunctor.lift_ι_assoc, lift_fst])
    (fun s => by rw [Subfunctor.lift_ι_assoc, lift_snd])
    (fun s m h₁ h₂ => ?_)⟩⟩
  · rintro d _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition d) x
  · refine (cancel_mono (fibreProduct f g).ι).1 ((?_ : _ = lift s.fst s.snd).trans
      (Subfunctor.lift_ι _ _).symm)
    exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁) (by simpa using h₂)

namespace animatedAlgebras

variable (k : Type u) [CommRing k]

/-- The functor that sends an animated algebra `A` to the reduced quotient of `π₀(A)`.

See more: gaitsgory-outline-gl2 p.28 -/
def reducedPiZero : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k) :=
  piZero k ≫ nerveMap (CommAlgCat.nilradicalReduction k)

/-- The functor that sends an animated algebra `A` to the reduced quotient of `π₀(A)` as a
discrete animated algebra; in geometric terms `S ↦ (ᶜˡS)_red`.

See more: gaitsgory-outline-gl2 p.28 -/
def reducedPoints : animatedAlgebras k ⟶ animatedAlgebras k :=
  reducedPiZero k ≫ ofAlgebraFunctor k

/-- The map of algebras of components `π₀(A) → π₀(B)` of the edge from `A` to `B` that a homotopy
of maps out of animated algebras gives at the vertex `A`. -/
abbrev piZeroOfHomotopy (θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k)
    (A : (animatedAlgebras k) _⦋0⦌) :=
  ((piZero k).app _ (SSet.yonedaEquiv (lift (SSet.const A) (𝟙 Δ[1]) ≫ θ))).hom

/-- `θ` is the natural map `A → (π₀ A)_red` of animated algebras: a natural transformation from
the identity to `reducedPoints k` that induces on `π₀` surjections with the nilradical as kernel.

See more: standard textbooks
Convention: a natural transformation is a homotopy of maps of simplicial sets; it is determined by its effect on π₀ up to homotopy, the target being discrete, and is not chosen. -/
def IsReductionTransformation (θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k) : Prop :=
  ι₀ ≫ θ = 𝟙 _ ∧ ι₁ ≫ θ = reducedPoints k ∧
    ∀ A : (animatedAlgebras k) _⦋0⦌, Function.Surjective (piZeroOfHomotopy k θ A).hom ∧
      RingHom.ker (piZeroOfHomotopy k θ A).hom = nilradical _

end animatedAlgebras

namespace Prestack

variable {k : Type u} [CommRing k]

/-- The de Rham prestack `Y_dR` of a prestack `Y`, whose points over an animated algebra `A` are
the points of `Y` over the reduced quotient of `π₀(A)`: the pullback of the left fibration of `Y`
along that functor.

See more: gaitsgory-outline-gl2 p.28
Convention: a functor to spaces is given by its left fibration, so composition with an endofunctor of animated algebras is the strict pullback of left fibrations. -/
def deRham (Y : Prestack k) : Prestack k :=
  ⟨Over.mk ((fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫ snd _ _),
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct _ _) Y.property⟩

/-- A map of prestacks carries the points over reduced quotients to points over them. -/
theorem range_deRhamMap_le {X Y : Prestack k} (f : X ⟶ Y) :
    Subcomplex.range ((fibreProduct X.proj (animatedAlgebras.reducedPoints k)).ι ≫
      Hom.points f ▷ animatedAlgebras k) ≤
      fibreProduct Y.proj (animatedAlgebras.reducedPoints k) := by
  rintro d _ ⟨⟨⟨x, a⟩, hx⟩, rfl⟩
  change Y.proj.app d ((Hom.points f).app d x) = _
  rw [← NatTrans.comp_app_apply, Hom.points_proj]
  exact hx

/-- The map `f_dR` of de Rham prestacks of a map `f` of prestacks.

See more: gaitsgory-outline-gl2 p.28 -/
def deRhamMap {X Y : Prestack k} (f : X ⟶ Y) : deRham X ⟶ deRham Y :=
  ObjectProperty.homMk (Over.homMk
    (Subcomplex.lift _ (range_deRhamMap_le f))
    (by
      change Subcomplex.lift _ (range_deRhamMap_le f) ≫ Subfunctor.ι _ ≫ snd _ _ = _
      rw [Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_snd]
      rfl))

/-- `η : Y ⟶ Y_dR` is the natural map of a prestack to its de Rham prestack: it sends a point
over `A` to its image along `A → (π₀ A)_red`, coherently.

See more: standard textbooks
Convention: the image of points along a natural map of algebras is the end of a lift of that homotopy through the left fibration of Y starting at the identity; such lifts are unique up to homotopy. -/
def IsToDeRham {Y : Prestack k} (η : Y ⟶ deRham Y) : Prop :=
  ∃ θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k,
    animatedAlgebras.IsReductionTransformation k θ ∧
    ∃ H : Y.points ⊗ Δ[1] ⟶ Y.points, H ≫ Y.proj = Y.proj ▷ Δ[1] ≫ θ ∧ ι₀ ≫ H = 𝟙 _ ∧
      ι₁ ≫ H = Hom.points η ≫ (fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _

variable [Algebra ℚ k]

/-- D-modules on a prestack `Y` with their pointwise tensor product: the symmetric monoidal
infinity-category of quasi-coherent sheaves on `Y_dR`, as a total space over pointed finite sets.

See more: gaitsgory-outline-gl2 p.28
Convention: quasi-coherent sheaves are taken with the library's model of modules over animated algebras by dg algebras, for k containing ℚ. -/
abbrev DModTensor (Y : Prestack k) :
    ((ihom (dgPoints (deRham Y) : SSet.{u + 1})).obj (moduleFamily k) ⊗
      InfinityCat.NFin.{u + 1}).Subcomplex :=
  QCohTensor (deRham Y)

/-- The map of D-modules to pointed finite sets, which is their pointwise tensor product as a
symmetric monoidal structure.

See more: gaitsgory-outline-gl2 p.28
Convention: a symmetric monoidal structure is given as the map of its total simplicial set to pointed finite sets. -/
abbrev dmodProj (Y : Prestack k) :
    (DModTensor Y : SSet.{u + 1}) ⟶ InfinityCat.NFin.{u + 1} :=
  qcohProj (deRham Y)

end Prestack

end DerivedGeometry

end

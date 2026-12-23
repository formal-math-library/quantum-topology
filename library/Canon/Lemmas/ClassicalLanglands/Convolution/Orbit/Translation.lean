/-
Translations of the affine Grassmannian by loops over the ground ring.
-/
import Canon.ClassicalLanglands.LoopQuotientSheaf
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Topology

/-!
# Translations of the quotient sheaf `LG/L⁺G`

A loop over the ground ring acts on `LG/L⁺G` by an automorphism of the functor, hence by a
homeomorphism of its points with the Zariski topology.

## Main results

* `AlgebraicGeometry.exists_loopQuotient_translation`: the automorphism.
* `AlgebraicGeometry.exists_homeomorph_loopQuotient_translation`: the homeomorphism of points.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The structure map of an algebra as a map from the ground ring. -/
abbrev constantHom (R : CommAlgCat.{u} k) : CommAlgCat.of k k ⟶ R :=
  CommAlgCat.ofHom (Algebra.ofId k R)

/-- The image in `LG(R)` of a loop over the ground ring. -/
def constantLoop (R : CommAlgCat.{u} k) (g : LoopGroup k H k) : LoopGroup k H R :=
  ((loopGroupPresheaf k H).map (constantHom k R)).hom g

/-- Constant loops are natural in the algebra. -/
theorem map_constantLoop {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : LoopGroup k H k) :
    ((loopGroupPresheaf k H).map φ).hom (constantLoop k H R g) = constantLoop k H S g := by
  rw [constantLoop, constantLoop]
  rw [show constantHom k S = constantHom k R ≫ φ from
      CommAlgCat.hom_ext (Subsingleton.elim _ _), Functor.map_comp]
  rfl

/-- Over the ground ring a constant loop is the loop. -/
theorem constantLoop_self (g : LoopGroup k H k) :
    constantLoop k H (CommAlgCat.of k k) g = g := by
  rw [constantLoop, show constantHom k (CommAlgCat.of k k) = 𝟙 (CommAlgCat.of k k) from
    CommAlgCat.hom_ext (Subsingleton.elim _ _)]
  exact congrArg (fun f => f.hom g) ((loopGroupPresheaf k H).map_id (CommAlgCat.of k k))

/-- Left translation of the presheaf of cosets by a loop over the ground ring. -/
def loopCosetTranslate (g : LoopGroup k H k) : loopCosetFunctor k H ≅ loopCosetFunctor k H :=
  NatIso.ofComponents (fun R => (MulAction.toPerm (α := LoopGroup k H R)
      (β := AffineGrassmannian k H R) (constantLoop k H R g)).toIso)
    fun {R S} φ => ConcreteCategory.hom_ext _ _ fun x => by
      induction x using QuotientGroup.induction_on with
      | H a =>
        refine congrArg (QuotientGroup.mk (s := (ArcGroup.toLoopGroup k H S).range)) ?_
        exact ((map_mul ((loopGroupPresheaf k H).map φ).hom _ a).trans
          (congrArg (· * _) (map_constantLoop k H φ g))).symm

/-- A loop over the ground ring acts on `LG/L⁺G` by an automorphism of the functor of points. -/
theorem exists_loopQuotient_translation (g : LoopGroup k H k) :
    ∃ e : loopQuotient k H ≅ loopQuotient k H, ∀ (R : CommAlgCat.{u} k) (x : LoopGroup k H R),
      e.hom.app R (loopQuotientPoint k H R x) =
        loopQuotientPoint k H R (constantLoop k H R g * x) := by
  refine ⟨Functor.isoWhiskerLeft (opOp _) ((sheafToPresheaf _ _).mapIso
    ((presheafToSheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1))).mapIso
      (Functor.isoWhiskerLeft (unopUnop _)
        (Functor.isoWhiskerRight (loopCosetTranslate k H g) uliftFunctor.{u + 1})))),
    fun R x => ?_⟩
  exact (congrArg (fun f => f.app (op (op R))
      (ULift.up (AffineGrassmannian.ofLoop k H R x)))
    (toSheafify_naturality (affineFppfTopology (CommRingCat.of k))
      (Functor.whiskerLeft (unopUnop _)
        (Functor.whiskerRight (loopCosetTranslate k H g).hom uliftFunctor.{u + 1})))).symm

/-- A loop over an integral ground ring acts on the points of `LG/L⁺G` by a homeomorphism of the
Zariski topology. -/
theorem exists_homeomorph_loopQuotient_translation [IsDomain k] (g : LoopGroup k H k) :
    ∃ f : (loopQuotient k H).obj (CommAlgCat.of k k) → (loopQuotient k H).obj (CommAlgCat.of k k),
      @IsHomeomorph _ _ (zariskiTopologyPoints (loopQuotient k H))
        (zariskiTopologyPoints (loopQuotient k H)) f ∧
      ∀ x : LoopGroup k H k, f (loopQuotientPoint k H (CommAlgCat.of k k) x) =
        loopQuotientPoint k H (CommAlgCat.of k k) (g * x) := by
  obtain ⟨e, he⟩ := exists_loopQuotient_translation k H g
  refine ⟨e.hom.app (CommAlgCat.of k k), isHomeomorph_zariskiTopologyPoints e, fun x => ?_⟩
  have h := he (CommAlgCat.of k k) x
  rw [constantLoop_self] at h
  exact h

end AlgebraicGeometry

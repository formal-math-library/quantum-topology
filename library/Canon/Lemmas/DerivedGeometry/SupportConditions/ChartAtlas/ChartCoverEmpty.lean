import Canon.DerivedGeometry.AffineMorphism
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.StrictSquarePoints

/-!
# Charts that miss a fibre product

If the base change of `s : X ⟶ V` to the image in `V` of a point `w` of `U` has no point over a
nonzero algebra, neither has the base change of the fibre product of `s` and `g : U ⟶ V` to `w`:
the path of such a point turns the map of `w` into one to the image of a point of `X`.

## Main results

* `DerivedGeometry.Prestack.subsingleton_pointRing_fibreProduct`: the statement.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U V : Prestack k}

/-- A point has the algebra of its image under a map over the base. -/
private theorem subsingleton_pointRing_of_comp {Z W B : SSet.{u + 1}}
    {π : B ⟶ nerve (CommAlgCat.{u} k)} {F : Z ⟶ W} {q : W ⟶ B} {q' : Z ⟶ B} (hF : F ≫ q = q')
    (z : Z _⦋0⦌) (h : Subsingleton (pointRing π q (F.app _ z))) :
    Subsingleton (pointRing π q' z) := by
  subst hF
  exact h

/-- The path of a point of a fibre product of prestacks is invertible. -/
private theorem isInvertibleEdge_vertexPath [Quasicategory V.points] (s : X ⟶ V) (g : U ⟶ V)
    (P : (fibreProduct s g).points _⦋0⦌) :
    InfinityCat.IsInvertibleEdge (InfinityCat.pathFibreProduct.vertexPath s.hom g.hom P) := by
  have := animatedAlgebras.quasicategory k
  let z : ((fibreProduct s g).points ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌ :=
    ((fibreProduct s g).points.σ 0 P, SSet.yonedaEquiv (𝟙 Δ[1]))
  have hp : V.proj.app _ ((InfinityCat.pathFibreProduct.homotopy s.hom g.hom).app _ z) =
      (animatedAlgebras k).σ 0 ((fibreProduct s g).proj.app _ P) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibreProduct.homotopy_proj s g) (op ⦋1⦌))
      z).trans (σ_naturality_apply (fibreProduct s g).proj 0 P)
  exact (isInvertibleEdge_iff_edge _).2 ((V.2 : leftFibrations V.proj).isInvertibleEdge_of_map
    (hp.symm ▸ InfinityCat.isInvertibleEdge_σ _))

/-- A fibre product has no point over a nonzero algebra on an affine whose image misses the first
map. -/
theorem subsingleton_pointRing_fibreProduct [Quasicategory V.points] (s : X ⟶ V) (g : U ⟶ V)
    {w : U.points _⦋0⦌}
    (h : ∀ c : (pointFibreProduct (Hom.points s) ((Hom.points g).app _ w) : SSet.{u + 1}) _⦋0⦌,
      Subsingleton (pointRing (animatedAlgebras.piZero k) X.proj c.1.1))
    (d : (pointFibreProduct (Hom.points (fibreProduct.snd s g)) w : SSet.{u + 1}) _⦋0⦌) :
    Subsingleton (pointRing (animatedAlgebras.piZero k) (fibreProduct s g).proj d.1.1) := by
  let P := d.1.1
  obtain ⟨I⟩ := (isInvertibleEdge_vertexPath s g P).nonempty_invStruct
  let a : Edge ((Hom.points g).app _ w)
      ((Hom.points g).app _ ((Hom.points (fibreProduct.snd s g)).app _ P)) :=
    ((slicePointEdge d.1.2).ofEq rfl d.2.symm).map (Hom.points g)
  obtain ⟨b, -⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj V.points) a.toTruncated ≫ homMk I.inv.toTruncated)
  obtain ⟨x, hx, -⟩ := exists_slicePointEdge_eq b
  have hS := h ⟨((Hom.points (fibreProduct.fst s g)).app _ P, x), hx.symm⟩
  exact subsingleton_pointRing_of_comp (Hom.points_proj (fibreProduct.fst s g)) P hS

end DerivedGeometry.Prestack

end

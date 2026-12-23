import Canon.Lemmas.DerivedGeometry.CotangentSpace.LineSelfIntersection
import Canon.Lemmas.LanglandsSpectral.LS.LiftingFibreProduct

/-!
# Cotangent spaces of the derived loops of the affine line

Over an ordinary algebra the derived self-intersection of a point of the affine line has one point
up to paths, because the algebra has no loops.  So its cotangent space is the algebra in degree one
at every point over the algebra.

## Main results

* `ComplementaryLemmas.DeformationTheory.isCotangentSpace_lineLoops`
-/

universe u

open CategoryTheory Limits Opposite SSet Simplicial DerivedGeometry InfinityCat FurtherNotions
  LanglandsSpectral MainEquivalence
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open DerivedGeometry.Prestack (fibreProduct IsCotangentSpace)
open HigherCat (hoMap)

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

/-- A space that is equivalent to one without loops has none. -/
theorem subsingleton_loops_of_isWeakEquivalence {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    {f : X ⟶ Y} (hf : HigherCat.IsWeakEquivalence f)
    (h : ∀ x : X _⦋0⦌, Subsingleton (HigherCat.hoVertex x ⟶ HigherCat.hoVertex x)) (y : Y _⦋0⦌) :
    Subsingleton (HigherCat.hoVertex y ⟶ HigherCat.hoVertex y) := by
  have := isEquivalence_hoMap hf
  let i := (hoMap f).objObjPreimageIso (HigherCat.hoVertex y)
  let d := (hoMap f).objPreimage (HigherCat.hoVertex y)
  obtain ⟨x, hx⟩ : ∃ x, HigherCat.hoVertex x = d := Truncated.HomotopyCategory.mk_surjective d
  have := h x
  rw [hx] at this
  refine ⟨fun α β => ?_⟩
  rw [← cancel_epi i.hom, ← cancel_mono i.inv, ← (hoMap f).map_preimage ((i.hom ≫ α) ≫ i.inv),
    Subsingleton.elim ((hoMap f).preimage ((i.hom ≫ α) ≫ i.inv))
      ((hoMap f).preimage ((i.hom ≫ β) ≫ i.inv)), (hoMap f).map_preimage]

variable {k : Type u} [CommRing k] (K : CommAlgCat.{u} k)

/-- The space of elements of an ordinary algebra has no loops. -/
theorem subsingleton_loops_elementSpaces
    (x : ((elementSpaces k).obj (ULiftHom.up.obj ((Functor.const SimplexCategoryᵒᵖ).obj K))) _⦋0⦌) :
    Subsingleton (HigherCat.hoVertex x ⟶ HigherCat.hoVertex x) := by
  let D := (elementSpaces k).obj (ULiftHom.up.obj ((Functor.const SimplexCategoryᵒᵖ).obj K))
  refine ⟨fun α β => ?_⟩
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := D) α
  obtain ⟨e', rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := D) β
  congr 2
  have h : ∀ e : Edge (X := D) x x, e.edge = ULift.up x.down := fun e => e.src_eq
  exact Edge.ext ((h e).trans (h e').symm)

variable {K} (z : Prestack.point k ⟶ affineLine k)

variable (K) in
/-- Over an ordinary algebra the self-intersection of a point of the line is connected. -/
theorem subsingleton_π₀_lineLoops :
    Subsingleton (π₀ (pullback (fibreProduct z z).proj
      (SSet.const (X := Δ[0]) (pointVertex K)))) := by
  have := kanComplex_fibre_of_leftFibration (affineLine k).property (pointVertex K)
  have := kanComplex_fibre_of_leftFibration (Prestack.point k).property (pointVertex K)
  have h := subsingleton_loops_of_isWeakEquivalence
    (isWeakEquivalence_elementsFibre ((Functor.const SimplexCategoryᵒᵖ).obj K))
    (subsingleton_loops_elementSpaces K)
  let s := pullback.snd (Prestack.point k).proj (SSet.const (X := Δ[0]) (pointVertex K))
  have hs : IsIso s := by
    have : IsIso (Prestack.point k).proj := inferInstanceAs (IsIso (𝟙 _))
    infer_instance
  have hp : Subsingleton (π₀ (pullback (Prestack.point k).proj
      (SSet.const (X := Δ[0]) (pointVertex K)))) :=
    have := HigherCat.subsingleton_π₀_stdSimplex_zero.{u + 1}
    (HigherCat.isWeakEquivalence_of_isIso s).bijective_mapπ₀.1.subsingleton
  let f := pullbackFibreMap (Prestack.Hom.points z) (Over.w z.hom)
    (SSet.const (X := Δ[0]) (pointVertex K))
  have := subsingleton_π₀_hoPullback_of_surjective_loops f f
    ((inv s).app _ (stdSimplex.obj₀Equiv.symm 0)) fun β => ⟨𝟙 _, (h _).elim _ _⟩
  exact (HigherCat.isWeakEquivalence_of_isIso (pathFibreProduct.toFibreHoPullback z.hom z.hom
    (pointVertex K))).bijective_mapπ₀.1.subsingleton

/-- **The self-intersection of a point of the affine line** has the ground ring in degree one for
cotangent space, at every point. -/
theorem isCotangentSpace_lineLoops {σ : (fibreProduct z z).points _⦋0⦌}
    (hσ : (fibreProduct z z).proj.app _ σ = pointVertex K) :
    IsCotangentSpace K (fibreProduct z z) σ (shiftedGroundComplex K) := by
  have h₀ := isCotangentSpace_affineLine_selfIntersection (K := K) z
  obtain ⟨t, rfl⟩ := exists_fibre_point (W := (fibreProduct z z).obj) σ hσ
  obtain ⟨t₀, ht₀⟩ := exists_fibre_point (W := (fibreProduct z z).obj) _ h₀.1
  have := kanComplex_fibre_of_leftFibration (fibreProduct z z).property (pointVertex K)
  obtain ⟨γ⟩ := exists_edge_of_π₀_eq ((subsingleton_π₀_lineLoops K z).elim (π₀.mk t₀) (π₀.mk t))
  let j := pullback.fst (fibreProduct z z).proj (SSet.const (X := Δ[0]) (pointVertex K))
  refine isCotangentSpace_of_edge (γ.map j) ?_ (ht₀ ▸ h₀)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (fibreProduct z z).proj) (g := SSet.const (X := Δ[0]) (pointVertex K))) (op ⦋1⦌))
      γ.edge).trans (yonedaEquiv_const_one (pointVertex K))

end ComplementaryLemmas.DeformationTheory

end

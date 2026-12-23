import Canon.Lemmas.DerivedGeometry.DG.SemifreeInduction
import Canon.Lemmas.DerivedGeometry.DG.TupleSimplices

/-!
# The prescribed differential under semilinear maps and restrictions

A semilinear map sends the differential prescribed by a multilinear map to the one prescribed by
another as soon as it sends the values of smaller rank to the values of the other.  For the
restriction along a map of simplices this gives the differential of the value of a morphism at the
lower level.

## Main results

* `DerivedGeometry.IsGradedMultilinear.map_prescribedBoundary`.
* `DerivedGeometry.IsGradedMultilinear.map_prescribedBoundary_eq_d`.
* `DerivedGeometry.SemifreeTuple.restrict_prescribedBoundary`.
-/

universe u v

open CategoryTheory Opposite Simplicial DerivedGeometry.Koszul

namespace DerivedGeometry

section Semilinear

variable {k : Type v} [CommRing k] {A B B' : CommDGAlgCat.{u} k} {φ : A.obj ⟶ B.obj}
  {χ : B.obj ⟶ B'.obj} {p : ℕ} {M : Fin p → SemifreeModule A.obj} {S : Finset (Fin p)}
  {N : DGModule B.obj} {N' : DGModule B'.obj}
  {f : (∀ a, ((M a).toDGModule).Homog) → N.carrier}

/-- A semilinear map that sends the values of smaller rank to those of another multilinear map
sends the prescribed differential to the one prescribed by the other. -/
theorem IsGradedMultilinear.map_prescribedBoundary
    (hf : IsGradedMultilinear φ (fun a => (M a).toDGModule) S N 0 0 f)
    (L : N.carrier →+ N'.carrier)
    (hmem : ∀ {n : ℤ} {v : N.carrier}, v ∈ N.deg n → L v ∈ N'.deg n)
    (hsmul : ∀ (r : B.obj.carrier) (v : N.carrier), L (r • v) = χ.toAlgHom r • L v)
    {g : (∀ a, ((M a).toDGModule).Homog) → N'.carrier}
    (hg : IsGradedMultilinear (φ ≫ χ) (fun a => (M a).toDGModule) S N' 0 0 g) (i : Gens M S)
    (h : ∀ l : Gens M S, Gens.rank l < Gens.rank i → L (f (genTuple l)) = g (genTuple l)) :
    L (prescribedBoundary f i) = prescribedBoundary g i :=
  (_root_.map_sum L _ _).trans (Finset.sum_congr rfl fun a ha => (map_zsmul L _ _).trans
    (congrArg (((before S a fun b => (genTuple i b).degree).negOnePow : ℤ) • ·)
      (sub_eq_zero.1 (((hf.postcomp L hmem hsmul).sub hg).slot_boundary_eq_zero i
        (fun l hl => sub_eq_zero.2 (h l hl)) ha))))

/-- A semilinear map that sends the values of smaller rank to those of a map of multilinear maps
sends the prescribed differential to the differential of its value. -/
theorem IsGradedMultilinear.map_prescribedBoundary_eq_d
    (hf : IsGradedMultilinear φ (fun a => (M a).toDGModule) S N 0 0 f)
    (L : N.carrier →+ N'.carrier)
    (hmem : ∀ {n : ℤ} {v : N.carrier}, v ∈ N.deg n → L v ∈ N'.deg n)
    (hsmul : ∀ (r : B.obj.carrier) (v : N.carrier), L (r • v) = χ.toAlgHom r • L v)
    {ψ : A.obj ⟶ B'.obj} (g : MultilinearMap ψ (fun a => (M a).toDGModule) S N')
    (hψ : ψ = φ ≫ χ) (i : Gens M S)
    (h : ∀ l : Gens M S, Gens.rank l < Gens.rank i → L (f (genTuple l)) = g.toFun (genTuple l)) :
    L (prescribedBoundary f i) = N'.d (g.toFun (genTuple i)) := by
  subst hψ
  exact (hf.map_prescribedBoundary L hmem hsmul g.isGradedMultilinear i h).trans
    (g.d_apply' (genTuple i)).symm

end Semilinear

namespace SemifreeTuple

variable {k : Type u} [CommRing k] (W X : SemifreeTuple k) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')

/-- The restriction of a prescribed differential is the differential of the value below, if the
restrictions of the values of smaller rank are the values below. -/
theorem restrict_prescribedBoundary (ψ : (W.level d).alg ⟶ (X.level d).alg)
    (G : W.level d' ⟶ X.level d')
    (hψ : (W.levelMap θ).algHom ≫ G.algHom = ψ ≫ (X.levelMap θ).algHom)
    (j : Fin X.index.card) {S : Finset (Fin W.index.card)} (hS : fibre G.indexHom j = S)
    {f : (∀ a, ((W.level d).obj a).Homog) → ((X.level d).obj j).carrier}
    (hf : IsGradedMultilinear ψ.hom (W.level d).obj S ((X.level d).obj j) 0 0 f)
    (i : Gens (W.levelModule d) S)
    (h : ∀ l : Gens (W.levelModule d) S, Gens.rank l < Gens.rank i →
      X.restrict θ j (f (genTuple l)) =
        (G.maps j).toFun (genTuple (M := W.levelModule d') l)) :
    X.restrict θ j (prescribedBoundary f i) =
      ((X.level d').obj j).d ((G.maps j).toFun (genTuple (M := W.levelModule d') i)) := by
  subst hS
  have hpre := (G.maps j).isGradedMultilinear.precomp (χ := (W.levelMap θ).algHom.hom)
    (M' := (W.level d).obj) (W.restrict (n := d) (n' := d') θ)
    (fun a => W.restrict_mem (n := d) (n' := d') θ a)
    (W.restrict_smul (n := d) (n' := d') θ)
  rw [show (W.levelMap θ).algHom.hom ≫ G.algHom.hom = ψ.hom ≫ (X.levelMap θ).algHom.hom from
    congrArg InducedCategory.Hom.hom hψ] at hpre
  refine (hf.map_prescribedBoundary (M := W.levelModule d) (X.restrict θ j) (X.restrict_mem θ j)
    (X.restrict_smul θ j) hpre i fun l hl => (h l hl).trans
      (congrArg (G.maps j).toFun (mapTuple_restrict_genTuple W θ l)).symm).trans ?_
  refine Eq.trans ?_ ((G.maps j).d_apply' _).symm
  refine Finset.sum_congr rfl fun a _ => ?_
  have hgen := mapTuple_restrict_genTuple W θ i
  refine congrArg₂ (fun (s : ℤ) (w : ((X.level d').obj j).carrier) => s • w) ?_ ?_
  · exact congrArg (fun e => ((before (fibre G.indexHom j) a e).negOnePow : ℤ))
      (funext fun b => congrArg DGModule.Homog.degree (congrFun hgen b))
  · refine congrArg (G.maps j).toFun ((mapTuple_slot _ _ _ a _).trans ?_)
    refine congrArg₂ (fun T u => DGModule.slot T a u) hgen ?_
    refine Eq.trans ?_ (congrArg DGModule.Homog.boundary (congrFun hgen a))
    exact DGModule.Homog.ext rfl (W.restrict_d θ a (genTuple i a).val)

end SemifreeTuple

end DerivedGeometry

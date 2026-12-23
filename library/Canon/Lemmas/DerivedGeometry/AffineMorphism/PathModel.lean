import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.InfinityCat.PathPointInitial

/-!
# Affine charts from fibre products by paths

Let `χ : W ⟶ L` be a map of left fibrations over `B` and `w` a strongly initial point of `W`.  The
point `χ w` of `L` is affine with base changes in a set `S` of maps of the base as soon as, for
every point `y` of `L`, some left fibration `U` over `B` with a strongly initial point `s` and a
map to `L` carrying `s` to `y` has a fibre product by paths with `χ` that is corepresented by a
point reached from `s` by an edge over a map in `S`.

The paths out of the images of `χ` form a left fibration over `L` corepresented at `χ w`, and the
fibre product by paths is its strict base change.

## Main results

* `DerivedGeometry.isAffineMorphismWith_forget_of_pathFibreProduct`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace DerivedGeometry

open InfinityCat

variable {B : SSet.{u}} [Quasicategory B] {S : Set (B _⦋1⦌)}

/-- **Affine charts from fibre products by paths.**  The image of the strongly initial point of
`W` is affine with base changes in `S` if the fibre products by paths of `χ` with corepresented
left fibrations through the points of `L` are corepresented along maps in `S`. -/
theorem isAffineMorphismWith_forget_of_pathFibreProduct
    (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
    (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)
    {W L : Over B} (χ : W ⟶ L) (hW : leftFibrations W.hom) (hL : leftFibrations L.hom)
    {w : W.left _⦋0⦌} (hw : IsStronglyInitial w)
    (h : ∀ y : L.left _⦋0⦌, ∃ (U : Over B) (g : U ⟶ L) (s : U.left _⦋0⦌)
      (v : (pathFibreProduct χ g).left _⦋0⦌)
      (e : Edge s ((pathFibreProduct.snd χ g).left.app _ v)),
        leftFibrations U.hom ∧ IsStronglyInitial s ∧ g.left.app _ s = y ∧
          IsStronglyInitial v ∧ U.hom.app _ e.edge ∈ S) :
    IsAffineMorphismWith L.hom S
      (altSlice.forget (SSet.const (χ.left.app _ w) : Δ[0] ⟶ L.left)) := by
  have := quasicategory_of_leftFibrations hL
  have := quasicategory_of_leftFibrations (pathFibreProduct.leftFibrations_hom χ (𝟙 L) hW hL hL)
  let f := (pathFibreProduct.snd χ (𝟙 L)).left
  have hf : leftFibrations f := pathFibreProduct.leftFibrations_snd_id χ hW hL
  have haff : IsAffineMorphismWith L.hom S f := by
    refine isAffineMorphismWith_of_forall hcomp hinv hL
      (by first
        | exact hf
        | exact MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hf hL) fun y => ?_
    obtain ⟨U, g, s, v, e, hU, hs, hgs, hv, he⟩ := h y
    let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ L.left)
    have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
    have := quasicategory_of_leftFibrations hτ
    have hi := HomInitial.isStronglyInitial_identity y
    obtain ⟨l, hlτ, hls⟩ := leftFibrations.exists_map_of_isStronglyInitial hτ g.left hs
      (sliceIdentity y) ((SSet.yonedaEquiv_const _).trans hgs.symm)
    have hl : IsEquivalence l := leftFibrations.isEquivalence_of_isStronglyInitial hU
      (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hτ hL) l
      (by rw [← Category.assoc, hlτ, Over.w g]) hs (hls.symm ▸ hi)
    obtain ⟨m, -, -, sq⟩ := pathFibreProduct.exists_isPullback_snd χ g
    let k : (pathFibreProduct χ g).left ⟶ pullback τ f :=
      pullback.lift ((pathFibreProduct.snd χ g).left ≫ l) m
        (by rw [Category.assoc, hlτ, sq.w])
    have hk : IsPullback k (pathFibreProduct.snd χ g).left (pullback.fst τ f) l := by
      refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
        (IsPullback.of_hasPullback τ f).flip
      rw [pullback.lift_snd, hlτ]
      exact sq
    obtain ⟨_, _, l', -, hl'⟩ := id hl
    have hfst : leftFibrations (pullback.fst τ f) :=
      MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) τ f hf
    have hke := (hfst.isCoCartesianFibration.exists_isEquivalence_lift_of_isPullback hk hl
      hl'.symm).1
    have hsrc : l.app _ ((pathFibreProduct.snd χ g).left.app _ v) =
        (pullback.fst τ f).app _ (k.app _ v) := by
      change _ = (k ≫ pullback.fst τ f).app _ v
      rw [pullback.lift_fst]
      rfl
    refine ⟨_, τ, sliceIdentity y, k.app _ v, (e.map l).ofEq hls hsrc, hτ, hi,
      SSet.yonedaEquiv_const _, hke.isStronglyInitial_app hv, ?_⟩
    rw [show L.hom.app _ (τ.app _ ((e.map l).ofEq hls hsrc).edge) = U.hom.app _ e.edge from
      congrArg (fun φ => φ.app _ e.edge) ((Category.assoc l τ L.hom).symm.trans
        ((congrArg (· ≫ L.hom) hlτ).trans (Over.w g)))]
    exact he
  refine haff.of_isStronglyInitial hcomp hinv hL hf (altSlice.leftFibrations_forget _)
    ((pathFibreProduct.isEquivalence_lift_id χ hW hL).isStronglyInitial_app hw)
    (HomInitial.isStronglyInitial_identity (χ.left.app _ w)) ?_
  exact (SSet.yonedaEquiv_const _).trans (congrArg (fun φ => φ.app _ w)
    (pathFibreProduct.lift_projections (f := χ) (g := 𝟙 L) (𝟙 W) χ (by simp)).2.1.symm)

end DerivedGeometry

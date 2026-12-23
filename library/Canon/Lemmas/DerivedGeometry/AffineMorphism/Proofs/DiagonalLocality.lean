import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.MonoRestriction
import Canon.Lemmas.InfinityCat.ProductDescent

/-!
# Restriction into a prestack with affine diagonal

Along a map over the base whose target starts at one vertex, and along which the left fibrations
with an initial point are local, the vertical paths of a left fibration with affine diagonal are
local along every lift.  So restriction into it is a monomorphism of spaces.

## Main results

* `DerivedGeometry.restricts_ends_of_hasAffineDiagonal`: locality of the paths along lifts.
* `DerivedGeometry.hasLiftingProperty_restr_of_hasAffineDiagonal`: the boundaries of the interval
  and of the square lift against restriction.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry

variable {B : SSet.{u}} [Quasicategory B] {K K' Z : Over B} {g : K ⟶ K'} [Mono g.left]

/-- **Vertical paths are local along every lift.** -/
theorem restricts_ends_of_hasAffineDiagonal (hZ : leftFibrations Z.hom)
    (hd : HasAffineDiagonal Z.hom) {c : K'.left _⦋0⦌}
    (hc : leftAnodyne (SSet.const c : Δ[0] ⟶ K'.left))
    (hloc : ∀ W : Over B, leftFibrations W.hom → (∃ w : W.left _⦋0⦌, IsStronglyInitial w) →
      IsLocalAlong g W)
    (b : K'.left ⟶ pullback Z.hom Z.hom) (hb : b ≫ pullback.fst Z.hom Z.hom ≫ Z.hom = K'.hom) :
    Restricts (Over.homMk g.left rfl : Over.mk (g.left ≫ b) ⟶ Over.mk b)
      (Over.mk (VerticalPath.ends Z.hom)) := by
  have := quasicategory_of_leftFibrations hZ
  have hP := leftFibrations_diagonalObj hZ
  have := quasicategory_of_leftFibrations hP
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex (b.app _ c)
  let τ := altSlice.forget (SSet.const (b.app _ c) : Δ[0] ⟶ pullback Z.hom Z.hom)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  -- the lift of `b` through the slice at its first vertex
  have := hc τ hτ
  have sq : CommSq (SSet.const s) (SSet.const c : Δ[0] ⟶ K'.left) τ b :=
    ⟨by rw [SSet.const_comp, SSet.const_comp]; exact congrArg SSet.const hsy⟩
  let E : SSet.{u} := pullback τ (VerticalPath.ends Z.hom)
  let W : Over B := Over.mk (τ ≫ pullback.fst Z.hom Z.hom ≫ Z.hom)
  let V : Over B :=
    Over.mk (pullback.fst τ (VerticalPath.ends Z.hom) ≫ τ ≫ pullback.fst Z.hom Z.hom ≫ Z.hom)
  let f : V ⟶ W := Over.homMk (pullback.fst τ (VerticalPath.ends Z.hom)) rfl
  have hf : leftFibrations f.left :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) τ _
      (leftFibrations.leftFibrations_ends hZ)
  have hW : leftFibrations W.hom :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hτ hP
  have hV : leftFibrations V.hom :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hf hW
  let b' : K' ⟶ W := Over.homMk sq.lift (by
    change sq.lift ≫ τ ≫ _ = _
    rw [sq.fac_right_assoc, hb])
  have hE := IsLocalAlong.isWeakEquivalence_precomp_lift (g := g) hW hV f hf
    (hloc W hW ⟨s, hs⟩)
    (hloc V hV ((hd.isAffineMorphism_ends hZ).exists_isStronglyInitial_pullback hτ hs)) b'
  let g' : Over.mk (g.left ≫ b'.left) ⟶ Over.mk b'.left := Over.homMk g.left rfl
  have hr : Restricts g' (Over.mk f.left) := by
    have := hf.kanComplex_mapOver b'.left
    have := hf.kanComplex_mapOver (g.left ≫ b'.left)
    have := hf.fibration_precomp g.left (rfl : g.left ≫ b'.left = _)
    exact fun _ _ i (_ : Mono i) =>
      HigherCat.hasLiftingProperty_of_fibration_of_isWeakEquivalence hE i
  -- transport along the base change
  intro P Q i hi
  refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
  let u' : K'.left ⊗ P ⟶ E := pullback.lift (fst _ _ ≫ sq.lift) u (by
    rw [Category.assoc, sq.fac_right]; exact hu.symm)
  let v' : K.left ⊗ Q ⟶ E := pullback.lift (fst _ _ ≫ g.left ≫ sq.lift) v (by
    rw [Category.assoc, Category.assoc, sq.fac_right]; exact hv.symm)
  have huv' : (g.left ▷ P) ≫ u' = (K.left ◁ i) ≫ v' := by
    refine pullback.hom_ext ?_ ?_
    · simp only [u', v', Category.assoc, pullback.lift_fst, whiskerLeft_fst_assoc,
        whiskerRight_fst_assoc]
    · simp only [u', v', Category.assoc, pullback.lift_snd]
      exact huv
  obtain ⟨w, hw, hwu, hwv⟩ := exists_extension (hr i hi) u' v'
    (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _) huv'
  refine ⟨w ≫ pullback.snd τ _, ?_, ?_, ?_⟩
  · change (w ≫ pullback.snd τ _) ≫ VerticalPath.ends Z.hom = fst _ _ ≫ b
    have hw' : w ≫ pullback.fst τ (VerticalPath.ends Z.hom) = fst _ _ ≫ sq.lift := hw
    rw [Category.assoc, ← pullback.condition, reassoc_of% hw', sq.fac_right]
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd τ _) hwu)).trans
      (pullback.lift_snd _ _ _)
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd τ _) hwv)).trans
      (pullback.lift_snd _ _ _)

/-- **Restriction into a left fibration with affine diagonal is a monomorphism of spaces** along
a family of cones along which the left fibrations with an initial point are local. -/
theorem hasLiftingProperty_restr_of_hasAffineDiagonal {S T Y : SSet.{u}} (e : S ⟶ T) [Mono e]
    (G : T ⊗ Y ⟶ B) (hZ : leftFibrations Z.hom) (hd : HasAffineDiagonal Z.hom) {c : T _⦋0⦌}
    (hc : leftAnodyne (SSet.const c : Δ[0] ⟶ T))
    (hloc : ∀ (y : Y _⦋0⦌) (W : Over B), leftFibrations W.hom →
      (∃ w : W.left _⦋0⦌, IsStronglyInitial w) →
        IsLocalAlong (Over.homMk e rfl :
          Over.mk (e ≫ lift (𝟙 T) (SSet.const y) ≫ G) ⟶
            Over.mk (lift (𝟙 T) (SSet.const y) ≫ G)) W) :
    HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
        (restr (Over.homMk (e ▷ Y) rfl : Over.mk (e ▷ Y ≫ G) ⟶ Over.mk G) Z) ∧
      HasLiftingProperty
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd ∂Δ[1]).ι
        (restr (Over.homMk (e ▷ Y) rfl : Over.mk (e ▷ Y ≫ G) ⟶ Over.mk G) Z) := by
  have := SSet.mono_tensorRight e Y
  have := quasicategory_of_leftFibrations hZ
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hZ)
  have he := leftFibrations.leftFibrations_ends hZ
  refine hasLiftingProperty_restr_boundary_of_ends hZ fun b hb => ?_
  refine (restricts_iff_isLocalAlong he _).2
    (SSet.isLocalAlong_whiskerRight_of_forall_vertex he e b fun y => ?_)
  refine (restricts_iff_isLocalAlong he _).1 ?_
  exact restricts_ends_of_hasAffineDiagonal (g := (Over.homMk e rfl :
      Over.mk (e ≫ lift (𝟙 T) (SSet.const y) ≫ G) ⟶ Over.mk (lift (𝟙 T) (SSet.const y) ≫ G)))
    hZ hd hc (hloc y) _ (by
      change (lift (𝟙 T) (SSet.const y) ≫ b) ≫ _ = _
      rw [Category.assoc, hb]
      rfl)

end DerivedGeometry

end

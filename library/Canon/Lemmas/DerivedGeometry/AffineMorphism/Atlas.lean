import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.InfinityCat.LeftClasses.Cells

/-!
# Atlases of fibre products

Let `u` and `v` be atlases by affines of `X` and `U` over a base with coproducts, and let `V`
have affine diagonal.  The pairs of points of the affines of `u i` and `v j` with a path in `V`
form an affine over the fibre product by paths, and these affines are an atlas of it.

## Main results

* `DerivedGeometry.exists_lift_of_isJointlySurjective`: primes lift along left fibrations.
* `DerivedGeometry.exists_isAffineAtlas_pathFibreProduct`: the atlas.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace DerivedGeometry

open InfinityCat

variable {k : Type u} [CommRing k] {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))

/-- A prime of the algebra of a point is reached from a lift of a family of points that is jointly
surjective on the target of a left fibration. -/
theorem exists_lift_of_isJointlySurjective {Y Z : SSet.{u + 1}} {φ : Y ⟶ Z}
    (hφ : leftFibrations φ) {p : Z ⟶ B} {r : Y ⟶ B} (hr : φ ≫ p = r) {ι : Type (u + 1)}
    {u : ι → Z _⦋0⦌} (hu : IsJointlySurjective π p u) (y : Y _⦋0⦌)
    (P : PrimeSpectrum (pointRing π r y)) :
    ∃ (i : ι) (y' : Y _⦋0⦌) (e : Edge y y'), Nonempty (Edge (u i) (φ.app _ y')) ∧
      P ∈ Set.range (PrimeSpectrum.comap (pointMap π r e).hom.toRingHom) := by
  subst hr
  obtain ⟨i, z, e, d, hP⟩ := hu (φ.app _ y) P
  obtain ⟨l, hl, hlφ⟩ := hφ.exists_lift_edge y e.edge e.src_eq
  let e' : Edge y (Y.δ 0 l) := Edge.mk l hl rfl
  have hz : φ.app _ (Y.δ 0 l) = z := by
    rw [SSet.δ_naturality_apply, hlφ, e.tgt_eq]
  refine ⟨i, _, e', ⟨d.ofEq rfl hz.symm⟩, ?_⟩
  subst hz
  obtain rfl : e = e'.map φ := Edge.ext hlφ.symm
  exact hP

/-- The maps of ordinary algebras along composable edges compose. -/
theorem mem_range_pointMap_comp {Y : SSet.{u + 1}} (q : Y ⟶ B) {x y z : Y _⦋0⦌} {e : Edge x y}
    {e' : Edge y z} {e'' : Edge x z} (t : Edge.CompStruct e e' e'')
    {P : PrimeSpectrum (pointRing π q x)} {P' : PrimeSpectrum (pointRing π q y)}
    (h : PrimeSpectrum.comap (pointMap π q e).hom.toRingHom P' = P)
    (h' : P' ∈ Set.range (PrimeSpectrum.comap (pointMap π q e').hom.toRingHom)) :
    P ∈ Set.range (PrimeSpectrum.comap (pointMap π q e'').hom.toRingHom) := by
  obtain ⟨P'', rfl⟩ := h'
  refine ⟨P'', ?_⟩
  rw [← h, pointMap, pointMap, pointMap, ← nerve.homEquiv_comp (t.map (q ≫ π))]
  rfl

variable [Quasicategory B] {S : Set (B _⦋1⦌)}
  (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
  (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)
  (hcoprod : ∀ s a : B _⦋0⦌, ∃ w : (pullback (altSlice.forget (SSet.const s : Δ[0] ⟶ B))
    (altSlice.forget (SSet.const a : Δ[0] ⟶ B))) _⦋0⦌, IsStronglyInitial w)
  {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V) (hX : leftFibrations X.hom)
  (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) (dV : HasAffineDiagonal V.hom)

include hcomp hinv hcoprod hX hU hV dV in
/-- The affine of a pair of affines over the factors and a path, as a point of the fibre product:
its slice is affine over it with base changes in `S`, and it maps to every point whose images
lie in the two affines. -/
theorem exists_point_pathFibreProduct (x : X.left _⦋0⦌) (a : U.left _⦋0⦌)
    (hx : IsAffineMorphismWith X.hom S (altSlice.forget (SSet.const x : Δ[0] ⟶ X.left)))
    (ha : IsAffineMorphismWith U.hom S (altSlice.forget (SSet.const a : Δ[0] ⟶ U.left))) :
    ∃ w : (pathFibreProduct f g).left _⦋0⦌,
      IsAffineMorphismWith (pathFibreProduct f g).hom S
          (altSlice.forget (SSet.const w : Δ[0] ⟶ (pathFibreProduct f g).left)) ∧
        ∀ z, Nonempty (Edge x ((pathFibreProduct.fst f g).left.app _ z)) →
          Nonempty (Edge a ((pathFibreProduct.snd f g).left.app _ z)) → Nonempty (Edge w z) := by
  have := quasicategory_of_leftFibrations hX
  have := quasicategory_of_leftFibrations hU
  have hW := leftFibrations.fst_comp_pullback hX hU
  have := quasicategory_of_leftFibrations hW
  let τ := altSlice.forget (SSet.const x : Δ[0] ⟶ X.left)
  let ρ := altSlice.forget (SSet.const a : Δ[0] ⟶ U.left)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hρ : leftFibrations ρ := altSlice.leftFibrations_forget _
  have := quasicategory_of_leftFibrations hτ
  have := quasicategory_of_leftFibrations hρ
  let pW := pullback.fst X.hom U.hom
  let qW := pullback.snd X.hom U.hom
  have hpW : leftFibrations pW :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _ hU
  have hqW : leftFibrations qW :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hX
  -- the affine over the product
  let a₁ := pullback.snd τ pW
  have ha₁l : leftFibrations a₁ :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hτ
  have hl₁ : leftFibrations (a₁ ≫ qW) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ ha₁l hqW
  let a₂ := pullback.snd ρ (a₁ ≫ qW)
  have ha₂l : leftFibrations a₂ :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hρ
  have := quasicategory_of_leftFibrations ha₁l
  have := quasicategory_of_leftFibrations ha₂l
  have hA : IsAffineMorphismWith (pW ≫ X.hom) S (a₂ ≫ a₁) :=
    IsAffineMorphismWith.comp hcomp hinv hW
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ ha₁l hW) rfl
      (ha.of_isPullback hcomp hinv hU (l := a₁ ≫ qW) (p := a₁ ≫ pW ≫ X.hom)
        (by rw [Category.assoc, ← pullback.condition]) (IsPullback.of_hasPullback ρ (a₁ ≫ qW)) hl₁)
      (hx.of_isPullback hcomp hinv hX rfl (IsPullback.of_hasPullback τ pW) hpW)
  have hAl : leftFibrations (a₂ ≫ a₁) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ ha₂l ha₁l
  -- it is corepresented by the coproduct of the two algebras
  obtain ⟨t, ht⟩ : ∃ t : (pullback ρ (a₁ ≫ qW)) _⦋0⦌, IsStronglyInitial t := by
    have sq₁ := (IsPullback.of_hasPullback τ pW).paste_vert
      (IsPullback.of_hasPullback X.hom U.hom)
    obtain ⟨w, hw⟩ := hcoprod (U.hom.app _ a) (X.hom.app _ x)
    obtain ⟨z, hz, -⟩ := leftFibrations.exists_isStronglyInitial_pullback
      (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _)
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hρ hU)
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hτ hX)
      (HomInitial.isStronglyInitial_identity (U.hom.app _ a))
      (HomInitial.isStronglyInitial_identity (X.hom.app _ x))
      (HomInitial.isStronglyInitial_identity a) (HomInitial.isStronglyInitial_identity x)
      ((congrArg (U.hom.app _) (SSet.yonedaEquiv_const a)).trans (SSet.yonedaEquiv_const _).symm)
      ((congrArg (X.hom.app _) (SSet.yonedaEquiv_const x)).trans (SSet.yonedaEquiv_const _).symm) hw
    exact (exists_isStronglyInitial_iff_of_iso
      ((IsPullback.of_hasPullback ρ (a₁ ≫ qW)).paste_vert sq₁.flip).isoPullback).2 ⟨z, hz⟩
  -- its base change to the fibre product
  let πW := pullback.fst (imagesOfPair f g) (VerticalPath.ends V.hom)
  have hπW : leftFibrations πW :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _ hV.leftFibrations_ends
  have hπWa : IsAffineMorphism πW :=
    (dV.isAffineMorphism_ends hV).of_isPullback_over hV.leftFibrations_ends
      (p := pullback.fst V.hom V.hom ≫ V.hom) (leftFibrations_diagonalObj hV) (by
        rw [imagesOfPair, pullback.lift_fst_assoc, Category.assoc, Over.w f]
        exact hW) (IsPullback.of_hasPullback (imagesOfPair f g) _).flip
  obtain ⟨c, hc⟩ := hπWa.exists_isStronglyInitial_pullback hAl ht
  let a' := pullback.snd (a₂ ≫ a₁) πW
  have ha'l : leftFibrations a' :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hAl
  have hP := pathFibreProduct.leftFibrations_hom f g hX hU hV
  have := quasicategory_of_leftFibrations hP
  have : Quasicategory (pullback (imagesOfPair f g) (VerticalPath.ends V.hom)) :=
    quasicategory_of_leftFibrations hP
  have := quasicategory_of_leftFibrations ha'l
  have ha' : IsAffineMorphismWith (pathFibreProduct f g).hom S a' :=
    hA.of_isPullback hcomp hinv hW rfl (IsPullback.of_hasPullback (a₂ ≫ a₁) πW) hπW
  refine ⟨a'.app _ c, ha'.of_isStronglyInitial hcomp hinv hP ha'l
    (altSlice.leftFibrations_forget _) hc (HomInitial.isStronglyInitial_identity _)
    (SSet.yonedaEquiv_const _), fun z hzx hza => ?_⟩
  -- lifts of the two edges give a point of the affine over `z`
  have hlift : ∀ {Y : SSet.{u + 1}} [Quasicategory Y] {y y' : Y _⦋0⦌}, Nonempty (Edge y y') →
      ∃ r, (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)).app _ r = y' := fun {Y _ y y'} ⟨e⟩ => by
    obtain ⟨l, -, hl⟩ := (altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ Y)).exists_lift_edge
      (sliceIdentity y) e.edge (e.src_eq.trans (SSet.yonedaEquiv_const y).symm)
    exact ⟨(altSlice (SSet.const y : Δ[0] ⟶ Y)).δ 0 l, by
      rw [SSet.δ_naturality_apply, hl, e.tgt_eq]⟩
  obtain ⟨r, hr⟩ := hlift hzx
  obtain ⟨r', hr'⟩ := hlift hza
  obtain ⟨t₁, -, ht₁⟩ := LeftClass.exists_pullback_vertex (f := τ) (g := pW) r (πW.app _ z) hr
  obtain ⟨t₂, -, ht₂⟩ := LeftClass.exists_pullback_vertex (f := ρ) (g := a₁ ≫ qW) r' t₁ (by
    rw [hr', NatTrans.comp_app_apply, ht₁]
    rfl)
  obtain ⟨d, -, hd⟩ := LeftClass.exists_pullback_vertex (f := a₂ ≫ a₁) (g := πW) t₂ z (by
    rw [NatTrans.comp_app_apply, ht₂, ht₁])
  obtain ⟨e⟩ := hc.nonempty_edge d
  exact ⟨(e.map a').ofEq rfl hd⟩

include hcomp hinv hcoprod hX hU hV dV in
/-- **Atlases of fibre products**: atlases by affines of the factors of a fibre product by paths
over a prestack with affine diagonal give one of the fibre product. -/
theorem exists_isAffineAtlas_pathFibreProduct {ι κ : Type (u + 1)} {u : ι → X.left _⦋0⦌}
    {v : κ → U.left _⦋0⦌} (hu : IsAffineAtlas π X.hom u S) (hv : IsAffineAtlas π U.hom v S) :
    ∃ w : ι × κ → (pathFibreProduct f g).left _⦋0⦌,
      IsAffineAtlas π (pathFibreProduct f g).hom w S := by
  choose w hw hwz using fun ij : ι × κ =>
    exists_point_pathFibreProduct hcomp hinv hcoprod f g hX hU hV dV (u ij.1) (v ij.2)
      (hu.1 ij.1) (hv.1 ij.2)
  refine ⟨w, hw, fun y P => ?_⟩
  have hP := pathFibreProduct.leftFibrations_hom f g hX hU hV
  have := quasicategory_of_leftFibrations hP
  have := quasicategory_of_leftFibrations hX
  have hπ : leftFibrations (pullback.fst (imagesOfPair f g) (VerticalPath.ends V.hom)) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _ hV.leftFibrations_ends
  have hfst : leftFibrations (pathFibreProduct.fst f g).left :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hπ
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _ hU)
  have hsnd : leftFibrations (pathFibreProduct.snd f g).left :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hπ
      (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hX)
  -- reach the prime from an affine of the first factor, then from one of the second
  obtain ⟨i, y', e₁', ⟨d₁⟩, P', hP'⟩ := exists_lift_of_isJointlySurjective π hfst
    (Over.w (pathFibreProduct.fst f g)) hu.2 y P
  obtain ⟨j, z, e₂', ⟨d₂⟩, h₂'⟩ := exists_lift_of_isJointlySurjective π hsnd
    (Over.w (pathFibreProduct.snd f g)) hv.2 y' P'
  have := quasicategory₂_truncation (E := (pathFibreProduct f g).left)
  let t : Edge.CompStruct e₁' e₂' _ := Edge.CompStruct.ofTruncated
    (Truncated.Edge.compStruct (A := (truncation 2).obj (pathFibreProduct f g).left)
      e₁'.toTruncated e₂'.toTruncated)
  have := quasicategory₂_truncation (E := X.left)
  have hzx : Nonempty (Edge (u i) ((pathFibreProduct.fst f g).left.app _ z)) :=
    ⟨Edge.ofTruncated (Truncated.Edge.comp (A := (truncation 2).obj X.left)
      d₁.toTruncated (e₂'.map (pathFibreProduct.fst f g).left).toTruncated)⟩
  obtain ⟨d⟩ := hwz (i, j) z hzx ⟨d₂⟩
  exact ⟨(i, j), z, _, d, mem_range_pointMap_comp π _ t hP' h₂'⟩

end DerivedGeometry

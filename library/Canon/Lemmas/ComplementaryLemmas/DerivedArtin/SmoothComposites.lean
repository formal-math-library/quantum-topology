import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.RepresentableClass
import Canon.Lemmas.DerivedGeometry.AffineMorphism.AnyBaseChange
import Canon.Lemmas.DerivedGeometry.ArtinStack.OneAtlas

/-!
# Smooth atlases over a smooth atlas

Let `f : Y ⟶ Z` be a map to an Artin stack whose base changes to affine schemes are Artin stacks.
An affine scheme smooth over the base change of `f` to an affine scheme smooth over `Z` is smooth
over `Y`.  So atlases of the base changes of `f` to the members of an atlas of `Z` make up an atlas
of `Y`, and `Y` is an Artin stack of the same level.

## Main results

* `ComplementaryLemmas.DerivedArtin.isJointlySurjective_toSource`: covers.
* `ComplementaryLemmas.DerivedArtin.isArtinOfLevel_of_forall_baseChange`: levels and smooth affine schemes.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack ComplementaryLemmas.DerivedScheme

noncomputable section

namespace ComplementaryLemmas.DerivedArtin

variable {k : Type u} [CommRing k] {Y Z : Prestack k}

/-- **Surjectivity is tested on fields.**  A family of affine schemes over `Y` is jointly surjective
if each point with values in a field meets one of them over a nonzero algebra. -/
theorem isJointlySurjective_of_forall_isField {ι : Type (u + 1)} {v : ι → AffineOver Y.obj}
    (h : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) → ∃ i z,
      Nonempty (Edge x z) ∧ Nonempty (Edge (v i) z) ∧
        Nontrivial (pointRing (animatedAlgebras.piZero k) Y.proj z)) :
    IsJointlySurjective (animatedAlgebras.piZero k) Y.proj v := fun y p => by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨x, e, hx, he⟩ := exists_edge_field_point y p
  obtain ⟨i, z, ⟨a⟩, ⟨b⟩, hz⟩ := h x hx
  obtain ⟨c, ⟨t⟩⟩ := InfinityCat.exists_compStruct e a
  let q : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj z) :=
    Nonempty.some inferInstance
  have h : pointMap (animatedAlgebras.piZero k) Y.proj e ≫ pointMap _ _ a = pointMap _ _ c :=
    nerve.homEquiv_comp (t.map _)
  have := Set.mem_range_self (f := PrimeSpectrum.comap
    (pointMap (animatedAlgebras.piZero k) Y.proj e).hom.toRingHom)
    (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) Y.proj a).hom.toRingHom q)
  rw [he] at this
  exact ⟨i, z, c, b, q, (comap_of_comp h q).symm.trans this⟩

/-- **Covers over a cover.**  If the `v i` cover `Z`, and the `w i j` cover the base change of
`f : Y ⟶ Z` to `v i` for each `i`, then all the `w i j` together cover `Y`. -/
theorem isJointlySurjective_toSource {f : Y ⟶ Z} {ι : Type (u + 1)} {v : ι → AffineOver Z.obj}
    (hv : IsJointlySurjective (animatedAlgebras.piZero k) Z.proj v) {κ : ι → Type (u + 1)}
    {w : ∀ i, κ i → AffineOver (baseChange f (v i)).obj}
    (hw : ∀ i, IsJointlySurjective (animatedAlgebras.piZero k) (baseChange f (v i)).proj (w i)) :
    IsJointlySurjective (animatedAlgebras.piZero k) Y.proj fun a : (i : ι) × κ i =>
      (Hom.points (toSource f (v a.1))).app _ (w a.1 a.2) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations Z.property
  have hr (y : AffineOver Y.obj) : pointRing (animatedAlgebras.piZero k) Z.proj
      ((Hom.points f).app _ y) = pointRing (animatedAlgebras.piZero k) Y.proj y := by
    rw [← Hom.points_proj f]
    rfl
  refine isJointlySurjective_of_forall_isField fun x hx => ?_
  have := hx.nontrivial
  rw [← hr] at this
  obtain ⟨i, z, e, d, q, -⟩ := hv ((Hom.points f).app _ x) (Nonempty.some inferInstance)
  have := q.nontrivial
  -- the common point of `x` and `v i` lifts to a point `y` of `Y`
  obtain ⟨s, rfl, -⟩ := exists_slicePointEdge_eq e
  obtain ⟨g, hg, hge⟩ := exists_isEquivalence_slices Y.property Z.property (Hom.points_proj f)
    (y := x) (Edge.id _) (isInvertibleEdge_id _)
  obtain ⟨t, j, hj⟩ := hge.exists_invertible_edge_app s
  have := hge.2.1
  obtain ⟨M⟩ := hj.nonempty_invStruct
  let y : AffineOver Y.obj := (altSlice.forget (SSet.const x : Δ[0] ⟶ Y.points)).app _ t
  have hy : (altSlice.forget (SSet.const ((Hom.points f).app _ x) : Δ[0] ⟶ Z.points)).app _
    (g.app _ t) = (Hom.points f).app _ y := ConcreteCategory.congr_hom
      (NatTrans.congr_app hg (op ⦋0⦌)) t
  have hn : Nontrivial (pointRing (animatedAlgebras.piZero k) Z.proj ((Hom.points f).app _ y)) :=
    (pointMap (animatedAlgebras.piZero k) Z.proj ((M.inv.map (altSlice.forget _)).ofEq hy
      rfl)).hom.toRingHom.domain_nontrivial
  rw [hr] at hn
  -- which is a point of the base change to `v i`
  obtain ⟨d', -⟩ := InfinityCat.exists_compStruct d ((j.map (altSlice.forget _)).ofEq rfl hy)
  obtain ⟨s', hs', -⟩ := exists_slicePointEdge_eq d'
  let y' : AffineOver (baseChange f (v i)).obj := ⟨(y, s'), hs'.symm⟩
  have : Nontrivial (pointRing (animatedAlgebras.piZero k) (baseChange f (v i)).proj y') := hn
  obtain ⟨l, c, a, b, r, -⟩ := hw i y' (Nonempty.some inferInstance)
  obtain ⟨a', -⟩ := InfinityCat.exists_compStruct (slicePointEdge t)
    (a.map (Hom.points (toSource f (v i))))
  exact ⟨⟨i, l⟩, _, ⟨a'⟩, ⟨b.map (Hom.points (toSource f (v i)))⟩, r.nontrivial⟩

/-- Affine schemes whose maps to `v` and from there to `Z` are affine and smooth have an affine and
smooth map to `Y`. -/
theorem isSmoothOfLevel_zero_toSource {f : Y ⟶ Z} {v : AffineOver Z.obj}
    {w : AffineOver (baseChange f v).obj} (hv : IsSmoothOfLevel 0 Z.obj v)
    (hw : IsSmoothOfLevel 0 (baseChange f v).obj w) :
    IsSmoothOfLevel 0 Y.obj ((Hom.points (toSource f v)).app _ w) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations Z.property
  have := quasicategory_of_leftFibrations (baseChange f v).property
  have := quasicategory_of_leftFibrations (affine w).property
  have hcomp := Prestack.isSmooth_δ_one (k := k)
  have hinv : ∀ {a b : (animatedAlgebras k) _⦋0⦌} (e : Edge a b), IsInvertibleEdge e →
      animatedAlgebras.IsSmooth e.edge := animatedAlgebras.isSmooth_of_isInvertibleEdge
  have h := IsAffineMorphismWith.comp (S := {e | animatedAlgebras.IsSmooth e}) hcomp hinv Y.property
    (baseChange f v).property (Hom.points_proj (toSource f v)) hw
      (IsAffineMorphismWith.baseChange hcomp hinv Z.property Y.property (Hom.points_proj f)
        (altSlice.leftFibrations_forget _) hv
        (isPullback_fibreProduct (Hom.points f) v.toStack).flip)
  exact h.of_isStronglyInitial hcomp hinv Y.property
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (altSlice.leftFibrations_forget _)
      (leftFibrations_toSource f v)) (altSlice.leftFibrations_forget _)
    (HomInitial.isStronglyInitial_identity _) (HomInitial.isStronglyInitial_identity _)
    ((SSet.yonedaEquiv_const _).trans (congrArg ((Hom.points (toSource f v)).app _)
      (SSet.yonedaEquiv_const w)).symm)

/-- **Artin stacks over Artin stacks.**  Let `Z` and the base changes of `f : Y ⟶ Z` to affine
schemes be Artin stacks of level `n`.  Then so is `Y`, and an affine scheme that is smooth over the
base change to an affine scheme smooth over `Z` is smooth over `Y`. -/
theorem isArtinOfLevel_of_forall_baseChange (n : ℕ) : ∀ {Y Z : Prestack k} (f : Y ⟶ Z),
    IsArtinOfLevel n Z.obj → (∀ x, IsArtinOfLevel n (baseChange f x).obj) →
      IsArtinOfLevel n Y.obj ∧ ∀ {v : AffineOver Z.obj} {w : AffineOver (baseChange f v).obj},
        IsSmoothOfLevel n Z.obj v → IsSmoothOfLevel n (baseChange f v).obj w →
          IsSmoothOfLevel n Y.obj ((Hom.points (toSource f v)).app _ w) := by
  have := animatedAlgebras.quasicategory k
  induction n with
  | zero =>
    intro Y Z f ⟨z, hz⟩ hf
    have := quasicategory_of_leftFibrations Z.property
    exact ⟨(exists_isStronglyInitial_iff_of_trivialFibration (trivialFibrations_of_isPullback
      (isPullback_fibreProduct (Hom.points f) (AffineOver.toStack z)).flip
      (HomInitial.trivialFibrations_forget hz.isHomInitial))).1 (hf z),
      isSmoothOfLevel_zero_toSource⟩
  | succ n ih =>
    intro Y Z f hZ hf
    have := quasicategory_of_leftFibrations Y.property
    have he : ∀ {Y Y' : Prestack k} (F : Y ⟶ Y'), InfinityCat.IsEquivalence (Hom.points F) →
        (IsArtinOfLevel n Y.obj ↔ IsArtinOfLevel n Y'.obj) := fun {Y Y'} F hF =>
      isArtinOfLevel_iff_of_isEquivalence n Y.property Y'.property F.hom hF
    have hd : ∀ p, IsArtinOfLevel n (diagonalFibre Y.obj p) :=
      (forall_diagonalFibre_iff (P := fun Y => IsArtinOfLevel n Y.obj) he).2
        (forall_baseChange_diagonal (P := fun Y => IsArtinOfLevel n Y.obj) he
          (fun f hZ hf => (ih f hZ hf).1)
          (fun {Y c} hc => IsArtinOfLevel.mono (m := 0) Y.property ⟨c, hc⟩ (Nat.zero_le n)) (f := f)
          ((forall_diagonalFibre_iff (P := fun Y => IsArtinOfLevel n Y.obj) he).1 hZ.1) fun x =>
            (forall_diagonalFibre_iff (P := fun Y => IsArtinOfLevel n Y.obj) he).1 (hf x).1)
    have hs : ∀ {v : AffineOver Z.obj} {w : AffineOver (baseChange f v).obj},
        IsSmoothOfLevel (n + 1) Z.obj v → IsSmoothOfLevel (n + 1) (baseChange f v).obj w →
          IsSmoothOfLevel (n + 1) Y.obj ((Hom.points (toSource f v)).app _ w) := by
      intro v w hv hw
      refine (isSmoothOfLevel_succ_iff_exists_atlas Y.property fun t => ?_).2 fun t => ?_
      · obtain ⟨p, Φ, hΦ⟩ := exists_isEquivalence_diagonalFibre_fibreProduct Y.property
          ((Hom.points (toSource f v)).app _ w) t
        exact isArtinOfLevel_of_isEquivalence n (leftFibrations_diagonalFibre Y.property p)
          (baseChange (affineMap ((Hom.points (toSource f v)).app _ w : AffineOver Y.obj))
            t).property Φ hΦ (hd p)
      -- the base change `T` of `v` to `t` has an atlas of affine schemes smooth over `t`
      obtain ⟨Ψ, hΨ, hΨs⟩ := exists_isEquivalence_baseChange_toSource f v t
      have hl := (baseChange (toSource f v) t).property
      have hT : IsArtinOfLevel n (baseChange (toSource f v) t).obj :=
        (he Ψ hΨ).2 (hZ.fibreProduct Z.property v _)
      have hTs (τ : AffineOver (baseChange (toSource f v) t).obj)
          (hτ : IsSmoothOfLevel n (baseChange (toSource f v) t).obj τ) :
          animatedAlgebras.IsSmooth (Y.proj.app _ (pointFibreProduct.edge τ)) :=
        (hΨs τ).1 (hv _ _ ((isSmoothOfLevel_iff_of_isEquivalence n hl
          (baseChange (affineMap v) _).property Ψ.hom hΨ (Edge.id _) (isInvertibleEdge_id _)).1 hτ))
      obtain ⟨-, ι, hι, τ, hτ, hτs⟩ := hT.succ n hl
      have hτ' (i) := (hT.isSmoothOfLevel_succ_iff n hl).1 (hτ i)
      -- and the base change of `w` to `t` maps to `T` with base changes that have such atlases
      obtain ⟨φ, sq, hφ⟩ := exists_baseChange_comp (affineMap w) (toSource f v) t
      have hE (τ : AffineOver (baseChange (toSource f v) t).obj) :
          IsArtinOfLevel n (baseChange φ τ).obj ∧ ∀ r, IsSmoothOfLevel n (baseChange φ τ).obj r →
            animatedAlgebras.IsSmooth
              ((baseChange (toSource f v) t).proj.app _ (pointFibreProduct.edge r)) := by
        obtain ⟨Θ, hΘ, hΘs⟩ := exists_isEquivalence_baseChange_of_isPullback sq
          (.inl (leftFibrations_toSource _ t)) τ
        exact ⟨(he Θ hΘ).2 ((hf v).fibreProduct (baseChange f v).property w _), fun r hr =>
          (hΘs r).1 (hw _ _ ((isSmoothOfLevel_iff_of_isEquivalence n (baseChange φ τ).property
            (baseChange (affineMap w) _).property Θ.hom hΘ (Edge.id _)
              (isInvertibleEdge_id _)).1 hr))⟩
      choose κ hκ r hr hrs using fun i => ((hE (τ i)).1.succ n (baseChange φ (τ i)).property).2
      have hr' (i j) := ((hE (τ i)).1.isSmoothOfLevel_succ_iff n
        (baseChange φ (τ i)).property).1 (hr i j)
      obtain ⟨a, ha, h⟩ := exists_isEquivalence_affine (toSource f v) w
      obtain ⟨Ξ, hΞ, hΞs⟩ := exists_isEquivalence_baseChange_of_isEquivalence ha h t
      refine ⟨(i : ι) × κ i, inferInstance, fun a => (Hom.points Ξ).app _
        ((Hom.points (toSource φ (τ a.1))).app _ (r a.1 a.2)), fun a => ?_, ?_, fun a => ?_⟩
      · exact (isSmoothOfLevel_iff_of_isEquivalence n (baseChange _ t).property
          (baseChange (affineMap _) t).property Ξ.hom hΞ (Edge.id _) (isInvertibleEdge_id _)).1
            ((ih φ hT fun τ => (hE τ).1).2 (hτ' a.1) (hr' a.1 a.2))
      · refine isJointlySurjective_app_of_isEquivalence hΞ ?_
        have := isJointlySurjective_toSource hτs hrs
        rwa [← Hom.points_proj Ξ] at this
      · refine (hΞs _).2 (hφ _ ▸ ?_)
        exact edge_mem_of_edge Y.proj (S := {e | animatedAlgebras.IsSmooth e})
          Prestack.isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge (hTs _ (hτ' a.1))
          ((slicePointEdge (r a.1 a.2).1.2).ofEq rfl (r a.1 a.2).2.symm)
          ((hE (τ a.1)).2 _ (hr' a.1 a.2))
    obtain ⟨-, ι, hι, v, hv, hvs⟩ := id hZ
    choose κ hκ w hw hws using fun i => (hf (v i)).2
    exact ⟨⟨hd, (i : ι) × κ i, inferInstance, _, fun a => hs (hv a.1) (hw a.1 a.2),
      isJointlySurjective_toSource hvs hws⟩, hs⟩

end ComplementaryLemmas.DerivedArtin

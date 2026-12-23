import Canon.AlgebraicGeometry.Prestack.SeparatedScheme
import Canon.Lemmas.DerivedGeometry.ArtinStack.LevelEquivalences

/-!
# Base changes to affine schemes along squares

The base change of a map of prestacks to an affine scheme depends only on the map near that scheme:
in a fibre product of prestacks the base changes of two parallel maps to corresponding affine
schemes are equivalent.  The equivalences keep the maps of algebras that are smooth.

## Main definitions

* `ComplementaryLemmas.DerivedArtin.toSource f x`: the projection of a base change to the source of `f`.
* `ComplementaryLemmas.DerivedArtin.affineMap y`: the map from the affine scheme `y` over `Y` to `Y`.

## Main results

* `ComplementaryLemmas.DerivedArtin.exists_isEquivalence_baseChange_of_isPullback`: fibre products.
* `ComplementaryLemmas.DerivedArtin.exists_isEquivalence_baseChange_of_isEquivalence`: equivalent sources.
* `ComplementaryLemmas.DerivedArtin.exists_baseChange_comp`: composites.
* `ComplementaryLemmas.DerivedArtin.exists_isEquivalence_baseChange_toSource`: the map `toSource f x`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack ComplementaryLemmas.DerivedScheme

noncomputable section

namespace ComplementaryLemmas.DerivedArtin

variable {k : Type u} [CommRing k] {X X' Y Y' Z : Prestack k}

/-- The projection of the base change of a map to its source. -/
abbrev toSource (f : Y ⟶ Z) (x : AffineOver Z.obj) : baseChange f x ⟶ Y :=
  ObjectProperty.homMk (Over.homMk ((pointFibreProduct (Hom.points f) x).ι ≫ fst _ _)
    (Category.assoc _ _ _))

/-- The affine scheme `y` over `Y`, as a prestack. -/
abbrev affine (y : AffineOver Y.obj) : Prestack k :=
  ⟨Over.mk (y.toStack ≫ Y.proj),
    have := animatedAlgebras.quasicategory k
    have := quasicategory_of_leftFibrations Y.property
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (altSlice.leftFibrations_forget _)
      Y.property⟩

/-- The map to `Y` from the affine scheme `y` over it. -/
abbrev affineMap (y : AffineOver Y.obj) : affine y ⟶ Y :=
  ObjectProperty.homMk (Over.homMk y.toStack rfl)

/-- The projection of a base change to the source is a left fibration. -/
theorem leftFibrations_toSource (f : Y ⟶ Z) (x : AffineOver Z.obj) :
    leftFibrations (Hom.points (toSource f x)) :=
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Z.property
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (isPullback_fibreProduct (Hom.points f) x.toStack).flip (altSlice.leftFibrations_forget _)

/-- An affine scheme over `X` is equivalent to the same scheme over `Y`, for any map `X ⟶ Y`. -/
theorem exists_isEquivalence_affine (f : X ⟶ Y) (w : AffineOver X.obj) :
    ∃ a : affine w ⟶ affine (Y := Y) ((Hom.points f).app _ w),
      InfinityCat.IsEquivalence (Hom.points a) ∧ a ≫ affineMap _ = affineMap w ≫ f := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨g, hg, hge⟩ := exists_isEquivalence_slices X.property Y.property (Hom.points_proj f)
    (y := w) (Edge.id _) (isInvertibleEdge_id _)
  refine ⟨ObjectProperty.homMk (Over.homMk g ?_), hge, by ext1; ext1; exact hg⟩
  have h := congrArg (· ≫ Y.proj) hg
  simp only [Category.assoc, Hom.points_proj] at h
  exact h

/-- A square of prestacks induces a map of the base changes to corresponding affine schemes.  It is
given by an equivalence of these affine schemes, and keeps the points smooth over them. -/
theorem exists_baseChange_map {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {l : Y ⟶ Y'}
    (h : a ≫ f' = f ≫ l) (y : AffineOver Y.obj) :
    ∃ (g : altSlice (SSet.const y : Δ[0] ⟶ Y.points) ⟶
        altSlice (SSet.const ((Hom.points l).app _ y) : Δ[0] ⟶ Y'.points))
      (Φ : baseChange f y ⟶ baseChange f' ((Hom.points l).app _ y)),
      InfinityCat.IsEquivalence g ∧ g ≫ altSlice.forget _ = altSlice.forget _ ≫ Hom.points l ∧
        Hom.points Φ ≫ (pointFibreProduct (Hom.points f') _).ι ≫ fst _ _ =
          ((pointFibreProduct (Hom.points f) y).ι ≫ fst _ _) ≫ Hom.points a ∧
        Hom.points Φ ≫ (pointFibreProduct (Hom.points f') _).ι ≫ snd _ _ =
          ((pointFibreProduct (Hom.points f) y).ι ≫ snd _ _) ≫ g ∧
        ∀ w, animatedAlgebras.IsSmooth
            (Y'.proj.app _ (pointFibreProduct.edge ((Hom.points Φ).app _ w))) ↔
          animatedAlgebras.IsSmooth (Y.proj.app _ (pointFibreProduct.edge w)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations Y'.property
  have hcomp := Prestack.isSmooth_δ_one (k := k)
  have hinv : ∀ {a b : (animatedAlgebras k) _⦋0⦌} (e : Edge a b), IsInvertibleEdge e →
      animatedAlgebras.IsSmooth e.edge := animatedAlgebras.isSmooth_of_isInvertibleEdge
  obtain ⟨g, hg, hge⟩ := exists_isEquivalence_slices Y.property Y'.property (Hom.points_proj l)
    (Edge.id ((Hom.points l).app _ y)) (isInvertibleEdge_id _)
  let y' : AffineOver Y'.obj := (Hom.points l).app _ y
  let sq := isPullback_fibreProduct (Hom.points f) y.toStack
  let sq' := isPullback_fibreProduct (Hom.points f') y'.toStack
  let Φ : (pointFibreProduct (Hom.points f) y : SSet.{u + 1}) ⟶
      (pointFibreProduct (Hom.points f') y' : SSet.{u + 1}) :=
    sq'.lift (((pointFibreProduct (Hom.points f) y).ι ≫ fst _ _) ≫ Hom.points a)
      (((pointFibreProduct (Hom.points f) y).ι ≫ snd _ _) ≫ g)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ Hom.points ·) h).trans ((sq.w_assoc _).trans
        ((congrArg (_ ≫ ·) hg).symm.trans (Category.assoc _ _ _).symm))))
  have h₁ : Φ ≫ (pointFibreProduct (Hom.points f') y').ι ≫ fst _ _ =
      ((pointFibreProduct (Hom.points f) y).ι ≫ fst _ _) ≫ Hom.points a := sq'.lift_fst _ _ _
  have h₂ : Φ ≫ (pointFibreProduct (Hom.points f') y').ι ≫ snd _ _ =
      ((pointFibreProduct (Hom.points f) y).ι ≫ snd _ _) ≫ g := sq'.lift_snd _ _ _
  refine ⟨g, ObjectProperty.homMk (Over.homMk Φ ?_), hge, hg, h₁, h₂, fun w => ?_⟩
  · have h := congrArg (· ≫ X'.proj) h₁
    simp only [Category.assoc, Hom.points_proj] at h
    exact h
  · have hy := HomInitial.isStronglyInitial_identity y
    have hy' := HomInitial.isStronglyInitial_identity y'
    obtain ⟨σ⟩ := hy.nonempty_edge w.1.2
    have hw : (Φ.app (op ⦋0⦌) w).1.2 = g.app _ w.1.2 := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) w
      exact h
    obtain ⟨σ'⟩ := hy'.nonempty_edge (Φ.app _ w).1.2
    have := quasicategory_of_leftFibrations
      (altSlice.leftFibrations_forget (SSet.const y' : Δ[0] ⟶ Y'.points))
    refine (slicePointEdge_mem_iff Y'.proj (S := {e | animatedAlgebras.IsSmooth e}) hcomp hinv
      σ').trans ((mem_iff_of_isStronglyInitial (y'.toStack ≫ Y'.proj)
        (S := {e | animatedAlgebras.IsSmooth e}) hcomp hinv hy' (hge.isStronglyInitial_app hy) σ'
        ((σ.map g).ofEq rfl hw.symm)).trans (Iff.trans (iff_of_eq ?_)
          (slicePointEdge_mem_iff Y.proj (S := {e | animatedAlgebras.IsSmooth e}) hcomp hinv
            σ).symm))
    have h : (g ≫ y'.toStack ≫ Y'.proj).app _ σ.edge = Y.proj.app _ (y.toStack.app _ σ.edge) := by
      rw [reassoc_of% hg, Hom.points_proj l]
      rfl
    exact congrArg animatedAlgebras.IsSmooth h

/-- **Base changes along fibre products.**  In a fibre product of prestacks, with a left fibration
as one of the maps to the common target, the base changes of the parallel maps to corresponding
affine schemes are equivalent. -/
theorem exists_isEquivalence_baseChange_of_isPullback {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'}
    {l : Y ⟶ Y'} (h : IsPullback (Hom.points a) (Hom.points f) (Hom.points f') (Hom.points l))
    (hl : leftFibrations (Hom.points l) ∨ leftFibrations (Hom.points f')) (y : AffineOver Y.obj) :
    ∃ Φ : baseChange f y ⟶ baseChange f' ((Hom.points l).app _ y),
      InfinityCat.IsEquivalence (Hom.points Φ) ∧
        ∀ w, animatedAlgebras.IsSmooth
            (Y'.proj.app _ (pointFibreProduct.edge ((Hom.points Φ).app _ w))) ↔
          animatedAlgebras.IsSmooth (Y.proj.app _ (pointFibreProduct.edge w)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X'.property
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations Y'.property
  obtain ⟨g, Φ, hge, hg, h₁, h₂, hs⟩ := exists_baseChange_map
    (by ext1; ext1; exact h.w : a ≫ f' = f ≫ l) y
  have sq := (isPullback_fibreProduct (Hom.points f) y.toStack).flip.paste_vert h.flip
  have sq' := isPullback_fibreProduct (Hom.points f')
    (AffineOver.toStack (Y := Y'.obj) ((Hom.points l).app _ y))
  have hg' := hg.trans (Category.comp_id _).symm
  have h₁' := h₁.trans (Category.comp_id _).symm
  have h₀ : 𝟙 _ ≫ Hom.points f' = Hom.points f' ≫ 𝟙 _ := by simp
  refine ⟨Φ, ?_, hs⟩
  rcases hl with hl | hl
  · exact isEquivalence_of_isPullback sq.flip sq' (MorphismProperty.comp_mem leftHornInclusions.rlp
      _ _ (altSlice.leftFibrations_forget _) hl) (altSlice.leftFibrations_forget _)
      (isEquivalence_of_isIso (𝟙 _)) (isEquivalence_of_isIso (𝟙 _)) h₀ hge hg' h₁' h₂
  · exact isEquivalence_of_isPullback sq sq'.flip hl hl (isEquivalence_of_isIso (𝟙 _)) hge hg'
      (isEquivalence_of_isIso (𝟙 _)) h₀ h₂ h₁'

/-- **Base changes of maps with equivalent sources** are equivalent. -/
theorem exists_isEquivalence_baseChange_of_isEquivalence {f : X ⟶ Y} {f' : X' ⟶ Y} {a : X ⟶ X'}
    (ha : InfinityCat.IsEquivalence (Hom.points a)) (h : a ≫ f' = f) (y : AffineOver Y.obj) :
    ∃ Φ : baseChange f y ⟶ baseChange f' y, InfinityCat.IsEquivalence (Hom.points Φ) ∧
      ∀ w, animatedAlgebras.IsSmooth
          (Y.proj.app _ (pointFibreProduct.edge ((Hom.points Φ).app _ w))) ↔
        animatedAlgebras.IsSmooth (Y.proj.app _ (pointFibreProduct.edge w)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have h := h.trans (Category.comp_id f).symm
  obtain ⟨g, Φ, hge, hg, h₁, h₂, hs⟩ := exists_baseChange_map (l := 𝟙 Y) h y
  exact ⟨Φ, isEquivalence_of_isPullback (isPullback_fibreProduct (Hom.points f) y.toStack)
    (isPullback_fibreProduct (Hom.points f') y.toStack) (altSlice.leftFibrations_forget _)
    (altSlice.leftFibrations_forget _) (isEquivalence_of_isIso (𝟙 _)) ha
    (congrArg Hom.points h) hge hg h₁ h₂, hs⟩

/-- **Base changes of composites.**  The base change of `f ≫ g` maps to that of `g`.  This map is a
base change of `f`, and the maps of algebras stay the same. -/
theorem exists_baseChange_comp (f : X ⟶ Y) (g : Y ⟶ Z) (z : AffineOver Z.obj) :
    ∃ φ : baseChange (f ≫ g) z ⟶ baseChange g z,
      IsPullback (Hom.points (toSource (f ≫ g) z)) (Hom.points φ) (Hom.points f)
        (Hom.points (toSource g z)) ∧
      ∀ w, pointFibreProduct.edge ((Hom.points φ).app _ w) = pointFibreProduct.edge w := by
  let sq := (isPullback_fibreProduct (Hom.points g) z.toStack).flip
  let sq' := (isPullback_fibreProduct (Hom.points f ≫ Hom.points g) z.toStack).flip
  have h₁ := sq.lift_snd _ _ (sq'.w.trans (Category.assoc _ _ _).symm)
  have h₂ := sq.lift_fst _ _ (sq'.w.trans (Category.assoc _ _ _).symm)
  refine ⟨ObjectProperty.homMk (Over.homMk _ ?_), (IsPullback.of_right' sq' sq).flip, fun w => ?_⟩
  · have h := congrArg (· ≫ Y.proj) h₁
    simp only [Category.assoc, Hom.points_proj] at h
    exact h
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) w
    exact congrArg (fun s => (slicePointEdge s).edge) h

/-- The base changes of the projection `Y ×_Z x ⟶ Y` are the fibre products over `Z` of the affine
scheme `x` with affine schemes over `Y`. -/
theorem exists_isEquivalence_baseChange_toSource (f : Y ⟶ Z) (x : AffineOver Z.obj)
    (y : AffineOver Y.obj) :
    ∃ Φ : baseChange (toSource f x) y ⟶ baseChange (affineMap x) ((Hom.points f).app _ y),
      InfinityCat.IsEquivalence (Hom.points Φ) ∧
        ∀ w, animatedAlgebras.IsSmooth
            (Z.proj.app _ (pointFibreProduct.edge ((Hom.points Φ).app _ w))) ↔
          animatedAlgebras.IsSmooth (Y.proj.app _ (pointFibreProduct.edge w)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Z.property
  let sq := isPullback_fibreProduct (Hom.points f) x.toStack
  let a : baseChange f x ⟶ affine x := ObjectProperty.homMk
    (Over.homMk ((pointFibreProduct (Hom.points f) x).ι ≫ snd _ _) (by
      have h := congrArg (· ≫ Z.proj) sq.w
      simp only [Category.assoc, Hom.points_proj] at h
      exact (Category.assoc _ _ _).trans h.symm))
  exact exists_isEquivalence_baseChange_of_isPullback (f := toSource f x) (f' := affineMap x)
    (a := a) (l := f) sq.flip (.inr (altSlice.leftFibrations_forget _)) y

end ComplementaryLemmas.DerivedArtin

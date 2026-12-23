import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalBaseChange
import Canon.Lemmas.InfinityCat.InitialSectionAnodyne

/-!
# The pullback of a universal map

Let `η : T ⟶ W` be a map over `B`, `φ : W ⟶ S` a map over `B` that is a left fibration, and `Q` a
left fibration over `S`.  Suppose that `S` and the relative mapping objects from `Q` into the left
fibrations with a property are local along `η`, and that over every vertex `t` of `T` the triples of
`t`, an arrow out of its image in `S` and a point of `Q` over its end have one that is initial.
These initial triples form a diagram indexed by `T`, and its map to `W ×_S Q` is universal for the
property.  For stacks this computes a fibre of a map out of a stackification from the diagram
alone: no stackification of the fibre, and no loops of `W`, enter.

## Main definitions

* `InfinityCat.mappingFibration.relativeMaps`: the relative mapping object, over the base.

## Main results

* `SSet.IsLocalAlong.isWeakEquivalence_precomp_triples`: locality passes to triples.
* `SSet.IsUniversalMapTo.exists_pullback`: the universal map to the pullback.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {B : SSet.{u}} {S : Over B}

/-- The mapping object over `S` from `Q` into the base change of `V`, as an object over the base:
a point over `b` is a point `s` of `S` over `b` and a family of points of `V` over the arrows out
of `s` with a point of `Q` at their ends. -/
abbrev relativeMaps (Q : Over S.left) (V : Over B) : Over B :=
  (Over.map S.hom).obj (mappingFibration Q ((Over.pullback S.hom).obj V))

/-- The relative mapping object into a left fibration is a left fibration. -/
theorem leftFibrations_relativeMaps [SSet.Quasicategory B] (hS : SSet.leftFibrations S.hom)
    (Q : Over S.left) {V : Over B} (hV : SSet.leftFibrations V.hom) :
    SSet.leftFibrations (relativeMaps Q V).hom := by
  have := hS.innerFibration
  have : SSet.Quasicategory S.left := SSet.quasicategory_of_innerFibration S.hom
  exact MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
    (leftFibrations_hom (S := S.left)
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback V.hom S.hom) hV)) hS

end InfinityCat.mappingFibration

namespace SSet

open InfinityCat.mappingFibration

variable {B : SSet.{u}} [Quasicategory B] {T W S : Over B} {Q : Over S.left}

/-- If `S` and the relative mapping object from `Q` into `V` are local along `η`, then `V` is
local along the triples of `η` with arrows in `S`. -/
theorem IsLocalAlong.isWeakEquivalence_precomp_triples {V : Over B} {η : T ⟶ W} (φ : W ⟶ S)
    (hS : leftFibrations S.hom) (hV : leftFibrations V.hom) (hlS : IsLocalAlong η S)
    (hlM : IsLocalAlong η (relativeMaps Q V)) :
    HigherCat.IsWeakEquivalence (mapOver.precomp
      (arrowTriplesMap η.left (rfl : η.left ≫ φ.left = _) Q.hom)
      (show _ ≫ arrowTriples.hom φ.left Q.hom ≫ S.hom =
        arrowTriples.hom (η.left ≫ φ.left) Q.hom ≫ S.hom by
          rw [← Category.assoc, arrowTriplesMap_hom]) V.hom) := by
  have := hS.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  let V' : Over S.left := (Over.pullback S.hom).obj V
  have hV' : leftFibrations V'.hom :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback V.hom S.hom) hV
  have hM : leftFibrations (mappingFibration Q V').hom := mappingFibration.leftFibrations_hom hV'
  let T' : Over S.left := Over.mk (η.left ≫ φ.left)
  let W' : Over S.left := Over.mk φ.left
  let e : T' ⟶ W' := Over.homMk η.left rfl
  have key : HigherCat.IsWeakEquivalence
      (mapOver.precomp e.left (Over.w e) (mappingFibration Q V').hom) :=
    hlS.isWeakEquivalence_precomp_lift hS (V := relativeMaps Q V)
      (leftFibrations_relativeMaps hS Q hV)
      (Over.homMk (mappingFibration Q V').hom rfl) hM hlM φ
  let j : arrowTriples T'.hom Q.hom ⟶ arrowTriples W'.hom Q.hom :=
    arrowTriplesMap e.left (Over.w e) Q.hom
  have hj : j ≫ arrowTriples.hom W'.hom Q.hom = arrowTriples.hom T'.hom Q.hom :=
    arrowTriplesMap_hom e.left (Over.w e) Q.hom
  have key' : HigherCat.IsWeakEquivalence (mapOver.precomp j hj V'.hom) := by
    refine (HigherCat.isWeakEquivalence_of_isIso (curriedMap W' Q V')).of_comp_left ?_
    rw [← curriedMap_precomp e Q V']
    exact key.comp (HigherCat.isWeakEquivalence_of_isIso _)
  let sq := IsPullback.of_hasPullback V.hom S.hom
  refine (HigherCat.isWeakEquivalence_of_isIso
    (mapOverIsoOfIsPullback sq (arrowTriples.hom W'.hom Q.hom)).hom).of_comp_left ?_
  have h := key'.comp
    (HigherCat.isWeakEquivalence_of_isIso (mapOverIsoOfIsPullback sq _).hom)
  exact (mapOverIsoOfIsPullback_precomp sq j hj) ▸ h

/-- **The pullback of a universal map.** Let `η : T ⟶ W` be such that `S` and the relative
mapping objects from `Q` into the left fibrations with the property `P` are local along it.  A
section `u` of the triples over `T`, with values initial over `T`, gives a diagram over the base
with a map to `W ×_S Q` that is universal for `P` as soon as `W ×_S Q` has it; this map keeps
the points of `Q`. -/
theorem IsUniversalMapTo.exists_pullback {P : ObjectProperty (Over B)} {η : T ⟶ W} (φ : W ⟶ S)
    (hφ : leftFibrations φ.left) (hS : leftFibrations S.hom) (hQ : leftFibrations Q.hom)
    (hlS : IsLocalAlong η S)
    (hlM : ∀ V : Over B, leftFibrations V.hom → P V → IsLocalAlong η (relativeMaps Q V))
    (u : T.left ⟶ arrowTriples (η.left ≫ φ.left) Q.hom)
    (hu : u ≫ triplePoint (η.left ≫ φ.left) Q.hom = 𝟙 _)
    (hinit : ∀ a, IsInitialOver (triplePoint (η.left ≫ φ.left) Q.hom) (u.app _ a))
    (hP : P (Over.mk (pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom))) :
    ∃ e : Over.mk (u ≫ arrowTriples.hom (η.left ≫ φ.left) Q.hom ≫ S.hom) ⟶
        Over.mk (pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom),
      IsUniversalMapTo P e ∧
        e.left ≫ pullback.snd φ.left Q.hom = u ≫ tripleEnd (η.left ≫ φ.left) Q.hom := by
  have hWQ : leftFibrations (pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback φ.left Q.hom) hφ)
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hQ hS)
  obtain ⟨r, H, hre, her, h₀, h₁, hHe⟩ := exists_deformation_over_ends φ.left Q.hom hφ
  have hr : r ≫ pullback.snd φ.left Q.hom ≫ Q.hom = arrowTriples.hom φ.left Q.hom := by
    rw [reassoc_of% hre]
  let j := arrowTriplesMap η.left (rfl : η.left ≫ φ.left = _) Q.hom
  have hj : j ≫ arrowTriples.hom φ.left Q.hom ≫ S.hom =
      arrowTriples.hom (η.left ≫ φ.left) Q.hom ≫ S.hom := by
    rw [← Category.assoc, arrowTriplesMap_hom]
  have hr' : r ≫ pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom =
      arrowTriples.hom φ.left Q.hom ≫ S.hom := by
    rw [← Category.assoc (pullback.snd φ.left Q.hom), ← Category.assoc r, hr]
  let e : Over.mk (u ≫ arrowTriples.hom (η.left ≫ φ.left) Q.hom ≫ S.hom) ⟶
      Over.mk (pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom) :=
    Over.homMk (u ≫ j ≫ r) (by
      change (u ≫ j ≫ r) ≫ pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom = _
      rw [Category.assoc, Category.assoc, hr', hj]
      rfl)
  refine ⟨e, ⟨hWQ, hP, fun V hV hPV ↦ ?_⟩, ?_⟩
  · have hWE : HigherCat.IsWeakEquivalence (mapOver.precomp e.left (Over.w e) V.hom) := by
      have hc : constTriple φ.left Q.hom ≫ arrowTriples.hom φ.left Q.hom ≫ S.hom =
          pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom := by
        rw [← Category.assoc, constTriple_hom, Category.assoc]
      have hH' : H ≫ arrowTriples.hom φ.left Q.hom ≫ S.hom =
          fst _ _ ≫ arrowTriples.hom φ.left Q.hom ≫ S.hom := by
        rw [← Category.assoc, arrowTriples.hom, reassoc_of% hHe]
        simp only [Category.assoc]
      have wc := isWeakEquivalence_precomp_of_deformation V.hom _ hc r hr' her H h₀ h₁ hH'
      have wr : HigherCat.IsWeakEquivalence (mapOver.precomp r hr' V.hom) := by
        refine HigherCat.IsWeakEquivalence.of_comp_right wc ?_
        rw [precomp_comp, precomp_id V.hom _ _ her]
        exact HigherCat.isWeakEquivalence_id _
      have wj := (hlS.isWeakEquivalence_precomp_triples φ hS hV (hlM V hV hPV))
      have wu : HigherCat.IsWeakEquivalence (mapOver.precomp u
          (rfl : u ≫ arrowTriples.hom (η.left ≫ φ.left) Q.hom ≫ S.hom = _) V.hom) :=
        CobordismLow.isWeakEquivalence_of_rlp fun i _ ↦
          LeftLocalization.restricts_of_leftAnodyne
            (Over.homMk u rfl :
              Over.mk (u ≫ arrowTriples.hom (η.left ≫ φ.left) Q.hom ≫ S.hom) ⟶
                Over.mk (arrowTriples.hom (η.left ≫ φ.left) Q.hom ≫ S.hom))
            (IsInitialOver.leftAnodyne_section hu hinit) hV i
            (MorphismProperty.monomorphisms.infer_property i)
      have h := (wr.comp wj).comp wu
      rw [precomp_comp, precomp_comp] at h
      exact h
    have : (mapOver (Over.mk (pullback.snd φ.left Q.hom ≫ Q.hom ≫ S.hom)).hom
        V.hom).KanComplex := hV.kanComplex_mapOver _
    have : (mapOver (Over.mk (u ≫ arrowTriples.hom (η.left ≫ φ.left) Q.hom ≫ S.hom)).hom
        V.hom).KanComplex := hV.kanComplex_mapOver _
    rw [isLocalAlong_iff_isEquivalence_precomp]
    exact (isEquivalence_iff_isWeakEquivalence _).2 hWE
  · change (u ≫ j ≫ r) ≫ pullback.snd φ.left Q.hom = _
    have hr₂ : r ≫ pullback.snd φ.left Q.hom = tripleEnd φ.left Q.hom := hre
    rw [Category.assoc, Category.assoc, hr₂, arrowTriplesMap_end]

end SSet

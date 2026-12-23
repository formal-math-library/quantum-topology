import Canon.Lemmas.DerivedGeometry.MappingPrestack.RelativeDescent
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalBaseChange
import Canon.Lemmas.InfinityCat.LocalAlongLifts
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# Mapping objects over a sheaf into a sheaf are sheaves

Let `Cov` be a class of sieves on the objects of a quasicategory `C` that is stable under base
change and along which a left fibration `V` descends.  Let `g` be a cone in `C` whose lifts to a
left fibration `W` are detected by such sieves: descent along all the sieves at the points of `W`
gives descent along the lifts.  If `W` descends along `g` then so do, for every left fibration `Q`
over `W`, the maps over `W` from `Q` to `V`.  This is the relative form of the fact that maps into
a sheaf form a sheaf, and makes sheafification commute with fibre products over a sheaf.

## Main results

* `InfinityCat.LeftLocalization.sliceMap_comp`: slices are functorial.
* `InfinityCat.LeftLocalization.restricts_map_mappingFibration`: the locality.
* `SSet.IsUniversalMapTo.isLocalAlong_baseChange`: base change of universal maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.LeftLocalization

variable {C X Y : SSet.{u}}

/-- The maps on arrows out of a point are functorial. -/
theorem sliceMap_comp (F : X ⟶ Y) (G : Y ⟶ C) (x : X _⦋0⦌) :
    sliceMap (F ≫ G) x = sliceMap F x ≫ sliceMap G (F.app _ x) := by
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp [sliceMap, pullback.lift_snd, pullback.lift_snd_assoc, Functor.map_comp]
    erw [pullback.lift_snd]

variable {W V : Over C} {K K' : Over C}

/-- The preimage of a simplicial subset whose inclusion is a left fibration is one as well. -/
theorem leftFibrations_preimage_ι (F : X ⟶ Y) (R : Y.Subcomplex)
    (hR : SSet.leftFibrations R.ι) : SSet.leftFibrations (R.preimage F).ι :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (isPullback_fromPreimage F R).flip hR

/-- **Relative descent along a sieve stable under base change.** Let `R` be the preimage in the
arrows out of `w` of a sieve of a class stable under base change along whose members `V` descends.
Then maps over `W` from any left fibration `Q` to `V` descend along `R`. -/
theorem restricts_mappingFibration_sieve [SSet.Quasicategory C] (hW : SSet.leftFibrations W.hom)
    (hV : SSet.leftFibrations V.hom) {Q : Over W.left} (hQ : SSet.leftFibrations Q.hom)
    (Cov : ∀ a : C _⦋0⦌, (slice a).Subcomplex → Prop)
    (hbase : ∀ (a : C _⦋0⦌) (R : (slice a).Subcomplex), Cov a R → ∀ v : (slice a) _⦋0⦌,
      ∃ R₀ : (slice ((sliceEnd a).app _ v)).Subcomplex,
        Cov _ R₀ ∧ R₀.preimage (sliceMap (sliceEnd a) v) = R.preimage (sliceEnd v))
    (hdesc : ∀ (a : C _⦋0⦌) (R : (slice a).Subcomplex), Cov a R →
      SSet.leftFibrations R.ι ∧ Restricts (subι (sliceEnd a) R) V)
    (w : W.left _⦋0⦌) (R : (slice (W.hom.app _ w)).Subcomplex) (hR : Cov _ R) :
    Restricts (subι (sliceEnd w) (R.preimage (sliceMap W.hom w)))
      (mappingFibration Q ((Over.pullback W.hom).obj V)) := by
  have := hW.innerFibration
  have : SSet.Quasicategory W.left := SSet.quasicategory_of_innerFibration W.hom
  have hT : SSet.leftFibrations (sliceEnd w) := leftFibrations_sliceEnd w
  let T : Over W.left := Over.mk (sliceEnd w)
  let R' : T.left.Subcomplex := R.preimage (sliceMap W.hom w)
  have hR' : SSet.leftFibrations (R'.ι ≫ T.hom) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (leftFibrations_preimage_ι _ R (hdesc _ R hR).1) hT
  refine restricts_mappingFibration_over hW hV (T := T) hT hQ R' hR' fun e => ?_
  let G : pullback T.hom Q.hom ⟶ slice (W.hom.app _ w) :=
    pullback.fst T.hom Q.hom ≫ sliceMap W.hom w
  obtain ⟨R₀, hR₀, heq⟩ := hbase _ R hR (G.app _ e)
  have key : ∀ p : pullback T.hom Q.hom ⟶ C, p = G ≫ sliceEnd (W.hom.app _ w) →
      ∃ R₁ : (slice (p.app _ e)).Subcomplex,
        R₁.preimage (sliceMap p e) =
            (R'.preimage (pullback.fst T.hom Q.hom)).preimage (sliceEnd e) ∧
          Restricts (subι (sliceEnd _) R₁) V := by
    rintro _ rfl
    refine ⟨R₀, ?_, (hdesc _ R₀ hR₀).2⟩
    rw [sliceMap_comp]
    change (R₀.preimage (sliceMap (sliceEnd (W.hom.app _ w)) (G.app _ e))).preimage
      (sliceMap G e) = _
    rw [heq]
    change R.preimage (sliceMap G e ≫ sliceEnd (G.app _ e)) =
      R.preimage (sliceEnd e ≫ pullback.fst T.hom Q.hom ≫ sliceMap W.hom w)
    rw [sliceMap_sliceEnd]
  refine key _ ?_
  rw [Category.assoc, ← pullback.condition_assoc, Category.assoc, sliceMap_sliceEnd]
  rfl

/-- **Mapping objects over a sheaf into a sheaf are sheaves.** If `W` is local along `g` and each
lift of `g` to `W` is detected by the sieves of a class stable under base change along whose
members `V` descends, the maps over `W` from a left fibration `Q` to `V` are local along `g`. -/
theorem restricts_map_mappingFibration [SSet.Quasicategory C] (hW : SSet.leftFibrations W.hom)
    (hV : SSet.leftFibrations V.hom) {Q : Over W.left} (hQ : SSet.leftFibrations Q.hom)
    (g : K ⟶ K') [Mono g.left] (hgW : Restricts g W)
    (Cov : ∀ a : C _⦋0⦌, (slice a).Subcomplex → Prop)
    (hbase : ∀ (a : C _⦋0⦌) (R : (slice a).Subcomplex), Cov a R → ∀ v : (slice a) _⦋0⦌,
      ∃ R₀ : (slice ((sliceEnd a).app _ v)).Subcomplex,
        Cov _ R₀ ∧ R₀.preimage (sliceMap (sliceEnd a) v) = R.preimage (sliceEnd v))
    (hdesc : ∀ (a : C _⦋0⦌) (R : (slice a).Subcomplex), Cov a R →
      SSet.leftFibrations R.ι ∧ Restricts (subι (sliceEnd a) R) V)
    (hdetect : ∀ (b : K' ⟶ W) (M : Over W.left), SSet.leftFibrations M.hom →
      (∀ (w : W.left _⦋0⦌) (R : (slice (W.hom.app _ w)).Subcomplex), Cov _ R →
        Restricts (subι (sliceEnd w) (R.preimage (sliceMap W.hom w))) M) →
      Restricts (Over.homMk g.left rfl : Over.mk (g.left ≫ b.left) ⟶ Over.mk b.left) M) :
    Restricts g ((Over.map W.hom).obj (mappingFibration Q ((Over.pullback W.hom).obj V))) := by
  have := hW.innerFibration
  have : SSet.Quasicategory W.left := SSet.quasicategory_of_innerFibration W.hom
  let V' : Over W.left := (Over.pullback W.hom).obj V
  have hV' : SSet.leftFibrations V'.hom :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback V.hom W.hom) hV
  have hM : SSet.leftFibrations (mappingFibration Q V').hom :=
    mappingFibration.leftFibrations_hom hV'
  refine Restricts.of_lifts (V := (Over.map W.hom).obj (mappingFibration Q V'))
    (Over.homMk (mappingFibration Q V').hom rfl) hM hgW fun b => ?_
  exact hdetect b _ hM fun w R hR => restricts_mappingFibration_sieve hW hV hQ Cov hbase hdesc w R hR

end InfinityCat.LeftLocalization

namespace SSet

open InfinityCat

variable {C : SSet.{u}} [Quasicategory C] {P : ObjectProperty (Over C)} {T W Q V : Over C}

/-- **Base change of universal maps.** A universal map to left fibrations with the property `P`
which is a left fibration pulls back along any map to its target to a map along which
`V` is local, when maps over the target into `V` keep the property. -/
theorem IsUniversalMapTo.isLocalAlong_baseChange {η : T ⟶ W} (hη : IsUniversalMapTo P η)
    (hηl : leftFibrations η.left) (hV : leftFibrations V.hom) (q : Q ⟶ W)
    (hP : P ((Over.map W.hom).obj
      (mappingFibration (Over.mk q.left) ((Over.pullback W.hom).obj V)))) :
    IsLocalAlong (Over.homMk (pullback.snd η.left q.left) rfl :
      Over.mk (pullback.snd η.left q.left ≫ Q.hom) ⟶ Q) V := by
  have hW := hη.1
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  have hV' : leftFibrations ((Over.pullback W.hom).obj V).hom :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback V.hom W.hom) hV
  have hM := mappingFibration.leftFibrations_hom (N := Over.mk q.left) hV'
  have h := IsLocalAlong.isWeakEquivalence_precomp_baseChange hηl hW hV q
    (hη.2.2 W hW hη.2.1) (hη.2.2 _ (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hM hW) hP)
  have : KanComplex (mapOver (Over.mk (pullback.snd η.left q.left ≫ Q.hom)).hom V.hom) :=
    hV.kanComplex_mapOver _
  have := hV.kanComplex_mapOver Q.hom
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence]
  exact h

end SSet

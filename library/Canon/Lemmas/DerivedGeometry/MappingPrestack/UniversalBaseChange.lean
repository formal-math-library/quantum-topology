import Canon.Lemmas.DerivedGeometry.MappingPrestack.CurryingNatural
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UncurryEquivalence
import Canon.Lemmas.InfinityCat.LocalAlongLifts

/-!
# Base change of universal maps

Let `η : T ⟶ W` and `q : Q ⟶ W` be left fibrations of left fibrations over `C`, and `V` a left
fibration over `C`.  If `W` and the left fibration over `C` of maps over `W` from `Q` to `V` are
local along `η`, restriction along the projection `T ×_W Q ⟶ Q` is a weak equivalence on maps
into `V`.  So when mapping objects over a stack into stacks are stacks, stackification commutes
with fibre products over a stack.

## Main results

* `InfinityCat.mappingFibration.curriedMap_precomp`: currying is natural in the source.
* `InfinityCat.mappingFibration.isWeakEquivalence_precomp_pairsMap`.
* `SSet.IsLocalAlong.isWeakEquivalence_precomp_baseChange`: base change of universal maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}}

/-- The triples of a cylinder are natural in the simplicial set. -/
theorem cylinderTriple_naturality {B T T' Z : SSet.{u}} (e : T' ⟶ T) {q' : T' ⟶ B} {q : T ⟶ B}
    (he : e ≫ q = q') (z : Z ⟶ B) (A : SSet.{u}) :
    cylinderTriple q' z A ≫
        arrowTriplesMap (e ▷ A) ((whiskerRight_fst_assoc _ _ _).trans
          (congrArg (fst T' A ≫ ·) he)) z =
      (arrowTriplesMap e he z ▷ A) ≫ cylinderTriple q z A := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, arrowTriplesMap, triplesLift_point,
      ← Category.assoc _ (triplePoint _ _), cylinderTriple_point, Category.assoc,
      cylinderTriple_point]
    apply CartesianMonoidalCategory.hom_ext
    · simp [arrowTriplesMap, triplesLift_point]
    · simp
  · rw [Category.assoc, arrowTriplesMap, triplesLift_arrow, cylinderTriple_arrow, Category.assoc,
      cylinderTriple_arrow, whiskerRight_fst_assoc]
    simp [arrowTriplesMap, triplesLift_arrow]
  · rw [Category.assoc, arrowTriplesMap, triplesLift_end, cylinderTriple_end, Category.assoc,
      cylinderTriple_end, whiskerRight_fst_assoc]
    simp [arrowTriplesMap, triplesLift_end]

/-- Maps out of the cylinder of triples are natural in the simplicial set. -/
theorem cylinderAdjunct_natural {T T' N W : Over S} (e : T' ⟶ T) {A : SSet.{u}}
    (f : cylinderOver T A ⟶ mappingFibration N W) (f' : cylinderOver T' A ⟶ mappingFibration N W)
    (hf : f'.left = (e.left ▷ A) ≫ f.left) :
    cylinderAdjunct f' =
      (arrowTriplesMap e.left (Over.w e) N.hom ▷ A) ≫ cylinderAdjunct f := by
  let k : cylinderOver T' A ⟶ cylinderOver T A :=
    Over.homMk (e.left ▷ A) ((whiskerRight_fst_assoc _ _ _).trans
      (congrArg (fst T'.left A ≫ ·) (Over.w e)))
  obtain rfl : f' = k ≫ f := Over.OverMorphism.ext hf
  have hk : adjunctMap (k ≫ f) = arrowTriplesMap (e.left ▷ A) (Over.w k) N.hom ≫ adjunctMap f :=
    (congrArg CommaMorphism.left (adjunct_comp k f)).trans
      (congrArg (· ≫ adjunctMap f) (arrowsOut_map_left_eq N k))
  rw [cylinderAdjunct, cylinderAdjunct, hk, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ adjunctMap f) (cylinderTriple_naturality e.left (Over.w e) N.hom A)

/-- **Currying is natural in the source.** -/
theorem curriedMap_precomp {T T' : Over S} (e : T' ⟶ T) (N W : Over S) :
    mapOver.precomp e.left (Over.w e) (mappingFibration N W).hom ≫ curriedMap T' N W =
      curriedMap T N W ≫ mapOver.precomp (arrowTriplesMap e.left (Over.w e) N.hom)
        (arrowTriplesMap_hom e.left (Over.w e) N.hom) W.hom :=
  SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext
    (cylinderAdjunct_natural e (cylinderHom h)
      (cylinderHom ((mapOver.precomp e.left (Over.w e) (mappingFibration N W).hom).app n h)) rfl)

/-- For a map of left fibrations `e`, restriction along `e` is a weak equivalence on maps into the
mapping object of `Q` and `V` only if restriction along its product with `Q` is one on maps into
`V`. -/
theorem isWeakEquivalence_precomp_pairsMap {T T' Q V : Over S} (e : T' ⟶ T)
    (hT : SSet.leftFibrations T.hom) (hT' : SSet.leftFibrations T'.hom)
    (h : HigherCat.IsWeakEquivalence
      (mapOver.precomp e.left (Over.w e) (mappingFibration Q V).hom)) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (pairsMap e.left (Over.w e) Q.hom)
      (pairsMap_hom e.left (Over.w e) Q.hom) V.hom) := by
  refine (isWeakEquivalence_precomp_arrowTriplesMap_iff e.left (Over.w e) hT hT' Q.hom V.hom).1 ?_
  refine (HigherCat.isWeakEquivalence_of_isIso (curriedMap T Q V)).of_comp_left ?_
  rw [← curriedMap_precomp e Q V]
  exact h.comp (HigherCat.isWeakEquivalence_of_isIso _)

end InfinityCat.mappingFibration

namespace SSet

open InfinityCat

variable {C : SSet.{u}} [Quasicategory C] {T W Q V : Over C}

/-- **Base change of universal maps.** If the target `W` of a left fibration `η` and the maps over
`W` from `Q` to `V` are local along `η`, then `V` is local along the base change of `η` to `Q`. -/
theorem IsLocalAlong.isWeakEquivalence_precomp_baseChange {η : T ⟶ W}
    (hη : leftFibrations η.left) (hW : leftFibrations W.hom) (hV : leftFibrations V.hom)
    (q : Q ⟶ W) (hlW : IsLocalAlong η W)
    (hlM : IsLocalAlong η ((Over.map W.hom).obj
      (mappingFibration (Over.mk q.left) ((Over.pullback W.hom).obj V)))) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (pullback.snd η.left q.left)
      (rfl : pullback.snd η.left q.left ≫ Q.hom = _) V.hom) := by
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  let Q' : Over W.left := Over.mk q.left
  let V' : Over W.left := (Over.pullback W.hom).obj V
  have hV' : leftFibrations V'.hom :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback V.hom W.hom) hV
  have hM : leftFibrations (mappingFibration Q' V').hom := mappingFibration.leftFibrations_hom hV'
  let T₀ : Over W.left := Over.mk η.left
  let T₁ : Over W.left := Over.mk (𝟙 W.left)
  let e : T₀ ⟶ T₁ := Over.homMk η.left (Category.comp_id _)
  have hT₁ : leftFibrations T₁.hom := fun _ _ i _ ↦ inferInstanceAs (HasLiftingProperty i (𝟙 W.left))
  have key : ∀ (s : T.left ⟶ W.left) (hs : η.left ≫ (𝟙 W : W ⟶ W).left = s),
      HigherCat.IsWeakEquivalence
        (mapOver.precomp η.left hs (mappingFibration Q' V').hom) := by
    intro s hs
    subst hs
    exact hlW.isWeakEquivalence_precomp_lift hW
      (V := (Over.map W.hom).obj (mappingFibration Q' V'))
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hM hW)
      (Over.homMk (mappingFibration Q' V').hom rfl) hM hlM (𝟙 W)
  have key' := mappingFibration.isWeakEquivalence_precomp_pairsMap e hT₁ hη
    (key η.left (Category.comp_id _))
  let j : pullback η.left q.left ⟶ pullback (𝟙 W.left) q.left :=
    pairsMap e.left (Over.w e) Q'.hom
  let σ : Q.left ⟶ pullback (𝟙 W.left) q.left :=
    pullback.lift q.left (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
  let π : pullback (𝟙 W.left) q.left ⟶ Q.left := pullback.snd _ _
  have hj : j ≫ π = pullback.snd η.left q.left := pullback.lift_snd _ _ _
  have e₃ : π ≫ σ = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [π, σ, Category.assoc, pullback.lift_fst, ← pullback.condition, Category.comp_id,
        Category.id_comp]
    · simp only [π, σ, Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  have e₄ : σ ≫ π = 𝟙 _ := pullback.lift_snd _ _ _
  have hπ : π ≫ Q.hom = (π ≫ q.left) ≫ W.hom := by rw [Category.assoc, Over.w q]
  have hσ : σ ≫ (π ≫ q.left) ≫ W.hom = Q.hom := by rw [← hπ, reassoc_of% e₄]
  have : IsIso (mapOver.precomp π hπ V.hom) := ⟨mapOver.precomp σ hσ V.hom,
    by rw [precomp_comp]; exact precomp_id V.hom _ _ e₄,
    by rw [precomp_comp]; exact precomp_id V.hom _ _ e₃⟩
  have hj₀ : j ≫ π ≫ q.left = pullback.snd η.left q.left ≫ q.left :=
    pairsMap_hom e.left (Over.w e) Q'.hom
  have hj₁ : j ≫ (π ≫ q.left) ≫ W.hom = (pullback.snd η.left q.left ≫ q.left) ≫ W.hom := by
    rw [← Category.assoc, hj₀]
  let sq := IsPullback.of_hasPullback V.hom W.hom
  have hpairs : HigherCat.IsWeakEquivalence (mapOver.precomp j hj₁ V.hom) := by
    refine (HigherCat.isWeakEquivalence_of_isIso
      (mapOverIsoOfIsPullback sq (π ≫ q.left)).hom).of_comp_left ?_
    rw [← mapOverIsoOfIsPullback_precomp sq j hj₀]
    exact key'.comp (HigherCat.isWeakEquivalence_of_isIso _)
  have h := (HigherCat.isWeakEquivalence_of_isIso (mapOver.precomp π hπ V.hom)).comp hpairs
  rw [precomp_comp] at h
  have congr' : ∀ {A : SSet.{u}} (a b : A ⟶ Q.left) {s s' : A ⟶ C} (ha : a ≫ Q.hom = s)
      (hb : b ≫ Q.hom = s'), a = b → HigherCat.IsWeakEquivalence (mapOver.precomp a ha V.hom) →
      HigherCat.IsWeakEquivalence (mapOver.precomp b hb V.hom) := by
    intro A a b s s' ha hb hab
    subst hab ha hb
    exact id
  exact congr' _ _ _ rfl hj h

end SSet

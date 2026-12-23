import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.Lemmas.DerivedGeometry.IntegralTransform.FibreProductSquares
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.QCStable
import Canon.Lemmas.InfinityCat.Operators.Proofs.PerfectFromProjections
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.InfinityCat.Operators.Retract
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence
import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.CompactSheaves

/-!
# Fibre products of perfect stacks over any commutative ring

Assume that tensor products of quasi-coherent sheaves preserve small colimits in each variable.
The fibre product of two maps of perfect stacks has the sheaves of the fibre product of the path
replacement of one map with the other, so it is perfect once, on the latter, pushforward to the
path replacement preserves small colimits and tensor products of pullbacks of dualisable
generators detect zero objects (Ben-Zvi, Francis and Nadler, Proposition 3.24).

## Main results

* `DerivedGeometry.Prestack.qc_perfect_of_projections`: perfection from two projections.
* `DerivedGeometry.Prestack.isPerfectQC_fibreProduct_of_detection`: the reduction.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open scoped Cardinal

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

section Fibrewise

variable [InnerFibration (simplicialModuleFamilyProj k)]
  [SSet.Quasicategory (simplicialModuleFamily k)] {U V X : Prestack k}

/-- Pullback along a fibrewise weak equivalence is an equivalence on sheaves. -/
theorem isEquivalence_underlyingMap_qcPullback (e : U ⟶ V)
    (he : ∀ A : (animatedAlgebras k) _⦋0⦌, HigherCat.IsWeakEquivalence
      (Limits.pullback.map U.proj (SSet.const (X := Δ[0]) A) V.proj (SSet.const A) (Hom.points e)
        (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Hom.points_proj e).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))) :
    InfinityCat.IsEquivalence (InfinityCat.underlyingMap (qcPullback e) (qcPullback_proj e)) := by
  have : InnerFibration (qcProj U) := InfinityCat.innerFibration_familiesProj inferInstance
  have : InnerFibration (qcProj V) := InfinityCat.innerFibration_familiesProj inferInstance
  exact (isEquivalence_qcPullback_of_fibrewise e he).2.isEquivalence_underlyingMap

/-- A prestack and the path replacement of a map out of it have the same sheaves, by the
projection to the source. -/
theorem isEquivalence_underlyingMap_qcPullback_snd (g : U ⟶ V) :
    InfinityCat.IsEquivalence (InfinityCat.underlyingMap (qcPullback (fibreProduct.snd (𝟙 V) g))
      (qcPullback_proj _)) := by
  refine isEquivalence_underlyingMap_qcPullback _ fun A => ?_
  refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
    (f' := Limits.pullback.fst (pathReplacement g).proj (SSet.const A))
    (f := Limits.pullback.fst U.proj (SSet.const A)) ?_
    (pathFibreProduct.trivialFibrations_snd_id g.hom V.property))
  refine IsPullback.of_bot ?_ (Limits.pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback U.proj (SSet.const A))
  rw [Limits.pullback.lift_snd, Category.comp_id]
  exact (congrArg (fun p => IsPullback _ _ p _) (Over.w _).symm).mp
    (IsPullback.of_hasPullback (pathReplacement g).proj (SSet.const A))

end Fibrewise

variable (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  (hT : ∀ (V : Prestack k) (T), (qcMonoidal hq V).IsTensorProduct T →
    PreservesColimitsInEachVariable.{u} T)

include hT in
/-- **Perfection passes along equivalences of sheaves.** -/
theorem qc_perfect_of_isEquivalence {W A : Prestack k} (e : W ⟶ A)
    (hA : InfinityCat.IsCompactlyGenerated.{u} (QC A : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ InfinityCat.IsDualisable (qcProj A) x)
    (he : InfinityCat.IsEquivalence (InfinityCat.underlyingMap (qcPullback e) (qcPullback_proj e))) :
    InfinityCat.IsCompactlyGenerated.{u} (QC W : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ InfinityCat.IsDualisable (qcProj W) x := by
  obtain ⟨hA₀, hW₀, G, hFG, hGF⟩ := id he
  have hG : InfinityCat.IsEquivalence G :=
    ⟨hW₀, hA₀, InfinityCat.underlyingMap (qcPullback e) (qcPullback_proj e), hGF.symm, hFG.symm⟩
  have hs := isSymMonFunctor_qcPullback hq e
  refine ⟨⟨hW₀, (hG.isPresentableRelativeTo_iff ℵ₀).2 hA.1.2⟩, fun x => ⟨fun hx => ?_,
    fun hx => isCardinalCompact_of_isDualisable_of_preservesColimits (C := qcMonoidal hq W)
      (hT W) (fun z hz => ?_) hx⟩⟩
  · obtain ⟨i⟩ := hGF.nonempty_iso_hoFunctor
    refine Operators.isDualisable_of_iso (C := qcMonoidal hq W) ?_
      (Operators.isDualisable_map (C := qcMonoidal hq A) (D := qcMonoidal hq W) hs
        ((hA.2 _).1 ((hG.isCardinalCompact_iff ℵ₀ x).2 hx)))
    exact (i.app (Truncated.HomotopyCategory.mk x)).symm
  · obtain ⟨zA, hzA⟩ := exists_unitObject (qcMonoidal hq A)
    obtain ⟨i⟩ := nonempty_iso_app_of_isUnitObject (C := qcMonoidal hq A)
      (D := qcMonoidal hq W) hs hzA hz
    exact isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩
      ((he.isCardinalCompact_iff ℵ₀ zA).2 ((hA.2 _).2 (Operators.isDualisable_of_isUnitObject hzA)))

include hT in
/-- When the sheaves on a prestack are compactly generated by the dualisable ones, a small family
of dualisable sheaves detects zero objects. -/
theorem qc_exists_dualisable_detecting {A : Prestack k}
    (hA : InfinityCat.IsCompactlyGenerated.{u} (QC A : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ InfinityCat.IsDualisable (qcProj A) x) :
    ∃ (ι : Type u) (G : ι → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq A))),
      (∀ i, ∃ d, Nonempty (ExactPairing (G i) d)) ∧
        ∀ Z, (∀ i, Subsingleton (G i ⟶ Z)) → Limits.IsZero Z := by
  have : Quasicategory (QC A : SSet.{u + 1}) := hA.1.1
  obtain ⟨S, _, hS, hSdet⟩ := hA.1.exists_detectsInvertible
  obtain ⟨hst, hcol, -⟩ := qc_stable_cocomplete hq A
  exact Operators.exists_dualisable_detecting (C := qcMonoidal hq A) hst hcol (hT A) S
    (fun s hs => (hA.2 s).1 (hS s hs)) hSdet

include hT in
/-- **Perfection from two projections, over any commutative ring.** -/
theorem qc_perfect_of_projections {W A B : Prestack k} (p : W ⟶ A) (q : W ⟶ B)
    (hA : InfinityCat.IsCompactlyGenerated.{u} (QC A : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ InfinityCat.IsDualisable (qcProj A) x)
    (hB : InfinityCat.IsCompactlyGenerated.{u} (QC B : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ InfinityCat.IsDualisable (qcProj B) x)
    {G : underlyingQCat (qcMonoidal hq W) ⟶ underlyingQCat (qcMonoidal hq A)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq p)) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom)
    (hdet : ∀ {ι κ : Type u}
      (m : ι → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq A)))
      (n : κ → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq B))),
      (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) → (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
      (∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z) →
      (∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z) →
      ∀ Z, (∀ i j, Subsingleton
        ((homotopyColours (C := qcMonoidal hq A) (D := qcMonoidal hq W) (F := qcPullback p)
            (isSymMonFunctor_qcPullback hq p)).obj (m i) ⊗
          (homotopyColours (C := qcMonoidal hq B) (D := qcMonoidal hq W) (F := qcPullback q)
            (isSymMonFunctor_qcPullback hq q)).obj (n j) ⟶ Z)) →
          Limits.IsZero Z) :
    InfinityCat.IsCompactlyGenerated.{u} (QC W : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ InfinityCat.IsDualisable (qcProj W) x := by
  obtain ⟨ι, m, hm, hmdet⟩ := qc_exists_dualisable_detecting hq hT hA
  obtain ⟨κ, n, hn, hndet⟩ := qc_exists_dualisable_detecting hq hT hB
  obtain ⟨hst, hcol, -⟩ := qc_stable_cocomplete hq W
  exact compactlyGenerated_of_projections (A := qcMonoidal hq A) (B := qcMonoidal hq B)
    (W := qcMonoidal hq W) (isSymMonFunctor_qcPullback hq p) (isSymMonFunctor_qcPullback hq q)
    hst hcol (hT W) adj hG hA.1
    (fun _ hz => (hA.2 _).2 (Operators.isDualisable_of_isUnitObject hz)) m n hm hn
    (hdet m n hm hn hmdet hndet)

include hT in
/-- **A fibre product of perfect stacks is perfect** once pushforward to the path replacement
preserves colimits and exterior products detect zero objects. -/
theorem isPerfectQC_fibreProduct_of_detection {X₁ X₂ Y : Prestack k} (f : X₁ ⟶ Y) (g : X₂ ⟶ Y)
    (hX₁ : IsPerfectQC X₁) (hX₂ : IsPerfectQC X₂) (hY : HasAffineDiagonal Y.proj)
    {G : underlyingQCat (qcMonoidal hq (fibreProduct (pathReplacement.proj g) f)) ⟶
      underlyingQCat (qcMonoidal hq (pathReplacement g))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
      (fibreProduct.fst (pathReplacement.proj g) f))) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom)
    (hdet : ∀ {ι κ : Type u}
      (m : ι → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (pathReplacement g))))
      (n : κ → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X₁))),
      (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) → (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
      (∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z) →
      (∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z) →
      ∀ Z, (∀ i j, Subsingleton
        ((homotopyColours (C := qcMonoidal hq (pathReplacement g))
            (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
            (F := qcPullback (fibreProduct.fst (pathReplacement.proj g) f))
            (isSymMonFunctor_qcPullback hq _)).obj (m i) ⊗
          (homotopyColours (C := qcMonoidal hq X₁)
            (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
            (F := qcPullback (fibreProduct.snd (pathReplacement.proj g) f))
            (isSymMonFunctor_qcPullback hq _)).obj (n j) ⟶ Z)) →
          Limits.IsZero Z) :
    IsPerfectQC (fibreProduct f g) := by
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have hU := qc_perfect_of_isEquivalence hq hT (fibreProduct.snd (𝟙 Y) g) hX₂.compact
    (isEquivalence_underlyingMap_qcPullback_snd g)
  exact isPerfectQC_iff.2 ⟨hasAffineDiagonal_fibreProduct f g hX₁.1 hX₂.1 hY,
    qc_perfect_of_isEquivalence hq hT (fibreProduct.toFibreProductProj f g)
      (qc_perfect_of_projections hq hT _ _ hU hX₁.compact adj hG hdet)
      (isEquivalence_underlyingMap_qcPullback _
        (pathFibreProduct.isWeakEquivalence_fibre_lift_mapFirst f.hom g.hom X₂.property
          Y.property))⟩

end DerivedGeometry.Prestack

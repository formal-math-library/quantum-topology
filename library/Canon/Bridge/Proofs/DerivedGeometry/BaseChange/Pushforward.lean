import Canon.Bridge.Proofs.InfinityCat.PerfectPushforward
import Canon.Bridge.Proofs.InfinityCat.PresentablyMonoidalOfColimits
import Canon.DerivedGeometry.PerfectArtinStack
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.QCohStable
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable

/-!
# Pushforward of sheaves along a map of perfect Artin stacks

When the modules over semifree algebras form a coCartesian family of presentable stable symmetric
monoidal infinity-categories with base change left adjoint to restriction, pullback along a map
of perfect Artin stacks has a right adjoint, every right adjoint preserves small colimits, and
the projection formula holds (Ben-Zvi, Francis and Nadler, Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.exists_adjunction_underlyingPullback`: the pushforward.
* `DerivedGeometry.Prestack.preservesSmallColimits_of_adjunction`: it preserves colimits.
* `DerivedGeometry.Prestack.satisfiesProjectionFormula_pullback`: the projection formula.
* `DerivedGeometry.Prestack.exists_pushforward`: the three together.
* `DerivedGeometry.Prestack.preservesSmallColimits_of_adjunction_evaluation`: the same for a
  right adjoint of evaluation at a dg point.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hsm : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    IsSymmetricMonoidal (modProj (algebraVertex R)))
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)
  (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
  (hmod : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1}),
    (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (modProj (algebraVertex R)))
  (hadj : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
    ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
      (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
      IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
        F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
          (underlying (modProj (algebraVertex R))).ι ≫ F ∧
        ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
          Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
            (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
              (InducedCategory.homMk G)))

/-- The quasi-coherent sheaves on `Y` as a symmetric monoidal infinity-category. -/
noncomputable abbrev qcohMonoidal (Y : Prestack k) : SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩

include hq hsm hpres hst hmod hadj in
/-- Sheaves with compactly generated underlying infinity-category are presentably symmetric
monoidal. -/
theorem isPresentablySymmetricMonoidal_qcoh {Y : Prestack k}
    (hY : InfinityCat.IsCompactlyGenerated.{u} (QCoh Y : SSet.{u + 1})) :
    (qcohMonoidal hq Y).IsPresentablySymmetricMonoidal.{u} := by
  have : Quasicategory (underlying (qcohMonoidal hq Y).proj : SSet.{u + 1}) := hY.1
  obtain ⟨-, hcol, hdet⟩ := qcoh_stable_cocomplete hq.1 hpres hst hadj Y
  exact (qcohMonoidal hq Y).isPresentablySymmetricMonoidal_of_compatible hY.isPresentable
    fun K hK => isCompatibleWithColimitsOfShape_qcohProj hq Y K (fun R => hmod R K hK) hsm
      (hasColimitsOfShape_of_isCocomplete hcol hK) fun d x hx => hdet K hK d x hx

include hq in
/-- Pullback between perfect Artin stacks sends compact sheaves to compact sheaves. -/
theorem isCardinalCompact_underlyingPullback {X Y : Prestack k} (f : X ⟶ Y)
    (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y)
    {y : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hy : SSet.IsCardinalCompact.{u} ℵ₀ y) :
    SSet.IsCardinalCompact.{u} ℵ₀ ((underlyingPullback f).app _ y) :=
  (hX.2.2 _).2 (Operators.isDualisable_map (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X)
    (isSymMonFunctor_pullback hq f) ((hY.2.2 y).1 hy))

include hq in
/-- The unit sheaves on a perfect Artin stack are compact. -/
theorem isCardinalCompact_of_isUnitObject {Y : Prestack k} (hY : IsPerfectArtinStack Y)
    {z : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hz : (qcohMonoidal hq Y).IsUnitObject z) :
    SSet.IsCardinalCompact.{u} ℵ₀ z :=
  (hY.2.2 z).2 (Operators.isDualisable_of_isUnitObject hz)

include hq hsm hpres hst hmod hadj in
/-- A right adjoint of evaluation at a dg point of a perfect Artin stack preserves small colimits,
when the unit of the modules there is compact and a small set of compact modules detects
invertible edges. -/
theorem preservesSmallColimits_of_adjunction_evaluation {Y : Prestack k}
    (hY : IsPerfectArtinStack Y) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hY₀ : Quasicategory (QCoh Y : SSet.{u + 1}))
    (hA₀ : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}))
    (hunit : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      ∃ z : (moduleCategory R) _⦋0⦌,
        IsUnitObject ⟨Mod (algebraVertex R), modProj (algebraVertex R), hsm R⟩ z ∧
          SSet.IsCardinalCompact.{u} ℵ₀ z)
    (hdetect : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      ∃ T : Set ((moduleCategory R) _⦋0⦌), Small.{u} T ∧
        (∀ t ∈ T, SSet.IsCardinalCompact.{u} ℵ₀ t) ∧ DetectsInvertible T)
    {G : (⟨(underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}), hA₀⟩ :
      SSet.QCat.{u + 1}) ⟶ ⟨(QCoh Y : SSet.{u + 1}), hY₀⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingEvaluation Y y)) G) :
    SSet.PreservesSmallColimits.{u} G.hom := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : algebraVertex R = v)
      (_ : Quasicategory (underlying (modProj v) : SSet.{u + 1}))
      (E : (QCohTensor Y : SSet.{u + 1}) ⟶ Mod v) (hE : IsSymMonFunctor (qcohProj Y) (modProj v) E)
      (G : (⟨(underlying (modProj v) : SSet.{u + 1}), ‹_›⟩ :
        SSet.QCat.{u + 1}) ⟶ ⟨(QCoh Y : SSet.{u + 1}), hY₀⟩)
      (_ : InfinityCat.Adjunction (ObjectProperty.homMk (InfinityCat.underlyingMap E hE.1)) G),
      SSet.PreservesSmallColimits.{u} G.hom := by
    rintro v rfl hA E hE G adj
    obtain ⟨hA', hA''⟩ := hpres R
    let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
      ⟨Mod (algebraVertex R), modProj (algebraVertex R), hsm R⟩
    have hD : D.IsPresentablySymmetricMonoidal.{u} :=
      have : Quasicategory (underlying D.proj : SSet.{u + 1}) := hA
      D.isPresentablySymmetricMonoidal_of_compatible hA'' fun K hK => hmod R K hK
    have hu : ∀ z, D.IsUnitObject z → SSet.IsCardinalCompact.{u} ℵ₀ z := fun z hz =>
      have : Quasicategory (underlying D.proj : SSet.{u + 1}) := hA
      let ⟨_, hz₀, hc⟩ := hunit R
      Operators.isCardinalCompact_of_isUnitObject_of_isUnitObject hz₀ hz hc
    obtain ⟨S, -, hS, hSdet⟩ := hY.2.1.exists_detectsInvertible
    obtain ⟨T, _, hT, hTdet⟩ := hdetect R
    exact adj.preservesSmallColimits_of_detectsInvertible
      (qcoh_stable_cocomplete hq.1 hpres hst hadj Y).1 (hst R) hY.2.1.2.1 hA''.1 hY.2.1.2.2.1
      hA''.2.1 hS (fun s hs => Operators.isCardinalCompact_of_isDualisable hD hu
        (Operators.isDualisable_map (C := qcohMonoidal hq Y) (D := D) hE ((hY.2.2 s).1 (hS s hs))))
      hSdet T hT hTdet
  exact key _ hR hA₀ (evaluation Y y) (isSymMonFunctor_evaluation hq Y y) G adj

variable {X Y : Prestack k} (f : X ⟶ Y) (hX₀ : Quasicategory (QCoh X : SSet.{u + 1}))
  (hY₀ : Quasicategory (QCoh Y : SSet.{u + 1}))

include hq hpres hst hadj in
/-- Pullback along a map of perfect Artin stacks has a right adjoint. -/
theorem exists_adjunction_underlyingPullback (hX : IsPerfectArtinStack X)
    (hY : IsPerfectArtinStack Y) :
    ∃ G, Nonempty (InfinityCat.Adjunction (C := ⟨_, hY₀⟩) (D := ⟨_, hX₀⟩)
      (ObjectProperty.homMk (underlyingPullback f)) G) := by
  exact hY.2.1.exists_adjunction (K := ⟨_, hY₀⟩) (L := ⟨_, hX₀⟩) hX.2.1 _
    (preservesSmallColimits_underlyingPullback hq f
      fun Z => (qcoh_stable_cocomplete hq.1 hpres hst hadj Z).2.2)

variable {G : (⟨(QCoh X : SSet.{u + 1}), hX₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY₀⟩}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) G)

include hq hpres hst hadj adj in
/-- A right adjoint of pullback along a map of perfect Artin stacks preserves small colimits. -/
theorem preservesSmallColimits_of_adjunction (hX : IsPerfectArtinStack X)
    (hY : IsPerfectArtinStack Y) : SSet.PreservesSmallColimits.{u} G.hom := by
  exact Operators.preservesSmallColimits_of_adjunction_of_perfect (C := qcohMonoidal hq Y)
    (D := qcohMonoidal hq X) (isSymMonFunctor_pullback hq f) hY.2.1 hY.2.2 hX.2.1
    (fun x => (hX.2.2 x).2) (qcoh_stable_cocomplete hq.1 hpres hst hadj Y).1
    (qcoh_stable_cocomplete hq.1 hpres hst hadj X).1 adj

include hsm hmod hpres hst hadj in
/-- Pullback along a map of perfect Artin stacks satisfies the projection formula. -/
theorem satisfiesProjectionFormula_pullback (hX : IsPerfectArtinStack X)
    (hY : IsPerfectArtinStack Y)
    {G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X)
        (isSymMonFunctor_pullback hq f)) G) :
    SatisfiesProjectionFormula (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X)
      (isSymMonFunctor_pullback hq f) adj := by
  exact Operators.satisfiesProjectionFormula_of_perfect _ hY.2.1 hY.2.2 hX.2.1
    (fun x => (hX.2.2 x).2) (qcoh_stable_cocomplete hq.1 hpres hst hadj Y).1
    (qcoh_stable_cocomplete hq.1 hpres hst hadj X).1 adj
    (isPresentablySymmetricMonoidal_qcoh hq hsm hpres hst hmod hadj hY.2.1)
    (isPresentablySymmetricMonoidal_qcoh hq hsm hpres hst hmod hadj hX.2.1)

include hq hsm hpres hst hmod hadj in
/-- **Pushforward along a map of perfect Artin stacks**: pullback has a right adjoint, and every
right adjoint preserves small colimits and satisfies the projection formula. -/
theorem exists_pushforward (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y) :
    ∃ (hY₀ : Quasicategory (QCoh Y : SSet.{u + 1})) (hX₀ : Quasicategory (QCoh X : SSet.{u + 1}))
      (hCY : IsSymmetricMonoidal (qcohProj Y)) (hCX : IsSymmetricMonoidal (qcohProj X))
      (hf : IsSymmetricMonoidalFunctor ⟨_, qcohProj Y, hCY⟩ ⟨_, qcohProj X, hCX⟩ (pullback f)),
      let F : (⟨_, hY₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX₀⟩ :=
        ObjectProperty.homMk (underlyingPullback f)
      (∃ G, Nonempty (InfinityCat.Adjunction F G)) ∧
      ∀ (G : (⟨_, hX₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY₀⟩) (adj : InfinityCat.Adjunction F G),
        SSet.PreservesSmallColimits.{u} G.hom ∧ SatisfiesProjectionFormula hf adj :=
  ⟨hY.2.1.1, hX.2.1.1, isSymmetricMonoidal_qcohProj hq Y, isSymmetricMonoidal_qcohProj hq X,
    isSymMonFunctor_pullback hq f,
    exists_adjunction_underlyingPullback hq hpres hst hadj f _ _ hX hY,
    fun _ adj => ⟨preservesSmallColimits_of_adjunction hq hpres hst hadj f _ _ adj hX hY,
      satisfiesProjectionFormula_pullback hq hsm hpres hst hmod hadj f hX hY adj⟩⟩

end DerivedGeometry.Prestack

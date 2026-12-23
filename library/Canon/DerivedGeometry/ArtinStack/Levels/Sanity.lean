import Canon.DerivedGeometry.ArtinStack.Levels
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.SmoothPoints.Sanity
import Canon.Lemmas.DerivedGeometry.ArtinStack.DerivedSchemes
import Canon.Lemmas.DerivedGeometry.ArtinStack.FormalCompletion
import Canon.Lemmas.DerivedGeometry.ArtinStack.OneAtlas
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.FiniteGroup
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledPlane
import Canon.Lemmas.DerivedGeometry.ArtinStack.SequenceGerms.BaseChanges
import Canon.Lemmas.DerivedGeometry.ArtinStack.SequenceGerms.Diagonal
import Canon.Lemmas.DerivedGeometry.ArtinStack.PointCopies

/-!
# Tests for Artin stacks of all levels

Artin stacks:
* `isArtinStack_iff`: those with affine diagonal are the algebraic stacks with affine diagonal.
* `isHigherArtinStack_iff_exists_atlas`: they are the derived stacks with a smooth atlas and a
  diagonal representable by Artin stacks of some level.
* `isArtinOfLevel_mono`: the levels are cumulative.
* `isDerivedStack_fibreProduct`: the fibre product over a stack of two affines is a stack.
* `isHigherArtinStack_spec`, `isHigherArtinStack_of_isQuasiCompactScheme`: affine schemes, and
  derived schemes, for instance `isHigherArtinStack_doubledPlane`, the plane with doubled origin,
  whose diagonal is not affine.
* `isHigherArtinStack_finiteGroupTorsors`: the torsors under a finite group, which form no scheme.
* `not_isHigherArtinStack_of_isEmpty`, `not_isHigherArtinStack_twoPoints`: a prestack without
  points and one with two points over every algebra are no Artin stacks.
* `not_isHigherArtinStack_formalCompletion`: the completion of `Spec k` along a non-zero-divisor is
  a derived stack with affine diagonal and no Artin stack.
* `isHigherArtinStack_pointCopies_iff`: copies of the point form an Artin stack exactly when there
  is a small set of them, also if they are infinitely many.
* `not_isHigherArtinStack_sequenceGerms`: the germs of sequences have a smooth atlas, but a diagonal
  that is not representable by Artin stacks.

Smooth maps from affines:
* `isSmoothOver_iff_isSmoothOfLevel`: they may be tested at any level of the stack.
* `isSmoothOver_iff_exists_atlas`: each base change to an affine has an atlas by affines smooth over
  it, which is how the source defines them.
* `isSmoothOver_iff_isSmoothPoint`: when the diagonal is affine, a map from an affine is smooth
  exactly when its base changes are; `exists_isSmoothOver_not_isSmoothPoint`: in general these need
  not be affine.
* `not_isSmoothOver_twoPoints`, `not_isSmoothOver_sequenceGerms`: base changes that are no stacks,
  and base changes that are stacks but no Artin stacks.
* `isSmoothOver_edgePoint_iff`: a map of affines is smooth exactly when the map of algebras is, so
  that the affine line is smooth over the point and its origin is not smooth over it.
-/

namespace DerivedGeometry.ArtinLevelsSanity

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open Limits (pullback pullbackSymmetry)
open scoped nonZeroDivisors

variable {k : Type u} [CommRing k]

/-! ### Artin stacks -/

/-- **The Artin stacks with affine diagonal** are the algebraic stacks with affine diagonal. -/
theorem isArtinStack_iff (Y : Prestack k) : Prestack.IsArtinStack Y ↔
    Prestack.IsHigherArtinStack Y ∧ HasAffineDiagonal Y.proj :=
  Prestack.isArtinStack_iff

/-- **A stack of one level has all higher levels.** -/
theorem isArtinOfLevel_mono (Y : Prestack k) {m n : ℕ} (h : IsArtinOfLevel m Y.obj) (hmn : m ≤ n) :
    IsArtinOfLevel n Y.obj :=
  h.mono Y.property hmn

/-- **The source's induction**: a derived stack is an Artin stack exactly when the base changes of
its diagonal to affines are Artin stacks, all of some level, and it has a smooth atlas. -/
theorem isHigherArtinStack_iff_exists_atlas (Y : Prestack k) : Prestack.IsHigherArtinStack Y ↔
    IsDerivedStack Y.obj ∧ (∃ n, ∀ z, IsArtinOfLevel n (diagonalFibre Y.obj z)) ∧
      ∃ (ι : Type (u + 1)) (_ : Small.{u} ι) (v : ι → AffineOver Y.obj),
        (∀ i, Prestack.IsSmoothOver Y (v i)) ∧
          IsJointlySurjective (animatedAlgebras.piZero k) Y.proj v := by
  refine and_congr_right fun hD => ⟨fun ⟨n, hn⟩ => ?_, fun ⟨⟨n, hn⟩, ι, hι, v, hv, hs⟩ => ?_⟩
  · obtain ⟨hd, ι, hι, v, hv, hs⟩ := hn.succ n Y.property
    exact ⟨⟨n, hd⟩, ι, hι, v,
      fun i => (Prestack.isSmoothOver_iff hD (hn.succ n Y.property)).2 (hv i), hs⟩
  · have := animatedAlgebras.quasicategory k
    have := quasicategory_of_leftFibrations Y.property
    refine ⟨n + 1, hn, ι, hι, v, fun i z w hw => ?_, hs⟩
    obtain ⟨-, m, hm, hy⟩ := hv i
    obtain ⟨p, Φ, hΦ⟩ := exists_isEquivalence_diagonalFibre_fibreProduct Y.property (v i) z
    have hF := leftFibrations_fibreProduct Y.property (v i) z
    have hp := leftFibrations_diagonalFibre Y.property p
    exact hy z w (((isArtinOfLevel_of_isEquivalence n hp hF Φ hΦ (hn p)).isSmoothOfLevel_iff hF
      (hm z)).1 hw)

/-- An affine over a prestack is an affine derived scheme, hence a derived stack. -/
theorem isDerivedStack_toStack [Algebra ℚ k] (Y : Prestack k) (y : AffineOver Y.obj) :
    IsDerivedStack (Over.mk (y.toStack ≫ Y.proj)) :=
  isDerivedStack_of_rlp (Q := (Prestack.Spec (Y.proj.app _ y)).obj)
    (Over.homMk (altSlice.postcomp (p' := SSet.const (Y.proj.app _ y)) Y.proj
      (SSet.const_comp y Y.proj)) (altSlice.postcomp_forget _ _))
    (altSlice.trivialFibrations_postcomp_vertex (x' := SSet.const (Y.proj.app _ y)) Y.property y
      (SSet.const_comp y Y.proj))
    (SatakeTheory.AnimatedEquivalence.isDerivedStack_spec _)

/-- **Descent passes to fibre products**: the fibre product over a derived stack of two affines is
a derived stack, so that descent need not be asked again at smaller levels. -/
theorem isDerivedStack_fibreProduct [Algebra ℚ k] {Y : Prestack k} (hY : IsDerivedStack Y.obj)
    (y z : AffineOver Y.obj) : IsDerivedStack (y.fibreProduct z) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.obj.left := quasicategory_of_leftFibrations Y.property
  have sq := isPullback_fibreProduct y.toStack z.toStack
  let e : y.fibreProduct z ⟶ Over.mk (pullback.snd y.toStack z.toStack ≫ z.toStack ≫ Y.proj) :=
    Over.homMk sq.isoPullback.hom
      ((sq.isoPullback_hom_snd_assoc _).trans (sq.w_assoc Y.proj).symm)
  have : IsIso e.left := sq.isoPullback.isIso_hom
  exact isDerivedStack_of_rlp e (MorphismProperty.of_isIso _ _)
    (isDerivedStack_pullback (W := Over.mk (y.toStack ≫ Y.proj)) (Over.homMk y.toStack)
      (altSlice.leftFibrations_forget _) (isDerivedStack_toStack Y y) hY z.toStack
      (altSlice.leftFibrations_forget _) (isDerivedStack_toStack Y z))

/-- Example: over a `ℚ`-algebra every affine derived scheme is an Artin stack. -/
theorem isHigherArtinStack_spec [Algebra ℚ k] (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.IsHigherArtinStack (Prestack.Spec A) :=
  ⟨SatakeTheory.AnimatedEquivalence.isDerivedStack_spec A, 0, Prestack.Spec.identityPoint A,
    HomInitial.isStronglyInitial_identity A⟩

/-- **Schemes are Artin stacks**: over a `ℚ`-algebra every quasi-compact derived scheme is one. -/
theorem isHigherArtinStack_of_isQuasiCompactScheme [Algebra ℚ k] (Y : Prestack k)
    (h : Y.IsQuasiCompactScheme) : Prestack.IsHigherArtinStack Y :=
  h.isHigherArtinStack

/-- Example: the affine plane with doubled origin is an Artin stack, although its diagonal is not
affine. -/
theorem isHigherArtinStack_doubledPlane :
    Prestack.IsHigherArtinStack (FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin) ∧
      ¬HasAffineDiagonal (FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin).proj :=
  ⟨Prestack.isHigherArtinStack_doubledPrestack _, FurtherNotions.not_hasAffineDiagonal_doubledPlane⟩

/-- Example: the torsors under a finite group form an Artin stack, which is no scheme unless the
group is trivial. -/
theorem isHigherArtinStack_finiteGroupTorsors (K : Type u) [Field K] [Algebra ℚ K] (Γ : Type)
    [Fintype Γ] [DecidableEq Γ] [Group Γ] [Nontrivial Γ] :
    Prestack.IsHigherArtinStack (finiteGroupTorsors K Γ) ∧
      ¬Prestack.IsQuasiCompactScheme (finiteGroupTorsors K Γ) :=
  ⟨((isArtinStack_iff _).1 (isArtinStack_finiteGroupTorsors K Γ)).1,
    not_isQuasiCompactScheme_finiteGroupTorsors K Γ⟩

/-- Non-example: a prestack without points, as a derived stack has a point over the zero ring. -/
theorem not_isHigherArtinStack_of_isEmpty (Y : Prestack k) (hY : IsEmpty (Y.points _⦋0⦌)) :
    ¬Prestack.IsHigherArtinStack Y := fun h => by
  obtain ⟨Z, hZ⟩ := exists_isStronglyFinal_animatedAlgebras k
  obtain ⟨y, -⟩ := IsDerivedStack.exists_point_over h.1 hZ
  exact hY.false y

/-- The prestack with two points over every algebra is no derived stack, as that has one point over
the zero ring. -/
theorem not_isDerivedStack_twoPoints : ¬IsDerivedStack (Prestack.twoPoints k).obj := fun h => by
  obtain ⟨Z, hZ⟩ := exists_isStronglyFinal_animatedAlgebras k
  obtain ⟨e⟩ := h.nonempty_edge_over hZ
    (y₀ := (Z, (⟨false⟩ : ULift.{u + 1} Bool))) (y₁ := (Z, (⟨true⟩ : ULift.{u + 1} Bool))) rfl rfl
  exact Bool.false_ne_true (congrArg ULift.down (Prestack.twoPoints.label_eq_of_edge e))

/-- Non-example: two points over every algebra form no Artin stack. -/
theorem not_isHigherArtinStack_twoPoints :
    ¬Prestack.IsHigherArtinStack (Prestack.twoPoints k) := fun h =>
  not_isDerivedStack_twoPoints h.1

/-- The formal completion of `Spec k` along `c = 0`: the algebras in which `c` is nilpotent. -/
noncomputable def formalCompletion (c : k) : Prestack k :=
  ⟨Over.mk (InfinityCat.fullSubcomplex (animatedAlgebras k) {A | IsNilpotent (algebraMap k
    (pointRing (animatedAlgebras.piZero k) (𝟙 _) A) c)}).ι,
    (FurtherTheory.nilpotentLocus c).property⟩

/-- Non-example: the formal completion along a non-zero-divisor `c` is a derived stack with affine
diagonal and no Artin stack, unless it is empty. -/
theorem not_isHigherArtinStack_formalCompletion {c : k} (hc : c ∈ k⁰) (hu : ¬IsUnit c) :
    IsDerivedStack (formalCompletion c).obj ∧ HasAffineDiagonal (formalCompletion c).proj ∧
      ¬Prestack.IsHigherArtinStack (formalCompletion c) :=
  ⟨FurtherTheory.isDerivedStack_nilpotentLocus c, FurtherTheory.hasAffineDiagonal_nilpotentLocus c,
    fun h => Prestack.not_isArtinStack_nilpotentLocus hc hu
      (Prestack.isArtinStack_iff.2 ⟨h, FurtherTheory.hasAffineDiagonal_nilpotentLocus c⟩)⟩

/-- **Disjoint unions of copies of the point** are Artin stacks exactly when the copies form a small
set, which may be infinite: an atlas is a small family of affines. -/
theorem isHigherArtinStack_pointCopies_iff {k : Type u} [CommRing k] [Nontrivial k] [Algebra ℚ k]
    (I : Type (u + 1)) : Prestack.IsHigherArtinStack (pointCopies k I) ↔ Small.{u} I := by
  refine ⟨fun ⟨_, n, hn⟩ => ?_, fun hI => Prestack.isHigherArtinStack_of_affineOpens
    (isDerivedStack_pointCopies k I) (isZariskiOpen_oneCopy k)
    (fun i => FurtherNotions.isAffineSubprestack_elementsIn (map_oneCopy k i))
    fun _ => exists_mem_oneCopy k⟩
  obtain ⟨-, ι, hι, v, -, hv⟩ := hn.succ n (pointCopies k I).property
  obtain ⟨s, hs⟩ := exists_finset_of_isJointlySurjective k hv
  choose m hm using hs
  exact small_of_surjective (f := fun x : Σ m, s m => x.2.1) fun i => ⟨⟨m i, i, hm i⟩, rfl⟩

/-- Non-example: the germs of sequences are covered by the affine of a universal sequence, which is
smooth over them, but their diagonal is not representable by Artin stacks. -/
theorem not_isHigherArtinStack_sequenceGerms {c : k} (hc : c ∈ k⁰) (hu : ¬IsUnit c) :
    ¬Prestack.IsHigherArtinStack (FurtherNotions.elementsPrestack (sequenceGerms k)) :=
  Prestack.not_isHigherArtinStack_sequenceGerms hc hu

/-! ### Smooth maps from affines -/

/-- **The source's definition**: the map to an Artin stack from an affine `y` is smooth exactly
when, for some `n`, its base changes to affines are Artin stacks of level `n`, each of which has an
atlas whose members are smooth over the affine below it. -/
theorem isSmoothOver_iff_exists_atlas [Algebra ℚ k] (Y : Prestack k)
    (hY : Prestack.IsHigherArtinStack Y) (y : AffineOver Y.obj) :
    Prestack.IsSmoothOver Y y ↔ ∃ n, ∀ z : AffineOver Y.obj,
      (IsDerivedStack (y.fibreProduct z) ∧ IsArtinOfLevel n (y.fibreProduct z)) ∧
        ∃ (ι : Type (u + 1)) (_ : Small.{u} ι) (w : ι → AffineOver (y.fibreProduct z)),
          (∀ i, IsSmoothOfLevel n (y.fibreProduct z) (w i)) ∧
            IsJointlySurjective (animatedAlgebras.piZero k) (y.fibreProduct z).hom w ∧
              ∀ i, animatedAlgebras.IsSmooth (Y.proj.app _ (pointFibreProduct.edge (w i))) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨hD, m, hm⟩ := hY
  have hF (z : AffineOver Y.obj) := leftFibrations_fibreProduct Y.property y z
  have hn := (hm.succ m Y.property).fibreProduct Y.property y
  have hs : IsSmoothOfLevel (m + 1) Y.obj y ↔ _ :=
    isSmoothOfLevel_succ_iff_exists_atlas Y.property hn
  refine (Prestack.isSmoothOver_iff hD (hm.succ m Y.property)).trans
    ⟨fun hy => ⟨m, fun z => ⟨⟨isDerivedStack_fibreProduct hD y z, hn z⟩, hs.1 hy z⟩⟩,
      fun ⟨n, h⟩ => hs.2 fun z => ?_⟩
  obtain ⟨hW, ι, hι, w, hw, hc⟩ := h z
  exact ⟨ι, hι, w, fun i => ((hn z).isSmoothOfLevel_iff (hF z) hW.2).2 (hw i), hc⟩

/-- **The level plays no part**: smooth maps to an Artin stack may be tested at any level of it. -/
theorem isSmoothOver_iff_isSmoothOfLevel {Y : Prestack k} (hY : IsDerivedStack Y.obj) {n : ℕ}
    (h : IsArtinOfLevel n Y.obj) (y : Y.points _⦋0⦌) :
    Prestack.IsSmoothOver Y y ↔ IsSmoothOfLevel n Y.obj y :=
  Prestack.isSmoothOver_iff hY h

/-- **Over an Artin stack with affine diagonal** the smooth maps from affines are those whose base
changes to affines are affine and smooth. -/
theorem isSmoothOver_iff_isSmoothPoint {Y : Prestack k} (hY : Prestack.IsHigherArtinStack Y)
    (hd : HasAffineDiagonal Y.proj) (y : Y.points _⦋0⦌) :
    Prestack.IsSmoothOver Y y ↔ Prestack.IsSmoothPoint Y y :=
  (Prestack.isArtinStack_iff.2 ⟨hY, hd⟩).isSmoothOver_iff

/-- Two affine parts meet in an affine part if the affine of the second is affine over the
prestack. -/
theorem isAffineSubprestack_inter {Y : SSet.{u + 1}} [Quasicategory Y] {P Q : Set (Y _⦋0⦌)}
    (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) (hQ : ∀ x y, Edge x y → x ∈ Q → y ∈ Q)
    (hPa : IsAffineSubprestack P) {d : (InfinityCat.fullSubcomplex Y Q : SSet.{u + 1}) _⦋0⦌}
    (hd : IsStronglyInitial d)
    (h : IsAffineMorphism (altSlice.forget (SSet.const d.1 : Δ[0] ⟶ Y))) :
    IsAffineSubprestack (P ∩ Q) := by
  obtain ⟨c, hc⟩ := hPa
  refine (exists_isStronglyInitial_iff_of_iso
    (isPullback_fullSubcomplex_inter P Q).isoPullback).2
      ((exists_isStronglyInitial_pullback_iff (leftFibrations_fullSubcomplex_ι Q hQ) hd _).2 ?_)
  obtain ⟨s, hs, hsd⟩ := exists_slice_vertex d.1
  have h' := (exists_isStronglyInitial_iff_of_iso (pullbackSymmetry _ _)).2
    ((exists_isStronglyInitial_pullback_iff (leftFibrations_fullSubcomplex_ι P hP) hc _).2
      (isAffineMorphism_iff_forall_underObjects.1 h _))
  have := (exists_isStronglyInitial_pullback_iff (altSlice.leftFibrations_forget _) hs _).1 h'
  rwa [hsd] at this

/-- A smooth map from an affine need not be affine: the plane with doubled origin has an affine
smooth over it, a copy of the plane, whose base changes to affines are not all affine. -/
theorem exists_isSmoothOver_not_isSmoothPoint :
    ∃ y, Prestack.IsSmoothOver (FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin) y ∧
      ¬Prestack.IsSmoothPoint (FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin) y := by
  let Y := FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin
  have := animatedAlgebras.quasicategory (MvPolynomial (Fin 2) ℚ)
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  obtain ⟨hD, n, hn⟩ := isHigherArtinStack_doubledPlane.1
  obtain ⟨m, P, hP, hcov⟩ :=
    FurtherNotions.hasFiniteAffineOpenCover_doubledPrestack FurtherNotions.awayFromOrigin
  obtain ⟨i, j, hij⟩ := FurtherNotions.exists_not_isAffineSubprestack_inter_doubledPlane hP hcov
  obtain ⟨d, hd⟩ := (hP j).2
  have hup : ∀ i (x y : Y.points _⦋0⦌), Edge x y → x ∈ P i → y ∈ P i :=
    fun i _ _ e => (hP i).1.mem_of_edge e
  refine ⟨d.1, (Prestack.isSmoothOver_iff hD (hn.succ n Y.property)).2
    (Prestack.IsAffineOpenPoint.isSmoothOfLevel ⟨P j, (hP j).1, d.2, hd⟩ n), fun h => hij ?_⟩
  exact isAffineSubprestack_inter (hup i) (hup j) (hP i).2 hd fun z =>
    (h.exists_initial z).imp fun _ hc => hc.1

/-- Non-example: no affine is smooth over two points over every algebra, as its base change to the
affine of the other point has no points and so is no stack. -/
theorem not_isSmoothOver_twoPoints (y : AffineOver (Prestack.twoPoints k).obj) :
    ¬Prestack.IsSmoothOver (Prestack.twoPoints k) y := fun ⟨hD, _⟩ => by
  obtain ⟨Z, hZ⟩ := exists_isStronglyFinal_animatedAlgebras k
  obtain ⟨z, hz⟩ := Prestack.twoPoints.exists_ne y
  obtain ⟨w, -⟩ := (hD.resolve_left not_isDerivedStack_twoPoints z).exists_point_over hZ
  exact hz ((Prestack.twoPoints.label_eq_of_edge (slicePointEdge w.1.1)).trans
    (Prestack.twoPoints.label_eq_of_edge (pointFibreProduct.pointArrow w)).symm)

/-- Non-example: the affine of a universal sequence is not smooth over the germs of sequences. Its
base changes are stacks, and only empty affines are smooth over them, but they are infinite
dimensional and no Artin stacks. -/
theorem not_isSmoothOver_sequenceGerms [Nontrivial k]
    {y : AffineOver (FurtherNotions.elementsPrestack (sequenceGerms k)).obj}
    {ξ : ℕ → pointRing (animatedAlgebras.piZero k)
      (FurtherNotions.elementsPrestack (sequenceGerms k)).proj y}
    (hy : FurtherNotions.elementAt y = sequenceGerm ξ) (hξ : IsUniversalSequence ξ) :
    ¬Prestack.IsSmoothOver (FurtherNotions.elementsPrestack (sequenceGerms k)) y :=
  sequenceGerms.not_isSmoothOver hy hξ

/-- **A map of affines is smooth** exactly when the map of algebras is, in characteristic zero. -/
theorem isSmoothOver_edgePoint_iff [Algebra ℚ k] (e : (animatedAlgebras k) _⦋1⦌) :
    Prestack.IsSmoothOver (Prestack.Spec ((animatedAlgebras k).δ 1 e)) (edgePoint e) ↔
      animatedAlgebras.IsSmooth e :=
  (isSmoothOver_iff_isSmoothPoint (isHigherArtinStack_spec _) (IsArtinOfLevel.hasAffineDiagonal
    (Prestack.Spec _).property ⟨_, HomInitial.isStronglyInitial_identity _⟩) _).trans
    (SmoothPointsSanity.isSmoothPoint_edgePoint_iff e)

end DerivedGeometry.ArtinLevelsSanity

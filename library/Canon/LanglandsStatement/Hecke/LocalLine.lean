import Canon.LanglandsStatement.Hecke.Local
import Canon.LanglandsStatement.StackLine
import Canon.Lemmas.SatakeTheory.LocalHecke.DiscPair

/-!
# The relative determinant on the local Hecke stack

The adjoint sections of the two bundles of a point of the local Hecke stack are two lattices in the
adjoint sections on the punctured disc.  For a connected reductive group their relative determinants
form a line on the local Hecke stack.

## Main definitions

* `LanglandsStatement.localHeckeLine`: the line of relative determinants.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement

open RelativeDet SatakeTheory.LocalHecke

namespace LocalHeckePoint

section Pairs

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {ι : Type} [Finite ι]
  (A : LocalHeckePoint X (hopfGroup k H) ι) {C : LocalHeckePoint X (hopfGroup k H) ι}

instance algebraDisc :
    Algebra A.algebra (PuncturedDiscData.functionsFunctor.obj (tupleDisc A.points ∅)) :=
  DiscSections.baseAlgebra (tupleDisc A.points ∅)

instance moduleDisc (P : SchemeTorsor (hopfGroup k H) (tupleDiscScheme A.points ∅)) :
    Module A.algebra (DiscSections (tupleDisc A.points ∅) P) :=
  DiscSections.moduleAlgebra (D := tupleDisc A.points ∅)

instance (P : SchemeTorsor (hopfGroup k H) (tupleDiscScheme A.points ∅)) :
    IsScalarTower A.algebra (PuncturedDiscData.functionsFunctor.obj (tupleDisc A.points ∅))
      (DiscSections (tupleDisc A.points ∅) P) :=
  DiscSections.instIsScalarTower (D := tupleDisc A.points ∅)

/-- The restriction of the modified torsor to the punctured disc, by the modification. -/
def restrictTarget : SchemeTorsor.MapOver (tuplePuncture A.points)
    (A.source.pullback (tuplePuncture A.points)) A.target :=
  (SchemeTorsor.MapOver.ofIso A.modification).compOver (.ofPullback A.target _) (Category.id_comp _)

/-- The pairs of adjoint sections of the two torsors that agree on the punctured disc. -/
def agreeing : Submodule (PuncturedDiscData.functionsFunctor.obj (tupleDisc A.points ∅))
    (DiscSections (tupleDisc A.points ∅) A.source × DiscSections (tupleDisc A.points ∅) A.target) where
  carrier := {p | DiscSections.pullback _
    (SchemeTorsor.MapOver.ofPullback A.source (tuplePuncture A.points)) p.1 =
      DiscSections.pullback _ A.restrictTarget p.2}
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add] at *
    rw [hp, hq]
  zero_mem' := by simp only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, map_zero]
  smul_mem' c p hp := by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, map_smulₛₗ] at *
    rw [hp]

/-- The ideal of the graphs of the points, added as divisors, in the functions on the disc. -/
abbrev graphsOnDisc :
    Ideal (PuncturedDiscData.functionsFunctor.obj (tupleDisc A.points ∅) : Type u) :=
  (RingHom.ker (discRestrict (tupleDisc A.points ∅).tuple 0)).map
    (toPuncturedAt (tupleDisc A.points ∅).tuple (tupleDisc A.points ∅).puncturedLabels).hom

/-- The relative determinant of the adjoint sections of the two torsors. -/
def relativeDet : ModuleCat.{u} A.algebra :=
  letI : AddCommGroup (relativeDetLine A.algebra A.graphsOnDisc A.agreeing) :=
    Module.addCommMonoidToAddCommGroup A.algebra
  ModuleCat.of A.algebra (relativeDetLine A.algebra A.graphsOnDisc A.agreeing)

variable {A}

/-- The maps at all stages of an element of the relative determinant. -/
def relativeDet.family (a : A.relativeDet) : Family A.algebra A.graphsOnDisc A.agreeing :=
  a.1

/-- The map of the adjoint sections of the torsors before the modification. -/
def sourceSections (m : LocalHeckePoint.Hom A C) : DiscSections (tupleDisc A.points ∅) A.source
    →ₛₗ[m.map.hom.toRingHom] DiscSections (tupleDisc C.points ∅) C.source :=
  DiscSections.pullbackₛₗ (tupleDiscHom m.map m.points_eq subset_rfl) m.source

/-- The map of the adjoint sections of the modified torsors. -/
def targetSections (m : LocalHeckePoint.Hom A C) : DiscSections (tupleDisc A.points ∅) A.target
    →ₛₗ[m.map.hom.toRingHom] DiscSections (tupleDisc C.points ∅) C.target :=
  DiscSections.pullbackₛₗ (tupleDiscHom m.map m.points_eq subset_rfl) m.target

/-- The maps of adjoint sections of a morphism of points carry the first element of the relative
determinants to the second. -/
def IsDetPushed (m : LocalHeckePoint.Hom A C) (a : A.relativeDet) (b : C.relativeDet) : Prop :=
  IsPushedBy (sourceSections m) (targetSections m) (relativeDet.family a) (relativeDet.family b)

theorem isDetPushed_id (a : A.relativeDet) : IsDetPushed (Hom.id A) a a :=
  IsPushedBy.refl (f₀ := sourceSections (Hom.id A)) (f₁ := targetSections (Hom.id A)) (fun _ => rfl)
    (DiscSections.pullback_id (Hom.id A).source rfl)
    (DiscSections.pullback_id (Hom.id A).target rfl) _

theorem IsDetPushed.comp {E : LocalHeckePoint X (hopfGroup k H) ι} {m : LocalHeckePoint.Hom A C}
    {n : LocalHeckePoint.Hom C E} {a : A.relativeDet} {b : C.relativeDet} {c : E.relativeDet}
    (h : IsDetPushed m a b) (h' : IsDetPushed n b c) : IsDetPushed (Hom.comp m n) a c :=
  have h₀ (s) : sourceSections (Hom.comp m n) s = sourceSections n (sourceSections m s) :=
    (DiscSections.pullback_pullback m.source n.source (Hom.comp m n).source rfl s).symm
  have h₁ (s) : targetSections (Hom.comp m n) s = targetSections n (targetSections m s) :=
    (DiscSections.pullback_pullback m.target n.target (Hom.comp m n).target rfl s).symm
  IsPushedBy.comp (fun _ => rfl) h₀ h₁ h h'

end Pairs

section Line

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type} [Finite ι]
  {A C : LocalHeckePoint X (hopfGroup k H) ι}

include hH

/-- The relative determinants map along morphisms of points. -/
theorem exists_detMap (m : LocalHeckePoint.Hom A C) :
    ∃ p : A.relativeDet →ₛₗ[m.map.hom.toRingHom] C.relativeDet,
      Submodule.span C.algebra (Set.range p) = ⊤ ∧ ∀ a b, IsDetPushed m a b ↔ b = p a :=
  exists_pushMap_of_disc hH (D := tupleDisc A.points ∅) (by simp)
    (f := tupleDiscHom (𝟙 _) _ (Set.subset_univ ∅)) rfl
    (e₀ := SchemeTorsor.MapOver.ofPullback A.source (tuplePuncture A.points))
    (e₁ := A.restrictTarget) (fun _ => Iff.rfl) (D' := tupleDisc C.points ∅) (by simp)
    (f' := tupleDiscHom (𝟙 _) _ (Set.subset_univ ∅)) rfl
    (e₀' := SchemeTorsor.MapOver.ofPullback C.source (tuplePuncture C.points))
    (e₁' := C.restrictTarget) (fun _ => Iff.rfl)
    (g := tupleDiscHom m.map m.points_eq subset_rfl) m.source m.target
    (gq := tupleDiscHom m.map m.points_eq subset_rfl)
    (m.source.restrict _ (tupleDiscMap_puncture m.map m.points_eq))
    (SchemeTorsor.MapOver.restrict_hom_fst _ _ _)
    ((SchemeTorsor.MapOver.eq_pullIso_iff.1 m.modification_eq).symm.trans (Category.assoc _ _ _).symm)
    fun p hp => by
      obtain ⟨i, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
      exact (Set.Finite.mem_toFinset _).2 ⟨i, trivial, m.points_eq i⟩

/-- The relative determinant is a line. -/
theorem invertible_relativeDet (A : LocalHeckePoint X (hopfGroup k H) ι) :
    Module.Invertible A.algebra A.relativeDet :=
  invertible_discDet hH (D := tupleDisc A.points ∅) (by simp)
    (f := tupleDiscHom (𝟙 _) _ (Set.subset_univ ∅)) rfl
    (e₀ := SchemeTorsor.MapOver.ofPullback A.source _) (e₁ := A.restrictTarget) fun _ => Iff.rfl

/-- The map of the relative determinants of a morphism of points, with its properties. -/
def detMapData (m : LocalHeckePoint.Hom A C) :
    {p : A.relativeDet →ₛₗ[m.map.hom.toRingHom] C.relativeDet //
      Submodule.span C.algebra (Set.range p) = ⊤ ∧ ∀ a b, IsDetPushed m a b ↔ b = p a} :=
  Classical.indefiniteDescription _ (exists_detMap hH m)

/-- The map of the relative determinants of a morphism of points. -/
def detMap (m : LocalHeckePoint.Hom A C) : A.relativeDet →ₛₗ[m.map.hom.toRingHom] C.relativeDet :=
  (detMapData hH m).1

theorem span_range_detMap (m : LocalHeckePoint.Hom A C) :
    Submodule.span C.algebra (Set.range (detMap hH m)) = ⊤ :=
  (detMapData hH m).2.1

theorem eq_detMap_iff (m : LocalHeckePoint.Hom A C) {a : A.relativeDet} {b : C.relativeDet} :
    b = detMap hH m a ↔ IsDetPushed m a b :=
  ((detMapData hH m).2.2 a b).symm

theorem detMap_id (a : A.relativeDet) : detMap hH (Hom.id A) a = a :=
  ((eq_detMap_iff hH _).2 (isDetPushed_id a)).symm

theorem detMap_comp {E : LocalHeckePoint X (hopfGroup k H) ι} (m : LocalHeckePoint.Hom A C)
    (n : LocalHeckePoint.Hom C E) (a : A.relativeDet) :
    detMap hH (Hom.comp m n) a = detMap hH n (detMap hH m a) :=
  ((eq_detMap_iff hH _).2
    (((eq_detMap_iff hH m).1 rfl).comp ((eq_detMap_iff hH n).1 rfl))).symm

end Line

end LocalHeckePoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] (ι : Type) [Finite ι]

/-- **The relative determinant** as a line on the local Hecke stack of a connected reductive group:
its module at a point is the relative determinant of the adjoint sections of the two bundles on the
disc, as lattices in those on the punctured disc.

See more: gaitsgory-outline-gl2 p.28 ; zhu-intro-affine-grassmannians p.19 -/
def localHeckeLine : StackLine (localHeckeStack X (hopfGroup k H) ι) where
  module A := LocalHeckePoint.relativeDet A
  invertible A := LocalHeckePoint.invertible_relativeDet hH A
  map m := (LocalHeckePoint.detMap hH m).toAddMonoidHom
  map_smul m := (LocalHeckePoint.detMap hH m).map_smulₛₗ
  span_range_map m := LocalHeckePoint.span_range_detMap hH m
  map_id _ := LocalHeckePoint.detMap_id hH
  map_comp m n := LocalHeckePoint.detMap_comp hH m n

end LanglandsStatement

end

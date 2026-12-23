import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.ChartPushforward
import Canon.Lemmas.DerivedGeometry.ProperPushforward.AugmentedSystem
import Canon.Lemmas.DerivedGeometry.ProperPushforward.ValueHomology
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges

/-!
# The augmented Čech system of a pushforward

Let `f : X ⟶ Y`, let `P` be a family of opens of `X` and `z` a dg point of `Y` with a dg point
initial in each intersection of members of the family over the points `z` maps to.  Homology of a
sheaf at these points is a system on the nonempty finite subsets, augmented by homology at `z` of
its pushforward, by the counit.

## Main definitions and results

* `DerivedGeometry.Prestack.CoverPoints`: the points, with their maps;
* `DerivedGeometry.Prestack.CoverPoints.ringSystem`, `DerivedGeometry.Prestack.CoverPoints.system`:
  the system, as algebras with modules and as modules over `H₀` of the algebra at `z`;
* `DerivedGeometry.Prestack.CoverPoints.nonempty`: the points exist for affine opens.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} (f : X ⟶ Y) {κ : Type w}
  (P : κ → Set (X.points _⦋0⦌))

/-- A dg point `z` of the target initial in an upward closed set `target`, and dg points initial in
the intersections of the family over that set. -/
structure CoverPoints where
  /-- the set of dg points of the target -/
  target : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌)
  mem_target_of_edge : ∀ a b, Edge a b → a ∈ target → b ∈ target
  mem_of_edge : ∀ i a b, Edge a b → a ∈ P i → b ∈ P i
  /-- its initial point -/
  base : (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) target : SSet.{u + 1}) _⦋0⦌
  isInitial_base : IsStronglyInitial base
  /-- the initial points of the intersections -/
  point : ∀ s : {s : Finset κ // s.Nonempty},
    (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) (coverSet f P target s.1) :
      SSet.{u + 1}) _⦋0⦌
  isInitial_point : ∀ s, IsStronglyInitial (point s)

variable {f P}

theorem CoverPoints.nonempty (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hX : HasAffineDiagonal X.proj) (hY : HasAffineDiagonal Y.proj)
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) X.proj (P i) ∧ IsAffineSubprestack (P i))
    {R : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌)} (hR : ∀ a b, Edge a b → a ∈ R → b ∈ R)
    {z : (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) R : SSet.{u + 1}) _⦋0⦌}
    (hz : IsStronglyInitial z) :
    ∃ D : CoverPoints f P, D.target = R ∧ HEq D.base z := by
  choose d hd using fun s : {s : Finset κ // s.Nonempty} => exists_initial_intersections hT
    (fun i _ _ e => IsZariskiOpen.mem_of_edge (hP i).1 e) hR hX hY (fun i => (hP i).2) hz s.1 s.2
  exact ⟨⟨R, hR, fun i _ _ e => IsZariskiOpen.mem_of_edge (hP i).1 e, z, hz, d, hd⟩, rfl, HEq.rfl⟩

namespace CoverPoints

variable (D : CoverPoints f P)

/-- Arrows out of the points are unique. -/
theorem hom_eq (s : {s : Finset κ // s.Nonempty}) {a : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (p q : hoObj (D.point s).1 ⟶ hoObj a) : p = q :=
  have := quasicategory_dgPoints X
  hom_eq_of_isStronglyInitial_fullSubcomplex (mem_coverSet_of_edge D.mem_of_edge D.mem_target_of_edge s.1)
    (hz := (D.point s).2) (D.isInitial_point s) p q

/-- Arrows out of the base are unique. -/
theorem hom_base_eq {a : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (p q : hoObj D.base.1 ⟶ hoObj a) : p = q :=
  have := quasicategory_dgPoints Y
  hom_eq_of_isStronglyInitial_fullSubcomplex D.mem_target_of_edge (hz := D.base.2) D.isInitial_base p q

omit [CharZero k] in
theorem mem_coverSet {s t : {s : Finset κ // s.Nonempty}} (h : s ≤ t) :
    (D.point t).1 ∈ coverSet f P D.target s.1 :=
  have ht := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (D.point t).2
  ⟨fun i hi => ht.1 i (h hi), ht.2⟩

/-- The arrow between two points. -/
def arrow {s t : {s : Finset κ // s.Nonempty}} (h : s ≤ t) :
    HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints X : SSet.{u + 1})) (D.point s).1 ⟶
      HomotopyCategory.mk (D.point t).1 :=
  HomotopyCategory.homMk (((D.isInitial_point s).nonempty_edge
    ⟨(D.point t).1, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 (D.mem_coverSet h)⟩).some.map
      (InfinityCat.fullSubcomplex _ _).ι).toTruncated

/-- The points as a functor. -/
def points : {s : Finset κ // s.Nonempty} ⥤
    ((SSet.truncation 2).obj (dgPoints X : SSet.{u + 1})).HomotopyCategory where
  obj s := HomotopyCategory.mk (D.point s).1
  map h := D.arrow (leOfHom h)
  map_id _ := D.hom_eq _ _ _
  map_comp _ _ := D.hom_eq _ _ _

/-- The arrow from the base to the image of a point. -/
def structureArrow (s : {s : Finset κ // s.Nonempty}) :
    HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1})) D.base.1 ⟶
      HomotopyCategory.mk ((dgPointsMap f).app _ (D.point s).1) :=
  HomotopyCategory.homMk ((D.isInitial_base.nonempty_edge
    ⟨(dgPointsMap f).app _ (D.point s).1, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (D.point s).2).2⟩).some.map
        (InfinityCat.fullSubcomplex _ _).ι).toTruncated

variable (G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory)
  (ε : G ⋙ mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f)) ⟶ 𝟭 _)

/-- The augmentation: the counit at the points. -/
def augmentation (n : ℤ) :
    (Functor.const _).obj (G ⋙ (Functor.curry.obj (sheafHomologyIn n Y)).obj
      (HomotopyCategory.mk D.base.1)) ⟶
        D.points ⋙ Functor.curry.obj (sheafHomologyIn n X) where
  app s :=
    { app := fun M => (counitHomologyIn f G ε n (D.structureArrow s)).app M
      naturality := fun _ _ φ => (counitHomologyIn f G ε n (D.structureArrow s)).naturality φ }
  naturality s t h := by
    refine NatTrans.ext (funext fun M => ?_)
    have := counitHomologyIn_comm f G ε n (D.structureArrow s) (D.structureArrow t) (𝟙 _)
      (D.arrow (leOfHom h)) (D.hom_base_eq _ _) M
    exact (congrArg (· ≫ _) ((sheafHomologyIn n Y).map_id _).symm).trans this

/-- **The augmented system**, as algebras with modules. -/
def ringSystem (n : ℤ) :
    ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      Finset κ ⥤ RingModule k :=
  (FinsetComplex.augmentedSystem (D.points ⋙ Functor.curry.obj (sheafHomologyIn n X))
    (D.augmentation G ε n)).flip

/-- The component at the empty set is homology at the base of the pushforward. -/
def ringSystemEmptyIso (n : ℤ) :
    D.ringSystem G ε n ⋙ (CategoryTheory.evaluation (Finset κ) (RingModule k)).obj ∅ ≅
      G ⋙ Prod.sectR (HomotopyCategory.mk D.base.1) _ ⋙ sheafHomologyIn n Y :=
  (FinsetComplex.augmentedObjIsoEmpty (D.points ⋙ Functor.curry.obj (sheafHomologyIn n X))
    (G ⋙ (Functor.curry.obj (sheafHomologyIn n Y)).obj (HomotopyCategory.mk D.base.1)) ∅
      Finset.not_nonempty_empty : _)

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R)

omit R in
/-- The component at the empty set. -/
theorem ringSystem_obj_empty
    (M : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory) (n : ℤ) :
    ((D.ringSystem G ε n).obj M).obj ∅ =
      (sheafHomologyIn n Y).obj (HomotopyCategory.mk D.base.1, G.obj M) :=
  have h : FinsetComplex.augmentedObj (D.points ⋙ Functor.curry.obj (sheafHomologyIn n X))
      (G ⋙ (Functor.curry.obj (sheafHomologyIn n Y)).obj (HomotopyCategory.mk D.base.1)) ∅ =
        G ⋙ (Functor.curry.obj (sheafHomologyIn n Y)).obj (HomotopyCategory.mk D.base.1) :=
    dif_neg Finset.not_nonempty_empty
  congrArg (fun T : _ ⥤ RingModule k => T.obj M) h

include hR in
/-- The ring at the empty set of the system in degree zero is `H₀` of the algebra at the base. -/
theorem ring_empty (M : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory) :
    RingModule.ringFunctor.obj (((D.ringSystem G ε 0).obj M).obj ∅) =
      CommAlgCat.of k R.1.zeroHomology :=
  (congrArg RingModule.ring (D.ringSystem_obj_empty G ε M 0)).trans
    (sheafHomology_ring hR (G.obj M))

/-- The algebras of the system receive `H₀` of the algebra at the base. -/
def structureMap (M : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory)
    (s : Finset κ) :
    CommAlgCat.of k R.1.zeroHomology ⟶
      RingModule.ringFunctor.obj (((D.ringSystem G ε 0).obj M).obj s) :=
  eqToHom (D.ring_empty G ε hR M).symm ≫
    RingModule.ringFunctor.map (((D.ringSystem G ε 0).obj M).map
      (homOfLE (Finset.empty_subset s)))

theorem structureMap_map (M : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory)
    {s t : Finset κ} (h : s ⟶ t) :
    D.structureMap G ε hR M s ≫ RingModule.ringFunctor.map (((D.ringSystem G ε 0).obj M).map h) =
      D.structureMap G ε hR M t := by
  rw [structureMap, structureMap, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem structureMap_natural
    {M N : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory} (φ : M ⟶ N)
    (s : Finset κ) :
    D.structureMap G ε hR M s ≫
        RingModule.ringFunctor.map (((D.ringSystem G ε 0).map φ).app s) =
      D.structureMap G ε hR N s := by
  have key : ∀ (T : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      RingModule k)
      (_ : T = G ⋙ (Functor.curry.obj (sheafHomologyIn 0 Y)).obj (HomotopyCategory.mk D.base.1))
      (a : RingModule.ringFunctor.obj (T.obj M) = CommAlgCat.of k R.1.zeroHomology)
      (b : RingModule.ringFunctor.obj (T.obj N) = CommAlgCat.of k R.1.zeroHomology),
      eqToHom a.symm ≫ RingModule.ringFunctor.map (T.map φ) = eqToHom b.symm := by
    rintro _ rfl a b
    exact homologyAt_map_ring hR (G.map φ)
  have h := key (FinsetComplex.augmentedObj (D.points ⋙ Functor.curry.obj (sheafHomologyIn 0 X))
      (G ⋙ (Functor.curry.obj (sheafHomologyIn 0 Y)).obj (HomotopyCategory.mk D.base.1)) ∅)
    (dif_neg Finset.not_nonempty_empty) (D.ring_empty G ε hR M) (D.ring_empty G ε hR N)
  simp only [structureMap, Category.assoc]
  rw [← Functor.map_comp, ((D.ringSystem G ε 0).map φ).naturality, Functor.map_comp,
    ← Category.assoc]
  exact congrArg (· ≫ _) h

/-- **The augmented system of modules** over `H₀` of the algebra at the base. -/
def system :
    ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      Finset κ ⥤ ModuleCat.{u} R.1.zeroHomology where
  obj M := ((D.ringSystem G ε 0).obj M).toStructuredArrow _ RingModule.ringFunctor
      (D.structureMap G ε hR M) (fun h => D.structureMap_map G ε hR M h) ⋙
    RingModule.restrictModule _
  map {M N} φ :=
    { app := fun s => (RingModule.restrictModule _).map
        (StructuredArrow.homMk (((D.ringSystem G ε 0).map φ).app s)
          (D.structureMap_natural G ε hR φ s))
      naturality := fun s t h => by
        dsimp only [Functor.comp_map]
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ (StructuredArrow.ext _ _ (((D.ringSystem G ε 0).map φ).naturality h)) }
  map_id M := by
    ext s : 2
    refine Eq.trans (congrArg (RingModule.restrictModule _).map ?_)
      (CategoryTheory.Functor.map_id _ _)
    exact StructuredArrow.ext _ _ (congrArg (fun t => NatTrans.app t s)
      ((D.ringSystem G ε 0).map_id M))
  map_comp φ ψ := by
    ext s : 2
    refine Eq.trans (congrArg (RingModule.restrictModule _).map ?_)
      (CategoryTheory.Functor.map_comp _ _ _)
    exact StructuredArrow.ext _ _ (congrArg (fun t => NatTrans.app t s)
      ((D.ringSystem G ε 0).map_comp φ ψ))

end CoverPoints

end DerivedGeometry.Prestack

end

/-
Unions of marked discs in the parts of a covered marked surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.RefinedRepresentatives
import Canon.Bridge.Proofs.FactorizationHomology.Families.UnionRepresentatives
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFusion
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTupleCocones

/-!
# Representatives over a covered marked surface

A union of marked discs in a marked surface covered by disjoint parts is the union of its parts.
So the tuples of unions of marked discs of the parts are ordered as their unions, every union is
one of them, and the unions refine the tuples.

* `DiskFunctor.Representatives.reindex`: representatives along a surjection of indices.
* `FamPseudoOn.unionTuple`, `unionTuple_le_iff`, `surjective_unionTuple`: the unions.
* `FamPseudoOn.markedUnionRefinement`, `isFusion_markedUnionRefinement`: the refinement, by
  fusions.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

universe w

namespace DiskFunctor.Representatives

variable {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {P : C → Prop} {M : C}
  {I J : Type*} (R : Representatives P M I) (σ : J → I) (hσ : Function.Surjective σ)

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem eqToHom_incl {i i' : I} (e : i = i') :
    eqToHom (congrArg (fun l => (R.obj l).1) e) ≫ R.incl i' = R.incl i := by
  subst e
  exact Category.id_comp _

/-- Representatives along a surjection of indices. -/
def reindex : Representatives P M J where
  obj j := R.obj (σ j)
  incl j := R.incl (σ j)
  mono j := R.mono (σ j)
  rep D f := Function.surjInv hσ (R.rep D f)
  toRep D f := R.toRep D f ≫
    eqToHom (congrArg (fun i => (R.obj i).1) (Function.surjInv_eq hσ (R.rep D f)).symm)
  toRep_incl D f := by
    refine (Category.assoc _ _ _).trans ?_
    rw [R.eqToHom_incl (Function.surjInv_eq hσ (R.rep D f)).symm]
    exact R.toRep_incl D f
  exists_repHom {D D'} a f' f w := by
    obtain ⟨p, hp, hp'⟩ := R.exists_repHom a f' f w
    refine ⟨eqToHom (congrArg (fun i => (R.obj i).1) (Function.surjInv_eq hσ (R.rep D f))) ≫ p ≫
      eqToHom (congrArg (fun i => (R.obj i).1) (Function.surjInv_eq hσ (R.rep D' f')).symm), ?_, ?_⟩
    · simp [reassoc_of% hp]
    · rw [Category.assoc, Category.assoc,
        R.eqToHom_incl (Function.surjInv_eq hσ (R.rep D' f')).symm, hp']
      exact R.eqToHom_incl (Function.surjInv_eq hσ (R.rep D f))

end DiskFunctor.Representatives

namespace FamPseudoOn

variable {X : coveringClass.{w + 1}.Wide} [∀ j, Small.{w} (memberSurface X j).marked.surface]
  {U : CoveredSurface.{w + 1}} [Small.{w} U.marked.surface] {Φ : X ⟶ coveredSingle.obj U}
  (hi : ∀ l, Fam.Hom.index Φ.1 l = some (0 : Fin 1))
  (hc : IsCover fun l => (slot Φ.1 (hi l)).1)

variable (U) in
/-- The small copy of a marked surface, as the member of a family. -/
abbrev singleCopy (j : Fin (coveredSingle.obj U).fam.1) :
    ((coveredSingle.obj U).fam.2 j).surface ≃ₜ Shrink.{w} U.marked.surface :=
  markedCopy U

variable (Φ) in
/-- The union of a tuple of the parts. -/
abbrev unionTuple (t : ∀ l, MemberDiscs X l) : MarkedTuples (singleCopy U) :=
  tupleOfHom (singleCopy U) (tupleIncl (e := memberCopies X) t ≫ Φ)

include hi in
omit [Small.{w} U.marked.surface] in
theorem index_tupleIncl_comp (t : ∀ l, MemberDiscs X l) (l : Fin X.fam.1) :
    Fam.Hom.index (tupleIncl (e := memberCopies X) t ≫ Φ).1 l = some (0 : Fin 1) :=
  (Fam.Hom.index_comp (tupleIncl (e := memberCopies X) t).1 Φ.1 l).trans
    ((congrArg (fun o => o.bind (Fam.Hom.index Φ.1))
      (congrFun (index_tupleIncl (e := memberCopies X) t) l)).trans (hi l))

omit [Small.{w} U.marked.surface] in
theorem slot_tupleIncl_comp (t : ∀ l, MemberDiscs X l) (l : Fin X.fam.1)
    (h : Fam.Hom.index (tupleIncl (e := memberCopies X) t ≫ Φ).1 l = some (0 : Fin 1)) :
    slot (tupleIncl (e := memberCopies X) t ≫ Φ).1 h =
      restrictMarkedHom ⟨X.fam.2 l⟩ (pullOpens (memberCopies X l) (t l).1) ≫ slot Φ.1 (hi l) :=
  (slot_comp (tupleIncl (e := memberCopies X) t).1 Φ.1
    (congrFun (index_tupleIncl (e := memberCopies X) t) l) (hi l) h).trans
      (congrArg (· ≫ slot Φ.1 (hi l)) (slot_tupleIncl (e := memberCopies X) t l _))

include hi in
/-- The union of a tuple consists of the images of its members. -/
theorem mem_unionTuple_iff (t : ∀ l, MemberDiscs X l) (y : U.marked.surface) :
    y ∈ pullOpens (singleCopy U (0 : Fin 1)) (unionTuple Φ t (0 : Fin 1)).1 ↔
      ∃ l, ∃ x ∈ pullOpens (memberCopies X l) (t l).1,
        Surface.Hom.toContinuousMap (slot Φ.1 (hi l)).1 x = y := by
  refine (SetLike.ext_iff.1 (pullOpens_tupleOfHom (e := singleCopy U)
    (tupleIncl (e := memberCopies X) t ≫ Φ) (0 : Fin 1)) y).trans (mem_iUnion.trans ⟨fun ⟨⟨l, h⟩, x, hx⟩ => ⟨l, x.1, x.2, ?_⟩, fun ⟨l, x, hx, e⟩ =>
    ⟨⟨l, index_tupleIncl_comp hi t l⟩, ⟨x, hx⟩, ?_⟩⟩)
  · refine Eq.trans ?_ hx
    exact (congrArg (fun g : (tupleObj (e := memberCopies X) t).1.fam.2 l ⟶ U.marked =>
      Surface.Hom.toContinuousMap g.1 x) (slot_tupleIncl_comp hi t l h)).symm
  · refine Eq.trans ?_ e
    exact congrArg (fun g : (tupleObj (e := memberCopies X) t).1.fam.2 l ⟶ U.marked =>
      Surface.Hom.toContinuousMap g.1 ⟨x, hx⟩) (slot_tupleIncl_comp hi t l _)

include hi hc in
/-- The unions are ordered as the tuples. -/
theorem unionTuple_le_iff {t t' : ∀ l, MemberDiscs X l} :
    unionTuple Φ t ≤ unionTuple Φ t' ↔ t ≤ t' := by
  refine ⟨fun h l => ((memberCopies X l).surjective.preimage_subset_preimage_iff).1 fun x hx => ?_,
    fun h => ?_⟩
  · obtain ⟨m, x', hx', e⟩ := (mem_unionTuple_iff hi t' _).1
      (preimage_mono (f := singleCopy U (0 : Fin 1)) (h (0 : Fin 1))
        ((mem_unionTuple_iff hi t (Surface.Hom.toContinuousMap (slot Φ.1 (hi l)).1 x)).2
          ⟨l, x, hx, rfl⟩))
    obtain rfl := hc.eq_of_eq e
    exact mem_of_eq_of_mem (Surface.Hom.injective (slot Φ.1 (hi m)).1 e).symm hx'
  · obtain ⟨a, ha⟩ := exists_tupleHom (e := memberCopies X) h
    exact tupleOfHom_le a (tupleIncl (e := memberCopies X) t' ≫ Φ) _
      (by rw [← Category.assoc, ha])

include hi hc in
/-- Every union of marked discs in the surface is the union of a tuple. -/
theorem surjective_unionTuple : Function.Surjective (unionTuple Φ) := fun s => by
  obtain ⟨k, P, φ, hP, hd, hcov⟩ := (s (0 : Fin 1)).2.2
  let O : Opens U.marked.surface := pullOpens (singleCopy U (0 : Fin 1)) (s (0 : Fin 1)).1
  let g (a : Fin k) : P a ⟶ U.marked := φ a ≫ restrictMarkedHom U O
  have hg : ∀ a, range (Surface.Hom.toContinuousMap (g a).1) ⊆ (O : Set U.marked.surface) := fun a => by
    rintro _ ⟨z, rfl⟩
    exact (Surface.Hom.toContinuousMap (φ a).1 z).2
  have hPd : ∀ a, (P a).IsDiskUnion := fun a =>
    ⟨1, fun _ => P a, fun _ => 𝟙 _, fun _ => hP a,
      fun b b' h => absurd (Subsingleton.elim b b') h,
      eq_univ_of_forall fun x => mem_iUnion.2 ⟨0, x, rfl⟩⟩
  have hpre : ∀ a, IsPreconnected (range (Surface.Hom.toContinuousMap (g a).1)) := fun a => by
    have key : ∀ (S : Surface.{w + 1} false) (_ : S = Surface.plane.{w + 1} false)
        (f : S ⟶ U.marked.surface), IsPreconnected (range (Surface.Hom.toContinuousMap f)) := by
      rintro _ rfl f
      exact DiskCover.isPreconnected_range_comp (Surface.Hom.toContinuousMap f).continuous
    exact key _ (by rcases hP a with e | e <;> rw [e] <;> rfl) _
  let I (l : Fin X.fam.1) := {a : Fin k // range (Surface.Hom.toContinuousMap (g a).1) ⊆
    range (Surface.Hom.toContinuousMap (slot Φ.1 (hi l)).1)}
  choose f hf using fun l (a : I l) => exists_markedFactor (slot Φ.1 (hi l)) (g a.1) a.2
  have hfv : ∀ l a z, Surface.Hom.toContinuousMap (slot Φ.1 (hi l)).1
      (Surface.Hom.toContinuousMap (f l a).1 z) = Surface.Hom.toContinuousMap (g a.1).1 z :=
    fun l a z => congrArg (fun h : P a.1 ⟶ U.marked => Surface.Hom.toContinuousMap h.1 z) (hf l a)
  let O' (l : Fin X.fam.1) : Opens (X.fam.2 l).surface :=
    ⟨Surface.Hom.toContinuousMap (slot Φ.1 (hi l)).1 ⁻¹' SetLike.coe O,
      O.2.preimage (Surface.Hom.toContinuousMap (slot Φ.1 (hi l)).1).continuous⟩
  have hO' : ∀ l, (O' l : Set (X.fam.2 l).surface) =
      ⋃ a : I l, range (Surface.Hom.toContinuousMap (f l a).1) := fun l => by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun a => ?_)
    · obtain ⟨a, z, hz⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ (⟨_, hx⟩ : O)))
      have hz' : Surface.Hom.toContinuousMap (g a).1 z =
          Surface.Hom.toContinuousMap (slot Φ.1 (hi l)).1 x := congrArg Subtype.val hz
      refine mem_iUnion.2 ⟨⟨a, (hpre a).subset_isClopen (hc.isClopen_range l)
        ⟨_, ⟨z, rfl⟩, ⟨x, hz'.symm⟩⟩⟩, z, ?_⟩
      exact Surface.Hom.injective (slot Φ.1 (hi l)).1 ((hfv l ⟨a, _⟩ z).trans hz')
    · rintro _ ⟨z, rfl⟩
      change _ ∈ Surface.Hom.toContinuousMap (slot Φ.1 (hi l)).1 ⁻¹' SetLike.coe O
      exact mem_preimage.2 (mem_of_eq_of_mem (hfv l a z) (hg a.1 (mem_range_self z)))
  have hmem : ∀ l, pullOpens (memberCopies X l) ⟨memberCopies X l '' O' l,
      (memberCopies X l).isOpenMap _ (O' l).2⟩ = O' l := fun l =>
    Opens.ext ((memberCopies X l).injective.preimage_image _)
  let j (l : Fin X.fam.1) : MemberDiscs X l :=
    ⟨⟨memberCopies X l '' O' l, (memberCopies X l).isOpenMap _ (O' l).2⟩, by
      rw [hmem l]
      refine ⟨fun q hq => (s (0 : Fin 1)).2.1 _ (((slot Φ.1 (hi l)).2 q).2 hq),
        isDiskUnion_restrictMarked_iUnion (D := fun a : I l => P a.1) (fun a => hPd a.1)
          (Y := memberSurface X l) (f l) (fun a a' hne => disjoint_left.2 ?_) _ (hO' l)⟩
      rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
      exact disjoint_left.1 (hd fun e => hne (Subtype.ext e)) ⟨z, rfl⟩
        ⟨z', Subtype.ext (((hfv l a' z').symm.trans (congrArg _ hz')).trans (hfv l a z))⟩⟩
  refine ⟨j, funext fun i => ?_⟩
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine Subtype.ext (Opens.ext ?_)
  refine (singleCopy U (0 : Fin 1)).surjective.preimage_injective (Set.ext fun y => ?_)
  refine (mem_unionTuple_iff hi j y).trans ⟨fun ⟨l, x, hx, e⟩ => ?_, fun hy => ?_⟩
  · rw [hmem l] at hx
    exact mem_of_eq_of_mem e.symm hx
  · obtain ⟨l, x, rfl⟩ := hc.exists_eq y
    exact ⟨l, x, (hmem l).symm ▸ hy, rfl⟩

/-- The unions of tuples represent the families of marked discs over the surface. -/
def markedUnionReps : DiskFunctor.Representatives
    (coveringClass.{w + 1}.HasMembers MarkedPointSurface.IsDiskUnion) (coveredSingle.obj U)
      (∀ l, MemberDiscs X l) :=
  (markedTupleRepresentatives (singleCopy U)).reindex (unionTuple Φ) (surjective_unionTuple hi hc)

/-- The unions of tuples refine the tuples. -/
def markedUnionRefinement : DiskFunctor.Refinement (markedTupleRepresentatives (memberCopies X))
    (markedUnionReps hi hc) Φ where
  hom t := (exists_toTuple (e := singleCopy U) (tupleIncl (e := memberCopies X) t ≫ Φ)).choose
  hom_incl t :=
    (exists_toTuple (e := singleCopy U) (tupleIncl (e := memberCopies X) t ≫ Φ)).choose_spec
  exists_lift a w := exists_tupleHom
    ((unionTuple_le_iff hi hc).1 ((markedTuples_le_iff _ _).2 ⟨a, w⟩))
  exists_push b w := exists_tupleHom
    ((unionTuple_le_iff hi hc).2 ((markedTuples_le_iff _ _).2 ⟨b, w⟩))

/-- The morphism of a tuple to its union is a fusion. -/
theorem isFusion_markedUnionRefinement (t : ∀ l, MemberDiscs X l) :
    IsFusion ((markedUnionRefinement hi hc).hom t).1 := by
  let a := (markedUnionRefinement hi hc).hom t
  have hw : a ≫ tupleIncl (e := singleCopy U) (unionTuple Φ t) =
      tupleIncl (e := memberCopies X) t ≫ Φ := (markedUnionRefinement hi hc).hom_incl t
  have hidx : ∀ l, Fam.Hom.index a.1 l = some (0 : Fin 1) := fun l =>
    (index_comp_tupleIncl a l).symm.trans ((congrArg (fun F : (tupleObj (e := memberCopies X) t).1 ⟶
      coveredSingle.obj U => Fam.Hom.index F.1 l) hw).trans (index_tupleIncl_comp hi t l))
  refine ⟨fun l => ⟨_, hidx l⟩, fun i y => ?_⟩
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨l, x, hx, e⟩ := (mem_unionTuple_iff hi t y.1).1 y.2
  refine ⟨l, hidx l, ⟨x, hx⟩, Subtype.ext ?_⟩
  have h₁ : Fam.Hom.index (a.1 ≫ (tupleIncl (e := singleCopy U) (unionTuple Φ t)).1) l =
      some (0 : Fin 1) := (index_comp_tupleIncl a l).trans (hidx l)
  have key := ((slot_comp a.1 (tupleIncl (e := singleCopy U) (unionTuple Φ t)).1 (hidx l)
    (congrFun (index_tupleIncl (e := singleCopy U) (unionTuple Φ t)) (0 : Fin 1)) h₁).symm.trans
    (slot_congr (congrArg Subtype.val hw) h₁ (index_tupleIncl_comp hi t l))).trans
      (slot_tupleIncl_comp hi t l _)
  replace key := (congrArg (slot a.1 (hidx l) ≫ ·) (slot_tupleIncl (e := singleCopy U)
    (unionTuple Φ t) (0 : Fin 1) _).symm).trans key
  exact (congrArg (fun h : (tupleObj (e := memberCopies X) t).1.fam.2 l ⟶ U.marked =>
    Surface.Hom.toContinuousMap h.1 ⟨x, hx⟩) key).trans e

end FamPseudoOn

end FactorizationHomology.Bridge

end

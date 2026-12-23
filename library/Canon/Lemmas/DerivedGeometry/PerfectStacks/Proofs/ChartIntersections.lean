import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeCharts
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicOpens
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Proofs.PushforwardCriterion

/-!
# Intersections of two charts of a cover

For two dg points of a cover by affine charts with pushforwards read at the intersections, as
`SchemeCharts` provides, homology that vanishes at either point vanishes at the intersection.  So
the restrictions commute on sheaves with zero restriction, and a pushforward restricts to zero at
another chart exactly when its module is torsion for finitely many elements.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.exists_overlap`: the point of the intersection.
* `DerivedGeometry.PerfectStacks.isZero_restriction_pushforward`: restrictions commute.
* `DerivedGeometry.PerfectStacks.exists_torsion_criterion`: pushforwards killed by a restriction.
-/

universe w u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry

namespace Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {P Q : Set (Y.points _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
  (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q)
  {y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {hyP : y ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
    {w | w.1.1 ∈ P}).obj (op ⦋0⦌)}
  (hy : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
    (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ P} : SSet.{u + 1})) ⟨y, hyP⟩)
  {hzQ : z ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
    {w | w.1.1 ∈ Q}).obj (op ⦋0⦌)}
  (hz : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
    (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ Q} : SSet.{u + 1})) ⟨z, hzQ⟩)

include hP hQ hy hz in
/-- Vanishing of homology in one degree passes to an affine open inside an affine open. -/
theorem homologyVanishes_of_open_edge (e : SSet.Edge y z) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {n : ℤ} (h : ∀ a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((valueTuple Y F z).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨S, hS⟩ : ∃ S, (dgPoints.algebra Y).app _ z = algebraVertex S :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  let d := e.map (dgPoints.algebra Y)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (R := R) (S := S)
    (SSet.Edge.mk d.edge (d.src_eq.trans hR) (d.tgt_eq.trans hS))
  exact homologyVanishes_of_flatEdge F e (isFlatMap_of_edge hP hQ hy hz e hφ.symm) hφ.symm h

end Prestack

namespace PerfectStacks

open Prestack

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k} {ι : Type w}
  {c : ι → (dgPoints X : SSet.{u + 1}) _⦋0⦌}
  {G : ∀ i, (underlying (modProj ((dgPoints.algebra X).app _ (c i))) : SSet.{u + 1}) ⟶ QCoh X}
  (hc : ∀ i, IsAffineOpenPoint X (c i).1.1)
  (hread : ∀ (i : ι) {P Q : Set (X.points _⦋0⦌)}
    (_ : IsZariskiOpen (animatedAlgebras.piZero k) X.proj P)
    (hy : (c i).1.1 ∈ (InfinityCat.fullSubcomplex X.points P).obj (op ⦋0⦌))
    (_ : IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex X.points P : SSet.{u + 1})) ⟨(c i).1.1, hy⟩)
    (_ : IsZariskiOpen (animatedAlgebras.piZero k) X.proj Q)
    {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (hz : z.1.1 ∈ (InfinityCat.fullSubcomplex X.points Q).obj (op ⦋0⦌))
    (_ : IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex X.points Q : SSet.{u + 1})) ⟨z.1.1, hz⟩),
    ∃ (w : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
      (hw : w ∈ (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
        {x | x.1.1 ∈ P ∩ Q}).obj (op ⦋0⦌)),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
        {x | x.1.1 ∈ P ∩ Q} : SSet.{u + 1})) ⟨w, hw⟩ ∧
      ∀ b n, (∀ a, ((valueTuple X ((G i).app _ b) z).obj a).toDGModule.HomologyVanishes n) ↔
        ∀ a, ((valueTuple X ((G i).app _ b) w).obj a).toDGModule.HomologyVanishes n)

include hc hread in
/-- Two charts of the cover have a point on which their pushforwards are read, strongly initial in
their intersection. -/
theorem exists_intersection (i j : ι) :
    ∃ (P P' : Set (X.points _⦋0⦌)) (w : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
      (hi : c i ∈ (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
        {x | x.1.1 ∈ P}).obj (op ⦋0⦌))
      (hj : c j ∈ (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
        {x | x.1.1 ∈ P'}).obj (op ⦋0⦌))
      (hw : w ∈ (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
        {x | x.1.1 ∈ P ∩ P'}).obj (op ⦋0⦌)),
      IsZariskiOpen (animatedAlgebras.piZero k) X.proj P ∧
      IsZariskiOpen (animatedAlgebras.piZero k) X.proj P' ∧
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
        {x | x.1.1 ∈ P} : SSet.{u + 1})) ⟨c i, hi⟩ ∧
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
        {x | x.1.1 ∈ P'} : SSet.{u + 1})) ⟨c j, hj⟩ ∧
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
        {x | x.1.1 ∈ P ∩ P'} : SSet.{u + 1})) ⟨w, hw⟩ ∧
      Nonempty (SSet.Edge (c i) w) ∧ Nonempty (SSet.Edge (c j) w) ∧
      ∀ b n, (∀ a, ((valueTuple X ((G i).app _ b) (c j)).obj a).toDGModule.HomologyVanishes n) ↔
        ∀ a, ((valueTuple X ((G i).app _ b) w).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨P, hP, hiP, hi⟩ := hc i
  obtain ⟨P', hP', hjP, hj⟩ := hc j
  obtain ⟨w, hw, hwi, hG⟩ := hread i hP hiP hi hP' hjP hj
  obtain ⟨hi', hii⟩ := isStronglyInitial_dgPoints_of_open (isEquivalence_toAnimated k) hP hiP hi
  obtain ⟨hj', hjj⟩ := isStronglyInitial_dgPoints_of_open (isEquivalence_toAnimated k) hP' hjP hj
  have hwm : w.1.1 ∈ P ∩ P' := (vertex_mem_fullSubcomplex_iff _).1 hw
  obtain ⟨e⟩ := hii.nonempty_edge ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hwm.1⟩
  obtain ⟨e'⟩ := hjj.nonempty_edge ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hwm.2⟩
  exact ⟨P, P', w, hi', hj', hw, hP, hP', hii, hjj, hwi,
    ⟨e.map (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) _).ι⟩,
    ⟨e'.map (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) _).ι⟩, hG⟩

include hc hread in
/-- **The overlap of two charts** keeps the vanishing at either chart, and detects it at the second
for pushforwards from the first. -/
theorem exists_overlap (i j : ι) : ∃ w : (dgPoints X : SSet.{u + 1}) _⦋0⦌,
    (∀ F n, (∀ a, ((valueTuple X F (c i)).obj a).toDGModule.HomologyVanishes n) →
      ∀ a, ((valueTuple X F w).obj a).toDGModule.HomologyVanishes n) ∧
    (∀ F n, (∀ a, ((valueTuple X F (c j)).obj a).toDGModule.HomologyVanishes n) →
      ∀ a, ((valueTuple X F w).obj a).toDGModule.HomologyVanishes n) ∧
    ∀ b n, (∀ a, ((valueTuple X ((hoFunctor.map (G i)).toFunctor.obj b).as.as w).obj
        a).toDGModule.HomologyVanishes n) →
      ∀ a, ((valueTuple X ((hoFunctor.map (G i)).toFunctor.obj b).as.as (c j)).obj
        a).toDGModule.HomologyVanishes n := by
  obtain ⟨P, P', w, _, _, _, hP, hP', hi, hj, hw, ⟨e⟩, ⟨e'⟩, hG⟩ :=
    exists_intersection hc hread i j
  exact ⟨w, fun F n => homologyVanishes_of_open_edge hP (hP.inter hP') hi hw e F,
    fun F n => homologyVanishes_of_open_edge hP' (hP.inter hP') hj hw e' F,
    fun b n => (hG b.as.as n).2⟩

include hc hread in
/-- **Restrictions commute**: a sheaf zero at one chart, restricted to another and pushed forward,
is still zero there. -/
theorem isZero_restriction_pushforward
    [∀ i, (hoFunctor.map (G i)).toFunctor.Full] [∀ i, (hoFunctor.map (G i)).toFunctor.Faithful]
    (adj : ∀ i, (hoFunctor.map (underlyingEvaluation X (c i))).toFunctor ⊣
      (hoFunctor.map (G i)).toFunctor)
    (i j : ι) (M : hoFunctor.obj (QCoh X : SSet.{u + 1}))
    (hM : IsZero ((hoFunctor.map (underlyingEvaluation X (c j))).toFunctor.obj M)) :
    IsZero ((hoFunctor.map (underlyingEvaluation X (c j))).toFunctor.obj
      ((hoFunctor.map (G i)).toFunctor.obj
        ((hoFunctor.map (underlyingEvaluation X (c i))).toFunctor.obj M))) := by
  have hst := isStableCategory_underlying_modProj (v := (dgPoints.algebra X).app _ (c j))
  let := hoPreadditive hst
  obtain ⟨P, P', w, _, _, _, hP, hP', hi, hj, hw, ⟨e⟩, ⟨e'⟩, hG⟩ :=
    exists_intersection hc hread i j
  exact Prestack.isZero_evaluation_pushforward hP (hP.inter hP') hi hw e (adj i)
    (fun b n => hG b.as.as n) hP' hj e' M hM

include hc hread in
/-- **A pushforward restricts to zero at another chart** exactly when its module is torsion for
finitely many elements of `H₀`. -/
theorem exists_torsion_criterion
    [∀ i, (hoFunctor.map (G i)).toFunctor.Full] [∀ i, (hoFunctor.map (G i)).toFunctor.Faithful]
    (adj : ∀ i, (hoFunctor.map (underlyingEvaluation X (c i))).toFunctor ⊣
      (hoFunctor.map (G i)).toFunctor)
    (i j : ι) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra X).app _ (c i) = algebraVertex R) :
    ∃ S : Finset R.1.zeroHomology,
      ∀ (x : (underlying (modProj ((dgPoints.algebra X).app _ (c i))) : SSet.{u + 1}) _⦋0⦌)
        (M : SemifreeModule R.1.obj), tupleOf x.1.1 = oneTuple R M →
        (IsZero ((hoFunctor.map (underlyingEvaluation X (c j))).toFunctor.obj
          ((hoFunctor.map (G i)).toFunctor.obj (hoObj x))) ↔
          ∀ n, ∀ d ∈ S, ∀ m : M.toDGModule.homology n, ∃ N : ℕ, d ^ N • m = 0) := by
  have hst := isStableCategory_underlying_modProj (v := (dgPoints.algebra X).app _ (c j))
  let := hoPreadditive hst
  obtain ⟨P, P', w, _, _, _, hP, hP', hi, hj, hw, ⟨e⟩, ⟨e'⟩, hG⟩ :=
    exists_intersection hc hread i j
  exact Prestack.exists_isZero_criterion hP (hP.inter hP') hi hw e (adj i)
    (fun b n => hG b.as.as n) hR

end PerfectStacks

end DerivedGeometry

end

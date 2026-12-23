import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.ModuleDescentGround
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DegreeZeroPullbackOfHomology
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointBaseChange
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout

/-!
# Degree-zero pullbacks from an affine scheme

A sheaf on the point `Spec k` is a complex of `k`-modules.  When it is connective, its degree-zero
pullback to a family of `k`-algebras is the natural descent datum of the `k`-module `H₀`: the base
changes of this module, with the canonical isomorphisms.

## Main results

* `DerivedGeometry.Prestack.isDegreeZeroPullback_groundDatum_of_initial`: any prestack with an
  initial dg point.
* `DerivedGeometry.Prestack.isDegreeZeroPullback_groundDatum`: the point.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace LinearMap.IsSemilinearBaseChange

variable {R S S' A M D N N' O O' : Type*} [CommRing R] [CommRing S] [CommRing S'] [CommRing A]
  [AddCommGroup M] [Module R M] [AddCommGroup D] [Module A D] [AddCommGroup N] [Module S N]
  [AddCommGroup O] [Module S O] [AddCommGroup O'] [Module S' O'] {χ : R →+* S}
  {f : M →ₛₗ[χ] N} {g : M →ₛₗ[χ] O}

/-- Equivalences with one base change are compatible with the maps under `M`. -/
theorem equivOfBaseChange_comp [AddCommGroup N'] [Module S N'] {f' : M →ₛₗ[χ] N'}
    (hf : f.IsSemilinearBaseChange) (hf' : f'.IsSemilinearBaseChange)
    (hg : g.IsSemilinearBaseChange) {θ : N →ₗ[S] N'} (h : ∀ m, θ (f m) = f' m) (n : N) :
    hf'.equivOfBaseChange hg (θ n) = hf.equivOfBaseChange hg n :=
  DFunLike.congr_fun (hf.hom_ext (g := (hf'.equivOfBaseChange hg).toLinearMap.comp θ)
    (g' := (hf.equivOfBaseChange hg).toLinearMap) fun m =>
      (congrArg (hf'.equivOfBaseChange hg) (h m)).trans ((hf'.equivOfBaseChange_apply hg m).trans
        (hf.equivOfBaseChange_apply hg m).symm)) n

/-- Equivalences with base changes to two rings are compatible with the maps under `M`. -/
theorem equivOfBaseChange_natural [AddCommGroup N'] [Module S' N'] {χ' : R →+* S'}
    {f' : M →ₛₗ[χ'] N'} {g' : M →ₛₗ[χ'] O'} (hf : f.IsSemilinearBaseChange)
    (hf' : f'.IsSemilinearBaseChange) (hg : g.IsSemilinearBaseChange)
    (hg' : g'.IsSemilinearBaseChange) {α : R →+* A} {i : M →ₛₗ[α] D}
    (hi : i.IsSemilinearBaseChange) {p : A →+* S} {p' : A →+* S'} {ψ : S →+* S'}
    (hp : p' = ψ.comp p) {j : D →ₛₗ[p] N} {j' : D →ₛₗ[p'] N'} (hj : ∀ m, j (i m) = f m)
    (hj' : ∀ m, j' (i m) = f' m) {γ : O →ₛₗ[ψ] O'} (hγ : ∀ m, γ (g m) = g' m) (d : D) :
    hf'.equivOfBaseChange hg' (j' d) = γ (hf.equivOfBaseChange hg (j d)) :=
  DFunLike.congr_fun (hi.hom_ext
    (g := (hf'.equivOfBaseChange hg').toLinearMap.compAlong j' (RingHom.id_comp _).symm)
    (g' := γ.compAlong ((hf.equivOfBaseChange hg).toLinearMap.compAlong j
      (RingHom.id_comp _).symm) hp) fun m => by
    refine (congrArg (hf'.equivOfBaseChange hg') (hj' m)).trans
      ((hf'.equivOfBaseChange_apply hg' m).trans ((hγ m).symm.trans (congrArg γ ?_)))
    exact (hf.equivOfBaseChange_apply hg m).symm.trans
      (congrArg (hf.equivOfBaseChange hg) (hj m).symm)) d

end LinearMap.IsSemilinearBaseChange

namespace DerivedGeometry

open TuplePoints

variable {k : Type u} [CommRing k] {ι : Type (u + 1)}

/-- **The natural descent datum of a module over the ground ring** is the pullback of every functor
of modules with base change that is, at an initial point, the base change of this module. -/
theorem TuplePoints.exists_groundEquiv {B Y A : SSet.{u + 1}} [Quasicategory A]
    {π : B ⟶ nerve (CommAlgCat.{u} k)} {q : Y ⟶ B} [Fact (leftFibrations q)]
    (v : ι → Y _⦋0⦌) (t : A ⟶ Y)
    (H : ((truncation 2).obj A).HomotopyCategory ⥤ RingModule k)
    (ρ : (hoFunctor.map t).toFunctor ⋙ pointRingFunctor π q ≅ H ⋙ RingModule.ringFunctor)
    (hbc : ∀ {w w' : A _⦋0⦌} (E : SSet.Edge w w'),
      (RingModule.Hom.semilinear (H.map (homMk E.toTruncated))).IsSemilinearBaseChange)
    {g : A _⦋0⦌} (hg : IsStronglyInitial g) {V : ModuleCat.{u} k}
    {s : V →ₛₗ[algebraMap k (pointRing π q (t.app _ g))] pointModule t H ρ g}
    (hs : s.IsSemilinearBaseChange) :
    ∃ φ : ∀ (i : ι) (w : A _⦋0⦌) (x : PointOver v i (t.app _ w)),
        ((ModuleCat.extendScalars (projectionMap π q v x)).obj ((groundDatum π q v V).obj i) :
          ModuleCat.{u} _) ≃ₗ[pointRing π q (t.app _ w)] pointModule t H ρ w,
      (∀ i i' w x y m, φ i' w y (((groundDatum π q v V).iso i i' (t.app _ w) x y).hom m) =
        φ i w x m) ∧
      ∀ (i : ι) (w w' : A _⦋0⦌) (E : SSet.Edge w w') (x : PointOver v i (t.app _ w))
        (x' : PointOver v i (t.app _ w')) (e : SSet.Edge x.1 x'.1),
        (atlasMap v i).app _ e.edge = (E.map t).edge → ∀ m,
          φ i w' x' (ModuleCat.oneTmul (projectionMap π q v x') ((groundDatum π q v V).obj i) m) =
            (H.map (homMk E.toTruncated)).map (φ i w x
              (ModuleCat.oneTmul (projectionMap π q v x) ((groundDatum π q v V).obj i) m)) := by
  let c : ∀ w : A _⦋0⦌, hoObj g ⟶ hoObj w := fun w => homMk (hg.nonempty_edge w).some.toTruncated
  have hr : ∀ {w w' : A _⦋0⦌} (d : hoObj w ⟶ hoObj w'),
      algebraMap k (pointRing π q (t.app _ w')) = (classRingMap π q t d).comp (algebraMap k _) :=
    fun d => RingHom.ext fun r => (AlgHom.commutes (CommAlgCat.Hom.hom _) r).symm
  let b : ∀ w, V →ₛₗ[algebraMap k (pointRing π q (t.app _ w))] pointModule t H ρ w := fun w =>
    (classModuleMap t H ρ (c w)).compAlong s (hr (c w))
  have hb : ∀ w, (b w).IsSemilinearBaseChange := fun w =>
    (isSemilinearBaseChange_classModuleMap t H ρ hbc (c w)).compAlong hs _
  have hbE : ∀ {w w' : A _⦋0⦌} (d : hoObj w ⟶ hoObj w') (m : V),
      classModuleMap t H ρ d (b w m) = b w' m := fun {w w'} d m =>
    ((congrArg (fun e => classModuleMap t H ρ e (s m)) (hg.hom_eq (c w') (c w ≫ d))).trans
      (classModuleMap_comp t H ρ (c w) d (s m))).symm
  have ht : ∀ (i : ι) (w : A _⦋0⦌) (x : PointOver v i (t.app _ w)),
      ((ModuleCat.oneTmul (projectionMap π q v x) _).compAlong
        (ModuleCat.oneTmul (algebraMap k _) V)
        (algebraMap_eq_comp_projectionMap π q v x)).IsSemilinearBaseChange := fun i w x =>
    (ModuleCat.isSemilinearBaseChange_oneTmul _ _).compAlong
      (ModuleCat.isSemilinearBaseChange_oneTmul _ V) _
  refine ⟨fun i w x => (ht i w x).equivOfBaseChange (hb w), fun i i' w x y =>
    (ht i w x).equivOfBaseChange_comp (ht i' w y) (hb w)
      (θ := ((groundDatum π q v V).iso i i' (t.app _ w) x y).hom.hom)
        (groundDatum_glue π q v V
          (⟨(t.app _ w, x.1, y.1), x.2, y.2⟩ : (overlap v i i' : SSet.{u + 1}) _⦋0⦌)),
    fun i w w' E x x' e he => ?_⟩
  refine (ht i w x).equivOfBaseChange_natural (ht i w' x') (hb w) (hb w')
    (ModuleCat.isSemilinearBaseChange_oneTmul (algebraMap k _) V) ?_
      (j := ModuleCat.oneTmul (projectionMap π q v x) _)
      (j' := ModuleCat.oneTmul (projectionMap π q v x') _)
      (fun _ => rfl) (fun _ => rfl) (γ := classModuleMap t H ρ (homMk E.toTruncated)) (hbE _)
  have hE : classRingMap π q t (homMk E.toTruncated) = (pointMap π q (E.map t)).hom.toRingHom :=
    congrArg (fun f : pointRing π q (t.app _ w) ⟶ pointRing π q (t.app _ w') => f.hom.toRingHom)
      (pointRingFunctor_map_homMk π q (E.map t))
  rw [hE]
  exact projectionMap_comp π q v e (E.map t) he

namespace Prestack

variable [Algebra ℚ k]

/-- On a prestack with an initial dg point, let the homology in degree zero of a connective sheaf be
there the base change of a `k`-module.  Then the natural descent datum of this module is the
degree-zero pullback of the sheaf to every family of points. -/
theorem isDegreeZeroPullback_groundDatum_of_initial {Y : Prestack k}
    {g : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hg : IsStronglyInitial g)
    {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hF : F ∈ connectiveSheaves Y) {V : ModuleCat.{u} k}
    {s : V →ₛₗ[algebraMap k (pointRing (animatedAlgebras.piZero k) Y.proj
        ((dgPoints.point Y).app _ g))]
      TuplePoints.pointModule (dgPoints.point Y) (sheafPointHomology F) (sheafPointRingIso F) g}
    (hs : s.IsSemilinearBaseChange) (v : ι → Y.points _⦋0⦌) :
    IsDegreeZeroPullback Y v F (groundDatum (animatedAlgebras.piZero k) Y.proj v V) := by
  have := quasicategory_dgPoints Y
  obtain ⟨φ, h₁, h₂⟩ := TuplePoints.exists_groundEquiv v (dgPoints.point Y) (sheafPointHomology F)
    (sheafPointRingIso F) (fun E => by
      rw [sheafPointHomology_map_homMk]
      exact isSemilinearBaseChange_sheafEdge F E (hF _)) hg hs
  exact isDegreeZeroPullback_of_pointEquiv φ h₁ h₂

/-- The homology in degree zero of a module over a dg algebra, as a module over the ground ring. -/
abbrev groundHomology {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (N : SemifreeModule R.1.obj) : ModuleCat.{u} k :=
  (ModuleCat.restrictScalars (algebraMap k R.1.zeroHomology)).obj
    (ModuleCat.of _ (N.toDGModule.homology 0))

/-- Let a prestack have an initial dg point whose homology in degree zero is the ground ring.  Then
a connective sheaf with the module `N` there has the natural descent datum of `H₀(N)` as its
degree-zero pullback to every family of points. -/
theorem isDegreeZeroPullback_groundDatum {Y : Prestack k} {g : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hg : IsStronglyInitial g) (hk : Function.Bijective
      (algebraMap k (algebraOf ((dgPoints.algebra Y).app _ g)).1.zeroHomology))
    {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hF : F ∈ connectiveSheaves Y)
    {N : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ g)).1.obj}
    (hN : valueTuple Y F g = oneTuple _ N) (v : ι → Y.points _⦋0⦌) :
    IsDegreeZeroPullback Y v F
      (groundDatum (animatedAlgebras.piZero k) Y.proj v (groundHomology N)) := by
  have h : (⟨algebraOf ((dgPoints.algebra Y).app _ g), N⟩ : SemifreePair k) = sheafPair F g :=
    SemifreePair.tuple_injective (hN.symm.trans (tuple_sheafPair F g).symm)
  have hr : ∀ {X X' : SemifreePair k} (h : X = X') (r : k) n, SemifreePair.homologyEquivOfEq h
      (algebraMap k X.ringHomology.ring r • n) = algebraMap k X'.ringHomology.ring r •
        SemifreePair.homologyEquivOfEq h n := by
    rintro X _ rfl r n
    rfl
  let s : groundHomology N →ₛₗ[algebraMap k (pointRing (animatedAlgebras.piZero k) Y.proj
      ((dgPoints.point Y).app _ g))] TuplePoints.pointModule (dgPoints.point Y)
        (sheafPointHomology F) (sheafPointRingIso F) g :=
    { toFun := SemifreePair.homologyEquivOfEq h
      map_add' := map_add (SemifreePair.homologyEquivOfEq h)
      map_smul' := fun r n => (hr h r n).trans (congrArg
        (fun a : (sheafPair F g).ringHomology.ring => a • SemifreePair.homologyEquivOfEq h n)
          (AlgHom.commutes ((sheafPointRingIso F).hom.app (hoObj g)).hom r).symm) }
  have hb : Function.Bijective (algebraMap k (pointRing (animatedAlgebras.piZero k) Y.proj
      ((dgPoints.point Y).app _ g))) :=
    (congrArg Function.Bijective (funext fun r => (dgPoints.pointRingEquiv g).commutes r)).mp
      ((dgPoints.pointRingEquiv g).bijective.comp hk)
  exact isDegreeZeroPullback_groundDatum_of_initial hg hF (s := s)
    (.of_bijective hb (SemifreePair.homologyEquivOfEq h).bijective) v

end Prestack

end DerivedGeometry

end

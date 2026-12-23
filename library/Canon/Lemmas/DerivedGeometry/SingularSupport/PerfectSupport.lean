import Canon.DerivedGeometry.PerfectStack
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells.Induction
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport
import Canon.Lemmas.DerivedGeometry.SingularSupport.MapSupport
import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroSection

/-!
# Perfect modules have their singular support in the zero section

Over an algebra that is coherent over itself and has Noetherian homology of degree zero, the
semifree modules on finitely many generators, and so the perfect modules, are coherent; their
singular support lies in the zero section, as that of a free module does and cones and retracts
keep it there.  So on a prestack whose smooth affines have such algebras the perfect sheaves are
coherent with singular support in every condition containing the zero sections.

## Main results

* `DerivedGeometry.SemifreeModule.isCoherent_and_mapSupport_subset_of_finite`;
* `DerivedGeometry.SemifreeModule.isCoherent_and_mapSupport_subset_of_isPerfect`;
* `DerivedGeometry.Prestack.mem_supportedCoherent_of_isPerfectObject`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreeModule

variable {R : CommDGAlgCat.{u} k}

/-- The unit is coherent when the algebra is coherent over itself. -/
theorem isCoherent_unit (h : (DGModule.self R.obj).IsCoherent) :
    (unit R.obj).toDGModule.IsCoherent := by
  let g : (unit R.obj).toDGModule ⟶ DGModule.self R.obj :=
    (unit R.obj).lift (fun _ => (1 : R.obj.carrier)) (fun _ => SetLike.one_mem_graded R.obj.deg)
      (fun _ => by
        rw [show (unit R.obj).differential _ = 0 from rfl, map_zero]
        exact DGAlgCat.d_unit R.obj)
  let e : R.obj.carrier →ₗ[R.obj.carrier] (PUnit.{u + 1} →₀ R.obj.carrier) :=
    Finsupp.lsingle PUnit.unit
  let f : DGModule.self R.obj ⟶ (unit R.obj).toDGModule :=
    { toLinearMap := e
      map_mem := fun {n a} (ha : a ∈ R.obj.deg n) =>
        (unit R.obj).single_mem (i := PUnit.unit) ha (add_zero n)
      map_d := fun (a : R.obj.carrier) => by
        show Finsupp.single PUnit.unit (R.obj.d a) =
          extendD R.obj (unit R.obj).differential (Finsupp.single PUnit.unit a)
        have key : ∀ δ : PUnit.{u + 1} → (PUnit.{u + 1} →₀ R.obj.carrier), (∀ i, δ i = 0) →
            extendD R.obj δ (Finsupp.single PUnit.unit a) =
              Finsupp.single PUnit.unit (R.obj.d a) :=
          fun δ hδ => by rw [extendD_single, hδ, smul_zero, add_zero]
        exact (key _ fun _ => rfl).symm }
  refine DGModule.IsCoherent.of_maps g f (fun n z _ => ?_) h
  have hgf : g ≫ f = 𝟙 _ := (unit R.obj).hom_ext fun i => by
    exact (congrArg f.toLinearMap ((unit R.obj).lift_gen _ _ _ i)).trans rfl
  rw [show f.toLinearMap (g.toLinearMap z) = z from congrArg (fun m => m.toLinearMap z) hgf,
    sub_self]
  exact zero_mem _

/-- The free module on one generator of any degree is coherent when the algebra is. -/
theorem isCoherent_free_punit (h : (DGModule.self R.obj).IsCoherent) (n : ℤ) :
    (free R.obj fun _ : PUnit.{u + 1} => n).toDGModule.IsCoherent := by
  let F := free R.obj fun _ : PUnit.{u + 1} => n
  let G := (unit R.obj).shift n
  have hG : ∀ i, G.differential i = 0 := fun i => by
    show (unit R.obj).shiftDifferential n i = 0
    show (n.negOnePow : ℤ) • (unit R.obj).suspend n ((unit R.obj).differential i) = 0
    exact (congrArg (_ • ·) (map_zero ((unit R.obj).suspend n))).trans (smul_zero _)
  let a : F.toDGModule ⟶ G.toDGModule := mapBasis (M := F) (M' := G) id (fun _ => zero_add n)
    fun i => (hG i).trans Finsupp.mapDomain_zero.symm
  let b : G.toDGModule ⟶ F.toDGModule := mapBasis (M := G) (M' := F) id
    (fun _ => (zero_add n).symm) fun i =>
      ((congrArg (Finsupp.mapDomain id) (hG i)).trans Finsupp.mapDomain_zero).symm
  refine DGModule.IsCoherent.of_maps a b (fun m z _ => ?_)
    (isCoherent_shift (isCoherent_unit h) n)
  have hab : a ≫ b = 𝟙 _ := F.hom_ext fun i =>
    ((congrArg b.toLinearMap (mapBasis_gen (M := F) (M' := G) id _ _ i)).trans
      (mapBasis_gen (M := G) (M' := F) id _ _ i))
  rw [show b.toLinearMap (a.toLinearMap z) = z from congrArg (fun m => m.toLinearMap z) hab,
    sub_self]
  exact zero_mem _

/-- The Atiyah class of a module without differential is represented by zero. -/
theorem atiyahClass_free_eq_zero {ι : Type u} (degree : ι → ℤ) :
    DG.atiyahClass (free R.obj degree) = 0 := by
  let F := free R.obj degree
  have hzero : ∀ {B : DGAlgCat.{u} k} (δ : ι → (ι →₀ B.carrier)) (i : ι), δ i = 0 →
      extendD B δ (Finsupp.single i 1) = 0 := fun {B} δ i hδ => by
    rw [extendD_single, DGAlgCat.d_unit, Finsupp.single_zero, hδ, smul_zero, add_zero]
  have h : DG.boundaryMap F = 0 := AddMonoidHom.ext fun x =>
    apply_eq_of_support (DG.boundaryMap_mem F).1 (zero_mem _) x fun i _ => by
      refine (congrArg (Finsupp.mapRange.addMonoidHom (DG.retraction (R := R))) ?_).trans
        (map_zero _)
      have hd : F.toDGModule.d (F.gen i).val = 0 := hzero _ i rfl
      show (DG.jets F).d (DG.sectionMap F (F.gen i).val) -
        ((0 : ℤ).negOnePow : ℤ) • DG.sectionMap F (F.toDGModule.d (F.gen i).val) =
          (0 : (DG.jets F).carrier)
      refine (congrArg (fun z => (DG.jets F).d (DG.sectionMap F (F.gen i).val) -
        ((0 : ℤ).negOnePow : ℤ) • DG.sectionMap F z) hd).trans ?_
      rw [map_zero, smul_zero, sub_zero]
      refine (congrArg (DG.jets F).d (show DG.sectionMap F (F.gen i).val =
        (Finsupp.single i 1 : ι →₀ (DG.firstNeighbourhood R).obj.carrier) from
          (Finsupp.mapRange_single (hf := map_zero (DG.zeroSection R).hom.toAlgHom) ..).trans
            (congrArg _ (map_one (DG.zeroSection R).hom.toAlgHom)))).trans ?_
      exact hzero _ i (Finsupp.mapRange_zero (hf := map_zero (DG.derivationSection R).hom.toAlgHom))
  exact congrArg DGModule.homClass (Subtype.ext h)

variable [Fact (IsSemifree R)]

/-- The classes of degree two act by zero on a module without differential. -/
theorem mapSupport_free_le {ι : Type u} (degree : ι → ℤ) :
    DG.mapSupport (free R.obj degree) ⊆ DG.zeroSectionLocus R := by
  refine DG.mapSupport_subset_support.trans (Module.support_subset_zeroLocus_iff.2 ?_)
  rintro _ ⟨ξ, rfl⟩ m
  refine ⟨1, (congrArg (· • m) (pow_one _)).trans ?_⟩
  induction m using DirectSum.induction_on with
  | zero => exact smul_zero _
  | add x y hx hy => exact (smul_add _ x y).trans (by rw [hx, hy, add_zero])
  | of n y =>
    rw [DG.ι_smul_of, DG.contractAtiyah, AddMonoidHom.comp_apply, AddMonoidHom.flip_apply,
      atiyahClass_free_eq_zero, map_zero, map_zero, map_zero]

variable [IsNoetherianRing (CommDGAlgCat.zeroHomology R)]

/-- **Modules on finitely many generators are coherent with support in the zero section.** -/
theorem isCoherent_and_mapSupport_subset_of_finite (h : (DGModule.self R.obj).IsCoherent)
    (F : SemifreeModule R.obj) [Finite F.basis] :
    F.toDGModule.IsCoherent ∧ DG.mapSupport F ⊆ DG.zeroSectionLocus R := by
  induction F using finiteCells_induction with
  | empty F hF =>
    have : Subsingleton F.toDGModule.carrier :=
      inferInstanceAs (Subsingleton (F.basis →₀ R.obj.carrier))
    have e : DGModule.homComp (add_zero 0)
        (DGModule.homClass (0 : DGModule.homCycles (unit R.obj).toDGModule F.toDGModule 0))
        (DGModule.homClass (0 : DGModule.homCycles F.toDGModule (unit R.obj).toDGModule 0)) =
          DGModule.homId F.toDGModule :=
      (DGModule.homComp_homClass _ _ _).trans (congrArg DGModule.homClass (Subtype.ext
        (AddMonoidHom.ext fun _ => Subsingleton.elim _ _)))
    exact ⟨(isCoherent_unit h).of_retract (add_zero 0) _ _ e,
      (DG.mapSupport_subset_of_retract (add_zero 0) _ _ e).trans (mapSupport_free_le _)⟩
  | free n => exact ⟨isCoherent_free_punit h n, mapSupport_free_le _⟩
  | cone M N f hM hN =>
    exact ⟨isCoherent_cone f hM.1 hN.1,
      (DG.mapSupport_cone_subset f).trans (Set.union_subset hN.2 hM.2)⟩
  | retract M N s r hsr hN =>
    have e : DGModule.homComp (add_zero 0) (DGModule.homClass (DGModule.homCycleOfHom r))
        (DGModule.homClass (DGModule.homCycleOfHom s)) = DGModule.homId M.toDGModule :=
      (DGModule.homComp_homClass _ _ _).trans (congrArg DGModule.homClass (Subtype.ext
        (AddMonoidHom.ext fun x => congrArg (fun m => m.toLinearMap x) hsr)))
    exact ⟨hN.1.of_retract (add_zero 0) _ _ e,
      (DG.mapSupport_subset_of_retract (add_zero 0) _ _ e).trans hN.2⟩

/-- **Perfect modules are coherent with support in the zero section.** -/
theorem isCoherent_and_mapSupport_subset_of_isPerfect (h : (DGModule.self R.obj).IsCoherent)
    {F : SemifreeModule R.obj} (hF : F.toDGModule.IsPerfect) :
    F.toDGModule.IsCoherent ∧ DG.mapSupport F ⊆ DG.zeroSectionLocus R := by
  obtain ⟨P, hP, i, hi, r, hr, hd⟩ := F.isPerfect_iff_isRetractOfFinite.1 hF
  obtain ⟨hc, hs⟩ := isCoherent_and_mapSupport_subset_of_finite h P
  have e : DGModule.homComp (add_zero 0) (DGModule.homClass ⟨r, hr⟩)
      (DGModule.homClass ⟨i, hi⟩) = DGModule.homId F.toDGModule := by
    rw [DGModule.homComp_homClass, DGModule.homId, QuotientAddGroup.eq_iff_sub_mem,
      AddSubgroup.mem_addSubgroupOf]
    have h' := neg_mem hd
    rw [neg_sub] at h'
    exact h'
  exact ⟨hc.of_retract (add_zero 0) _ _ e,
    (DG.mapSupport_subset_of_retract (add_zero 0) _ _ e).trans hs⟩

end SemifreeModule

namespace Prestack

variable [Algebra ℚ k] {Y : Prestack k}

/-- The value of a section at a smooth point lies over the algebra of the point. -/
theorem alg_tupleOf_sectionValue (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (tupleOf (sectionValue Y F y.1)).alg = algebraOf ((smoothPoints.algebra Y).app _ y) :=
  congrArg algebraOf (congrArg Prod.fst (congrArg
    (fun f : (dgPoints Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ _ =>
      f.app (op ⦋0⦌) (y.1, F)) (qcohEvaluation_proj Y)))

/-- **Perfect sheaves are coherent with singular support in any condition containing the zero
sections**, when the algebras of the affines smooth over `Y` are coherent over themselves with
Noetherian homology of degree zero. -/
theorem mem_supportedCoherent_of_isPerfectObject {N : SupportCondition Y}
    (hY : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsNoetherianRing
        (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1) ∧
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).IsCoherent)
    (hN : ∀ y, DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⊆ N y)
    {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hF : IsPerfectObject Y F) :
    F ∈ (supportedCoherent Y N).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff F).2 fun y => ?_
  have key : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (v : (moduleFamily k) _⦋0⦌),
      (tupleOf v).alg = R → ∀ (M : Set (PrimeSpectrum (DG.SingularityRing R.1))),
      IsNoetherianRing (CommDGAlgCat.zeroHomology R.1) → (DGModule.self R.1.obj).IsCoherent →
      DG.zeroSectionLocus R.1 ⊆ M → (∀ a, ((tupleOf v).obj a).toDGModule.IsPerfect) →
      IsCoherentWithSupport R M v := by
    rintro _ v rfl M hnoeth hself hM hp
    have := hnoeth
    exact ⟨rfl, fun a => DG.isCoherent_and_singularSupport_subset_iff.2
      ((SemifreeModule.isCoherent_and_mapSupport_subset_of_isPerfect hself
        (hp a)).imp_right fun h => h.trans hM)⟩
  refine key _ _ (alg_tupleOf_sectionValue F y) _ (hY y).1 (hY y).2 (hN y) ?_
  rw [sectionValue_eq_underlyingEvaluation]
  exact hF y.1

end Prestack

end DerivedGeometry

import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianSections

/-!
# The value of a sheaf along a map of points

Along a map of dg points over a map `φ` of semifree algebras, the module of a quasi-coherent
sheaf at the target is the base change along `φ` of its module at the source, up to isomorphism
in the homotopy category of modules.  So the two have the same homology.

## Main results

* `DerivedGeometry.Prestack.forall_homologyVanishes_valueTuple_iff`: vanishing of homology at the
  target is read on the base change.
* `DerivedGeometry.Prestack.forall_homologyVanishes_valueTuple_of_edge`: the sheaves acyclic at
  the source of a map of points are acyclic at its target.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An edge over the point of one algebra and one position, coCartesian over algebras and
positions, is an isomorphism in the homotopy category of modules over the algebra. -/
theorem exists_hoObj_iso_of_isCoCartesianEdge [Algebra ℚ k] (v : (DGAlgebra k) _⦋0⦌)
    (d : (moduleFamily k) _⦋1⦌) (hd : IsCoCartesianEdge (moduleFamilyProj k) d)
    (hp : (moduleFamilyProj k).app _ d =
      ((DGAlgebra k).σ 0 v, NFin.{u + 1}.σ 0 (NFin.pt 1))) :
    ∃ x z : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌,
      x.1.1 = (moduleFamily k).δ 1 d ∧ z.1.1 = (moduleFamily k).δ 0 d ∧
        Nonempty (SSet.hoObj x ≅ SSet.hoObj z) := by
  let s : (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) _⦋0⦌ := (v, NFin.pt 1)
  have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have hfst : (fibre (moduleFamilyProj k) s).ι ≫ moduleFamilyToAlgebra k = SSet.const v := by
    have h := fibre_ι_comp (moduleFamilyProj k) s =≫ fst _ _
    rw [Category.assoc, moduleFamilyProj, lift_fst, SSet.const_comp] at h
    exact h
  have hsnd : (fibre (moduleFamilyProj k) s).ι ≫ moduleFamilyToNFin k =
      SSet.const (NFin.pt 1) := by
    have h := fibre_ι_comp (moduleFamilyProj k) s =≫ snd _ _
    rw [Category.assoc, moduleFamilyProj, lift_snd, SSet.const_comp] at h
    exact h
  let θ : (fibre (moduleFamilyProj k) s : SSet.{u + 1}) ⟶ underlying (modProj v) :=
    SSet.Subcomplex.lift (SSet.Subcomplex.lift (fibre (moduleFamilyProj k) s).ι
      (range_le_fibre _ _ _ hfst)) (range_le_fibre _ _ _ hsnd)
  have hmem : d ∈ (fibre (moduleFamilyProj k) s).obj (op ⦋1⦌) :=
    (SSet.Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨SimplexCategory.σ 0, hp.symm⟩
  let d' : (fibre (moduleFamilyProj k) s : SSet.{u + 1}) _⦋1⦌ := ⟨d, hmem⟩
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (SSet.Edge.mk' d') hd
  exact ⟨_, _, rfl, rfl,
    ⟨@asIso _ _ _ _ (SSet.Truncated.HomotopyCategory.homMk ((SSet.Edge.mk' d').map θ).toTruncated)
      (SSet.isIso_homMk_of_invStruct (I.map θ))⟩⟩

namespace Prestack

variable [Algebra ℚ k] {Y : Prestack k} (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)

/-- The value of a sheaf at an edge of points. -/
def valueEdge (e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌) : (moduleFamily k) _⦋1⦌ :=
  (MonoidalClosed.uncurry ((QCohTensor Y).ι ≫ fst _ _)).app _
    (e, (QCohTensor Y : SSet.{u + 1}).σ 0 F.1)

/-- The ends of the value at an edge are the values at its ends. -/
theorem δ_valueEdge (e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌) (i : Fin 2) :
    (moduleFamily k).δ i (valueEdge F e) =
      ((evaluation Y ((dgPoints Y : SSet.{u + 1}).δ i e)).app _ F.1).1 := by
  refine (SSet.δ_naturality_apply _ i _).symm.trans ?_
  refine congrArg ((MonoidalClosed.uncurry ((QCohTensor Y).ι ≫ fst _ _)).app (op ⦋0⦌))
    (Prod.ext (const_app_zero ((dgPoints Y : SSet.{u + 1}).δ i e) F.1).symm ?_)
  fin_cases i
  · exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) F.1
  · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) F.1

/-- The value at an edge is coCartesian. -/
theorem isCoCartesianEdge_valueEdge (e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (moduleFamilyProj k) (valueEdge F e) := by
  have h := isCoCartesianEdge_uncurry_coCartesianSections
    (q := moduleFamilyProj k) (g := dgPoints.algebra Y ▷ NFin.{u + 1})
    (𝟙 (QCohTensor Y : SSet.{u + 1})) e F.1
  erw [Category.id_comp] at h
  exact h

/-- The value at an edge lies over the map of algebras. -/
theorem moduleFamilyProj_valueEdge (e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌) :
    (moduleFamilyProj k).app _ (valueEdge F e) =
      ((dgPoints.algebra Y).app _ e, NFin.{u + 1}.σ 0 (NFin.pt 1)) := by
  have h := uncurry_coCartesianSections_comp (q := moduleFamilyProj k)
    (g := dgPoints.algebra Y ▷ NFin.{u + 1}) (𝟙 (QCohTensor Y : SSet.{u + 1}))
  erw [Category.id_comp, Category.id_comp] at h
  refine (congrArg (fun f : (dgPoints Y : SSet.{u + 1}) ⊗ (QCohTensor Y : SSet.{u + 1}) ⟶
      DGAlgebra k ⊗ NFin.{u + 1} => f.app (op ⦋1⦌) (e, (QCohTensor Y : SSet.{u + 1}).σ 0 F.1))
    h).trans (Prod.ext rfl ?_)
  exact (SSet.σ_naturality_apply (qcohProj Y) 0 F.1).trans
    (congrArg _ ((vertex_mem_fibre_iff (qcohProj Y) _ _).1 F.2))

section Edge

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)

omit [Algebra ℚ k] in
/-- The source of the edge to the base change. -/
theorem δ_one_baseChangeEdge (M : SemifreeModule R.1.obj) :
    (moduleFamily k).δ 1 (baseChangeEdge φ 1 fun _ => M) = tupleVertex (oneTuple R M) :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) 1 _).symm.trans
    (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl))

omit [Algebra ℚ k] in
/-- The target of the edge to the base change. -/
theorem δ_zero_baseChangeEdge (M : SemifreeModule R.1.obj) :
    (moduleFamily k).δ 0 (baseChangeEdge φ 1 fun _ => M) =
      tupleVertex (oneTuple S (M.baseChange φ.hom)) :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) 0 _).symm.trans
    (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl))

omit [Algebra ℚ k] in
/-- The edge to the base change lies over `φ` and the identity of one position. -/
theorem moduleFamilyProj_baseChangeEdge (M : SemifreeModule R.1.obj) :
    (moduleFamilyProj k).app _ (baseChangeEdge φ 1 fun _ => M) =
      ((algebraEdge φ).edge, NFin.{u + 1}.σ 0 (NFin.pt 1)) := by
  refine Prod.ext ?_ (ComposableArrows.ext₁ rfl rfl rfl)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CoherentNerve.ofNerve_comp_mapOfEnriched.{u, u + 1} (moduleTuplesToAlgebras k)) (op ⦋1⦌))
      (ComposableArrows.mk₁ (baseChangeHom φ 1 fun _ => M))).trans ?_
  refine congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine (Subtype.ext rfl : (CoherentNerve.underlying (moduleTuplesToAlgebras k)).map
    (baseChangeHom φ 1 fun _ => M) = algebraMapHom φ).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌}
  (he : (dgPoints.algebra Y).app _ e = (algebraEdge φ).edge) {M : SemifreeModule R.1.obj}
  (hM : valueTuple Y F ((dgPoints Y : SSet.{u + 1}).δ 1 e) = oneTuple R M)

include he hM in
/-- Homology of the value at the target of a map of points vanishes exactly when that of the base
change of the value at the source does. -/
theorem forall_homologyVanishes_valueTuple_iff (n : ℤ) :
    (∀ a, ((valueTuple Y F ((dgPoints Y : SSet.{u + 1}).δ 0 e)).obj a).toDGModule.HomologyVanishes
        n) ↔ (M.baseChange φ.hom).toDGModule.HomologyVanishes n := by
  have hv : ((evaluation Y ((dgPoints Y : SSet.{u + 1}).δ 1 e)).app _ F.1).1 =
      tupleVertex (oneTuple R M) := by
    obtain ⟨X, hX⟩ : ∃ X, ((evaluation Y ((dgPoints Y : SSet.{u + 1}).δ 1 e)).app _ F.1).1 =
        tupleVertex X := ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    exact hX.trans (congrArg tupleVertex ((congrArg tupleOf hX).symm.trans hM))
  let c := baseChangeEdge φ 1 fun _ => M
  let w := valueEdge F e
  have hw : (moduleFamilyProj k).app _ w = (moduleFamilyProj k).app _ c := by
    rw [moduleFamilyProj_valueEdge, moduleFamilyProj_baseChangeEdge, he]
  have hs : (moduleFamily k).δ 1 w = (moduleFamily k).δ 1 c := by
    rw [δ_valueEdge, hv, δ_one_baseChangeEdge]
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  let B := (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1})
  have hc := isCoCartesianEdge_baseChangeEdge_proj φ 1 fun _ => M
  obtain ⟨σ, h₂, h₁, hσ⟩ := hc.exists_two_simplex w hs (B.σ 1 ((moduleFamilyProj k).app _ c))
    (B.δ_comp_σ_succ_apply (1 : Fin 2) _) ((B.δ_comp_σ_self_apply (1 : Fin 2) _).trans hw.symm)
  let d := (moduleFamily k).δ 0 σ
  have hd : IsCoCartesianEdge (moduleFamilyProj k) d :=
    IsCoCartesianEdge.second_of_triangle (innerFibration_moduleFamilyProj k) σ
      (h₂.symm ▸ hc)
      (h₁.symm ▸ isCoCartesianEdge_valueEdge F e)
  have hp : (moduleFamilyProj k).app _ d =
      ((DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 0 e)),
        NFin.{u + 1}.σ 0 (NFin.pt 1)) := by
    refine (SSet.δ_naturality_apply _ 0 σ).trans ((congrArg (fun t => B.δ 0 t) hσ).trans ?_)
    refine (B.δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) _).trans ?_
    refine (congrArg (fun t => B.σ 0 (B.δ 0 t)) (moduleFamilyProj_baseChangeEdge φ M)).trans ?_
    refine Prod.ext (congrArg ((DGAlgebra k).σ 0) ?_) (congrArg (NFin.{u + 1}.σ 0) ?_)
    · rw [SSet.δ_naturality_apply, he]
      rfl
    · exact NFin.{u + 1}.δ_comp_σ_self_apply (i := (0 : Fin 1)) _
  obtain ⟨x, z, hx, hz, ⟨i⟩⟩ := exists_hoObj_iso_of_isCoCartesianEdge _ d hd hp
  have hx' : tupleOf x.1.1 = oneTuple S (M.baseChange φ.hom) := by
    have h : (moduleFamily k).δ 1 d = (moduleFamily k).δ 0 c :=
      ((moduleFamily k).δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
        (congrArg ((moduleFamily k).δ 0) h₂)
    rw [hx, h, δ_zero_baseChangeEdge]
    rfl
  have hz' : tupleOf z.1.1 = valueTuple Y F ((dgPoints Y : SSet.{u + 1}).δ 0 e) := by
    have h : (moduleFamily k).δ 0 d = (moduleFamily k).δ 0 w :=
      ((moduleFamily k).δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
        (congrArg ((moduleFamily k).δ 0) h₁)
    rw [hz, h, δ_valueEdge]
    rfl
  have key : ∀ {x z : (underlying (modProj ((dgPoints.algebra Y).app _
      ((dgPoints Y : SSet.{u + 1}).δ 0 e))) : SSet.{u + 1}) _⦋0⦌},
      (SSet.hoObj x ≅ SSet.hoObj z) →
      (∀ a, ((tupleOf z.1.1).obj a).toDGModule.HomologyVanishes n) →
        ∀ a, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes n := fun i h =>
    forall_tupleOf_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩ (fun M => M.HomologyVanishes n)
      (fun g g' hg hN => hN.of_maps g g' hg) h
  have h : (∀ a, ((tupleOf z.1.1).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes n := ⟨key i, key i.symm⟩
  rw [hx', hz'] at h
  exact h.trans ⟨fun h' => h' 0, fun h' _ => h'⟩

include he hM in
/-- A sheaf acyclic at the source of a map of points is acyclic at its target. -/
theorem forall_homologyVanishes_valueTuple_of_edge
    (h : ∀ n, M.toDGModule.HomologyVanishes n) (n : ℤ) (a) :
    ((valueTuple Y F ((dgPoints Y : SSet.{u + 1}).δ 0 e)).obj a).toDGModule.HomologyVanishes n :=
  (forall_homologyVanishes_valueTuple_iff F φ he hM n).2
    (fun _ hx => M.mem_boundaries_baseChange φ.hom (fun m _ hy => h m hy) hx) a

end Edge

end Prestack

end DerivedGeometry

end

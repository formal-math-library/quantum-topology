import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.DerivedGeometry.DG.BaseChangeEdgeEnds
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.InfinityCat.CoCartesianTargets
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# The values of a sheaf along maps of dg points

Every edge of semifree algebras is the edge of a map of algebras, and along a map of dg points the
value of a quasi-coherent sheaf at the target is, in the homotopy category of modules, the base
change of its value at the source.  So properties of modules that pass to retracts can be read on
base changes.

## Main results

* `DerivedGeometry.exists_eq_algebraEdge`: edges of semifree algebras are maps of algebras.
* `DerivedGeometry.Prestack.exists_valueTuple_baseChange`: values along maps of dg points.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An edge of semifree algebras is the edge of a map of algebras. -/
theorem exists_eq_algebraEdge (e : (DGAlgebra k) _⦋1⦌) :
    ∃ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      e = (algebraEdge φ).edge := by
  obtain ⟨R, S, f, hf⟩ : ∃ (R S : (semifreeAlgebras k).Obj) (f : R ⟶ S),
      e = (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f) := ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩
  obtain ⟨φ, hφ⟩ := exists_constants_map f
  refine ⟨R, S, φ, hf.trans (congrArg
    (fun g : R ⟶ S => (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g)) (Subtype.ext ?_))⟩
  refine NatTrans.ext (funext fun n => ?_)
  refine tensorForms_hom_ext ((hφ n).trans (constIncl_formsMap φ n).symm) ?_
  exact (f.2 n (SimplexCategory.const n.unop ⦋0⦌ 0).op).trans (formsIncl_formsMap φ n).symm

namespace Prestack

variable [Algebra ℚ k] {Y : Prestack k}

/-- Along a map of dg points the value of a sheaf at the target has the same properties, among
those passing to retracts, as the base change of its value at the source. -/
theorem exists_valueTuple_baseChange {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge w w') (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1)
      (M : SemifreeModule R.1.obj),
      (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge ∧
      valueTuple Y F w = oneTuple R M ∧
      ∀ (P : ∀ {A : DGAlgCat.{u} k}, DGModule A → Prop),
        (∀ {A : DGAlgCat.{u} k} {M N : DGModule A} (g : M ⟶ N) (h : N ⟶ M),
          (∀ n, ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n) →
            P N → P M) →
        ((∀ a, P ((valueTuple Y F w').obj a).toDGModule) ↔
          P (M.baseChange φ.hom).toDGModule) := by
  obtain ⟨R, S, φ, hφ⟩ := exists_eq_algebraEdge ((dgPoints.algebra Y).app _ e.edge)
  let s : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k := (homVertexEquiv _ _).symm F.1.1.1
  let t : NFin.{u + 1} _⦋0⦌ := NFin.pt 1
  have ht : F.1.1.2 = t := (vertex_mem_fibre_iff _ _ _).1 F.2
  have hs : s ≫ moduleFamilyProj k =
      lift (𝟙 _) (SSet.const t) ≫ dgPoints.algebra Y ▷ NFin.{u + 1} := by
    have h : ((ihom (dgPoints Y : SSet.{u + 1})).map (moduleFamilyProj k)).app (op ⦋0⦌) F.1.1.1 =
        (MonoidalClosed.curry (dgPoints.algebra Y ▷ NFin.{u + 1})).app (op ⦋0⦌) F.1.1.2 := F.1.2.1
    rw [ht] at h
    refine Eq.trans (congrArg (homVertexEquiv _ _).symm h) ?_
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  have hs₀ : ∀ x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, (moduleFamilyProj k).app _ (s.app _ x) =
      ((dgPoints.algebra Y).app _ x, t) := fun x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) x).trans
      (Prod.ext rfl (const_app_vertex t x))
  have hval : ∀ x, valueTuple Y F x = tupleOf (s.app _ x) := fun x =>
    congrArg tupleOf (evaluation_eq_section Y x F.1)
  have hR : (dgPoints.algebra Y).app _ w = algebraVertex R := by
    have h := SSet.δ_naturality_apply (dgPoints.algebra Y) (n := 0) 1 e.edge
    rw [e.src_eq, hφ, (algebraEdge φ).src_eq] at h
    exact h
  have hS : (dgPoints.algebra Y).app _ w' = algebraVertex S := by
    have h := SSet.δ_naturality_apply (dgPoints.algebra Y) (n := 0) 0 e.edge
    rw [e.tgt_eq, hφ, (algebraEdge φ).tgt_eq] at h
    exact h
  have hmem : ∀ (T : {R : CommDGAlgCat.{u} k // IsSemifree R}) (v : (moduleFamily k) _⦋0⦌),
      (moduleFamilyProj k).app _ v = (algebraVertex T, t) →
        ∃ x : (moduleCategory T) _⦋0⦌, x.1.1 = v := fun T v hv =>
    ⟨⟨⟨v, (vertex_mem_fibre_iff _ _ _).2 (congrArg Prod.fst hv)⟩,
      (vertex_mem_fibre_iff _ _ _).2 (congrArg Prod.snd hv)⟩, rfl⟩
  obtain ⟨x, hx⟩ := hmem R (s.app _ w) (by rw [hs₀, hR])
  let M := moduleOf R x
  have hM : tupleOf (s.app _ w) = oneTuple R M :=
    (congrArg tupleOf hx.symm).trans (tupleOf_moduleCategoryIncl R x)
  refine ⟨R, S, φ, M, hφ, (hval w).trans hM, fun P hP => ?_⟩
  let b := baseChangeEdge φ 1 (fun _ => M)
  let t' : (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) _⦋0⦌ := (algebraVertex S, t)
  have hb : (moduleFamilyProj k).app _ b = (moduleFamilyProj k).app _ (s.app _ e.edge) := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋1⦌)) e.edge).symm
    exact Prod.ext ((moduleFamilyToAlgebra_baseChangeEdge φ 1 _).trans hφ.symm)
      ((moduleFamilyToNFin_baseChangeEdge φ 1 _).trans (const_app_one t e.edge).symm)
  have h₁ : (moduleFamily k).δ 1 b = (moduleFamily k).δ 1 (s.app _ e.edge) := by
    rw [(δ_baseChangeEdge φ 1 _).1, ← SSet.δ_naturality_apply, e.src_eq,
      ← tupleVertex_tupleOf (s.app _ w), hM]
  have h₀ : (moduleFamily k).δ 0 (s.app _ e.edge) = s.app _ w' := by
    rw [← SSet.δ_naturality_apply, e.tgt_eq]
  have hy₀ : (moduleFamilyProj k).app _ ((moduleFamily k).δ 0 b) = t' := by
    rw [SSet.δ_naturality_apply, hb, ← SSet.δ_naturality_apply, h₀, hs₀, hS]
  have hx₀ : (moduleFamilyProj k).app _ (s.app _ w') = t' := by rw [hs₀, hS]
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin _
  obtain ⟨i⟩ := (isCoCartesianFibration_moduleFamilyProj k).nonempty_iso_of_isCoCartesianEdge
    (t := t') (x := ⟨s.app _ w', (vertex_mem_fibre_iff _ _ _).2 hx₀⟩)
    (y := ⟨_, (vertex_mem_fibre_iff _ _ _).2 hy₀⟩)
    ((vertex_mem_fullSubcomplex_iff _).1 F.1.2.2 e.edge)
    (isCoCartesianEdge_baseChangeEdge_proj φ 1 _) hb h₁ h₀ rfl
  let Φ : (fibre (moduleFamilyProj k) t' : SSet.{u + 1}) ⟶ moduleCategory S :=
    SSet.Subcomplex.lift
      (SSet.Subcomplex.lift (fibre (moduleFamilyProj k) t').ι (range_le_fibre _ _ _ (by
        rw [← lift_fst (moduleFamilyToAlgebra k) (moduleFamilyToNFin k), ← moduleFamilyProj,
          ← Category.assoc, fibre_ι_comp, SSet.const_comp]
        rfl)))
      (range_le_fibre _ _ _ (by
        refine (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ moduleFamilyToNFin k) (SSet.Subcomplex.lift_ι _ _)).trans ?_)
        rw [← lift_snd (moduleFamilyToAlgebra k) (moduleFamilyToNFin k), ← moduleFamilyProj,
          ← Category.assoc, fibre_ι_comp, SSet.const_comp]
        rfl))
  let x₁ := Φ.app (op ⦋0⦌) ⟨s.app _ w', (vertex_mem_fibre_iff _ _ _).2 hx₀⟩
  let y₁ := Φ.app (op ⦋0⦌) ⟨(moduleFamily k).δ 0 b, (vertex_mem_fibre_iff _ _ _).2 hy₀⟩
  let j : SSet.hoObj x₁ ≅ SSet.hoObj y₁ := (SSet.hoFunctor.map Φ).toFunctor.mapIso i
  have hx₁ : tupleOf x₁.1.1 = valueTuple Y F w' := (hval w').symm
  have hy₁ : tupleOf y₁.1.1 = oneTuple S (M.baseChange φ.hom) :=
    congrArg tupleOf (δ_baseChangeEdge φ 1 (fun _ => M)).2
  rw [← hx₁]
  constructor
  · intro h
    have h' := forall_tupleOf_of_retract (x := y₁) (y := x₁)
      ⟨j.inv, j.hom, j.inv_hom_id⟩ P hP h
    rw [hy₁] at h'
    exact h' (0 : Fin 1)
  · intro h
    refine forall_tupleOf_of_retract (x := x₁) (y := y₁) ⟨j.hom, j.inv, j.hom_inv_id⟩ P hP ?_
    rw [hy₁]
    exact fun _ => h

end Prestack

end DerivedGeometry

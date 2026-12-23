import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.IndProper.ValueTransport
import Canon.Lemmas.DerivedGeometry.PerfectStacks.DualisableSheaves
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport

/-!
# Perfect modules along coCartesian edges

Base change along a map of dg algebras keeps retracts of finite semifree modules, and these are
closed under retracts in the homotopy category.  So the target of a coCartesian edge of the family
of modules with perfect source is perfect.

## Main results

* `DerivedGeometry.SemifreeModule.IsRetractOfFinite.baseChange`
* `DerivedGeometry.SemifreeModule.IsRetractOfFinite.of_hoObj_retract`
* `DerivedGeometry.isPerfect_δ_zero_of_isCoCartesianEdge`
-/

universe u v

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

namespace SemifreeModule

open DGModule

/-- Base change keeps retracts of finite semifree modules. -/
theorem IsRetractOfFinite.baseChange {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k}
    {Q : SemifreeModule A} (hQ : Q.IsRetractOfFinite) (φ : A ⟶ B) :
    (Q.baseChange φ).IsRetractOfFinite := by
  obtain ⟨P, hP, i, hi, r, hr, hd⟩ := hQ
  obtain ⟨h, hh, hd⟩ := AddSubgroup.mem_map.1 hd
  rw [zero_add] at hh hd
  refine ⟨P.baseChange φ, hP, _, homBaseChange_mem_homCycles φ hi, _,
    homBaseChange_mem_homCycles φ hr,
    AddSubgroup.mem_map.2 ⟨-homBaseChange (F := Q) (G := Q) φ 1 (-h), ?_, ?_⟩⟩
  · rw [zero_add]
    exact neg_mem (homBaseChange_mem (neg_mem hh))
  · rw [zero_add]
    have hd' : homD Q.toDGModule Q.toDGModule 1 (-h) = r.comp i - AddMonoidHom.id _ :=
      (map_neg _ _).trans ((congrArg Neg.neg hd).trans (neg_sub _ _))
    refine AddMonoidHom.ext fun x => ?_
    refine (DFunLike.congr_fun (map_neg
      (homD (Q.baseChange φ).toDGModule (Q.baseChange φ).toDGModule 1) _) x).trans ?_
    exact (congrArg Neg.neg (homBaseChange_comp_sub_id φ hr (neg_mem hh) hd' x).symm).trans
      (neg_sub _ _)

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Retracts in the homotopy category of modules keep retracts of finite semifree modules. -/
theorem IsRetractOfFinite.of_hoObj_retract {P Q : SemifreeModule R.1.obj}
    (hQ : Q.IsRetractOfFinite) (i : hoObj (moduleObject R P) ⟶ hoObj (moduleObject R Q))
    (r : hoObj (moduleObject R Q) ⟶ hoObj (moduleObject R P)) (h : i ≫ r = 𝟙 _) :
    P.IsRetractOfFinite := by
  obtain ⟨c, rfl⟩ := exists_homMk_chainMapEdge i
  obtain ⟨d, rfl⟩ := exists_homMk_chainMapEdge r
  exact hQ.of_retract (homClass c) (homClass d) ((homComp_homClass _ _ _).trans
    (homMk_chainMapEdge_eq_iff.1
      ((homMk_chainMapEdge_comp c d).symm.trans (h.trans homMk_chainMapEdge_id.symm))))

end SemifreeModule

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The target of a coCartesian edge with perfect source is perfect.** -/
theorem isPerfect_δ_zero_of_isCoCartesianEdge {w : (moduleFamily k) _⦋1⦌}
    (hw : IsCoCartesianEdge (moduleFamilyProj k) w)
    (hp : ((moduleFamilyProj k).app _ w).2 = NFin.{u + 1}.σ 0 (NFin.pt 1))
    (hs : ∀ a, ((tupleOf ((moduleFamily k).δ 1 w)).obj a).toDGModule.IsPerfect) :
    ∀ a, ((tupleOf ((moduleFamily k).δ 0 w)).obj a).toDGModule.IsPerfect := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  let B := (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1})
  have : SSet.Quasicategory B := quasicategory_tensorObj _ _
  let e := ((moduleFamilyProj k).app _ w).1
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((DGAlgebra k).δ 1 e)
  obtain ⟨S, hS⟩ := exists_algebraVertex_eq ((DGAlgebra k).δ 0 e)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq
    (Edge.mk e hR.symm hS.symm : Edge (algebraVertex R) (algebraVertex S))
  have hwp : (moduleFamilyProj k).app _ w =
      ((algebraEdge φ).edge, NFin.{u + 1}.σ 0 (NFin.pt 1)) := Prod.ext hφ.symm hp
  obtain ⟨M, hM⟩ : ∃ M : SemifreeModule R.1.obj,
      (moduleFamily k).δ 1 w = tupleVertex (oneTuple R M) := by
    have h : (moduleFamilyProj k).app _ ((moduleFamily k).δ 1 w) =
        (algebraVertex R, NFin.pt.{u + 1} 1) := by
      rw [SSet.δ_naturality_apply, hwp]
      exact Prod.ext (algebraEdge φ).src_eq
        (NFin.{u + 1}.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _)
    let x : (moduleCategory R) _⦋0⦌ :=
      ⟨⟨(moduleFamily k).δ 1 w,
        (vertex_mem_fibre_iff (moduleFamilyToAlgebra k) _ _).2 (congrArg Prod.fst h)⟩,
        (vertex_mem_fibre_iff (modProj (algebraVertex R)) _ _).2 (congrArg Prod.snd h)⟩
    obtain ⟨M, hM⟩ := exists_eq_moduleObject x
    exact ⟨M, congrArg (fun x => (moduleCategoryIncl R).app (op ⦋0⦌) x) hM⟩
  rw [hM] at hs
  have hMf : M.IsRetractOfFinite :=
    (SemifreeModule.isPerfect_iff_isRetractOfFinite M).1 (hs ⟨0, Nat.one_pos⟩)
  let c := baseChangeEdge φ 1 fun _ => M
  have hc := isCoCartesianEdge_baseChangeEdge_proj φ 1 fun _ => M
  obtain ⟨σ, h₂, h₁, hσ⟩ := hc.exists_two_simplex w
    (hM.trans (Prestack.δ_one_baseChangeEdge φ M).symm)
    (B.σ 1 ((moduleFamilyProj k).app _ c))
    (B.δ_comp_σ_succ_apply (1 : Fin 2) _) ((B.δ_comp_σ_self_apply (1 : Fin 2) _).trans
      ((Prestack.moduleFamilyProj_baseChangeEdge φ M).trans hwp.symm))
  let d := (moduleFamily k).δ 0 σ
  have hd : IsCoCartesianEdge (moduleFamilyProj k) d :=
    IsCoCartesianEdge.second_of_triangle (innerFibration_moduleFamilyProj k) σ
      (h₂.symm ▸ hc) (h₁.symm ▸ hw)
  have hdp : (moduleFamilyProj k).app _ d =
      ((DGAlgebra k).σ 0 (algebraVertex S), NFin.{u + 1}.σ 0 (NFin.pt 1)) := by
    refine (SSet.δ_naturality_apply _ 0 σ).trans ((congrArg (fun t => B.δ 0 t) hσ).trans ?_)
    refine (B.δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) _).trans ?_
    refine (congrArg (fun t => B.σ 0 (B.δ 0 t))
      (Prestack.moduleFamilyProj_baseChangeEdge φ M)).trans ?_
    exact Prod.ext (congrArg ((DGAlgebra k).σ 0) (algebraEdge φ).tgt_eq)
      (congrArg (NFin.{u + 1}.σ 0) (NFin.{u + 1}.δ_comp_σ_self_apply (i := (0 : Fin 1)) _))
  obtain ⟨x, z, hx, hz, ⟨i⟩⟩ := exists_hoObj_iso_of_isCoCartesianEdge _ d hd hdp
  have hzw : (moduleCategoryIncl S).app _ z = (moduleFamily k).δ 0 w :=
    hz.trans (((moduleFamily k).δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
      (congrArg ((moduleFamily k).δ 0) h₁))
  have hxc : x = moduleObject S (M.baseChange φ.hom) := Subtype.ext (Subtype.ext
    (hx.trans ((((moduleFamily k).δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide)
      σ).symm.trans
      (congrArg ((moduleFamily k).δ 0) h₂)).trans (Prestack.δ_zero_baseChangeEdge φ M))))
  obtain ⟨Q, rfl⟩ := exists_eq_moduleObject (R := S) z
  subst hxc
  rw [← hzw]
  exact fun _ => ((hMf.baseChange φ.hom).of_hoObj_retract i.inv i.hom i.inv_hom_id).isPerfect

end DerivedGeometry

end

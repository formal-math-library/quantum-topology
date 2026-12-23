import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.ExteriorProductExistence
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable.UnitShifts
import Canon.Bridge.Proofs.DerivedGeometry.ModuleSectionsTStructure
import Canon.Bridge.Proofs.DerivedGeometry.VectRigid
import Canon.DerivedGeometry.DiagramModules
import Canon.Lemmas.DerivedGeometry.AffineProduct.SpecProduct
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.EquivalentSmoothPoints
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.FurtherNotions.PerfectStacks.DGCategories

/-!
# The t-structure on quasi-coherent sheaves on a stack with smooth descent

Let `Y` be a prestack whose sheaves are the families of modules over the affines smooth over `Y`
with the smooth maps between them.  The maps being flat, the families of connective modules and
the families of coconnective modules form a t-structure, and a sheaf lies in either half exactly
when its pullback to any given smooth atlas does.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.5.

## Main results

* `DerivedGeometry.Prestack.exists_isTStructure_eq_atlas`: the t-structure.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (Y : Prestack k)

omit [CharZero k] in
/-- Restriction to a diagram of points, read at a presented simplex, is evaluation at its dg
point. -/
theorem coCartesianSectionsRestrict_homOfLE_eval {C : SSet.{u + 1}} (a : C ⟶ Y.points)
    (x : (diagramPoints (a ≫ Y.proj) : SSet.{u + 1}) _⦋0⦌)
    {g : (diagramPoints (a ≫ Y.proj) : SSet.{u + 1}) ⊗ NFin.{u + 1} ⟶
      (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1})}
    (h : diagramPointsMap Y a ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1} = g)
    (hle : coCartesianSections (moduleFamilyProj k)
        (diagramPointsMap Y a ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1}) ≤
      coCartesianSections (moduleFamilyProj k) g) :
    coCartesianSectionsRestrict (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
        (diagramPointsMap Y a) ≫ Subcomplex.homOfLE hle ≫
          coCartesianSectionsEval (moduleFamilyProj k) g x =
      coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
        ((diagramPointsMap Y a).app _ x) := by
  subst h
  exact coCartesianSectionsRestrict_comp_eval _ _ _ _

/-- The value at a presented simplex equivalent to one of a diagram of points of a sheaf
restricted to the diagram is the value of the sheaf at its dg point. -/
theorem sectionTuple_diagramRestriction {C : SSet.{u + 1}} (c : C ⟶ Y.points)
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (x : (diagramPoints (equivalentPoints.map c ≫ Y.proj) : SSet.{u + 1}) _⦋0⦌) :
    valueTupleAt (diagramPoints.algebra (equivalentPoints.map c ≫ Y.proj))
        ((diagramRestriction Y c).app _ F) x =
      valueTuple Y F ((diagramPointsMap Y (equivalentPoints.map c)).app _ x) := by
  let a := equivalentPoints.map c
  have hg : diagramPointsMap Y a ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1} =
      diagramPoints.algebra (a ≫ Y.proj) ▷ NFin.{u + 1} := by
    rw [← comp_whiskerRight, diagramPointsMap_algebra]
  obtain ⟨r, hr⟩ : ∃ r, r = coCartesianSectionsRestrict (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ NFin.{u + 1}) (diagramPointsMap Y a) := ⟨_, rfl⟩
  have hle : coCartesianSections (moduleFamilyProj k)
      (diagramPointsMap Y a ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1}) ≤
        coCartesianSections (moduleFamilyProj k)
          (diagramPoints.algebra (a ≫ Y.proj) ▷ NFin.{u + 1}) := le_of_eq (by rw [hg])
  have h₁ : ((diagramRestriction Y c).app (op ⦋0⦌) F).1 =
      (Subcomplex.homOfLE hle).app (op ⦋0⦌) (r.app (op ⦋0⦌) F.1) := by
    subst hr
    rfl
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (coCartesianSectionsRestrict_homOfLE_eval Y a x hg hle) (op ⦋0⦌)) F.1
  rw [← hr, NatTrans.comp_app, NatTrans.comp_app] at h₂
  refine congrArg tupleOf (Eq.trans ?_ h₂)
  exact congrArg ((coCartesianSectionsEval (moduleFamilyProj k)
    (diagramPoints.algebra (a ≫ Y.proj) ▷ NFin.{u + 1}) x).app (op ⦋0⦌)) h₁

omit [CharZero k] in
/-- A smooth dg point presents a vertex of the affines smooth over `Y` with smooth maps. -/
theorem mem_smoothAffinesSmoothMaps {y : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y) :
    y ∈ (smoothAffinesSmoothMaps Y).unop.obj (op ⦋0⦌) := fun e => by
  obtain rfl : e = SimplexCategory.σ 0 := Subsingleton.elim _ _
  refine ⟨((SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) y).symm ▸ hy :),
    ((SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) y).symm ▸ hy :), ?_⟩
  rw [NatTrans.naturality_apply Y.proj _ y]
  exact animatedAlgebras.isSmooth_σ _

omit [CharZero k] in
/-- A vertex of the affines smooth over `Y` with smooth maps is a smooth point. -/
theorem isSmoothPoint_of_mem_smoothAffinesSmoothMaps {y : Y.points _⦋0⦌}
    (hy : y ∈ (smoothAffinesSmoothMaps Y).unop.obj (op ⦋0⦌)) : IsSmoothPoint Y y := by
  have h := (hy (SimplexCategory.σ 0)).1
  rwa [show Y.points.δ 1 (Y.points.map (SimplexCategory.σ 0).op y) = y from
    SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) y] at h

omit [CharZero k] in
/-- The edges of the points equivalent to the affines smooth over `Y` with smooth maps are
flat. -/
theorem isFlat_of_smoothAffinesSmoothMaps
    (e : (diagramPoints (equivalentPoints.map (smoothAffinesSmoothMaps Y).ι ≫ Y.proj) :
      SSet.{u + 1}) _⦋1⦌) :
    animatedAlgebras.IsFlat ((toAnimated k).app _
      ((diagramPoints.algebra
        (equivalentPoints.map (smoothAffinesSmoothMaps Y).ι ≫ Y.proj)).app _ e)) := by
  have h := (range_equivalentPointsMap_le_smoothAffinesSmoothMaps Y _ ⟨e.1.1, rfl⟩ (𝟙 _)).2.2.1
  rw [op_id, Functor.map_id_apply] at h
  exact Eq.mp (congrArg animatedAlgebras.IsFlat e.2) h

omit [CharZero k] in
/-- Every smooth dg point presents a point equivalent to an affine smooth over `Y`. -/
theorem exists_diagramPointsMap_eq [Quasicategory Y.points]
    (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (hw : IsSmoothPoint Y ((dgPoints.point Y).app _ w)) :
    ∃ x : (diagramPoints (equivalentPoints.map (smoothAffinesSmoothMaps Y).ι ≫ Y.proj) :
      SSet.{u + 1}) _⦋0⦌,
      (diagramPointsMap Y (equivalentPoints.map (smoothAffinesSmoothMaps Y).ι)).app _ x = w := by
  have hH : IsInvertibleTransformation (fst Y.points Δ[1]) := fun x =>
    isInvertibleEdge_of_edge_eq (f := SSet.Edge.id x)
      (by simpa using (InfinityCat.component_fst_comp (𝟙 Y.points) x).symm)
      (isInvertibleEdge_id x)
  let c := invertibleArrows.ofCylinder _ hH
  have h₀ : c ≫ invertibleArrows.ev Y.points 0 = 𝟙 _ :=
    (invertibleArrows.ofCylinder_ev_zero _ hH).trans (ι₀_fst _)
  have h₁ : c ≫ invertibleArrows.ev Y.points 1 = 𝟙 _ :=
    (invertibleArrows.ofCylinder_ev_one _ hH).trans (ι₁_fst _)
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) w.1.1
  have e₀ := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) w.1.1
  exact ⟨⟨(⟨(⟨w.1.1, mem_smoothAffinesSmoothMaps Y hw⟩, c.app (op ⦋0⦌) w.1.1), e₀.symm⟩, w.1.2),
    (congrArg (Y.proj.app _) e₁).trans w.2⟩, Subtype.ext (Prod.ext e₁ rfl)⟩

/-- Vanishing of homology in degrees `D` of the restrictions of a sheaf to the affines smooth
over `Y` with smooth maps is vanishing at all smooth dg points. -/
theorem forall_sectionTuple_iff [Quasicategory Y.points] (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (D : ℤ → Prop) :
    (∀ x b, ∀ n : ℤ, D n →
      ((valueTupleAt
        (diagramPoints.algebra (equivalentPoints.map (smoothAffinesSmoothMaps Y).ι ≫ Y.proj))
        ((diagramRestriction Y (smoothAffinesSmoothMaps Y).ι).app _ F) x).obj
          b).toDGModule.HomologyVanishes n) ↔
    ∀ w, IsSmoothPoint Y ((dgPoints.point Y).app _ w) → ∀ b, ∀ n : ℤ, D n →
      ((valueTuple Y F w).obj b).toDGModule.HomologyVanishes n := by
  let E : SemifreeTuple k → Prop := fun T =>
    ∀ b, ∀ n : ℤ, D n → (T.obj b).toDGModule.HomologyVanishes n
  refine ⟨fun hF w hw => ?_, fun hF x => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_diagramPointsMap_eq Y w hw
    exact Eq.mp (congrArg E
      (sectionTuple_diagramRestriction Y (smoothAffinesSmoothMaps Y).ι F x)) (hF x)
  · exact Eq.mpr (congrArg E (sectionTuple_diagramRestriction Y (smoothAffinesSmoothMaps Y).ι F x))
      (hF _ (isSmoothPoint_of_mem_smoothAffinesSmoothMaps Y
        (range_equivalentPointsMap_le_smoothAffinesSmoothMaps Y _ ⟨x.1.1, rfl⟩)))

variable {Y}

/-- **The t-structure on sheaves.**  If dg algebras model animated algebras and sheaves descend to
the affines smooth over `Y` with smooth maps, sheaves have one t-structure with halves the
sheaves with connective, resp. coconnective, pullback to each smooth atlas. -/
theorem exists_isTStructure_eq_atlas (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hres : InfinityCat.IsEquivalence (diagramRestriction Y (smoothAffinesSmoothMaps Y).ι)) :
    ∃ P Q : Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌),
      IsTStructure (QCoh Y : SSet.{u + 1}) P Q ∧
      ∀ (ι : Type (u + 1)) (v : ι → Y.points _⦋0⦌), IsSmoothAtlas Y v →
        P = atlasConnective Y v ∧ Q = atlasCoconnective Y v := by
  refine ⟨{F | ∀ w, IsSmoothPoint Y ((dgPoints.point Y).app _ w) → ∀ a, ∀ n : ℤ, n < 0 →
      ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n},
    {F | ∀ w, IsSmoothPoint Y ((dgPoints.point Y).app _ w) → ∀ a, ∀ n : ℤ, 0 < n →
      ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n}, ?_,
    fun ι v hv => ⟨(atlasConnective_eq hT hv).symm, (atlasCoconnective_eq hT hv).symm⟩⟩
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  have h := (isTStructure_moduleSectionsUnderlying
    (diagramPoints.algebra (equivalentPoints.map (smoothAffinesSmoothMaps Y).ι ≫ Y.proj))
    isPresentable_moduleCategory (isFlat_of_smoothAffinesSmoothMaps Y)).preimage hres
  exact Eq.mp (congrArg₂ (IsTStructure _)
    (Set.ext fun F => forall_sectionTuple_iff Y F (· < 0))
    (Set.ext fun F => forall_sectionTuple_iff Y F (0 < ·))) h

end DerivedGeometry.Prestack

import Canon.DerivedGeometry.DerivedQCohTensor
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.GlobalSections
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.UniversalResolution
import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Components
import Canon.Lemmas.DerivedGeometry.DGModule.SurjectiveBaseChange
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges

/-!
# CoCartesian edges of global sections are quasi-isomorphisms

A map of K-flat complexes on an affine scheme whose edge of global sections is coCartesian is a
quasi-isomorphism on global sections.

## Main results

* `DerivedGeometry.ModuleTuple.quasiIsomorphisms_of_isCoCartesianEdge`: single dg modules;
* `DerivedGeometry.quasiIso_sections_of_isCoCartesianEdge`: K-flat complexes.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry.Koszul AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A coCartesian edge of single modules over an isomorphism of algebras comes from a
quasi-isomorphism of the modules. -/
theorem SemifreeTuples.quasiIsomorphisms_of_isCoCartesianEdge {φ : R.1 ⟶ S.1} [IsIso φ]
    {M : Fin 1 → SemifreeModule R.1.obj} {N : Fin 1 → SemifreeModule S.1.obj}
    {f : @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of 1, M⟩ ⟨S, FinPtd.of 1, N⟩}
    (hφ : f.hom.algHom = φ) (hindex : f.hom.indexHom = 𝟙 _)
    (Φ : (M 0).toDGModule ⟶ (N 0).toDGModule.restrictScalars φ.hom)
    (hf : ∀ x, (f.hom.maps 0).toFun x = Φ.toLinearMap (x 0).val)
    (h : IsCoCartesianEdge (moduleFamilyProj k) (edge f)) :
    DGModule.quasiIsomorphisms R.1.obj Φ := by
  obtain ⟨M, rfl⟩ : ∃ M', M = fun _ => M' :=
    ⟨M 0, funext fun j => congrArg M (Subsingleton.elim j 0)⟩
  obtain ⟨N, rfl⟩ : ∃ N', N = fun _ => N' :=
    ⟨N 0, funext fun j => congrArg N (Subsingleton.elim j 0)⟩
  let g : (⟨R, M⟩ : SemifreePair k) ⟶ ⟨S, N⟩ := ⟨φ.hom, Φ⟩
  have hg : (SemifreePair.toTuples k).map g = f := by
    refine InducedCategory.hom_ext (ModuleTuple.Hom.ext hφ.symm hindex.symm fun j x => ?_)
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    exact (hf x).symm
  have he : SemifreePair.edge g = edge f :=
    (congrArg ((toFamily k).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm :
      ComposableArrows.mk₁ g ⋙ SemifreePair.toTuples k =
        ComposableArrows.mk₁ ((SemifreePair.toTuples k).map g))).trans (congrArg edge hg)
  have hq := (SemifreePair.isCoCartesianEdge_edge_proj_iff g).1 (he ▸ h)
  have hinv (b : S.1.obj.carrier) : φ.hom.toAlgHom ((inv φ).hom.toAlgHom b) = b :=
    congrArg (fun ψ : S.1 ⟶ S.1 => ψ.hom.toAlgHom b) (IsIso.inv_hom_id φ)
  have hinj : Function.Injective φ.hom.toAlgHom := Function.LeftInverse.injective
    fun a => congrArg (fun ψ : R.1 ⟶ R.1 => ψ.hom.toAlgHom a) (IsIso.hom_inv_id φ)
  have h₂ := (DGModule.quasiIsomorphisms R.1.obj).comp_mem _ _
    (DGModule.isAcyclicSurjection_toBaseChangeHom_of_kernel φ.hom
      (fun _ b hb => ⟨_, (inv φ).hom.map_mem hb, hinv b⟩) (fun _ a _ h₀ _ =>
        ⟨0, zero_mem _, map_zero _, (map_zero _).trans (hinj (h₀.trans (map_zero _).symm)).symm⟩)
      M).quasiIsomorphisms
    (DGModule.quasiIsomorphisms_restrictHom φ.hom hq)
  exact (DGModule.toBaseChangeHom_baseChangeLift φ.hom Φ) ▸ h₂

/-- **A map of single modules over an isomorphism of algebras is a quasi-isomorphism** if the
edge of its replacement is coCartesian. -/
theorem ModuleTuple.quasiIsomorphisms_of_isCoCartesianEdge {A B : CommDGAlgCat.{u} k} {φ : A ⟶ B}
    [IsIso φ] {M : Fin 1 → DGModule A.obj} {N : Fin 1 → DGModule B.obj}
    (m : (⟨A, FinPtd.of 1, M⟩ : ModuleTuple.{u} k) ⟶ ⟨B, FinPtd.of 1, N⟩)
    (hφ : m.algHom = φ) (hm : m.indexHom = 𝟙 _) (T : M 0 ⟶ (N 0).restrictScalars φ.hom)
    (hT : ∀ x, (m.maps (0 : Fin 1)).toFun x = T.toLinearMap (x (0 : Fin 1)).val)
    (h : IsCoCartesianEdge (moduleFamilyProj k)
      (SemifreeTuples.edge ((toSemifreeTuples k).map m))) :
    DGModule.quasiIsomorphisms A.obj T := by
  subst hφ
  let X : ModuleTuple.{u} k := ⟨A, FinPtd.of 1, M⟩
  let Y : ModuleTuple.{u} k := ⟨B, FinPtd.of 1, N⟩
  let f := (toSemifreeTuples k).map m
  have hfib : fibre f.hom.indexHom (0 : Fin 1) = {(0 : Fin 1)} :=
    show fibre m.indexHom (0 : Fin 1) = {0} from hm ▸ ModuleTuple.fibre_id.{u} (0 : Fin 1)
  obtain ⟨Φ, hΦ⟩ := MultilinearMap.exists_semilinear
    (((replacementAlong (resolutionProjNat k)).map m).maps (0 : Fin 1)) hfib
  have : IsIso (X := semifreeResolution A) (Y := semifreeResolution B)
    ((semifreeResolutionFunctor k).map m.algHom) := Functor.map_isIso _ _
  have hq := SemifreeTuples.quasiIsomorphisms_of_isCoCartesianEdge
    (R := ⟨semifreeResolution A, isSemifree_semifreeResolution A⟩)
    (S := ⟨semifreeResolution B, isSemifree_semifreeResolution B⟩)
    (M := replacementModule (restrictObj (resolutionProjNat k) X))
    (N := replacementModule (restrictObj (resolutionProjNat k) Y)) (f := f)
    (φ := (semifreeResolutionFunctor k).map m.algHom) rfl hm Φ hΦ h
  classical
  let Q := fun l : Fin 1 => (replacementModule (restrictObj (resolutionProjNat k) X) l).toDGModule
  let p := replacementComponent (resolutionProjNat k) X (0 : Fin 1)
  let q := replacementComponent (resolutionProjNat k) Y (0 : Fin 1)
  have e : ∀ {d : ℤ} x, x ∈ (Q 0).deg d →
      q.toLinearMap (Φ.toLinearMap x) = T.toLinearMap (p.toLinearMap x) := fun {d} x hx => by
    let z : ∀ l, (Q l).Homog := Function.update (fun l => (Q l).zeroHomog) 0 ⟨d, x, hx⟩
    have hz : z 0 = ⟨d, x, hx⟩ := Function.update_self _ _ _
    refine (congrArg (fun w => q.toLinearMap (Φ.toLinearMap (DGModule.Homog.val w))) hz).symm
      |>.trans ((congrArg q.toLinearMap (hΦ z)).symm.trans
        ((replacementComponent_map (resolutionProjNat k) m (0 : Fin 1) z).trans ((hT _).trans ?_)))
    exact congrArg (fun w => T.toLinearMap (p.toLinearMap (DGModule.Homog.val w))) hz
  have hp := quasiIsomorphisms_replacementComponent (resolutionProjNat k) X (0 : Fin 1)
  have hc := (DGModule.quasiIsomorphisms _).comp_mem _ _ hq
    (DGModule.quasiIsomorphisms_restrictHom ((semifreeResolutionFunctor k).map m.algHom).hom
      (quasiIsomorphisms_replacementComponent (resolutionProjNat k) Y (0 : Fin 1)))
  refine DGModule.of_quasiIsomorphisms_restrictHom ((resolutionProjNat k).app A).hom
    ((DGModule.quasiIsomorphisms _).of_precomp p _ hp fun d => ⟨fun y hy => ?_, fun x hx hb => ?_⟩)
  · obtain ⟨x, hx, hb⟩ := (hc d).1 y hy
    let y₀ : (N 0).carrier := y
    exact ⟨x, hx, (congrArg (fun w : (N 0).carrier => w - y₀ ∈ (N 0).boundaries d)
      (e x hx.1)).mp hb⟩
  · refine (hc d).2 x hx ?_
    exact (congrArg (fun w : (N 0).carrier => w ∈ (N 0).boundaries d) (e x hx.1)).mpr hb

attribute [local instance] Scheme.functionsAlgebraStructure

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} {Y : P.FullSubcategory}
  {K L : (Scheme.isKFlatQuasicoherent Y.obj.left).FullSubcategory}

/-- **A map of K-flat complexes is a quasi-isomorphism on global sections** if the edge of these
is coCartesian. -/
theorem quasiIso_sections_of_isCoCartesianEdge (ψ : K ⟶ L)
    (h : IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
      ((ModuleTuple.toSemifreeTuples k).map
        (Scheme.KFlatTuple.sectionsTupleMap ((Scheme.KFlatTuple.single Y).map ψ))))) :
    QuasiIso (((Scheme.Modules.openModuleSections ⊤).mapHomologicalComplex
      (ComplexShape.up ℤ)).map ψ.hom) := by
  let m := Scheme.KFlatTuple.sectionsTupleMap ((Scheme.KFlatTuple.single Y).map ψ)
  have : IsIso m.algHom := by
    have hid : m.algHom =
        𝟙 (Scheme.KFlatTuple.sectionsTuple ((Scheme.KFlatTuple.single Y).obj K)).alg :=
      ObjectProperty.hom_ext _ rfl
    rw [hid]
    exact IsIso.id _
  have hfib : fibre m.indexHom (0 : Fin 1) = {(0 : Fin 1)} := ModuleTuple.fibre_id.{u} (0 : Fin 1)
  obtain ⟨T, hT⟩ := MultilinearMap.exists_semilinear (m.maps (0 : Fin 1)) hfib
  have hq := ModuleTuple.quasiIsomorphisms_of_isCoCartesianEdge (φ := m.algHom) m rfl rfl T hT h
  let S := Scheme.sectionsModuleMap (k := k) ψ.hom
  have e : ∀ {d : ℤ} x, x ∈ (Scheme.sectionsModule Y.obj K.obj).deg d →
      T.toLinearMap x = S.toLinearMap x := fun {d} x hx => by
    let z : ∀ l : Fin 1, (Scheme.sectionsModule Y.obj K.obj).Homog := fun _ => ⟨d, x, hx⟩
    obtain ⟨y, rfl⟩ := hx
    refine (hT z).symm.trans (Eq.trans ?_ (Scheme.sectionsModuleMap_of ψ.hom d y).symm)
    have key : ∀ D, D = d → DirectSum.of (fun n : ℤ => (Scheme.sectionsComplex L.obj ⊤).X (-n)) D
        ((ψ.hom.f (-D)).app ⊤ ((Scheme.homogSection (z 0)).component (-D))) =
        DirectSum.of (fun n : ℤ => (Scheme.sectionsComplex L.obj ⊤).X (-n)) d
          ((ψ.hom.f (-d)).app ⊤ y) := by
      rintro D rfl
      rw [Scheme.homogSection_eq (z 0) y rfl rfl, Scheme.GradedSection.component_self]
    exact key _ (Finset.sum_singleton _ _)
  have hS : DGModule.quasiIsomorphisms _ S := fun d => by
    refine ⟨fun y hy => ?_, fun x hx hb => (hq d).2 x hx ?_⟩
    · obtain ⟨x, hx, hb⟩ := (hq d).1 y hy
      exact ⟨x, hx, (congrArg (fun w => w - y ∈ (Scheme.sectionsModule Y.obj L.obj).boundaries d)
        (e x hx.1)).mp hb⟩
    · exact (congrArg (fun w => w ∈ (Scheme.sectionsModule Y.obj L.obj).boundaries d)
        (e x hx.1)).mpr hb
  have hc : QuasiIso (DGModule.degreeCochainMap (Scheme.sectionsModuleMap (k := k) ψ.hom)) :=
    (DGModule.quasiIso_degreeCochainMap_iff S).2 hS
  rw [Scheme.sectionsModuleMap, DGModule.degreeCochainMap_toOfComplex,
    quasiIso_iff_comp_right] at hc
  have key : ∀ {A B C : CochainComplex (ModuleCat.{u} Γ(Y.obj.left, ⊤)) ℤ} (a : A ≅ B) (b : B ⟶ C),
      QuasiIso (a.hom ≫ b) → QuasiIso b := fun a b => (quasiIso_iff_comp_left a.hom b).1
  exact key (DGModule.cochainOfComplexIso (Scheme.sectionsComplex K.obj ⊤)).symm _ hc

end DerivedGeometry

/-
Coherent data on families of marked surfaces whose values at covers are universal.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFusion
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CoveringClass
import Canon.Bridge.Proofs.FactorizationHomology.Families.SymMon
import Canon.Bridge.Proofs.InfinityCat.Powers.Fibrations
import Canon.Bridge.Proofs.SkeinHomology.LFPHorns

/-!
# Symmetric monoidal maps from coherent data on families of marked surfaces

The ∞-category of marked surfaces is a quasicategory over pointed finite sets.  A coCartesian edge
out of a family differs from the edge to the disjoint unions of its members by an equivalence, so
coherent data with universal values at the covers give a symmetric monoidal functor.

* `FactorizationHomology.Bridge.innerFibration_mkd2Op`: the structure map is an inner fibration.
* `FactorizationHomology.Bridge.IsMarkedCover`, `exists_markedUnion`: covers by marked surfaces.
* `FamPseudoOn.isSymMonFunctor_toMkd2Map`: the symmetric monoidal functor.
-/

universe u w

open CategoryTheory Simplicial Opposite Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

/-- The long edge of a triangle covers the marks when the two others do. -/
theorem edgeCovers_δ_one
    (S : (OperadicNerve forget.{u} MarkedPointSurface.continuous_comp.{u}) _⦋2⦌)
    (h₂ : Mkd2Op.EdgeCovers ((OperadicNerve _ _).δ 2 S))
    (h₀ : Mkd2Op.EdgeCovers ((OperadicNerve _ _).δ 0 S)) :
    Mkd2Op.EdgeCovers ((OperadicNerve _ _).δ 1 S) := by
  have h01 : CoversMarks ((CoherentNerve.underlying S).map (CoherentNerve.edgePath
      (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ (by decide : (0 : Fin 3) ≤ 1))) :=
    (iff_of_eq (congrArg CoversMarks (CoherentNerve.underlying_face_map S 2))).1 h₂
  have h12 : CoversMarks ((CoherentNerve.underlying S).map (CoherentNerve.edgePath
      (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide : (1 : Fin 3) ≤ 2))) :=
    (iff_of_eq (congrArg CoversMarks (CoherentNerve.underlying_face_map S 0))).1 h₀
  refine (iff_of_eq (congrArg CoversMarks (CoherentNerve.underlying_face_map S 1))).2 ?_
  have p : CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide : (0 : Fin 3) ≤ 2) ⟶
      CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ (by decide : (0 : Fin 3) ≤ 1) ≫
        CoherentNerve.edgePath (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide : (1 : Fin 3) ≤ 2) := by
    refine ⟨⟨⟨?_⟩⟩⟩
    rintro t (rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  exact (coversMarks_congr ((CoherentNerve.map_underlying_eq_of_hom
    (Fam.isConstantOnEdges_indexFunctor forget.{u} MarkedPointSurface.continuous_comp.{u}) S
      p).trans (congrArg Fam.Hom.index ((CoherentNerve.underlying S).map_comp _ _)))).2
    (coversMarks_comp_of h01 h12)

theorem innerFibration_coveringSubcomplex_ι :
    SSet.InnerFibration Mkd2Op.coveringSubcomplex.{u}.ι :=
  innerFibration_ι_of_forall_edge Mkd2Op.coveringSubcomplex.{u} (fun _ hx e => by
    have h := hx e (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h) fun t h₂ h₀ e => by
    have h₂' := h₂ (𝟙 _)
    have h₀' := h₀ (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h₂' h₀'
    exact edge_mem_of_edgeCovers _ (edgeCovers_δ_one t h₂' h₀') e
where
  edge_mem_of_edgeCovers
      (x : (OperadicNerve forget.{u} MarkedPointSurface.continuous_comp.{u}) _⦋1⦌)
      (h : Mkd2Op.EdgeCovers x) : x ∈ Mkd2Op.coveringSubcomplex.{u}.obj (op ⦋1⦌) := by
    obtain ⟨X, Y, F, rfl⟩ := exists_edge_eq x
    exact Mkd2Op.edge_mem F ((Mkd2Op.edgeCovers_edge_iff F).1 h)

/-- The marked surfaces form a quasicategory. -/
instance quasicategory_mkd2Op : SSet.Quasicategory (Mkd2Op.{u}).1 :=
  @SSet.quasicategory_of_innerFibration _ _ Mkd2Op.coveringSubcomplex.{u}.ι
    innerFibration_coveringSubcomplex_ι _

/-- The structure map of the marked surfaces is an inner fibration. -/
theorem innerFibration_mkd2Op : SSet.InnerFibration (Mkd2Op.{u}).2 :=
  innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _

/-- Every point of a member of the target is in an image. -/
def IsMarkedCover {X Y : Families.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (j : Fin Y.1) (y : (Y.2 j).surface),
    ∃ (i : Fin X.1) (h : Fam.Hom.index F i = some j) (x : (X.2 i).surface),
      forget.map (slot F h) x = y

namespace IsMarkedCover

variable {X Y : Families.{u}} {F : X ⟶ Y}

/-- The members sent to a member cover it disjointly. -/
theorem isCover (hF : IsMarkedCover F) (j : Fin Y.1) :
    IsCover fun i : {i : Fin X.1 // Fam.Hom.index F i = some j} => (slot F i.2).1 where
  disjoint i i' hne := disjoint_slot F (fun e => hne (Subtype.ext e)) i.2 i'.2
  exists_eq y := by
    obtain ⟨i, h, x, hx⟩ := hF j y
    exact ⟨⟨i, h⟩, x, hx⟩

theorem coversMarks (hF : IsMarkedCover F) : CoversMarks F := fun j q _ => by
  obtain ⟨i, h, x, hx⟩ := hF j q
  exact ⟨i, slot F h, slot_spec F h, x, hx⟩

/-- A cover is coCartesian. -/
theorem isCoCartesianEdge (hF : IsMarkedCover F) :
    IsCoCartesianEdge (Mkd2Op.{u}).2 ⟨edge F, Mkd2Op.edge_mem F hF.coversMarks⟩ := by
  refine isCoCartesianEdge_covering _
    (isCoCartesianEdge_edge_of_forall_isDisjointUnion F fun j inc hinc => ?_)
  obtain rfl : inc = fun i => slot F i.2 := funext fun i => (slot_eq F i.2 (hinc i)).symm
  exact isDisjointUnion_marked _ (hF.isCover j)

end IsMarkedCover

/-- Finitely many marked surfaces have a disjoint union. -/
theorem exists_markedUnion {ι : Type} [Finite ι] (M : ι → MarkedPointSurface.{u}) :
    ∃ (S : MarkedPointSurface.{u}) (inc : ∀ i, M i ⟶ S), IsCover fun i => (inc i).1 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨S, inc, -, hinj, hdisj, hcov, -⟩ :=
    exists_isDisjointUnion (U := Surface.forget.{u} false)
      (Surface.continuous_comp.{u} false) (fun _ => True)
      ⟨(Surface.plane.{u} false).restrict ⊥, trivial, Surface.isEmpty_restrict_bot _,
        fun Z => Surface.nonempty_unique_hom_of_isEmpty _ Z⟩
      (fun A B _ _ => let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion A B
        ⟨S, inl, inr, trivial, h⟩)
      ι (fun i => (M i).surface) fun _ => trivial
  let marks : Finset S := Finset.univ.biUnion fun i =>
    (M i).marks.image (Surface.Hom.toContinuousMap (inc i))
  have hmk : ∀ q, q ∈ marks ↔ ∃ i, ∃ p ∈ (M i).marks, Surface.Hom.toContinuousMap (inc i) p = q :=
    fun q => by simp [marks]
  refine ⟨⟨S, marks, fun q hq => ?_⟩, fun i => ⟨inc i, fun p => ?_⟩,
    ⟨fun i i' hne => hdisj hne, fun y => mem_iUnion.1 (hcov ▸ mem_univ y)⟩⟩
  · obtain ⟨i, p, hp, rfl⟩ := (hmk q).1 hq
    exact fun h => (M i).not_isBoundaryPoint p hp ((Surface.Hom.isBoundaryPoint_iff (inc i) p).1 h)
  · refine ((hmk _).trans ⟨fun ⟨l, q, hq, e⟩ => ?_, fun hp => ⟨i, p, hp, rfl⟩⟩)
    by_cases hl : l = i
    · subst hl
      exact hinj l e ▸ hq
    · exact absurd ⟨p, rfl⟩ (disjoint_left.1 (hdisj hl) ⟨q, e⟩)

namespace FamPseudoOn

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [Field k] (W : FamPseudoOn k coveringClass.{w + 1} fun _ => True)

/-- The value of the map at an edge is the value of its morphism. -/
theorem toMkd2Map_app_edge {X Y : coveringClass.{w + 1}.Wide} (F : X ⟶ Y) :
    (W.toMkd2Map fun _ => trivial).app (op ⦋1⦌) ⟨edge F.1, Mkd2Op.edge_mem F.1 F.2⟩ =
      PrOp.edge ((W.val ⟨X, fun _ => trivial⟩ ⟨Y, fun _ => trivial⟩).obj ⟨F⟩) := by
  refine Eq.trans (PrOp.edge_hom _).symm ?_
  refine congrArg (fun f => PrOp.edge f) ((CellMap.underlying_toFunctor_map _ _).trans ?_)
  exact W.val_congr (X := ⟨X, fun _ => trivial⟩) (Y := ⟨Y, fun _ => trivial⟩)
    (FamClass.wide_ext (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _))

/-- **Coherent data on all families of marked surfaces with universal values at covers give a
symmetric monoidal functor.** -/
theorem isSymMonFunctor_toMkd2Map
    (hW : ∀ (X Y : coveringClass.{w + 1}.Wide) (F : X ⟶ Y), IsMarkedCover F.1 →
      IsUniversalHom ((W.val ⟨X, fun _ => trivial⟩ ⟨Y, fun _ => trivial⟩).obj ⟨F⟩)) :
    IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) (W.toMkd2Map fun _ => trivial) := by
  refine ⟨W.toMkd2Map_proj _, ?_⟩
  rintro ⟨e, heA⟩ he
  obtain ⟨X, Y, F, rfl⟩ := exists_edge_eq e
  choose S inc hS using fun j : Fin Y.1 =>
    exists_markedUnion fun i : {i : Fin X.1 // Fam.Hom.index F i = some j} => X.2 i.1
  obtain ⟨u, hu, hus⟩ := exists_hom_of_slots (X := X) (Y := (⟨Y.1, S⟩ : Families.{w + 1}))
    (Fam.Hom.index (X := X) (Y := Y) F) (fun i j h => inc j ⟨i, h⟩) (fun i j h => injective_markedForget_map _)
    (fun i i' hne j h h' => (hS j).disjoint (i := ⟨i, h⟩) (j := ⟨i', h'⟩) fun e => hne (congrArg Subtype.val e))
  have huc : IsMarkedCover u := fun j y => by
    obtain ⟨⟨i, hi⟩, x, hx⟩ := (hS j).exists_eq y
    refine ⟨i, (congrFun hu i).trans hi, x, ?_⟩
    rw [hus i j hi]
    exact hx
  let E : (Mkd2Op.{w + 1}).1 _⦋1⦌ := ⟨edge F, heA⟩
  let U : (Mkd2Op.{w + 1}).1 _⦋1⦌ := ⟨edge u, Mkd2Op.edge_mem u huc.coversMarks⟩
  let α : FinPtd.of.{w + 2} X.1 ⟶ FinPtd.of Y.1 := Fam.Hom.index F
  have hU : (Mkd2Op.{w + 1}).2.app _ U = ComposableArrows.mk₁ α :=
    (proj_app_edge u).trans (congrArg (fun β : Fin X.1 → Option (Fin Y.1) =>
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{w + 2} X.1) (X₁ := FinPtd.of.{w + 2} Y.1) β) hu)
  have hE : (Mkd2Op.{w + 1}).2.app _ E = ComposableArrows.mk₁ α := proj_app_edge F
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := huc.isCoCartesianEdge.exists_two_simplex E
    (Subtype.ext ((δ_one_edge F).trans (δ_one_edge u).symm))
    (ComposableArrows.mk₂ α (𝟙 _)) ((nerve.δ₂_mk₂_eq _ _).trans hU.symm)
    ((nerve.δ₁_mk₂_eq _ _).trans
      ((congrArg ComposableArrows.mk₁ (Category.comp_id α)).trans hE.symm))
  let g := (Mkd2Op.{w + 1}).1.δ 0 σ
  have hg₀ : (Mkd2Op.{w + 1}).2.app _ g =
      NFin.{w + 2}.σ 0 (ComposableArrows.mk₀ (FinPtd.of.{w + 2} Y.1)) := by
    rw [SSet.δ_naturality_apply, hσ]
    exact (nerve.δ₀_mk₂_eq _ _).trans (nerve.σ₀_mk₀_eq _).symm
  have hg : IsCoCartesianEdge (Mkd2Op.{w + 1}).2 g :=
    IsCoCartesianEdge.of_triangle innerFibration_mkd2Op σ (hσ₂ ▸ huc.isCoCartesianEdge)
      (hσ₁ ▸ he)
  obtain ⟨I⟩ := hg.isEquivalenceEdge_of_degenerate innerFibration_mkd2Op hg₀
  let G := W.toMkd2Map fun _ => trivial
  have hGu : IsCoCartesianEdge (PrOp.proj k) (G.app _ U) :=
    (congrArg (IsCoCartesianEdge (PrOp.proj k))
      (toMkd2Map_app_edge W (X := ⟨X⟩) (Y := ⟨⟨Y.1, S⟩⟩) ⟨u, huc.coversMarks⟩)).mpr
        (IsUniversalHom.isCoCartesianEdge (hW _ _ _ huc))
  change IsCoCartesianEdge (PrOp.proj k) (G.app _ E)
  rw [show E = _ from hσ₁.symm, SSet.δ_naturality_apply]
  refine IsCoCartesianEdge.comp_triangle PrOp.innerFibration_proj _ ?_ ?_
  · rw [← SSet.δ_naturality_apply, hσ₂]
    exact hGu
  · rw [← SSet.δ_naturality_apply]
    exact isCoCartesianEdge_of_isEquivalenceEdge PrOp.innerFibration_proj
      (SSet.isEquivalenceEdge_of_edge_eq (e := (SSet.Edge.mk' g).map G) rfl ⟨I.map G⟩)

end FamPseudoOn

end FactorizationHomology.Bridge

end

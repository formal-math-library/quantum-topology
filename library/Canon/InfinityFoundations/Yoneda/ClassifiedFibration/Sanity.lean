import Canon.InfinityFoundations.Yoneda.ClassifiedFibration
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization.Sanity
import Canon.InfinityCat.AltSlice.Sanity
import Canon.InfinityFoundations.MappingSpace.Sanity
import Canon.Lemmas.FurtherTheory.Yoneda.YonedaMapExamples
import Canon.Lemmas.StatementNotions.Yoneda.UniversalFibration

/-!
# Tests for the left fibration classified by a functor to spaces

The fibre of pointed spaces over a space is the space: its vertices are the points, its
components those of the space; the identity of the point is a zero object.  The points of the
left fibration classified by `F` over `b` are the edges from the point to `F b`, and its
projection is the only natural family of maps to the base.
-/

namespace InfinityFoundations

namespace YonedaSanity

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open MappingSpaceSanity (pullback_exists pullback_ext)

noncomputable section

/-- The universal left fibration is a left fibration. -/
theorem leftFibrations_pointedSpacesProjection :
    SSet.leftFibrations pointedSpacesProjection.{w} := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  exact InfinityCat.altSlice.leftFibrations_forget _

/-- The points of the universal left fibration over a space are the edges from the point to it. -/
theorem exists_pointedSpacesProjection_eq_iff (x : kanComplexNerve.{w} _⦋0⦌) :
    (∃ s, pointedSpacesProjection.{w}.app _ s = x) ↔
      Nonempty (Edge kanComplexNerve.point x) := by
  refine (InfinityCat.AltSliceSanity.altSlice_vertex_iff_cocone _ x).trans ⟨?_, ?_⟩
  · rintro ⟨h, h₀, h₁⟩
    let z : (Δ[0] : SSet.{w + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    exact ⟨Edge.mk (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ h))
      ((InfinityCat.δ_one_component _ _).trans
        (by rw [h₀]; exact InfinityCat.MapSpace.const_app_vertex _ z))
      ((InfinityCat.δ_zero_component _ _).trans
        (by rw [h₁]; exact InfinityCat.MapSpace.const_app_vertex _ z))⟩
  · rintro ⟨e⟩
    refine ⟨snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge, ?_, ?_⟩
    · rw [ι₀_snd_assoc, const_comp]
      exact congrArg SSet.const (Eq.trans (congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ =>
        kanComplexNerve.{w}.map t.op e.edge)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (l : Fin 1) => by
          fin_cases l; rfl)))) e.src_eq)
    · rw [ι₁_snd_assoc, const_comp]
      exact congrArg SSet.const (Eq.trans (congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ =>
        kanComplexNerve.{w}.map t.op e.edge)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (l : Fin 1) => by
          fin_cases l; rfl)))) e.tgt_eq)

/-- No edge leads from the point to the empty space. -/
theorem isEmpty_edge_point_empty :
    IsEmpty (Edge kanComplexNerve.point GeometricRealizationSanity.emptyVertex.{w}) := by
  have h : IsEmpty (((GeometricRealizationSanity.emptyVertex.{w}).obj ⟨⟨0⟩⟩).obj.obj (op ⦋0⦌)) := by
    dsimp [GeometricRealizationSanity.emptyVertex, kanComplexNerve.ofKanComplex,
      GeometricRealizationSanity.emptyKan]
    infer_instance
  exact ⟨fun e => GeometricRealizationSanity.false_of_edge_to_empty e.edge e.src_eq e.tgt_eq
    (stdSimplex.obj₀Equiv.symm 0) h⟩

/-- No point of the universal left fibration lies over the empty space. -/
theorem not_exists_pointedSpacesProjection_eq_empty :
    ¬ ∃ s, pointedSpacesProjection.{w}.app _ s = GeometricRealizationSanity.emptyVertex := by
  rw [exists_pointedSpacesProjection_eq_iff]
  exact fun ⟨e⟩ => isEmpty_edge_point_empty.{w}.false e

/-- The identity of the point is a point of the universal left fibration. -/
theorem exists_pointedSpacesProjection_eq_point :
    ∃ s, pointedSpacesProjection.{w}.app _ s = kanComplexNerve.point :=
  (exists_pointedSpacesProjection_eq_iff _).2 ⟨Edge.id _⟩

/-- The universal left fibration is not surjective on objects: some spaces have no point. -/
theorem exists_not_exists_pointedSpacesProjection_eq :
    ∃ x, ¬ ∃ s, pointedSpacesProjection.{w}.app (op ⦋0⦌) s = x :=
  ⟨_, not_exists_pointedSpacesProjection_eq_empty⟩

/-- The edge from the point that a point of the universal left fibration gives. -/
def pointEdge (s : (InfinityCat.altSlice (SSet.const kanComplexNerve.point :
      (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w})) _⦋0⦌) :
    Edge kanComplexNerve.point (pointedSpacesProjection.app _ s) :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const
      (((stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{w + 1}) _⦋0⦌),
        stdSimplex.obj₀Equiv.symm 0) : ((Δ[0] : SSet.{w + 1}) ⊗ Δ[0]) _⦋0⦌)) (𝟙 Δ[1]) ≫ s.1.1))
    ((InfinityCat.δ_one_component _ _).trans
      ((congrArg (fun f : ((Δ[0] : SSet.{w + 1}) ⊗ Δ[0]) ⟶ kanComplexNerve.{w} =>
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) s.2.1).trans
        (InfinityCat.MapSpace.const_app_vertex _ _)))
    ((InfinityCat.δ_zero_component _ _).trans
      ((congrArg (fun f : ((Δ[0] : SSet.{w + 1}) ⊗ Δ[0]) ⟶ kanComplexNerve.{w} =>
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) s.2.2).trans
        (congrArg (s.1.2.app _) (stdSimplex.obj₀Equiv.injective
          (Subsingleton.elim (α := Fin 1) _ _)))))

/-- Two points of a space that are joined by an edge over its identity give homotopic edges. -/
theorem homMk_pointEdge_eq_of_edge {x : kanComplexNerve.{w} _⦋0⦌}
    {s t : (InfinityCat.altSlice (SSet.const kanComplexNerve.point :
      (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w})) _⦋0⦌} (ε : Edge s t)
    (hε : pointedSpacesProjection.app _ ε.edge = kanComplexNerve.{w}.σ 0 x)
    (es et : Edge kanComplexNerve.point x) (hes : es.edge = (pointEdge s).edge)
    (het : et.edge = (pointEdge t).edge) :
    Truncated.HomotopyCategory.homMk es.toTruncated =
      Truncated.HomotopyCategory.homMk et.toTruncated := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  let z : (Δ[0] : SSet.{w + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let G := ε.edge.1.1
  let φ : (Δ[1] : SSet.{w + 1}) ⊗ Δ[1] ⟶ kanComplexNerve.{w} :=
    (lift (SSet.const z) (𝟙 Δ[1]) ▷ Δ[1]) ≫ G
  let sq := InfinityCat.squareEdge.{w + 1}
  let id₁ : (Δ[1] : SSet.{w + 1}) _⦋1⦌ := stdSimplex.edge 1 0 1 (Fin.zero_le _)
  let pt₁ : ((Δ[0] : SSet.{w + 1}) ⊗ Δ[1]) _⦋1⦌ := (stdSimplex.const 0 0 _, id₁)
  let endPt (i : Fin 2) : (Δ[1] : SSet.{w + 1}) _⦋1⦌ := stdSimplex.const 1 i _
  have hφ : ∀ u : ((Δ[1] : SSet.{w + 1}) ⊗ Δ[1]) _⦋1⦌,
      φ.app _ u = G.app _ (((stdSimplex.const 0 0 _, u.1) :
        ((Δ[0] : SSet.{w + 1}) ⊗ Δ[1]) _⦋1⦌), u.2) := fun u =>
    congrArg (G.app _) (Prod.ext (Prod.ext
      (SSet.stdSimplex.ext _ _ fun a => Subsingleton.elim (α := Fin 1) _ _) rfl) rfl)
  have hb₀ : (ι₀ ≫ G).app _ pt₁ = G.app _ (pt₁, endPt 0) :=
    congrArg (G.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl))
  have hb₁ : (ι₁ ≫ G).app _ pt₁ = G.app _ (pt₁, endPt 1) :=
    congrArg (G.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl))
  have hid : id₁ = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{w + 1})) :=
    SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
  have hbot : φ.app _ (sq 0 0 1 0 (Fin.zero_le _) le_rfl).edge =
      kanComplexNerve.{w}.σ 0 kanComplexNerve.point := by
    refine (hφ _).trans ?_
    refine Eq.trans ?_ ((congrArg (fun f : (Δ[0] : SSet.{w + 1}) ⊗ Δ[1] ⟶ kanComplexNerve.{w} =>
      f.app (op ⦋1⦌) pt₁) ε.edge.2.1).trans (InfinityCat.const_app_edge _ _))
    refine Eq.trans ?_ hb₀.symm
    exact congrArg (G.app _) (Prod.ext (Prod.ext rfl rfl)
      (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl))
  have htop : φ.app _ (sq 0 1 1 1 (Fin.zero_le _) le_rfl).edge = kanComplexNerve.{w}.σ 0 x := by
    refine (hφ _).trans (Eq.trans ?_ hε)
    refine Eq.trans ?_ ((congrArg (fun f : (Δ[0] : SSet.{w + 1}) ⊗ Δ[1] ⟶ kanComplexNerve.{w} =>
      f.app (op ⦋1⦌) pt₁) ε.edge.2.2).trans (congrArg (ε.edge.1.2.app _) hid))
    refine Eq.trans ?_ hb₁.symm
    exact congrArg (G.app _) (Prod.ext (Prod.ext rfl rfl)
      (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl))
  have hside : ∀ (i : Fin 2) (u : ((Δ[1] : SSet.{w + 1}) ⊗ Δ[1]) _⦋1⦌),
      u.1 = endPt i → u.2 = id₁ → φ.app _ u = G.app _ (((stdSimplex.const 0 0 _, endPt i) :
        ((Δ[0] : SSet.{w + 1}) ⊗ Δ[1]) _⦋1⦌), id₁) := fun i u h₁ h₂ => by
    rw [hφ, h₁, h₂]
  have hleft : φ.app _ (sq 0 0 0 1 le_rfl (Fin.zero_le _)).edge = es.edge := by
    refine (hside 0 _ (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl) rfl).trans ?_
    refine Eq.trans ?_ ((congrArg (fun v => (pointEdge v).edge) ε.src_eq).trans hes.symm)
    change G.app _ _ = G.app _ ((((Δ[0] : SSet.{w + 1}) ◁
      SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) ▷ Δ[1]).app _
        ((lift (SSet.const ((z, z) : ((Δ[0] : SSet.{w + 1}) ⊗ Δ[0]) _⦋0⦌)) (𝟙 Δ[1])).app _
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{w + 1})))))
    refine congrArg (G.app _) (Prod.ext (Prod.ext ?_ ?_) hid)
    · exact SSet.stdSimplex.ext _ _ fun a => Subsingleton.elim (α := Fin 1) _ _
    · exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
  have hright : φ.app _ (sq 1 0 1 1 le_rfl (Fin.zero_le _)).edge = et.edge := by
    refine (hside 1 _ (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl) rfl).trans ?_
    refine Eq.trans ?_ ((congrArg (fun v => (pointEdge v).edge) ε.tgt_eq).trans het.symm)
    change G.app _ _ = G.app _ ((((Δ[0] : SSet.{w + 1}) ◁
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) ▷ Δ[1]).app _
        ((lift (SSet.const ((z, z) : ((Δ[0] : SSet.{w + 1}) ⊗ Δ[0]) _⦋0⦌)) (𝟙 Δ[1])).app _
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{w + 1})))))
    refine congrArg (G.app _) (Prod.ext (Prod.ext ?_ ?_) hid)
    · exact SSet.stdSimplex.ext _ _ fun a => Subsingleton.elim (α := Fin 1) _ _
    · exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
  have h₀₀ : φ.app _ (InfinityCat.squareVertex 0 0) = kanComplexNerve.point :=
    ((sq 0 0 0 1 le_rfl (Fin.zero_le _)).map φ).src_eq.symm.trans
      ((congrArg (kanComplexNerve.{w}.δ 1) hleft).trans es.src_eq)
  have h₁₁ : φ.app _ (InfinityCat.squareVertex 1 1) = x :=
    ((sq 1 0 1 1 le_rfl (Fin.zero_le _)).map φ).tgt_eq.symm.trans
      ((congrArg (kanComplexNerve.{w}.δ 0) hright).trans et.tgt_eq)
  let d : Edge kanComplexNerve.point x :=
    ((sq 0 0 1 1 (Fin.zero_le _) (Fin.zero_le _)).map φ).ofEq h₀₀ h₁₁
  have a : SSet.Edge.CompStruct es (Edge.id x) d :=
    ((InfinityCat.squareComp.{w + 1} 0 1).map φ).ofEq hleft htop rfl
  have b : SSet.Edge.CompStruct (Edge.id _) et d :=
    ((InfinityCat.squareComp.{w + 1} 1 0).map φ).ofEq hbot hright rfl
  calc Truncated.HomotopyCategory.homMk es.toTruncated
      = Truncated.HomotopyCategory.homMk es.toTruncated ≫
          Truncated.HomotopyCategory.homMk (Edge.id x).toTruncated :=
        (((congrArg (Truncated.HomotopyCategory.homMk es.toTruncated ≫ ·)
          (Truncated.HomotopyCategory.homMk_id _))).trans (Category.comp_id _)).symm
    _ = Truncated.HomotopyCategory.homMk (Edge.id _).toTruncated ≫
          Truncated.HomotopyCategory.homMk et.toTruncated :=
        (Truncated.HomotopyCategory.homMk_comp_homMk a.toTruncated).trans
          (Truncated.HomotopyCategory.homMk_comp_homMk b.toTruncated).symm
    _ = Truncated.HomotopyCategory.homMk et.toTruncated :=
        (congrArg (· ≫ Truncated.HomotopyCategory.homMk et.toTruncated)
          (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)

/-- An edge from the point gives a point of the universal left fibration with that edge. -/
theorem exists_pointEdge_eq {x : kanComplexNerve.{w} _⦋0⦌} (e : Edge kanComplexNerve.point x) :
    ∃ s, pointedSpacesProjection.app _ s = x ∧ (pointEdge s).edge = e.edge := by
  refine ⟨⟨⟨(fst (Δ[0] : SSet.{w + 1}) Δ[0] ▷ Δ[1]) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm e.edge,
    SSet.const x⟩, ?_, ?_⟩, ?_, SSet.yonedaEquiv.apply_symm_apply _⟩
  · rw [ι₀_comp_assoc, InfinityCat.ι₀_snd_yonedaEquiv_symm, e.src_eq, comp_const]
  · rw [ι₁_comp_assoc, InfinityCat.ι₁_snd_yonedaEquiv_symm, e.tgt_eq, comp_const]
    exact (comp_const _ _).symm
  · change SSet.yonedaEquiv (SSet.const x) = x
    rw [← yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

/-- The identity of the point is a zero object of pointed spaces: strongly initial and strongly
final. -/
theorem exists_zero_pointedSpaces :
    ∃ z : (InfinityCat.altSlice (SSet.const kanComplexNerve.point : (Δ[0] : SSet.{w + 1}) ⟶
        kanComplexNerve.{w})) _⦋0⦌,
      pointedSpacesProjection.app _ z = kanComplexNerve.point ∧
        InfinityCat.IsStronglyInitial z ∧ InfinityCat.IsStronglyFinal z :=
  StatementNotions.Yoneda.exists_zero_pointedSpaces

/-- The fibre over a space is the space: its vertices are the points of the space, and two of
them that an edge of the fibre joins are points in one component. -/
theorem exists_points_pointedSpaces (x : kanComplexNerve.{w} _⦋0⦌) :
    ∃ F : (x.obj ⟨⟨0⟩⟩).obj _⦋0⦌ → { s // pointedSpacesProjection.{w}.app (op ⦋0⦌) s = x },
      Function.Bijective F ∧ ∀ p q, (∃ ε : Edge (F p).1 (F q).1,
        pointedSpacesProjection.app _ ε.edge = kanComplexNerve.{w}.σ 0 x) →
          Nonempty (Edge p q) := by
  obtain ⟨F, hF, h⟩ := StatementNotions.Yoneda.exists_bijective_points x
  refine ⟨F, hF, fun p q ⟨ε, hε⟩ => ?_⟩
  let es : Edge kanComplexNerve.point x := (pointEdge (F p).1).ofEq rfl (F p).2
  let et : Edge kanComplexNerve.point x := (pointEdge (F q).1).ofEq rfl (F q).2
  exact (h p q es et rfl rfl).1 (homMk_pointEdge_eq_of_edge ε hε es et rfl rfl)

/-- The fibre over a space is the mapping space from the point to it. -/
theorem exists_isIso_fibre_mapSpace (x : kanComplexNerve.{w} _⦋0⦌) :
    ∃ θ : (InfinityCat.fibre pointedSpacesProjection.{w} x : SSet.{w + 1}) ⟶
        SSet.mapSpace kanComplexNerve.{w} kanComplexNerve.point x, IsIso θ :=
  FurtherTheory.exists_isIso_mapSpace_fibre_pointedSpacesProjection x

/-- Over the point the fibre is contractible. -/
theorem isHomotopyEquivalence_fibre_point :
    InfinityFoundations.IsHomotopyEquivalence (stdSimplex.isTerminalObj₀.from
      (InfinityCat.fibre pointedSpacesProjection.{w} kanComplexNerve.point : SSet.{w + 1})) :=
  FurtherTheory.isHomotopyEquivalence_fibre_pointedSpacesProjection_point

variable {B B' : SSet.{w + 1}}

/-- The classified left fibration is the base change of the universal one. -/
theorem isPullback_classifiedFibration (F : B ⟶ kanComplexNerve.{w}) :
    IsPullback (classifiedFibration.proj F) (pullback.snd F pointedSpacesProjection) F
      pointedSpacesProjection :=
  IsPullback.of_hasPullback _ _

/-- The classified left fibration is a left fibration. -/
theorem leftFibrations_classifiedFibration (F : B ⟶ kanComplexNerve.{w}) :
    SSet.leftFibrations (classifiedFibration.proj F) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{w + 1}.rlp)
    (isPullback_classifiedFibration F).flip leftFibrations_pointedSpacesProjection

/-- A point of the classified left fibration over `b` is a point of the space `F b`. -/
theorem exists_classifiedFibration_eq_iff (F : B ⟶ kanComplexNerve.{w}) (b : B _⦋0⦌) :
    (∃ s, (classifiedFibration.proj F).app _ s = b) ↔
      Nonempty (Edge kanComplexNerve.point (F.app _ b)) := by
  rw [← exists_pointedSpacesProjection_eq_iff]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, (ConcreteCategory.congr_hom
      (NatTrans.congr_app (isPullback_classifiedFibration F).w _) s).symm⟩
  · rintro ⟨t, ht⟩
    obtain ⟨a, h₁, h₂⟩ := pullback_exists F pointedSpacesProjection b t ht.symm
    exact ⟨a, h₁⟩

/-- The fibre over `b` is the space of maps from the point to `F b`. -/
theorem exists_iso_fibre_classifiedFibration (F : B ⟶ kanComplexNerve.{w}) (b : B _⦋0⦌) :
    Nonempty (pullback (classifiedFibration.proj F) (SSet.const b : Δ[0] ⟶ B) ≅
      SSet.mapSpace kanComplexNerve.{w} kanComplexNerve.point (F.app _ b)) :=
  SatakeTheory.ClassifiedFibration.exists_iso_fibre F b

/-- The functor constant at a space `K` classifies the product of the base with the fibre over `K`
of the universal left fibration. -/
theorem exists_iso_classifiedFibration_const (B : SSet.{w + 1}) (K : kanComplexNerve.{w} _⦋0⦌) :
    ∃ e : classifiedFibration (SSet.const K : B ⟶ kanComplexNerve.{w}) ≅
        B ⊗ (InfinityCat.fibre pointedSpacesProjection.{w} K : SSet.{w + 1}),
      e.hom ≫ fst _ _ = classifiedFibration.proj _ :=
  SatakeTheory.ClassifiedFibration.exists_iso_const B K

/-- For a functor `F` from spaces to spaces the points over a space `x` are those of `F x`. -/
theorem exists_classifiedFibration_spaces_eq_iff (F : kanComplexNerve.{w} ⟶ kanComplexNerve.{w})
    (x : kanComplexNerve.{w} _⦋0⦌) :
    (∃ s, (classifiedFibration.proj F).app _ s = x) ↔
      Nonempty (Edge kanComplexNerve.point (F.app _ x)) :=
  exists_classifiedFibration_eq_iff F x

/-- For a functor `F` from pointed spaces to spaces the points over a pointed space `z` are those
of `F z`. -/
theorem exists_classifiedFibration_pointedSpaces_eq_iff
    (F : InfinityCat.altSlice (SSet.const kanComplexNerve.point : (Δ[0] : SSet.{w + 1}) ⟶
      kanComplexNerve.{w}) ⟶ kanComplexNerve.{w})
    (z : (InfinityCat.altSlice (SSet.const kanComplexNerve.point : (Δ[0] : SSet.{w + 1}) ⟶
      kanComplexNerve.{w})) _⦋0⦌) :
    (∃ s, (classifiedFibration.proj F).app _ s = z) ↔
      Nonempty (Edge kanComplexNerve.point (F.app _ z)) :=
  exists_classifiedFibration_eq_iff F z

/-- Over a point, the left fibration classified by the point is the point. -/
theorem isIso_classifiedFibration_point :
    IsIso (classifiedFibration.proj (SSet.const kanComplexNerve.point :
      (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w})) := by
  let P := kanComplexNerve.point.{w}
  have hiso := MappingSpaceSanity.isIso_fatSliceUnderFibreToMapSpace P P
  let e : classifiedFibration (SSet.const P : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}) ≅
      SSet.mapSpace kanComplexNerve.{w} P P :=
    pullbackSymmetry (SSet.const P) pointedSpacesProjection ≪≫
      @asIso _ _ _ _ (fatSliceUnderFibreToMapSpace P P) hiso
  have hsub : ∀ n, Subsingleton ((SSet.mapSpace kanComplexNerve.{w} P P).obj n) :=
    fun n => SSet.homSpacePointSubsingleton P n.unop.len
  obtain ⟨s, hs⟩ := (exists_classifiedFibration_eq_iff (SSet.const P)
    (stdSimplex.obj₀Equiv.symm 0)).2
    ⟨(Edge.id P).ofEq rfl (InfinityCat.MapSpace.const_app_vertex _ _).symm⟩
  refine ⟨SSet.const s, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  rw [← cancel_mono e.hom]
  ext n x
  exact (hsub n).elim _ _

/-- Over a base that is a point, the left fibration classified by the point is the point. -/
theorem isIso_classifiedFibration_comp (G : B' ⟶ B) [IsIso G] (F : B ⟶ kanComplexNerve.{w})
    [IsIso (classifiedFibration.proj F)] : IsIso (classifiedFibration.proj (G ≫ F)) := by
  have h : classifiedFibration.proj (G ≫ F) ≫ G =
      classifiedFibration.baseChange G F ≫ classifiedFibration.proj F :=
    (pullback.lift_fst _ _ _).symm
  have : IsIso (classifiedFibration.baseChange G F) := by
    unfold classifiedFibration.baseChange classifiedFibration
    infer_instance
  have : IsIso (classifiedFibration.proj (G ≫ F) ≫ G) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ G

/-- The projection is the only family of maps to the base that is natural in it. -/
theorem eq_proj_of_natural
    (η : ∀ {B : SSet.{w + 1}} (F : B ⟶ kanComplexNerve.{w}), classifiedFibration F ⟶ B)
    (hη : ∀ {B B' : SSet.{w + 1}} (G : B' ⟶ B) (F : B ⟶ kanComplexNerve.{w}),
      classifiedFibration.baseChange G F ≫ η F = η (G ≫ F) ≫ G)
    {B : SSet.{w + 1}} (F : B ⟶ kanComplexNerve.{w}) : η F = classifiedFibration.proj F := by
  have hb : ∀ {B B' : SSet.{w + 1}} (G : B' ⟶ B) (F : B ⟶ kanComplexNerve.{w}),
      classifiedFibration.baseChange G F ≫ classifiedFibration.proj F =
        classifiedFibration.proj (G ≫ F) ≫ G :=
    fun G F => pullback.lift_fst _ _ _
  -- a simplex lifts along the simplex of the base under it
  have lift' : ∀ {B : SSet.{w + 1}} (F : B ⟶ kanComplexNerve.{w}) {n : ℕ}
      (s : (classifiedFibration F) _⦋n⦌),
      ∃ s', (classifiedFibration.baseChange
        (SSet.yonedaEquiv.symm ((classifiedFibration.proj F).app _ s)) F).app _ s' = s ∧
        (classifiedFibration.proj _).app _ s' = stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) := by
    intro B F n s
    let G := SSet.yonedaEquiv.symm ((classifiedFibration.proj F).app _ s)
    have hG : G.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) =
        (classifiedFibration.proj F).app _ s :=
      SSet.yonedaEquiv.apply_symm_apply _
    obtain ⟨a, ha, ha'⟩ := pullback_exists (G ≫ F) pointedSpacesProjection
      (n := ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
      ((pullback.snd F pointedSpacesProjection).app _ s)
      ((congrArg (F.app _) hG).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (isPullback_classifiedFibration F).w _) s))
    refine ⟨a, pullback_ext (n := ⦋n⦌) ?_ ?_, ha⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hb G F) _) a).trans
        ((congrArg (G.app _) ha).trans hG)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((pullback.lift_snd _ _ _ : classifiedFibration.baseChange G F ≫ _ = _).trans
          (Category.comp_id _)) _) a).trans ha'
  -- so the two agree on vertices
  have h₀ : ∀ {B : SSet.{w + 1}} (F : B ⟶ kanComplexNerve.{w})
      (v : (classifiedFibration F) _⦋0⦌),
      (η F).app _ v = (classifiedFibration.proj F).app _ v := by
    intro B F v
    obtain ⟨v', hv, -⟩ := lift' F v
    rw [← hv]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hη _ F) _) v').trans
      (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (hb _ F) _) v').symm)
    exact congrArg (fun z => (SSet.yonedaEquiv.symm ((classifiedFibration.proj F).app _ v)).app
      (op ⦋0⦌) z) (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_)
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ n => ?_
  obtain ⟨s', hs, -⟩ := lift' F s
  rw [← hs]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hη _ F) _) s').trans
    (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (hb _ F) _) s').symm)
  refine congrArg ((SSet.yonedaEquiv.symm ((classifiedFibration.proj F).app _ s)).app _) ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have h := congrArg (fun z : (Δ[n] : SSet.{w + 1}) _⦋0⦌ => stdSimplex.obj₀Equiv z)
    (h₀ _ ((classifiedFibration (SSet.yonedaEquiv.symm _ ≫ F)).map
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s'))
  simp only [NatTrans.naturality_apply] at h
  exact h

end

end YonedaSanity

end InfinityFoundations

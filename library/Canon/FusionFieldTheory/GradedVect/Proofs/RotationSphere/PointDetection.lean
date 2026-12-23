/-
Detection of the loop of one turn at points of the spaces of arrows.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathSquare
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.CellDetection
import Canon.FusionFieldTheory.Proofs.RotationSphere.MiddleWitnesses

/-!
# Detection at given points of the spaces of arrows

Classes of arrows which detect the loop of one turn make composition detect it at every edge and
every arrow into an object with these classes. The class of an arrow given by an edge and a path
of its start follows the arrow of that path to the class of the edge.

## Main results

* `FusionFieldTheory.RotationSphere.DetectsTurnAt.compositionDetectsTurn_point`: detection at an
  edge followed by a given arrow into an object.
* `FusionFieldTheory.RotationSphere.exists_markedArr_arrow`: such arrows as cells between
  1-morphisms of the bicategory of marks.
* `FusionFieldTheory.RotationSphere.pathArrow_comp_eq`: the class of such an arrow.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.RotationSphere

variable {Y : SimplicialObject SSet.{0}}

/-- A vertex of a simplicial set as a map out of the point, followed by a map. -/
theorem yonedaEquiv_symm_app {A B : SSet.{0}} (f : A ⟶ B) (x : A _⦋0⦌) :
    SSet.yonedaEquiv.symm (f.app _ x) = SSet.yonedaEquiv.symm x ≫ f :=
  SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply])

/-- The edge of an arrow into an object is that of the arrow. -/
theorem sourceIncl_fst (b c : (Y _⦋0⦌) _⦋0⦌) :
    sourceIncl Y c b ≫ hoPullback.fst (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c)) =
      hoPullback.fst _ _ :=
  (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)

/-- The paths of an arrow into an object are those of the arrow. -/
theorem sourceIncl_path (b c : (Y _⦋0⦌) _⦋0⦌) :
    sourceIncl Y c b ≫ hoPullback.path (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c)) =
      hoPullback.path _ _ :=
  (hoPullback.map_path _ _ _ _ _).trans
    ((congrArg (hoPullback.path _ _ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.comp_id _))

/-- An arrow from `b` is determined by itself as an arrow into its end. -/
theorem sourceIncl_injective (b c : (Y _⦋0⦌) _⦋0⦌) :
    Function.Injective ((sourceIncl Y c b).app (op ⦋0⦌)) := by
  intro r r' h
  refine SSet.yonedaEquiv.symm.injective ?_
  have h' := congrArg SSet.yonedaEquiv.symm h
  rw [yonedaEquiv_symm_app, yonedaEquiv_symm_app] at h'
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · exact (congrArg (_ ≫ ·) (sourceIncl_fst b c)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ hoPullback.fst _ _) h').trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (sourceIncl_fst b c)))))
  · exact (congrArg (_ ≫ ·) (sourceIncl_path b c)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ hoPullback.path _ _) h').trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (sourceIncl_path b c)))))

variable {hY : IsSegalSpace Y} {p q r : HoPoint hY}

/-- **Classes which detect the turn make composition detect it at an edge and an arrow** into
the end of the second class which represent them. -/
theorem DetectsTurnAt.compositionDetectsTurn_point {u : p ⟶ q} {v : q ⟶ r}
    (hd : DetectsTurnAt u v) {e : (Y _⦋1⦌) _⦋0⦌} {a d : (Y _⦋0⦌) _⦋0⦌}
    (hu : HoPoint.arrow u = HoArrow.ofEdge e)
    {r₀ : (HigherCat.mapSpace Y (edgeTarget Y e) d) _⦋0⦌}
    (hv : HoPoint.arrow v = ⟨edgeTarget Y e, d, SSet.π₀.mk r₀⟩)
    (hs : edgeSource Y e = a) (f : (HigherCat.mapSpace Y (edgeTarget Y e) d) _⦋0⦌)
    (hf : (sourceIncl Y d (edgeTarget Y e)).app _ f =
      (sourceIncl Y d (edgeTarget Y e)).app _ r₀) :
    CompositionDetectsTurn (HigherCat.mapSpace.point Y e hs rfl) f := by
  obtain rfl := sourceIncl_injective _ _ hf
  obtain ⟨x⟩ := p
  obtain ⟨y⟩ := q
  obtain ⟨z⟩ := r
  obtain rfl : x = a := (congrArg (fun w : HoArrow Y => w.src) hu).trans hs
  obtain rfl : y = edgeTarget Y e := congrArg (fun w : HoArrow Y => w.tgt) hu
  obtain rfl : z = d := congrArg (fun w : HoArrow Y => w.tgt) hv
  refine hd _ _ (HoPoint.arrow_injective ?_).symm (HoPoint.arrow_injective hv).symm
  exact hu.trans (HoArrow.mk_point_eq_ofEdge e hs rfl).symm

/-- The arrow of a path is the class of the identity moved along the path. -/
theorem arrow_eq_pathEquiv_id [SSet.KanComplex (Y _⦋1⦌)]
    [SSet.KanComplex (Y _⦋0⦌ ⊗ Y _⦋0⦌)] (P : Δ[1] ⟶ Y _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ P = SSet.const p.point)
    (h₁ : intervalVertex 1 ≫ P = SSet.const q.point) (u : p ⟶ q)
    (hu : HoPoint.arrow u = (pathArrow P).map (constMap Y)) :
    u = mapSpace.pathEquiv Y (SSet.const p.point) P (SSet.comp_const _ _) (SSet.comp_const _ _)
      h₀ h₁ (𝟙 p) := by
  refine HoPoint.arrow_injective (hu.trans ?_)
  have e₀ : pathEnd P 0 = p.point :=
    (congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _)
  have e₁ : pathEnd P 1 = q.point :=
    (congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _)
  refine (HoArrow.map_mk_pathPoint (constMap Y) ((constMap_app_zero_apply Y _).trans e₀)
    ((constMap_app_zero_apply Y _).trans e₁) _ _ _ _ _ _ _).trans ?_
  refine congrArg (fun c => (⟨p.point, q.point, c⟩ : HoArrow Y)) (Eq.trans ?_
    (HoPoint.pathEquiv_mk_point_eq _ (mapSpace.edgeSource_σ Y _) (mapSpace.edgeTarget_σ Y _)
      (SSet.const p.point) P (SSet.comp_const _ _) (SSet.comp_const _ _) h₀ h₁).symm)
  refine congrArg (fun c => SSet.π₀.mk (SSet.yonedaEquiv c))
    (mapSpace.pathPoint_ext ?_ ?_ ?_ _ _ _ _ _ _ _ _)
  · rw [e₀]
    exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ => (Y.map k.op).app (op ⦋0⦌) p.point)
      (Subsingleton.elim _ _)
  · rw [constMap_app_zero, Category.comp_id, e₀]
  · rw [constMap_app_zero, Category.comp_id]

/-- **The class of an edge with a path of its start.** When an arrow into `r` is the edge `e` with
the path `P` from the start of `e`, the arrow of `P` followed by its class is that of `e`. -/
theorem pathArrow_comp_eq (ψ : q ⟶ r) {r₀ : (HigherCat.mapSpace Y q.point r.point) _⦋0⦌}
    (hψ : ψ = SSet.π₀.mk r₀) {e : (Y _⦋1⦌) _⦋0⦌} {P : Δ[1] ⟶ Y _⦋0⦌}
    (hfst : (hoPullback.fst _ _).app _ ((sourceIncl Y r.point q.point).app _ r₀) = e)
    (hpath : (hoPullback.path _ _).app _ ((sourceIncl Y r.point q.point).app _ r₀) =
      SSet.yonedaEquiv (pathSpace.ofHom (lift P (SSet.const r.point))))
    (g : p ⟶ r) (hg : HoPoint.arrow g = HoArrow.ofEdge e)
    (u : p ⟶ q) (hu : HoPoint.arrow u = (pathArrow P).map (constMap Y)) : u ≫ ψ = g := by
  subst hψ
  have : SSet.KanComplex (Y _⦋0⦌) := hY.1 0
  have : SSet.KanComplex (Y _⦋1⦌) := hY.1 1
  have : SSet.KanComplex (Y _⦋2⦌) := hY.1 2
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌)
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌ ⊗ Y _⦋0⦌)
  have hp : edgeSource Y e = p.point := (congrArg (fun w : HoArrow Y => w.src) hg).symm
  have hr : edgeTarget Y e = r.point := (congrArg (fun w : HoArrow Y => w.tgt) hg).symm
  have hend : ∀ i : Fin 2, intervalVertex i ≫ P = SSet.const (![p.point, q.point] i) := fun i => by
    refine (eq_const_yonedaEquiv _).trans (congrArg SSet.const ?_)
    fin_cases i
    · exact ((congrArg (fun w : HoArrow Y => w.src) hu).trans (constMap_app_zero_apply Y _)).symm
    · exact ((congrArg (fun w : HoArrow Y => w.tgt) hu).trans (constMap_app_zero_apply Y _)).symm
  have hc : ∀ (x : (Y _⦋0⦌) _⦋0⦌) (i : Fin 2),
      intervalVertex i ≫ (SSet.const x : Δ[1] ⟶ Y _⦋0⦌) = SSet.const x :=
    fun x i => SSet.comp_const _ _
  have hr₀ : SSet.yonedaEquiv.symm r₀ = mapSpace.pathPoint Y e P (SSet.const r.point)
      ((hend 0).trans (congrArg SSet.const hp.symm)) (hend 1)
      ((hc _ 0).trans (congrArg SSet.const hr.symm)) (hc _ 1) := by
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · refine Eq.trans ?_ (hoPullback.mk_fst _ _ _ _ _).symm
      have h := congrArg SSet.yonedaEquiv.symm hfst
      rw [yonedaEquiv_symm_app, yonedaEquiv_symm_app, Category.assoc, sourceIncl_fst,
        SSet.yonedaEquiv_symm_zero e] at h
      exact h
    · refine Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm
      have h := congrArg SSet.yonedaEquiv.symm hpath
      rw [yonedaEquiv_symm_app, yonedaEquiv_symm_app, Category.assoc, sourceIncl_path,
        Equiv.symm_apply_apply] at h
      exact h
  obtain rfl : g = SSet.π₀.mk (mapSpace.point Y e hp hr) :=
    HoPoint.arrow_injective (hg.trans (HoArrow.mk_point_eq_ofEdge e hp hr).symm)
  have key := (isComposite_pathEquiv_iff Y (SSet.const p.point) P (SSet.const r.point)
    (hc _ 0) (hc _ 1) (hend 0) (hend 1) (hc _ 0) (hc _ 1) (𝟙 p)
    (SSet.π₀.mk (mapSpace.point Y e hp hr)) _).1
    (isComposite_idPoint_left Y (hY.1 0) (SSet.π₀.mk (mapSpace.point Y e hp hr)))
  have congr₃ : ∀ {a a' : p ⟶ q} {b b' : q ⟶ r} {c c' : p ⟶ r}, a = a' → b = b' → c = c' →
      IsComposite Y a b c → IsComposite Y a' b' c' := by
    rintro _ _ _ _ _ _ rfl rfl rfl h
    exact h
  refine HoPoint.composite_eq hY (congr₃ (arrow_eq_pathEquiv_id P (hend 0) (hend 1) u hu).symm
    ((HoPoint.pathEquiv_mk_point_eq e hp hr P (SSet.const r.point) (hend 0) (hend 1) (hc _ 0)
      (hc _ 1)).trans (congrArg SSet.π₀.mk
        ((congrArg SSet.yonedaEquiv hr₀.symm).trans (Equiv.apply_symm_apply _ _))))
    (Bridge.pathEquiv_mk_point Y (SSet.const e) (SSet.comp_const _ _) (SSet.comp_const _ _)
      hp hr hp hr _ _ (by rw [SSet.const_comp, ← hp]) (by rw [SSet.const_comp, ← hr]) _ _ _ _) key)

/-- A class of arrows between pinned edges is a cell, the marks of its ends being those of its
start. -/
theorem exists_markedArr_arrow {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h} (f : MarkedArr h a b)
    (c : HoArrow (W _⦋1⦌)) (hc : c.src = f.edge) :
    ∃ (f' : MarkedArr h a b) (φ : f ⟶ f'),
      f'.edge = c.tgt ∧ HoPoint.arrow (p := f.point) (q := f'.point) φ = c := by
  obtain ⟨x, y, c⟩ := c
  obtain rfl : x = f.edge := hc
  obtain ⟨h₁, h₂⟩ := markOf_eq_of_cell (h := h) (f := f.edge) (g := y) c
  exact ⟨⟨y, h₁.symm.trans f.start_eq, h₂.symm.trans f.end_eq⟩, c, rfl, rfl⟩

end FusionFieldTheory.RotationSphere

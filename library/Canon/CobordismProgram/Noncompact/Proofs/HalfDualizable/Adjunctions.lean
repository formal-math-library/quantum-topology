import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PinnedTriangle
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.AdjointClasses
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.LabelledArrows
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.TriangleData

/-!
# Right adjoints with fixed ends are adjunctions of the homotopy bicategory

An adjoint pair in the full part on two objects gives, forgetting labels, an adjunction of the
homotopy bicategory of the cells, and conversely an adjunction there has a cell whose marks are
the two objects alternately, which carries the alternating labels also when the objects agree.

## Main results

* `CobordismProgram.Noncompact.isRightAdjointArrow_iff`
* `CobordismProgram.Noncompact.isRightAdjointHom_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismGeneral.Values CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.DimensionOne (classHom_bijective classHom_mk)

noncomputable section

namespace CobordismProgram.Noncompact

/-- Maps carry adjoint pairs to adjoint pairs. -/
theorem isAdjointPair_map {W W' : SimplicialObject (SimplicialObject SSet.{0})} (φ : W ⟶ W')
    {l r : levelPoint W 1} (h : AdmitsAdjoints.IsAdjointPair W l r) :
    AdmitsAdjoints.IsAdjointPair W' (mapPoint φ l) (mapPoint φ r) := by
  obtain ⟨ω, hω, ⟨e, he, hes, het⟩, e', he', hes', het'⟩ := h
  exact ⟨_, UnitCounitCell.map φ hω,
    ⟨_, he.map (φ.app (op ⦋1⦌)), (HoArrow.src_map _ _).trans (congrArg _ hes),
      (HoArrow.tgt_map _ _).trans ((congrArg _ het).trans (edgeOf_map φ ω 1 2).symm)⟩,
    _, he'.map (φ.app (op ⦋1⦌)), (HoArrow.src_map _ _).trans (congrArg _ hes'),
      (HoArrow.tgt_map _ _).trans ((congrArg _ het').trans (edgeOf_map φ ω 2 3).symm)⟩

/-- The mark of the start and of the end of an edge are its two marks. -/
theorem markOf_ends {Y : SimplicialObject (SimplicialObject SSet.{0})}
    (e : levelPoint (pinned Y) 1) :
    markOf (pinnedMark Y) (startOf e) = marksOf e 0 ∧
      markOf (pinnedMark Y) (endOf e) = marksOf e 1 :=
  ⟨marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) e 0,
    marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) e 0⟩

/-- The marks of an edge of a simplex are those of its vertices. -/
theorem marksOf_edgeOf {Y : SimplicialObject (SimplicialObject SSet.{0})}
    (ω : levelPoint (pinned Y) 4) {i j : Fin 5} (hij : i ≤ j) :
    marksOf (edgeOf (pinned Y) ω i j) 0 = marksOf ω i ∧
      marksOf (edgeOf (pinned Y) ω i j) 1 = marksOf ω j :=
  ⟨marksOf_levelMap _ ω 0,
    (marksOf_levelMap _ ω 1).trans (congrArg (marksOf ω) (sup_of_le_right hij))⟩

variable {X : NUpleSimplicialSpace.{0} 2} (H : HasCompleteCells X)

section Arrows

variable {a b : ((truncation 1 1).obj X).Obj}

/-- An arrow of the truncation as a 1-morphism between the points of its ends. -/
def homArr (l : (((truncation 1 1).obj X).homSpace a b).Obj) :
    (⟨cellPoint a⟩ : H.Bicat) ⟶ ⟨cellPoint b⟩ where
  edge := (arrowPins (cellPoint a) (cellPoint b)).app (op ⦋0⦌)
    ((mapSpace.map (cellsColumnIso X).inv (((truncation 1 1).obj X).objZero a)
      (((truncation 1 1).obj X).objZero b)).app (op ⦋0⦌) l)
  start_eq := (markOf_ends _).1.trans (congrFun (marksOf_arrowPins _) 0)
  end_eq := (markOf_ends _).2.trans (congrFun (marksOf_arrowPins _) 1)

/-- The 1-morphism of an arrow has the class of the arrow. -/
theorem reads_homArr (l : (((truncation 1 1).obj X).homSpace a b).Obj) :
    Reads H (A := hoCat.mk a) (B := hoCat.mk b) (homArr H l) (hoCat.homMk l) := by
  have hc : homClass H (A := hoCat.mk a) (B := hoCat.mk b) (hoCat.homMk l) = SSet.π₀.mk l :=
    (classHom_bijective H.segalTrunc a b).1
      ((classHom_homClass H _).trans (classHom_mk l).symm)
  refine congrArg HoPoint.arrow
    ((edgeClass_eq_mk H.segalRow H.column (f := homArr H l) rfl).trans ?_)
  rw [cellClass, hc]
  exact (SSet.mapπ₀_mk _ _).symm

/-- The labels of the vertices of a labelled arrow. -/
theorem labelsOf_labelledArrow (x : Fin 2 → ((truncation 1 1).obj X).Obj) (i j : Fin 2)
    (f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) :
    labelsOf (mapPoint (twoObjectsPins X fun p ↦ ofTruncObj X (x p))
      (labelledArrow X x i j f)) = ![i, j] := by
  simp only [mapPoint, labelledArrow]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hoPullback.map_snd _ _ _
    (levelIso_vertexLeg X (op ⦋1⦌) (op ⦋0⦌))
    (levelIso_labelLeg X (fun p ↦ ofTruncObj X (x p)) (op ⦋1⦌) (op ⦋0⦌))) (op ⦋0⦌)) _).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hoPullback.map_snd _ _ _ _ _) (op ⦋0⦌)) f

/-- **Right adjoints with fixed ends are adjoint morphisms.** -/
theorem isRightAdjointArrow_iff (l : (((truncation 1 1).obj X).homSpace a b).Obj)
    (r : (((truncation 1 1).obj X).homSpace b a).Obj) :
    IsRightAdjointArrow X l r ↔
      AdjHom H (A := hoCat.mk a) (B := hoCat.mk b) (hoCat.homMk l) (hoCat.homMk r) := by
  let π := labelMarks X fun p ↦ ofTruncObj X (![a, b] p)
  let Θ := twoObjectsPins X fun p ↦ ofTruncObj X (![a, b] p)
  let L₁ := labelledArrow X ![a, b] 0 1 l
  let R₁ := labelledArrow X ![a, b] 1 0 r
  have hl : mapPoint (Θ ≫ labelsToMarks π) L₁ = (homArr H l).edge :=
    labelPins_labelledArrow X ![a, b] 0 1 l
  have hr : mapPoint (Θ ≫ labelsToMarks π) R₁ = (homArr H r).edge :=
    labelPins_labelledArrow X ![a, b] 1 0 r
  constructor
  · intro h
    obtain ⟨ω, hω, ⟨e, he, hes, het⟩, e', he', hes', het'⟩ :=
      isAdjointPair_map (Θ ≫ labelsToMarks π) h
    obtain ⟨α, β, _, _, η, ε, hd⟩ :=
      exists_isTriangleData_of_isAdjunctionCell H.isMarked.isPinned hω
    obtain ⟨a', b', F, G, hF, hG, ⟨adj⟩⟩ := exists_adjunction (h := H.isMarked) hd
    obtain ⟨i, rfl⟩ := HoPoint.exists_arrow_eq (hZ := H.isMarked.isPinned.segal 1) e
      (p := MarkedArr.point (homArr H l)) (q := MarkedArr.point F) (hes.trans hl)
      (het.trans hF.symm)
    obtain ⟨j, rfl⟩ := HoPoint.exists_arrow_eq (hZ := H.isMarked.isPinned.segal 1) e'
      (p := MarkedArr.point (homArr H r)) (q := MarkedArr.point G) (hes'.trans hr)
      (het'.trans hG.symm)
    have : IsIso i := (HoPoint.isIso_iff i).2 he
    have : IsIso j := (HoPoint.isIso_iff j).2 he'
    obtain ⟨a'⟩ := a'
    obtain ⟨b'⟩ := b'
    obtain rfl : a' = cellPoint a := F.start_eq.symm.trans
      ((markOf_eq_of_cell (h := H.isMarked) i).1.symm.trans (homArr H l).start_eq)
    obtain rfl : b' = cellPoint b := F.end_eq.symm.trans
      ((markOf_eq_of_cell (h := H.isMarked) i).2.symm.trans (homArr H l).end_eq)
    exact ⟨_, _, homArr H l, homArr H r, reads_homArr H l, reads_homArr H r,
      ⟨(adj.ofIsoLeft (isoOfCell (asIso i).symm)).ofIsoRight (isoOfCell (asIso j).symm)⟩⟩
  · intro h
    obtain ⟨adj⟩ := h.nonempty_adjunction (reads_homArr H l) (reads_homArr H r)
    obtain ⟨ω, hω, h₁₂, h₂₃⟩ := CobordismLow.DimensionTwo.DualPart.exists_isAdjunctionCell adj
    obtain ⟨α, β, _, _, η, ε, -⟩ :=
      exists_isTriangleData_of_isAdjunctionCell H.isMarked.isPinned hω
    -- the marks of the vertices alternate
    have m₁₂ := marksOf_eq_of_π₀_eq h₁₂
    have m₂₃ := marksOf_eq_of_π₀_eq h₂₃
    have mα := markOf_eq_of_cell (h := H.isMarked) α
    have mβ := markOf_eq_of_cell (h := H.isMarked) β
    rw [(markOf_ends _).1, (markOf_ends _).1, (markOf_ends _).2, (markOf_ends _).2] at mα mβ
    have v₁ : marksOf ω 1 = cellPoint a := ((marksOf_edgeOf ω (by decide)).1.symm.trans
      (congrFun m₁₂ 0)).trans (congrFun (marksOf_arrowPins _) 0)
    have v₂ : marksOf ω 2 = cellPoint b := ((marksOf_edgeOf ω (by decide)).2.symm.trans
      (congrFun m₁₂ 1)).trans (congrFun (marksOf_arrowPins _) 1)
    have v₃ : marksOf ω 3 = cellPoint a := ((marksOf_edgeOf ω (by decide)).2.symm.trans
      (congrFun m₂₃ 1)).trans (congrFun (marksOf_arrowPins _) 1)
    have v₀ : marksOf ω 0 = cellPoint b :=
      ((marksOf_edgeOf ω (j := 1) (by decide)).1.symm.trans mβ.1).trans
        ((marksOf_edgeOf ω (by decide)).1.trans v₂)
    have v₄ : marksOf ω 4 = cellPoint b :=
      ((marksOf_edgeOf ω (i := 3) (by decide)).2.symm.trans mα.2.symm).trans
        ((marksOf_edgeOf ω (by decide)).2.trans v₂)
    -- the cell with the labels
    let g : Fin 2 → levelPoint (X.cells 1) 0 × Fin 2 := fun p ↦ (π p, p)
    have hg : pointOfPair (X.cells 1) (Fin 2) ∘ g = π := rfl
    have hinj : Function.Injective g := fun p q h ↦ congrArg Prod.snd h
    let t : Fin 5 → Fin 2 := ![1, 0, 1, 0, 1]
    have hm : ∀ v, marksOf ω v = π (t v) := fun v ↦ by
      have ha : π 0 = cellPoint a := labelMarks_ofTruncObj X ![a, b] 0
      have hb : π 1 = cellPoint b := labelMarks_ofTruncObj X ![a, b] 1
      fin_cases v
      · exact v₀.trans hb.symm
      · exact v₁.trans ha.symm
      · exact v₂.trans hb.symm
      · exact v₃.trans ha.symm
      · exact v₄.trans hb.symm
    have hv : ∀ v, labelsOf (b := op ⦋0⦌) (((labelSection (Y := X.cells 1) (op ⦋4⦌) t).app
        (op ⦋0⦌)).app (op ⦋0⦌) ω) v = g (t v) := fun v ↦
      (labelsOf_labelSection (a := op ⦋4⦌) (b := op ⦋0⦌) t ω v).trans
        (congrArg (fun m ↦ (m, t v)) (hm v))
    obtain ⟨ω₀, hω₀⟩ := (mem_range_labelMap hg hinj (b := op ⦋0⦌)
      (((labelSection (Y := X.cells 1) (op ⦋4⦌) t).app (op ⦋0⦌)).app (op ⦋0⦌) ω)).2
      fun v ↦ ⟨t v, (hv v).symm⟩
    have hrows := fun m ↦ isSegalSpace_labelledPins_row (π := π) H.segalRow m
    have hω₁ : AdmitsAdjoints.IsAdjunctionCell (labelledPins π) ω₀ :=
      isAdjunctionCell_of_labelMap hg hinj H.segalRow (hω₀ ▸ isAdjunctionCell_labelSection hω t
        rfl rfl rfl :)
    have side : ∀ (i j : Fin 5) (k : Fin 2 → Fin 2) (e : levelPoint (labelledPins π) 1),
        (∀ v, t ((SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).toOrderHom v) = k v) →
        labelsOf e = k →
        SSet.π₀.mk (edgeOf (pinned (X.cells 1)) ω i j) =
          SSet.π₀.mk (mapPoint (labelsToMarks π) e) →
        ∃ u : HoArrow ((labelledPins π) _⦋1⦌), u.IsIso ∧ u.src = e ∧
          u.tgt = edgeOf (labelledPins π) ω₀ i j := by
      intro i j k e hk hek he
      obtain rfl : k = t ∘ (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).toOrderHom :=
        funext fun v ↦ (hk v).symm
      let θ := SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left
      let s := ((labelSection (Y := X.cells 1) (op ⦋1⦌) (t ∘ θ.toOrderHom)).app (op ⦋0⦌))
      have h₀ : mapPoint (labelMap g hg) (edgeOf (labelledPins π) ω₀ i j) =
          s.app (op ⦋0⦌) (edgeOf (pinned (X.cells 1)) ω i j) :=
        (edgeOf_map (labelMap g hg) ω₀ i j).symm.trans
          ((congrArg (fun z ↦ edgeOf _ z i j) hω₀).trans
            (congrArg (fun φ : (pinned (X.cells 1)) _⦋4⦌ ⟶
              (labelledPins (pointOfPair (X.cells 1) (Fin 2))) _⦋1⦌ ↦
                (φ.app (op ⦋0⦌)).app (op ⦋0⦌) ω) (map_comp_labelSection θ.op t)).symm)
      have h₁ : mapPoint (labelMap g hg) e = s.app (op ⦋0⦌) (mapPoint (labelsToMarks π) e) :=
        (labelMap_eq_labelSection hg e).trans (congrArg (fun q : Fin 2 → Fin 2 ↦
          (((labelSection (Y := X.cells 1) (op ⦋1⦌) q).app (op ⦋0⦌)).app (op ⦋0⦌)
            (mapPoint (labelsToMarks π) e))) hek)
      have : SSet.KanComplex (((labelledPins (pointOfPair (X.cells 1) (Fin 2))) _⦋1⦌) _⦋0⦌) :=
        (isSegalSpace_labelledPins_row H.segalRow _).kanComplex_obj _
      have e₀ : SSet.π₀.mk e = SSet.π₀.mk (edgeOf (labelledPins π) ω₀ i j) := by
        refine injective_mapπ₀_of_componentInclusion
          (isComponentInclusion_labelMap hg hinj (op ⦋1⦌) (op ⦋0⦌)) ?_
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
        exact (congrArg SSet.π₀.mk h₁).trans
          ((π₀_mk_app_eq s he.symm).trans (congrArg SSet.π₀.mk h₀.symm))
      obtain ⟨u⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hrows (op ⦋1⦌)) (p := ⟨e⟩)
        (q := ⟨edgeOf (labelledPins π) ω₀ i j⟩) e₀
      exact ⟨HoPoint.arrow u.hom, (HoPoint.isIso_iff u.hom).1 inferInstance, rfl, rfl⟩
    have hp : AdmitsAdjoints.IsAdjointPair (labelledPins π) (mapPoint Θ L₁) (mapPoint Θ R₁) :=
      ⟨ω₀, hω₁, side 1 2 ![0, 1] _ (fun v ↦ by fin_cases v <;> rfl)
          (labelsOf_labelledArrow ![a, b] 0 1 l) (h₁₂.trans (congrArg SSet.π₀.mk hl.symm)),
        side 2 3 ![1, 0] _ (fun v ↦ by fin_cases v <;> rfl)
          (labelsOf_labelledArrow ![a, b] 1 0 r) (h₂₃.trans (congrArg SSet.π₀.mk hr.symm))⟩
    have back : ∀ z, mapPoint (inv Θ) (mapPoint Θ z) = z := fun z ↦
      congrArg (fun φ : twoObjects X (fun p ↦ ofTruncObj X (![a, b] p)) ⟶ _ ↦
        ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z) (IsIso.hom_inv_id Θ)
    have := isAdjointPair_map (inv Θ) hp
    rwa [back, back] at this

end Arrows

include H in
/-- Every morphism is the class of an arrow. -/
theorem exists_homMk {A B : hoCat ((truncation 1 1).obj X)} (f : A ⟶ B) :
    ∃ l : (((truncation 1 1).obj X).homSpace A.as B.as).Obj, hoCat.homMk l = f := by
  obtain ⟨u, hu⟩ := (classHom_bijective H.segalTrunc A.as B.as).2 f
  obtain ⟨l, rfl⟩ := SSet.π₀.mk_surjective u
  exact ⟨l, hu⟩

/-- **Right adjoint classes with fixed ends are adjoint morphisms.** -/
theorem isRightAdjointHom_iff {A B : hoCat ((truncation 1 1).obj X)} (f : A ⟶ B) (g : B ⟶ A) :
    IsRightAdjointHom X f g ↔ AdjHom H f g := by
  constructor
  · rintro ⟨l, r, hl, hr, h⟩
    exact hl ▸ hr ▸ (isRightAdjointArrow_iff H l r).1 h
  · intro h
    obtain ⟨l, rfl⟩ := exists_homMk H f
    obtain ⟨r, rfl⟩ := exists_homMk H g
    exact ⟨l, r, rfl, rfl, (isRightAdjointArrow_iff H l r).2 h⟩

end CobordismProgram.Noncompact

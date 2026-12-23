import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MinimumAttached
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CircleSides

/-!
# The boundary of the cap is that of the coloured circle

The boundary of the cap restricts to the sides of the corner homotopically to the map given by
the cut circle with the colours of the cap: the sides without top triangle are empty, their
intervals move onto those of the triangle, the triangle moves through the stages to the last
annulus, which straightens into the product of the circle with the interval, all empty over the
outer intervals.

## Main results

* `CobordismLow.Slices.isHomotopic_precomp_cornerCapBoundary`: the homotopy on the boundary.
* `CobordismLow.Slices.isHomotopic_precomp_circleSides`: the homotopy on the sides.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Local (Index pairIndex vertexMap cornerSides part part_mono)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Sites (pairGrid pairProfile IsFoldModel foldTimes faceGrid)
open CobordismLow.Sites.BirthPath (share share_comp_map_zero share_comp_map_one)
open scoped unitInterval

noncomputable section

namespace CobordismLow.Slices

/-- Labelled bordisms without critical points. -/
private abbrev noCritical : Local.Diagram 2 := Generation.noCriticalSub.toDiagram

/-- Families without points and with the same intervals are equal. -/
theorem eq_of_forall_notMem_total {n m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} {D : FieldType n}
    {E E' : StructuredFamily (fieldStructure D) m k a}
    (hI : E.family.intervals = E'.family.intervals) (h : ∀ p, p ∉ E.family.total)
    (h' : ∀ p, p ∉ E'.family.total) : E = E' :=
  StructuredFamily.eq_of_value_eq (BordismFamily.ext hI (funext fun _ ↦ Set.ext fun p ↦
    iff_of_false (fun hp ↦ h p (E.family.mem_total_of_mem_part hp))
      fun hp ↦ h' p (E'.family.mem_total_of_mem_part hp)))
    fun p hp _ ↦ absurd hp (h p)

section Ends

variable {L : SimplexCategoryᵒᵖ}

/-- A bordism under a cut edge without points over the outer intervals of the first time. -/
def EndsEmpty (z : (noCritical.obj (Index.mk 1 cutEdgeIndex)).obj L) : Prop :=
  ∀ p ∈ (z.1 : StructuredFamily (fieldStructure labelType) 1 (fun i ↦ (cutEdgeIndex i).len)
      L.unop).family.total, ∀ j : Fin 3, j ≠ 1 →
    p.1.2 0 ∉ Ioo
      (((z.1 : StructuredFamily (fieldStructure labelType) 1 (fun i ↦ (cutEdgeIndex i).len)
        L.unop).family.intervals 0).lo j p.2)
      (((z.1 : StructuredFamily (fieldStructure labelType) 1 (fun i ↦ (cutEdgeIndex i).len)
        L.unop).family.intervals 0).hi j p.2)

/-- Such a bordism is empty at the ends. -/
theorem EndsEmpty.map_constEnd {z : (noCritical.obj (Index.mk 1 cutEdgeIndex)).obj L}
    (h : EndsEmpty z)
    (e : Fin 2) : (noCritical.map (constEnd e)).app L z =
      (noCritical.map (dropLabel cutEdgeIndex ≫ constEnd e)).app L z := by
  refine Subtype.ext (fieldBord_map_eq (D := labelType) z.1 (f := constEnd e)
    (f' := dropLabel cutEdgeIndex ≫ constEnd e) rfl fun p hp hb ↦ ?_)
  have hb₀ := hb 0
  fin_cases e
  all_goals
    simp only [IntervalGrid.reindex, IntervalFamily.reindex, Canon.TopologicalSimplex.map_id]
      at hb₀
  · exact h p hp 0 (by decide) hb₀
  · exact h p hp 2 (by decide) hb₀

variable {F : Local.Diagram 2}

/-- Maps of diagrams take these maps to those of the images. -/
theorem plainSides_comp {F' : Local.Diagram 2} (x : (F.obj (Index.mk 1 cutEdgeIndex)) _⦋0⦌)
    (hx : ∀ e, (F.map (constEnd e)).app _ x =
      (F.map (dropLabel cutEdgeIndex ≫ constEnd e)).app _ x) (η : F ⟶ F') :
    plainSides x hx ≫ η = plainSides ((η.app _).app _ x) (map_constEnd_app x hx η) := by
  have key : ∀ (y y' : (F'.obj (Index.mk 1 pairIndex)) _⦋0⦌) (_ : y = y') hy hy',
      sidesAt ((η.app _).app _ x) y hy (map_constEnd_app x hx η) =
        sidesAt ((η.app _).app _ x) y' hy' (map_constEnd_app x hx η) := by
    rintro y _ rfl hy hy'
    rfl
  have e : (η.app _).app _ (plainExtension x) = plainExtension ((η.app _).app _ x) := by
    rw [plainExtension, plainExtension, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
      η.naturality]
  exact (sidesAt_comp x (plainExtension x) (map_topTriangle_plainExtension x) hx η).trans
    (key _ _ e (map_topTriangle_app x _ (map_topTriangle_plainExtension x) η)
      (map_topTriangle_plainExtension _))

/-- A map out of the boundary is given by its value on the triangle and its value on the faces
not on top. -/
theorem eq_sidesAt (v : (part Local.cornerBoundary).toDiagram ⟶ F)
    (x : (F.obj (Index.mk 1 cutEdgeIndex)) _⦋0⦌) (y : (F.obj (Index.mk 1 pairIndex)) _⦋0⦌)
    (hy : (F.map topTriangle).app _ y = (F.map (dropLabel cutEdgeIndex)).app _ x)
    (hx : ∀ e, (F.map (constEnd e)).app _ x =
      (F.map (dropLabel cutEdgeIndex ≫ constEnd e)).app _ x)
    (htop : (v.app _).app (op ⦋0⦌) ⟨topTriangle, face_topTriangle_mem⟩ = x)
    (hnot : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
      (z : ((part Local.cornerBoundary).toDiagram.obj d).obj l),
      ¬ OnTop (z.1 : Index.mk 1 pairIndex ⟶ d) → (v.app d).app l z =
        (F.map (dropLabel pairIndex ≫ (z.1 : Index.mk 1 pairIndex ⟶ d))).app l
          ((F.obj (Index.mk 1 pairIndex)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op y)) :
    v = sidesAt x y hy hx := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun z ↦ ?_)
  refine Eq.trans ?_ (sidesAt_app x y hy hx z).symm
  unfold sidesValue
  split
  case isTrue h =>
    have e₁ := NatTrans.naturality_apply (v.app (Index.mk 1 cutEdgeIndex))
      (SimplexCategory.const l.unop ⦋0⦌ 0).op ⟨topTriangle, face_topTriangle_mem⟩
    rw [htop] at e₁
    refine Eq.trans ?_
      (congrArg ((F.map (clipTop ≫ (z.1 : Index.mk 1 pairIndex ⟶ d))).app l) e₁)
    have hz : z = ((part Local.cornerBoundary).toDiagram.map
        (clipTop ≫ (z.1 : Index.mk 1 pairIndex ⟶ d))).app l
          (((part Local.cornerBoundary).toDiagram.obj (Index.mk 1 cutEdgeIndex)).map
            (SimplexCategory.const l.unop ⦋0⦌ 0).op ⟨topTriangle, face_topTriangle_mem⟩) :=
      Subtype.ext (topTriangle_comp_clipTop_comp z.2 h).symm
    refine (congrArg ((v.app d).app l) hz).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality
      (clipTop ≫ (z.1 : Index.mk 1 pairIndex ⟶ d))) l) _
  case isFalse h => exact hnot z h

/-- **An edge empty at the ends gives homotopic restrictions of the maps given by its ends.** -/
theorem isHomotopic_precomp_plainSides (E : (F.obj (Index.mk 1 cutEdgeIndex)) _⦋1⦌)
    (hE : ∀ e, (F.map (constEnd e)).app _ E =
      (F.map (dropLabel cutEdgeIndex ≫ constEnd e)).app _ E)
    {x x' : (F.obj (Index.mk 1 cutEdgeIndex)) _⦋0⦌}
    (hx : ∀ e, (F.map (constEnd e)).app _ x =
      (F.map (dropLabel cutEdgeIndex ≫ constEnd e)).app _ x)
    (hx' : ∀ e, (F.map (constEnd e)).app _ x' =
      (F.map (dropLabel cutEdgeIndex ≫ constEnd e)).app _ x')
    (h₁ : (F.obj _).δ 1 E = x) (h₀ : (F.obj _).δ 0 E = x') (G : Local.Diagram 2) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (plainSides x hx) G)
      (Canon.mapSpace.precomp (plainSides x' hx') G) := by
  refine isHomotopic_precomp_sidesAt E ((F.map (clipTop ≫ dropLabel pairIndex)).app _ E) ?_ hE
    _ _ hx hx' ⟨h₁, ?_⟩ ⟨h₀, ?_⟩ G
  · rw [← NatTrans.comp_app_apply, ← F.map_comp, Category.assoc,
      clipTop_comp_dropLabel_comp_topTriangle]
  · exact (NatTrans.naturality_apply (F.map _) (SimplexCategory.δ 1).op E).symm.trans
      (congrArg ((F.map _).app _) h₁)
  · exact (NatTrans.naturality_apply (F.map _) (SimplexCategory.δ 0).op E).symm.trans
      (congrArg ((F.map _).app _) h₀)

end Ends

/-! ### The stages of the triangle -/

variable {L : SimplexCategoryᵒᵖ}

/-- The first stage, as members without critical points. -/
def triangleVertex (γ : C(I, Directions)) (g : C(Canon.TopologicalSimplex L.unop.len, I)) :
    (noCritical.obj (Index.mk 1 cutEdgeIndex)).obj L :=
  ⟨triangleFamily γ (a := L.unop) g, hasCriticalPointsIn_triangle γ g⟩

/-- The first stage is empty over the outer intervals. -/
theorem endsEmpty_triangleVertex (γ : C(I, Directions))
    (g : C(Canon.TopologicalSimplex L.unop.len, I)) : EndsEmpty (triangleVertex γ g) := by
  intro p hp j hj hX
  obtain ⟨i, v, hv, he⟩ := ((isFoldModel_triangle γ).isPlaced.mem_total_family_iff g p).1 hp
  have h0 : p.1.2 0 = v 0 := by
    rw [← he]
    simp [Patches.point, inclLinear, foldTimes]
  have h1 := (mem_span_triangle.1 hv).2.2
  simp only [foldTimes, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  have := le_triangleProfile_ends (X := v 0) hj (u := g p.2)
    (h0 ▸ Ioo_subset_Icc_self hX)
  change 1 / 8 + 31 / 8 * secondShare (g p.2) ^ 2 ≤ _ at this
  nlinarith [sq_nonneg (v 1)]

/-- The annuli at all stages are empty over the outer intervals. -/
theorem endsEmpty_movedVertex (g : C(Canon.TopologicalSimplex L.unop.len, I × I)) :
    EndsEmpty (movedVertex g) := by
  intro p hp j hj hX
  obtain ⟨i, v, hv, he⟩ := (isPlaced_movedCollar.mem_total_family_iff g p).1 hp
  have h0 : p.1.2 0 = v 0 := by
    rw [← he]
    simp [Patches.point, inclLinear]
    rfl
  obtain ⟨hb, -, -⟩ := collar_bounds (q := (v, (g p.2).1)) hv
  obtain ⟨hl, hh⟩ := hX
  have hu := (g p.2).1.2
  rw [h0] at hl hh
  fin_cases j
  · change v 0 < -2 + ((0 : ℕ) : ℝ) * _ at hh
    norm_num at hh
    nlinarith
  · exact hj rfl
  · change ((g p.2).1 : ℝ) - 4 + ((2 : ℕ) : ℝ) * (3 - ((g p.2).1 : ℝ) / 2) < v 0 at hl
    norm_num at hl
    nlinarith

/-- The annuli are empty over the outer intervals. -/
theorem endsEmpty_collarVertex (g : C(Canon.TopologicalSimplex L.unop.len, I)) :
    EndsEmpty (collarVertex g) := by
  intro p hp j hj hX
  obtain ⟨i, v, hv, he⟩ := (isPlaced_collar.mem_total_family_iff g p).1 hp
  have h0 : p.1.2 0 = v 0 := by
    rw [← he]
    simp [Patches.point, inclLinear, collarTimes]
  obtain ⟨hb, -, -⟩ := collar_bounds (q := (v, g p.2)) hv
  obtain ⟨hl, hh⟩ := hX
  have hu := (g p.2).2
  rw [h0] at hl hh
  fin_cases j
  · change v 0 < -2 + ((0 : ℕ) : ℝ) * _ at hh
    norm_num at hh
    nlinarith
  · exact hj rfl
  · change (g p.2 : ℝ) - 4 + ((2 : ℕ) : ℝ) * (3 - (g p.2 : ℝ) / 2) < v 0 at hl
    norm_num at hl
    nlinarith

/-! ### Straightening -/

variable {d : Index 2}

/-- A bordism without critical points, labels forgotten. -/
abbrev regularPart (z : (noCritical.obj d).obj L) :
    ((regularSub (framingStructure 2)).toDiagram.obj d).obj L :=
  (forgetRegular.app d).app L ((Local.Sub.homOfLE criticalSub_false_eq.le).app d |>.app L z)

/-- A bordism straightened, with labels zero. -/
def straightened (z : (noCritical.obj d).obj L) (u : C(Canon.TopologicalSimplex L.unop.len, I)) :
    (noCritical.obj d).obj L :=
  ((Local.Sub.homOfLE criticalSub_false_eq.ge).app d).app L ((zeroRegular.app d).app L
    ⟨straighten ((regularPart z).1 : StructuredFamily (framingStructure 2) _
      (fun i ↦ (d.2.unop i).len) L.unop) (regularPart z).2 u,
      isRegular_straighten _ (regularPart z).2 u⟩)

/-- Straightening commutes with maps of parameters. -/
theorem map_straightened {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (noCritical.obj d).obj L)
    (u : C(Canon.TopologicalSimplex L.unop.len, I)) :
    (noCritical.obj d).map f (straightened z u) =
      straightened ((noCritical.obj d).map f z) (u.comp (Canon.TopologicalSimplex.map f.unop)) := by
  have hz : regularPart ((noCritical.obj d).map f z) =
      ((regularSub (framingStructure 2)).toDiagram.obj d).map f (regularPart z) :=
    (congrArg ((forgetRegular.app d).app L') (NatTrans.naturality_apply
      ((Local.Sub.homOfLE criticalSub_false_eq.le).app d) f z)).trans
      (NatTrans.naturality_apply (forgetRegular.app d) f _)
  refine (NatTrans.naturality_apply ((Local.Sub.homOfLE criticalSub_false_eq.ge).app d) f _).symm
    |>.trans (congrArg _ ((NatTrans.naturality_apply (zeroRegular.app d) f _).symm.trans
      (congrArg _ (Subtype.ext ((straighten_reindex
        ((regularPart z).1 : StructuredFamily (framingStructure 2) _
          (fun i ↦ (d.2.unop i).len) L.unop) (regularPart z).2 u f.unop).trans ?_)))))
  have key : ∀ (x y : ((regularSub (framingStructure 2)).toDiagram.obj d).obj L') (_ : x = y),
      straighten (x.1 : StructuredFamily (framingStructure 2) _ (fun i ↦ (d.2.unop i).len) L'.unop)
          x.2 (u.comp (Canon.TopologicalSimplex.map f.unop)) =
        straighten
          (y.1 : StructuredFamily (framingStructure 2) _ (fun i ↦ (d.2.unop i).len) L'.unop)
          y.2 (u.comp (Canon.TopologicalSimplex.map f.unop)) := by
    rintro x _ rfl
    rfl
  exact key _ _ hz.symm

/-- At the first stage only the labels are forgotten. -/
theorem straightened_zero (z : (noCritical.obj d).obj L)
    (u : C(Canon.TopologicalSimplex L.unop.len, I)) (hu : ∀ s, (u s : ℝ) = 0) :
    (straightened z u).1 =
      (Framed.zeroLabels.app d).app L ((Framed.forgetLabels.app d).app L z.1) := by
  refine congrArg (fun y ↦ (Framed.zeroLabels.app d).app L ((framesIso.hom.app d).app L y))
    (straighten_eq_self _ (regularPart z).2 u hu) |>.trans ?_
  exact congrArg ((Framed.zeroLabels.app d).app L)
    (congrArg (fun t : fieldBord (frameType 2 2) ⟶ fieldBord (frameType 2 2) ↦
      (t.app d).app L ((Framed.forgetLabels.app d).app L z.1)) framesIso.inv_hom_id)

/-- At the last stage it is the product of the slice with the interval. -/
theorem straightened_one (z : (noCritical.obj d).obj L) :
    straightened z (ContinuousMap.const _ 1) =
      (curveMap.app d).app L ((curveSlice d).app L z) :=
  congrArg (fun y ↦ ((Local.Sub.homOfLE criticalSub_false_eq.ge).app d).app L
    ((zeroRegular.app d).app L y)) (Subtype.ext (suspFamily_slice
      ((regularPart z).1 :
        StructuredFamily (framingStructure 2) _ (fun i ↦ (d.2.unop i).len) L.unop)
      (regularPart z).2).symm)

/-- Straightening keeps the first time, so emptiness over the outer intervals. -/
theorem EndsEmpty.straightened {z : (noCritical.obj (Index.mk 1 cutEdgeIndex)).obj L}
    (h : EndsEmpty z)
    (u : C(Canon.TopologicalSimplex L.unop.len, I)) : EndsEmpty (straightened z u) := by
  intro p hp j hj hX
  set w := regularPart z
  have hw : (w.1 : StructuredFamily (framingStructure 2) 1 (fun i ↦ (cutEdgeIndex i).len)
      L.unop).family = (z.1 : StructuredFamily (fieldStructure labelType) 1
        (fun i ↦ (cutEdgeIndex i).len) L.unop).family :=
    fst_framesIso_inv ((Framed.forgetLabels.app _).app L z.1)
  have hu := isUpperTimeChange_straight (w.1 : StructuredFamily (framingStructure 2) 1
    (fun i ↦ (cutEdgeIndex i).len) L.unop) w.2 u
  obtain ⟨-, hq⟩ := (StructuredFamily.total_upperPullback hu).le hp
  rw [hw] at hq
  refine h _ hq j hj ?_
  change p.1.2 0 ∈ Ioo
    ((straightGrid (w.1 : StructuredFamily (framingStructure 2) 1 (fun i ↦ (cutEdgeIndex i).len)
      L.unop).family.intervals u 0).lo j p.2)
    ((straightGrid (w.1 : StructuredFamily (framingStructure 2) 1 (fun i ↦ (cutEdgeIndex i).len)
      L.unop).family.intervals u 0).hi j p.2) at hX
  rw [straightGrid_zero] at hX
  show straightTime _ u _ 0 ∈ _
  rw [straightTime_zero]
  exact hw ▸ hX

/-- The labels of the annuli are zero. -/
theorem zeroLabels_forgetLabels_collar (g : C(Canon.TopologicalSimplex L.unop.len, I)) :
    (Framed.zeroLabels.app (Index.mk 1 cutEdgeIndex)).app L
      ((Framed.forgetLabels.app (Index.mk 1 cutEdgeIndex)).app L (collarSimplex (L := L) g)) =
      collarSimplex (L := L) g := by
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ Prod.ext rfl ?_
  obtain ⟨i, v, hv, he⟩ := (isPlaced_collar.mem_total_family_iff g p).1 hp'
  exact (congrArg Prod.snd
    (isPlaced_collar.value_labelled continuousOn_collarTag g ⟨p, hp'⟩ hv he)).symm

/-- **The last annulus, straightened, is the product of the coloured circle.** -/
theorem isHomotopic_precomp_collarVertex_one (G : Local.Diagram 2) :
    Canon.IsHomotopic
      (Canon.mapSpace.precomp (plainSides
        (collarVertex (L := op ⦋0⦌) (ContinuousMap.const _ 1))
          (endsEmpty_collarVertex _).map_constEnd) G)
      (Canon.mapSpace.precomp (plainSides circleEdge map_constEnd_circleEdge ≫ curveMap) G) := by
  rw [plainSides_comp]
  set K := collarVertex (L := op ⦋0⦌) (ContinuousMap.const _ (1 : I))
  let E := straightened (collarVertex (L := op ⦋1⦌) (ContinuousMap.const _ (1 : I))) share
  have hK : ∀ i : Fin 2, (noCritical.obj (Index.mk 1 cutEdgeIndex)).δ i
      (collarVertex (L := op ⦋1⦌) (ContinuousMap.const _ (1 : I))) = K := fun i ↦
    Subtype.ext (isPlaced_collar.labelled_comp_map continuousOn_collarTag _ _).symm
  have hE : ∀ i : Fin 2, (noCritical.obj (Index.mk 1 cutEdgeIndex)).δ i E =
      straightened K (share.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ i))) := fun i ↦
    (map_straightened _ _ _).trans (congrArg (straightened · _) (hK i))
  have h₁ : (noCritical.obj (Index.mk 1 cutEdgeIndex)).δ 1 E = K := by
    rw [hE, share_comp_map_zero]
    exact Subtype.ext ((straightened_zero K _ fun _ ↦ rfl).trans
      (zeroLabels_forgetLabels_collar _))
  have h₀ : (noCritical.obj (Index.mk 1 cutEdgeIndex)).δ 0 E =
      (curveMap.app _).app _ circleEdge := by
    rw [hE, share_comp_map_one, straightened_one, circleEdge, ← curveSlice_collarVertex_one]
  have hc : ∀ e, (noCritical.map (constEnd e)).app _ ((curveMap.app _).app _ circleEdge) =
      (noCritical.map (dropLabel cutEdgeIndex ≫ constEnd e)).app _
        ((curveMap.app _).app _ circleEdge) :=
    map_constEnd_app circleEdge map_constEnd_circleEdge curveMap
  exact isHomotopic_precomp_plainSides E
    ((endsEmpty_collarVertex _).straightened _).map_constEnd _ hc h₁ h₀ G

/-! ### The boundary of the cap -/

/-- The vertices of the configuration on the way to those of the top triangle. -/
def idleGrid : MovingGrid I fun r ↦ (pairIndex r).len where
  lo r j := ⟨fun u ↦ (1 - (u : ℝ)) * (pairGrid I).lo r j u +
    u * (pairGrid I).lo r (vertexMap topTriangle r (vertexMap clipTop r j)) u, by fun_prop⟩
  hi r j := ⟨fun u ↦ (1 - (u : ℝ)) * (pairGrid I).hi r j u +
    u * (pairGrid I).hi r (vertexMap topTriangle r (vertexMap clipTop r j)) u, by fun_prop⟩
  lo_lt_hi r j u := by
    have h₀ := (pairGrid I).lo_lt_hi r j u
    have h₁ := (pairGrid I).lo_lt_hi r (vertexMap topTriangle r (vertexMap clipTop r j)) u
    obtain ⟨hu₀, hu₁⟩ := u.2
    simp only [ContinuousMap.coe_mk]
    rcases hu₀.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith
  monotone_lo r u i j h := by
    simp only [ContinuousMap.coe_mk]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((pairGrid I).monotone_lo r u h) (sub_nonneg.2 u.2.2))
      (mul_le_mul_of_nonneg_left ((pairGrid I).monotone_lo r u
        ((vertexMap topTriangle r).monotone ((vertexMap clipTop r).monotone h))) u.2.1)
  monotone_hi r u i j h := by
    simp only [ContinuousMap.coe_mk]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((pairGrid I).monotone_hi r u h) (sub_nonneg.2 u.2.2))
      (mul_le_mul_of_nonneg_left ((pairGrid I).monotone_hi r u
        ((vertexMap topTriangle r).monotone ((vertexMap clipTop r).monotone h))) u.2.1)

/-- Without colour the moving intervals give a model. -/
theorem isFoldModel_idle : IsFoldModel idleGrid (fun _ ↦ 0) 1
    (fun _ ↦ ![![1, 0], ![0, 1]]) (none : Option (Fin 1)) where
  ne_zero := one_ne_zero
  smooth := IsSmoothAlongFibres.of_contDiff contDiff_const
  continuousOn_frame := continuousOn_const
  frame_indep _ _ := Sites.linearIndependent_of_frameDet (by norm_num [Sites.frameDet])
  first h := absurd h Bool.false_ne_true
  last h := absurd h Bool.false_ne_true

/-- The empty bordisms over the moving intervals. -/
def idleVertex (g : C(Canon.TopologicalSimplex L.unop.len, I)) :
    (noCritical.obj (Index.mk 1 pairIndex)).obj L :=
  ⟨isFoldModel_idle.labelled (tag := fun _ ↦ (0, 0)) continuousOn_const g (a := L.unop),
    isFoldModel_idle.hasCriticalPointsIn continuousOn_const g
      (Framed.isKernelDetermined_of_forall (Q := fun _ ↦ False) fun _ _ _ _ _ h ↦ h)
      (fun _ _ ↦ by norm_num [Sites.frameDet]) fun h ↦ absurd h Bool.false_ne_true⟩

/-- They are empty. -/
theorem notMem_idleVertex (g : C(Canon.TopologicalSimplex L.unop.len, I))
    (p : Point 2 L.unop.len) : p ∉ ((idleVertex g).1 :
      StructuredFamily (fieldStructure labelType) 1 (fun i ↦ (pairIndex i).len)
        L.unop).family.total :=
  fun hp ↦ ((isFoldModel_idle.isPlaced.mem_total_family_iff g p).1 hp).choose.elim0

/-- Members of an empty one are empty. -/
theorem notMem_map {d' : Index 2} (g : d ⟶ d') {E : ((fieldBord labelType).obj d).obj L}
    (h : ∀ p, p ∉ (E : StructuredFamily (fieldStructure labelType) _ (fun i ↦ (d.2.unop i).len)
      L.unop).family.total) (p : Point 2 L.unop.len) :
    p ∉ (((fieldBord labelType).map g).app L E : StructuredFamily (fieldStructure labelType) _
      (fun i ↦ (d'.2.unop i).len) L.unop).family.total := by
  rw [Opens.fieldBord_map_apply]
  intro hp
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  obtain ⟨-, γ, -, hq⟩ := hβ
  exact h _ (BordismFamily.mem_total_of_mem_part _ hq)

/-- The sides of the configuration not on top have no points. -/
theorem not_foldTimes_mem {z : Index.mk 1 pairIndex ⟶ d}
    (hz : Local.face z ∈ Local.cornerBoundary) (hnot : ¬ OnTop z)
    (hs : (Sites.colour z).isSome) {P : Type} [TopologicalSpace P] (v : Fin 2 → ℝ) (s : P) :
    foldTimes 1 (fun q ↦ pairProfile 0 q.1) (v, s) ∉ (faceGrid (pairGrid P) z).span s := by
  intro hv
  have hl := (Sites.isSome_colour_iff z).1 hs
  have hzero := zero_mem_of_not_onTop hz hnot
  have hX : v 0 ∈ Ioo ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) (vertexMap z 0 0))
      ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) (vertexMap z 0 (Fin.last _))) := hv 0
  have hμ : pairProfile 0 (v 0) + 1 * v 1 ^ 2 <
      (![-2, 1 / 8, 3] : Fin 3 → ℝ) (vertexMap z 1 (Fin.last _)) := (hv 1).2
  have ha := Finset.mem_image_of_mem (vertexMap z 0) (Finset.mem_univ (0 : Fin _))
  have hb := Finset.mem_image_of_mem (vertexMap z 0) (Finset.mem_univ (Fin.last _))
  have hd := Finset.mem_image_of_mem (vertexMap z 1) (Finset.mem_univ (Fin.last _))
  have hab := (vertexMap z 0).monotone (Fin.zero_le (Fin.last _))
  change vertexMap z 0 0 ∈ (Local.face z).1 0 at ha
  change vertexMap z 0 (Fin.last _) ∈ (Local.face z).1 0 at hb
  change vertexMap z 1 (Fin.last _) ∈ (Local.face z).1 1 at hd
  generalize vertexMap z 0 0 = a at hX ha hab
  generalize vertexMap z 0 (Fin.last _) = b at hX hb hab
  generalize vertexMap z 1 (Fin.last _) = c at hμ hd
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hz
  change Fin 4 at a b
  change Fin 3 at c
  have hsq := sq_nonneg (v 1)
  have three : ∀ w : Fin 4, w ∈ ({1, 2, 3} : Finset (Fin 4)) → w = 1 ∨ w = 2 ∨ w = 3 := by decide
  have low : -5 / 8 ≤ v 0 := by
    have := hX.1
    rcases three a (h0 ha) with rfl | rfl | rfl
    · change (-5 / 8 : ℝ) < v 0 at this
      linarith
    · change (-1 / 32 : ℝ) < v 0 at this
      linarith
    · change (3 : ℝ) < v 0 at this
      linarith
  rcases (by decide : ∀ w : Fin 3, w ∈ ({0, 1} : Finset (Fin 3)) → w = 0 ∨ w = 1) c (h1 hd) with
    rfl | rfl
  · have : -1 ≤ pairProfile 0 (v 0) := by
      rw [pairProfile]
      nlinarith [mul_nonneg (sq_nonneg (v 0 - 1)) (by linarith : (0 : ℝ) ≤ v 0 + 2)]
    norm_num at hμ
    linarith
  · norm_num at hμ
    obtain ⟨e, he⟩ := exists_forall_eq_end ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ hnot hl hd
    obtain rfl := he a ha
    obtain rfl := he b hb
    fin_cases e
    · change (-5 / 8 : ℝ) < v 0 ∧ v 0 < -3 / 8 at hX
      linarith [(Sites.pairProfile_cut_left (X := v 0) hX.1.le hX.2.le).1]
    · change (3 : ℝ) < v 0 ∧ v 0 < 4 at hX
      linarith [Sites.pairProfile_right (t := 0) le_rfl (X := v 0) hX.1.le]

/-- Clipping keeps the vertices of the triangle. -/
theorem vertexMap_topTriangle_clipTop (r : Fin 2) (j : Fin ((cutEdgeIndex r).len + 1)) :
    vertexMap topTriangle r (vertexMap clipTop r (vertexMap topTriangle r j)) =
      vertexMap topTriangle r j := by
  fin_cases r <;> fin_cases j <;> rfl

/-- On top the moving intervals stay. -/
theorem idleGrid_topTriangle (r : Fin 2) (j : Fin ((cutEdgeIndex r).len + 1)) (u : I) :
    idleGrid.lo r (vertexMap topTriangle r j) u = triangleGrid.lo r j 0 ∧
      idleGrid.hi r (vertexMap topTriangle r j) u = triangleGrid.hi r j 0 := by
  obtain ⟨h, h'⟩ := pairGrid_topTriangle r j u
  constructor
  · show (1 - (u : ℝ)) * _ + (u : ℝ) * (pairGrid I).lo r _ u = _
    rw [vertexMap_topTriangle_clipTop, h]
    ring
  · show (1 - (u : ℝ)) * _ + (u : ℝ) * (pairGrid I).hi r _ u = _
    rw [vertexMap_topTriangle_clipTop, h']
    ring

/-- The last moving intervals are those of the triangle, clipped. -/
theorem idleGrid_one (r : Fin 2) (j : Fin ((pairIndex r).len + 1)) :
    idleGrid.lo r j 1 = triangleGrid.lo r (vertexMap clipTop r j) 0 ∧
      idleGrid.hi r j 1 = triangleGrid.hi r (vertexMap clipTop r j) 0 := by
  obtain ⟨h, h'⟩ := pairGrid_topTriangle r (vertexMap clipTop r j) 1
  constructor
  · show (1 - ((1 : I) : ℝ)) * _ + ((1 : I) : ℝ) * _ = _
    rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    exact h
  · show (1 - ((1 : I) : ℝ)) * _ + ((1 : I) : ℝ) * _ = _
    rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    exact h'

/-- The first moving intervals are those of the configuration. -/
theorem idleGrid_zero {P : Type} [TopologicalSpace P] (r : Fin 2)
    (j : Fin ((pairIndex r).len + 1)) (x : P) :
    (pairGrid P).lo r j x = idleGrid.lo r j 0 ∧ (pairGrid P).hi r j x = idleGrid.hi r j 0 := by
  constructor
  · show _ = (1 - ((0 : I) : ℝ)) * _ + ((0 : I) : ℝ) * _
    rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rfl
  · show _ = (1 - ((0 : I) : ℝ)) * _ + ((0 : I) : ℝ) * _
    rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rfl

/-- On top the moving intervals are those of the triangle. -/
theorem map_topTriangle_idleVertex (γ : C(I, Directions))
    (g : C(Canon.TopologicalSimplex L.unop.len, I)) :
    (noCritical.map topTriangle).app L (idleVertex g) =
      (noCritical.map (dropLabel cutEdgeIndex)).app L
        (triangleVertex γ (ContinuousMap.const _ 0)) := by
  refine Subtype.ext (eq_of_forall_notMem_total ?_ (notMem_map _ (notMem_idleVertex g)) ?_)
  · show (StructuredFamily.family (((fieldBord labelType).map topTriangle).app L _)).intervals =
      (StructuredFamily.family
        (((fieldBord labelType).map (dropLabel cutEdgeIndex)).app L _)).intervals
    rw [Opens.fieldBord_map_apply, Opens.fieldBord_map_apply]
    refine funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
      (funext fun j ↦ funext fun x ↦ ?_)
    · exact (idleGrid_topTriangle r j _).1
    · exact (idleGrid_topTriangle r j _).2
  · intro p
    have e : dropLabel cutEdgeIndex = dropLabel cutEdgeIndex ≫ 𝟙 _ := (Category.comp_id _).symm
    show p ∉ (StructuredFamily.family
      (((fieldBord labelType).map (dropLabel cutEdgeIndex)).app L _)).total
    rw [e]
    exact notMem_map_of_forall_none _ (toFun_dropLabel_comp (𝟙 _)) _ p

/-- The moving intervals end on those of the triangle without label, clipped. -/
theorem idleVertex_one (γ : C(I, Directions)) :
    idleVertex (L := op ⦋0⦌) (ContinuousMap.const _ 1) =
      plainExtension (F := noCritical)
        (triangleVertex (L := op ⦋0⦌) γ (ContinuousMap.const _ 0)) := by
  refine Subtype.ext (eq_of_forall_notMem_total ?_ (notMem_idleVertex _) ?_)
  · show _ = (StructuredFamily.family
      (((fieldBord labelType).map (clipTop ≫ dropLabel pairIndex)).app (op ⦋0⦌) _)).intervals
    rw [Opens.fieldBord_map_apply]
    refine funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
      (funext fun j ↦ funext fun x ↦ ?_)
    · exact (idleGrid_one r j).1
    · exact (idleGrid_one r j).2
  · intro p
    show p ∉ (StructuredFamily.family
      (((fieldBord labelType).map (clipTop ≫ dropLabel pairIndex)).app (op ⦋0⦌) _)).total
    rw [show clipTop ≫ dropLabel pairIndex = dropLabel cutEdgeIndex ≫ clipTop from
      index_hom_ext rfl fun _ _ ↦ rfl]
    exact notMem_map_of_forall_none _ (toFun_dropLabel_comp clipTop) _ p

open CobordismLow.Sites (cornerCapBoundary rotatedFrames stdReading)

/-- The boundary of the cap on a face is the pair configuration there. -/
theorem cornerCapBoundary_app (s : directionSimplices _⦋0⦌)
    (z : ((part Local.cornerBoundary).toDiagram.obj d).obj L) :
    (((cornerCapBoundary s).app d).app L z).1 =
      ((rotatedFrames.isFoldModel_pair z.1 (Local.pairCell_le (Local.pairOld_le
        (Local.pairCorner_le_old (Local.cornerBoundary_le z.2))))).labelled
          rotatedFrames.labelAt.continuous.continuousOn
          ((stdReading Directions).read (directionSimplices.map
            (SimplexCategory.const L.unop ⦋0⦌ 0).op s)) (a := L.unop) :) :=
  rfl

/-- The triangle is that of the boundary of the cap. -/
theorem cornerCapBoundary_topTriangle (s : directionSimplices _⦋0⦌) {γ : C(I, Directions)}
    (hγ : γ 0 = Sites.directionPoint s) :
    ((cornerCapBoundary s).app _).app (op ⦋0⦌) ⟨topTriangle, face_topTriangle_mem⟩ =
      triangleVertex (L := op ⦋0⦌) γ (ContinuousMap.const _ 0) := by
  refine Subtype.ext (birthZeroOneOld_topTriangle (Local.pairCorner_le_old
    (Local.cornerBoundary_le face_topTriangle_mem)) _ γ fun x ↦ ?_)
  have hs : directionSimplices.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op s = s := by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  refine (congrArg (fun t ↦ (stdReading Directions).read (L := op ⦋0⦌) t x) hs).trans ?_
  rw [Sites.read_eq_directionPoint]
  exact hγ.symm

/-- **The boundary of the cap is given by the triangle and an empty family.** -/
theorem cornerCapBoundary_eq_sidesAt (s : directionSimplices _⦋0⦌) {γ : C(I, Directions)}
    (hγ : γ 0 = Sites.directionPoint s) :
    cornerCapBoundary s = sidesAt (triangleVertex (L := op ⦋0⦌) γ (ContinuousMap.const _ 0))
      (idleVertex (L := op ⦋0⦌) (ContinuousMap.const _ 0)) (map_topTriangle_idleVertex γ _)
      (endsEmpty_triangleVertex γ _).map_constEnd := by
  refine eq_sidesAt (cornerCapBoundary s) _ _ _ _ (cornerCapBoundary_topTriangle s hγ)
    fun {d l} z hnot ↦ ?_
  refine Subtype.ext ((cornerCapBoundary_app s z).trans
    (eq_of_forall_notMem_total ?_ ?_ fun p ↦ ?_))
  · show _ = (StructuredFamily.family (((fieldBord labelType).map
      (dropLabel pairIndex ≫ (z.1 : Index.mk 1 pairIndex ⟶ d))).app l _)).intervals
    rw [Opens.fieldBord_map_apply]
    refine funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
      (funext fun j ↦ funext fun x ↦ ?_)
    · exact (idleGrid_zero r (vertexMap (z.1 : Index.mk 1 pairIndex ⟶ d) r j) _).1
    · exact (idleGrid_zero r (vertexMap (z.1 : Index.mk 1 pairIndex ⟶ d) r j) _).2
  · intro p hp
    obtain ⟨i, v, hv, -⟩ := ((rotatedFrames.isFoldModel_pair z.1
      (Local.pairCell_le (Local.pairOld_le
      (Local.pairCorner_le_old (Local.cornerBoundary_le z.2))))).isPlaced.mem_total_family_iff
      _ p).1 hp
    refine not_foldTimes_mem z.2 hnot ?_ v _ hv
    cases hc : Sites.colour (z.1 : Index.mk 1 pairIndex ⟶ d) with
    | none => exact (Fin.cast (congrArg (fun o ↦ o.toList.length) hc) i).elim0
    | some _ => rfl
  · exact notMem_map_of_forall_none _ (toFun_dropLabel_comp _) _ p

/-- The intervals of the empty sides move to those of the triangle. -/
theorem isHomotopic_precomp_idle (γ : C(I, Directions)) (G : Local.Diagram 2) :
    Canon.IsHomotopic
      (Canon.mapSpace.precomp (sidesAt (triangleVertex (L := op ⦋0⦌) γ (ContinuousMap.const _ 0))
        (idleVertex (L := op ⦋0⦌) (ContinuousMap.const _ 0)) (map_topTriangle_idleVertex γ _)
        (endsEmpty_triangleVertex γ _).map_constEnd) G)
      (Canon.mapSpace.precomp (plainSides (triangleVertex (L := op ⦋0⦌) γ (ContinuousMap.const _ 0))
        (endsEmpty_triangleVertex γ _).map_constEnd) G) := by
  refine isHomotopic_precomp_sidesAt (F := noCritical)
    (triangleVertex (L := op ⦋1⦌) γ (ContinuousMap.const _ 0))
    (idleVertex (L := op ⦋1⦌) share) (map_topTriangle_idleVertex (L := op ⦋1⦌) γ share)
    (endsEmpty_triangleVertex γ _).map_constEnd
    (map_topTriangle_idleVertex γ (L := op ⦋0⦌) (ContinuousMap.const _ 0))
    (map_topTriangle_plainExtension _)
    (endsEmpty_triangleVertex (L := op ⦋0⦌) γ (ContinuousMap.const _ 0)).map_constEnd
    (endsEmpty_triangleVertex (L := op ⦋0⦌) γ (ContinuousMap.const _ 0)).map_constEnd
    ⟨?_, ?_⟩ ⟨?_, ?_⟩ G
  · exact Subtype.ext ((isFoldModel_triangle γ).isPlaced.labelled_comp_map _ _ _).symm
  · exact Subtype.ext ((isFoldModel_idle.isPlaced.labelled_comp_map _ _ _).symm.trans
      (congrArg (fun g ↦ isFoldModel_idle.labelled (a := ⦋0⦌) (tag := fun _ ↦ (0, 0))
        continuousOn_const g) share_comp_map_zero))
  · exact Subtype.ext ((isFoldModel_triangle γ).isPlaced.labelled_comp_map _ _ _).symm
  · refine Eq.trans (Subtype.ext ?_) (idleVertex_one γ)
    exact (isFoldModel_idle.isPlaced.labelled_comp_map _ _ _).symm.trans
      (congrArg (fun g ↦ isFoldModel_idle.labelled (a := ⦋0⦌) (tag := fun _ ↦ (0, 0))
        continuousOn_const g) share_comp_map_one)

/-- The first stage moves the triangle to the annulus at its standard positions. -/
theorem isHomotopic_precomp_triangle {γ : C(I, Directions)} (hγ : γ 1 = straight)
    (G : Local.Diagram 2) :
    Canon.IsHomotopic
      (Canon.mapSpace.precomp (plainSides (triangleVertex (L := op ⦋0⦌) γ (ContinuousMap.const _ 0))
        (endsEmpty_triangleVertex γ _).map_constEnd) G)
      (Canon.mapSpace.precomp (plainSides (movedVertex (L := op ⦋0⦌) (ContinuousMap.const _ (0, 1)))
        (endsEmpty_movedVertex _).map_constEnd) G) := by
  refine isHomotopic_precomp_plainSides (triangleVertex (L := op ⦋1⦌) γ share)
    (endsEmpty_triangleVertex γ _).map_constEnd _ _ ?_ ?_ G
  · exact Subtype.ext (((isFoldModel_triangle γ).isPlaced.labelled_comp_map _ _ _).symm.trans
      (congrArg (triangleFamily γ (a := ⦋0⦌)) share_comp_map_zero))
  · refine Subtype.ext (Eq.trans ?_ (triangleFamily_one γ hγ))
    exact ((isFoldModel_triangle γ).isPlaced.labelled_comp_map _ _ _).symm.trans
      (congrArg (triangleFamily γ (a := ⦋0⦌)) share_comp_map_one)

/-- The positions move to those of the edge of the standard minimum. -/
theorem isHomotopic_precomp_moved (G : Local.Diagram 2) :
    Canon.IsHomotopic
      (Canon.mapSpace.precomp (plainSides (movedVertex (L := op ⦋0⦌) (ContinuousMap.const _ (0, 1)))
        (endsEmpty_movedVertex _).map_constEnd) G)
      (Canon.mapSpace.precomp (plainSides capEdge
        (endsEmpty_collarVertex (L := op ⦋0⦌) _).map_constEnd) G) := by
  let g : C(Canon.TopologicalSimplex 1, I × I) :=
    (ContinuousMap.const _ 0).prodMk ⟨fun x ↦ unitInterval.symm (share x), by fun_prop⟩
  have hg : ∀ i : Fin 2, g.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ i)) =
      ContinuousMap.const _ ((0 : I), if i = 0 then (0 : I) else 1) := fun i ↦
    ContinuousMap.ext fun x ↦ Prod.ext rfl (by
      show unitInterval.symm (share _) = _
      rw [Sites.BirthPath.share_map_δ]
      split_ifs <;> simp)
  refine isHomotopic_precomp_plainSides (movedVertex (L := op ⦋1⦌) g)
    (endsEmpty_movedVertex _).map_constEnd _ _ ?_ ?_ G
  · exact (map_movedVertex 1 g).trans (congrArg (movedVertex (L := op ⦋0⦌)) (hg 1))
  · exact ((map_movedVertex 0 g).trans (congrArg (movedVertex (L := op ⦋0⦌)) (hg 0))).trans
      (Subtype.ext movedCollar_zero)

/-- The edge of the standard minimum moves to the last annulus. -/
theorem isHomotopic_precomp_capEdge (G : Local.Diagram 2) :
    Canon.IsHomotopic
      (Canon.mapSpace.precomp (plainSides capEdge
        (endsEmpty_collarVertex (L := op ⦋0⦌) _).map_constEnd) G)
      (Canon.mapSpace.precomp (plainSides (collarVertex (L := op ⦋0⦌) (ContinuousMap.const _ 1))
        (endsEmpty_collarVertex _).map_constEnd) G) := by
  refine isHomotopic_precomp_plainSides (collarVertex (L := op ⦋1⦌) collarParam)
    (endsEmpty_collarVertex _).map_constEnd _ _ ?_ ?_ G
  · exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ (noCritical.obj (Index.mk 1 cutEdgeIndex)).map f.op
      (collarVertex (L := op ⦋1⦌) collarParam))
        (show SimplexCategory.δ 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)).trans
      (map_collarVertex 0)
  · exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ (noCritical.obj (Index.mk 1 cutEdgeIndex)).map f.op
      (collarVertex (L := op ⦋1⦌) collarParam))
        (show SimplexCategory.δ 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide)).trans
      (map_collarVertex 1)

/-- **The boundary of the cap restricts, up to homotopy, to the map given by the coloured
circle.** -/
theorem isHomotopic_precomp_cornerCapBoundary (s : directionSimplices _⦋0⦌) (G : Local.Diagram 2) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (cornerCapBoundary s) G)
      (Canon.mapSpace.precomp (plainSides circleEdge map_constEnd_circleEdge ≫ curveMap) G) := by
  obtain ⟨path⟩ := joined_straight (Sites.directionPoint s)
  rw [cornerCapBoundary_eq_sidesAt s (γ := path.toContinuousMap) path.source]
  exact (isHomotopic_precomp_idle _ G).trans
    ((isHomotopic_precomp_triangle path.target G).trans ((isHomotopic_precomp_moved G).trans
      ((isHomotopic_precomp_capEdge G).trans (isHomotopic_precomp_collarVertex_one G))))

/-- **On the sides of the corner the boundary of the cap is the coloured circle, up to
homotopy.** -/
theorem isHomotopic_precomp_circleSides (s : directionSimplices _⦋0⦌) (G : Local.Diagram 2) :
    Canon.IsHomotopic
      (Canon.mapSpace.precomp (Local.Sub.homOfLE (part_mono Local.cornerSides_le) ≫
        cornerCapBoundary s) G)
      (Canon.mapSpace.precomp (circleSides ≫ curveMap) G) := by
  rw [circleSides, Category.assoc, Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp]
  exact (isHomotopic_precomp_cornerCapBoundary s G).postcomp _

end CobordismLow.Slices

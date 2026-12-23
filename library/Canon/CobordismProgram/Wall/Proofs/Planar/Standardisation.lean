import Canon.CobordismProgram.Wall.Proofs.Planar.SheetSections
import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CommonGrid
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Sheets in a contractible shape are the point

Consider sheets whose positions lie in a convex set with a chosen finite point and whose times lie
in a set of independent families, contracted along a path to a chosen one.  Moving the grid
linearly to the unit box, the position to the chosen point and the times along the path deforms
such a sheet to the standard one with the same label.  So at every index the point maps to these
sheets by a weak equivalence.

## Main definitions

* `CobordismProgram.Walls.Planar.SheetShape n`: the convex set, the set of times and the path.
* `CobordismProgram.Walls.Planar.SheetShape.deform`: the deformation.
* `CobordismProgram.Walls.Planar.SheetShape.standardPoint`: the standard sheet, as a vertex.

## Main results

* `CobordismProgram.Walls.Planar.SheetShape.isWeakEquivalence_elementMap_app`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord objectIndex)
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

variable {n m : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory}

/-- The path of grids starts at the grid. -/
theorem combine_unitGrid_of_eq_zero (I : IntervalGrid k a.len)
    {u : C(TopologicalSimplex a.len, unitInterval)}
    (hu : ∀ s, (u s : ℝ) = 0) : (I.combine (unitGrid k a.len) u) = I := by
  funext i
  ext j s <;> simp [IntervalGrid.combine, IntervalFamily.combine, hu]

/-- The path of grids ends at the unit box. -/
theorem combine_unitGrid_of_eq_one (I : IntervalGrid k a.len)
    {u : C(TopologicalSimplex a.len, unitInterval)}
    (hu : ∀ s, (u s : ℝ) = 1) : (I.combine (unitGrid k a.len) u) = unitGrid k a.len := by
  funext i
  ext j s <;> simp [IntervalGrid.combine, IntervalFamily.combine, unitGrid, hu]

/-- The affine change of times carrying one box onto another. -/
def boxChange {l : ℕ} (I J : IntervalGrid k l) (q : (Fin n → ℝ) × TopologicalSimplex l) :
    (Fin n → ℝ) × TopologicalSimplex l :=
  (fun i ↦ (I i).lo 0 q.2 + (q.1 i - (J i).lo 0 q.2) *
    (((I i).hi (Fin.last _) q.2 - (I i).lo 0 q.2) /
      ((J i).hi (Fin.last _) q.2 - (J i).lo 0 q.2)), q.2)

/-- The width of a box is positive. -/
theorem box_width_pos {l : ℕ} (I : IntervalGrid k l) (i : Fin n) (s : TopologicalSimplex l) :
    0 < (I i).hi (Fin.last _) s - (I i).lo 0 s :=
  sub_pos.2 (((I i).lo_lt_hi 0 s).trans_le ((I i).monotone_hi s (Fin.le_last 0)))

/-- The change of times carries the one box into the other. -/
theorem mapsTo_boxChange {l : ℕ} (I J : IntervalGrid k l) :
    MapsTo (boxChange I J) J.box I.box := fun q hq i ↦ by
  have hI := box_width_pos I i q.2
  have hJ := box_width_pos J i q.2
  obtain ⟨h₁, h₂⟩ := hq i
  simp only [boxChange]
  refine ⟨?_, ?_⟩
  · have := mul_pos (sub_pos.2 h₁) (div_pos hI hJ)
    linarith
  · have h : (q.1 i - (J i).lo 0 q.2) *
        (((I i).hi (Fin.last _) q.2 - (I i).lo 0 q.2) /
          ((J i).hi (Fin.last _) q.2 - (J i).lo 0 q.2)) <
        (I i).hi (Fin.last _) q.2 - (I i).lo 0 q.2 := by
      rw [mul_div_assoc', div_lt_iff₀ hJ, mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith) hI
    linarith

/-- A box is carried to itself by the identity. -/
theorem boxChange_self {l : ℕ} (I : IntervalGrid k l) (q : (Fin n → ℝ) × TopologicalSimplex l) :
    boxChange I I q = q :=
  Prod.ext (funext fun i ↦ by simp [boxChange, (box_width_pos I i q.2).ne']) rfl

/-- The change of times is smooth along the times. -/
theorem isSmoothAlongFibres_boxChange {l : ℕ} (I J : IntervalGrid k l)
    (U : Set ((Fin n → ℝ) × TopologicalSimplex l)) :
    IsSmoothAlongFibres (fun q ↦ (boxChange I J q).1) U := by
  let c : TopologicalSimplex l → (Fin n → ℝ) × (Fin n → ℝ) := fun s ↦
    (fun i ↦ ((I i).hi (Fin.last _) s - (I i).lo 0 s) /
        ((J i).hi (Fin.last _) s - (J i).lo 0 s),
      fun i ↦ (I i).lo 0 s - (J i).lo 0 s * (((I i).hi (Fin.last _) s - (I i).lo 0 s) /
        ((J i).hi (Fin.last _) s - (J i).lo 0 s)))
  have hc : Continuous c := by
    have hr : ∀ i, Continuous fun s ↦ ((I i).hi (Fin.last _) s - (I i).lo 0 s) /
        ((J i).hi (Fin.last _) s - (J i).lo 0 s) := fun i ↦
      (((I i).continuous_hi _).sub ((I i).continuous_lo 0)).div
        (((J i).continuous_hi _).sub ((J i).continuous_lo 0)) fun s ↦ (box_width_pos J i s).ne'
    exact (continuous_pi hr).prodMk (continuous_pi fun i ↦
      ((I i).continuous_lo 0).sub (((J i).continuous_lo 0).mul (hr i)))
  have hg : ContDiff ℝ ∞ fun x : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
      fun i ↦ x.1 i * x.2.1 i + x.2.2 i := contDiff_pi.2 fun i ↦ by fun_prop
  convert IsSmoothAlongFibres.of_contDiff_param hg hc U using 1
  funext q i
  simp only [boxChange, c]
  ring

/-- A convex set of positions with a chosen finite point and a set of independent times with a
path to a chosen one. -/
structure SheetShape (n : ℕ) where
  /-- The positions. -/
  positions : Set (ℕ → ℝ)
  /-- The times. -/
  times : Set (Fin n → Fin n → ℝ)
  /-- The chosen position. -/
  centre : ℕ → ℝ
  /-- The chosen times. -/
  base : Fin n → Fin n → ℝ
  /-- The path to the chosen times. -/
  path : unitInterval → (Fin n → Fin n → ℝ) → Fin n → Fin n → ℝ
  convex : Convex ℝ positions
  centre_mem : centre ∈ positions
  exists_bound : ∃ N, ∀ j, N ≤ j → centre j = 0
  base_mem : base ∈ times
  linearIndependent : ∀ A ∈ times, LinearIndependent ℝ A
  continuousOn_path : ContinuousOn (fun x : unitInterval × (Fin n → Fin n → ℝ) ↦ path x.1 x.2)
      (univ ×ˢ times)
  path_mem : ∀ t, MapsTo (path t) times times
  path_zero : ∀ A ∈ times, path 0 A = A
  path_one : ∀ A ∈ times, path 1 A = base

namespace SheetShape

variable (S : SheetShape n)

/-- The sheets of a shape. -/
structure Mem (σ : StructuredFamily (fieldStructure (frameType n n)) m k a) : Prop
    extends IsSheet σ where
  /-- The positions are in the set. -/
  position_mem : ∀ p : σ.family.total, p.1.1.1 ∈ S.positions
  /-- The times are in the set. -/
  times_mem : ∀ p, frameTimes σ p ∈ S.times

variable {S} {σ : StructuredFamily (fieldStructure (frameType n n)) m k a}
  (h : S.Mem σ) (u : C(TopologicalSimplex a.len, unitInterval))

/-- The times over the box of a sheet, in the set. -/
theorem sheetTimes_mem' (h : S.Mem σ) (q : (Fin n → ℝ) × TopologicalSimplex a.len) :
    sheetTimes S.base σ q ∈ S.times :=
  sheetTimes_mem S.base_mem h.times_mem q

/-- The graph data of a sheet a part of the way to the standard one. -/
def deformData : GraphData n m k a where
  grid := (σ.family.intervals.combine (unitGrid k a.len) u)
  label := sheetLabel σ
  map q := (1 - (u q.2 : ℝ)) •
      sheetMap S.centre σ (boxChange σ.family.intervals ((σ.family.intervals.combine
        (unitGrid k a.len) u)) q) +
    (u q.2 : ℝ) • S.centre
  times q := S.path (u q.2)
    (sheetTimes S.base σ (boxChange σ.family.intervals ((σ.family.intervals.combine
      (unitGrid k a.len) u)) q))
  isGraphMap := by
    obtain ⟨N₀, hN₀⟩ := S.exists_bound
    have hG := h.toIsSheet.isGraphMap S.exists_bound
    obtain ⟨N₁, hN₁, hs⟩ := hG.exists_smooth
    let J := (σ.family.intervals.combine (unitGrid k a.len) u)
    let φ := boxChange σ.family.intervals J
    have hφ : MapsTo φ J.box σ.family.intervals.box := mapsTo_boxChange _ _
    refine ⟨⟨max N₀ N₁, fun q hq j hj ↦ ?_, ?_⟩, ?_⟩
    · simp [hN₀ j ((le_max_left _ _).trans hj), hN₁ _ (hφ hq) j ((le_max_right _ _).trans hj), φ, J]
    · have hs' : IsSmoothAlongFibres
          (fun q ↦ fun j : Fin (max N₀ N₁) ↦ sheetMap S.centre σ q j) σ.family.intervals.box := by
        let E : (Fin N₁ → ℝ) →L[ℝ] (Fin (max N₀ N₁) → ℝ) := ContinuousLinearMap.pi fun j ↦
          if hj : (j : ℕ) < N₁ then ContinuousLinearMap.proj ⟨j, hj⟩ else 0
        refine (hs.comp_left E).congr σ.family.intervals.isOpen_box fun q hq ↦ funext fun j ↦ ?_
        by_cases hj : (j : ℕ) < N₁
        · simp [E, hj]
        · simp [E, hj, hN₁ q hq j (not_lt.1 hj)]
      have hu : IsSmoothAlongFibres (fun q : (Fin n → ℝ) × TopologicalSimplex a.len ↦ (u q.2 : ℝ))
          J.box :=
        IsSmoothAlongFibres.of_contDiff_param (g := fun x : (Fin n → ℝ) × ℝ ↦ x.2) contDiff_snd
          (continuous_subtype_val.comp u.continuous) _
      exact IsSmoothAlongFibres.comp_contDiff
        (g := fun x : (Fin (max N₀ N₁) → ℝ) × ℝ ↦
          (1 - x.2) • x.1 + x.2 • fun j : Fin (max N₀ N₁) ↦ S.centre j)
        (by fun_prop)
        ((hs'.comp (isSmoothAlongFibres_boxChange _ J _) J.isOpen_box
          σ.family.intervals.isOpen_box hφ).prodMk hu) J.isOpen_box
    · rw [← Bornology.forall_isBounded_image_eval_iff]
      intro j
      obtain ⟨R, hR⟩ := ((Bornology.forall_isBounded_image_eval_iff.2 hG.bounded) j).exists_norm_le
      refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨max R |S.centre j|, ?_⟩
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have hv := hR _ (mem_image_of_mem _ (mem_image_of_mem _ (hφ hq)))
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      simp only [Function.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 (u q.2).2.2), abs_of_nonneg (u q.2).2.1]
      have h₁ := mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs _ ▸ hv).trans (le_max_left R |S.centre j|)) (sub_nonneg.2 (u q.2).2.2)
      have h₂ := mul_le_mul_of_nonneg_left (le_max_right R |S.centre j|) (u q.2).2.1
      linarith
  continuousOn_times := by
    have hA := h.toIsSheet.continuousOn_sheetTimes (e := S.base) S.exists_bound
    exact S.continuousOn_path.comp ((u.continuous.comp continuous_snd).continuousOn.prodMk
      (hA.comp ((isSmoothAlongFibres_boxChange σ.family.intervals
        ((σ.family.intervals.combine (unitGrid k a.len) u)) _).continuousOn.prodMk
          continuous_snd.continuousOn)
        (mapsTo_boxChange _ _))) fun q _ ↦ ⟨mem_univ _, sheetTimes_mem' h _⟩
  linearIndependent q _ := S.linearIndependent _ (S.path_mem _ (sheetTimes_mem' h _))

/-- A sheet of a shape a part of the way to the standard one. -/
def deform : StructuredFamily (fieldStructure (frameType n n)) m k a :=
  (deformData h u).bordism

/-- The deformation stays in the shape. -/
theorem mem_deform : S.Mem (deform h u) where
  toIsSheet := (deformData h u).isSheet
  position_mem p := by
    obtain ⟨-, -, hG⟩ := (deformData h u).mem_total_iff.1 p.2
    rw [hG]
    exact S.convex (sheetMap_mem S.centre_mem h.position_mem _) S.centre_mem
      (sub_nonneg.2 (u _).2.2) (u _).2.1 (by simp)
  times_mem p := S.path_mem _ (sheetTimes_mem' h _)

/-- The deformation starts at the sheet. -/
theorem deform_of_eq_zero (hu : ∀ s, (u s : ℝ) = 0) : deform h u = σ := by
  refine Eq.trans ?_ (h.toIsSheet.bordism_data S.exists_bound (S.linearIndependent _ S.base_mem))
  refine GraphData.bordism_ext _ (combine_unitGrid_of_eq_zero _ hu) rfl fun q _ _ ↦ ?_
  have hb : boxChange σ.family.intervals ((σ.family.intervals.combine (unitGrid k a.len)
      u)) q = q := by
    rw [combine_unitGrid_of_eq_zero _ hu, boxChange_self]
  refine ⟨?_, ?_⟩
  · simp [deformData, IsSheet.data, hb, hu]
  · change S.path (u q.2) (sheetTimes S.base σ (boxChange _ _ q)) = sheetTimes S.base σ q
    rw [hb, show u q.2 = 0 from Subtype.ext (hu _), S.path_zero _ (sheetTimes_mem' h _)]

variable (S) in
/-- The standard sheet with a label. -/
def standardData (k : Fin n → ℕ) (a : SimplexCategory) (φ : Option (Fin m)) :
    GraphData n m k a where
  grid := unitGrid k a.len
  label := φ
  map _ := S.centre
  times _ := S.base
  isGraphMap := by
    obtain ⟨N, hN⟩ := S.exists_bound
    exact ⟨⟨N, fun _ _ ↦ hN, IsSmoothAlongFibres.of_contDiff
      (g := fun _ : Fin n → ℝ ↦ fun j : Fin N ↦ S.centre j) contDiff_const⟩,
      Bornology.isBounded_singleton.subset (image_subset_iff.2 fun _ _ ↦ rfl)⟩
  continuousOn_times := continuousOn_const
  linearIndependent _ _ := S.linearIndependent _ S.base_mem

variable (S) in
/-- The standard sheets are in the shape. -/
theorem mem_standardData (φ : Option (Fin m)) : S.Mem (standardData S k a φ).bordism where
  toIsSheet := GraphData.isSheet _
  position_mem p := by
    rw [((standardData S k a φ).mem_total_iff.1 p.2).2.2]
    exact S.centre_mem
  times_mem _ := S.base_mem

/-- The deformation ends at the standard sheet with the same label. -/
theorem deform_of_eq_one (hu : ∀ s, (u s : ℝ) = 1) :
    deform h u = (standardData S k a (sheetLabel σ)).bordism := by
  refine GraphData.bordism_ext _ (combine_unitGrid_of_eq_one _ hu) rfl fun q _ _ ↦ ⟨?_, ?_⟩
  · simp [deformData, standardData, hu]
  · change S.path (u q.2) (sheetTimes S.base σ (boxChange _ _ q)) = S.base
    rw [show u q.2 = 1 from Subtype.ext (hu _), S.path_one _ (sheetTimes_mem' h _)]

/-- The deformation is natural in the parameters. -/
theorem reindex_deform {σ : StructuredFamily (fieldStructure (frameType n n)) m k b}
    (h : S.Mem σ) (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b)
    (h' : S.Mem (StructuredFamily.reindex σ some (fun _ ↦ OrderHom.id) f)) :
    StructuredFamily.reindex (deform h u) some (fun _ ↦ OrderHom.id) f =
      deform h' (u.comp (TopologicalSimplex.map f)) := by
  have he := S.linearIndependent _ S.base_mem
  rw [deform, GraphData.reindex_bordism]
  refine GraphData.bordism_ext _ rfl ?_ fun q hq hl ↦ ?_
  · change (sheetLabel σ).bind some = sheetLabel _
    rw [h.toIsSheet.sheetLabel_reindex]
    cases sheetLabel σ <;> rfl
  · have hl' : (sheetLabel σ).isSome := by
      change ((sheetLabel σ).bind some).isSome at hl
      cases hs : sheetLabel σ <;> simp_all
    have hq' := mapsTo_boxChange (σ.family.intervals.reindex (fun _ ↦ OrderHom.id) f)
      (((σ.family.intervals.combine (unitGrid k b.len) u)).reindex (fun _ ↦ OrderHom.id) f) hq
    obtain ⟨hG, hA⟩ := h.toIsSheet.sheetValues_reindex f S.exists_bound he hl' hq'
    refine ⟨?_, ?_⟩
    · exact congrArg (fun x ↦ (1 - (u (TopologicalSimplex.map f q.2) : ℝ)) • x +
        (u (TopologicalSimplex.map f q.2) : ℝ) • S.centre) hG.symm
    · exact congrArg (S.path (u (TopologicalSimplex.map f q.2))) hA.symm

section Diagram

variable (S)
variable (T : Local.Sub (Opens.fieldBord (frameType n n)))
  (hT : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (x : ((Opens.fieldBord (frameType n n)).obj d).obj L),
      T.Mem x ↔ S.Mem (x : StructuredFamily (fieldStructure (frameType n n)) _ _ _))

/-- The standard sheet as a vertex of the sheets of a shape. -/
def standardPoint : (T.toDiagram.obj (objectIndex n)) _⦋0⦌ :=
  ⟨(standardData S (fun _ ↦ 0) ⦋0⦌ (some (0 : Fin 1))).bordism,
    (hT (d := objectIndex n) _).2 (S.mem_standardData _)⟩

/-- The point at a map of labels is the standard sheet with the label. -/
theorem elementMap_standardPoint {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (p : objectIndex n ⟶ d) :
    Subtype.val (((CobordismLow.Slices.elementMap (S.standardPoint T hT)).app d).app L p) =
      (standardData S (fun i ↦ (d.2.unop i).len) L.unop
        ((Bridge.toCanonGamma.map p.1).toFun (0 : Fin 1))).bordism := by
  change ((Opens.fieldBord (frameType n n)).map p).app L
    (StructuredFamily.reindex (standardData S (fun _ ↦ 0) ⦋0⦌ (some (0 : Fin 1))).bordism some
      (fun _ ↦ OrderHom.id) (SimplexCategory.const L.unop ⦋0⦌ 0)) = _
  refine (Opens.fieldBord_map_apply p _).trans ((congrArg (fun z ↦ StructuredFamily.reindex z
    (Bridge.toCanonGamma.map p.1).toFun (fun i ↦ (p.2.unop i).toOrderHom) (𝟙 L.unop))
      (GraphData.reindex_bordism (standardData S (fun _ ↦ 0) ⦋0⦌ (some (0 : Fin 1))) some
        (fun _ ↦ OrderHom.id) (SimplexCategory.const L.unop ⦋0⦌ 0))).trans ?_)
  refine (GraphData.reindex_bordism _ _ _ _).trans ?_
  exact GraphData.bordism_ext _ rfl rfl fun q _ _ ↦ ⟨rfl, rfl⟩

/-- The map of indices with a given label. -/
def labelHom {d : Local.Index n} (φ : Option (Fin d.1)) : objectIndex n ⟶ d :=
  (SegalGamma.ofFun fun _ ↦ (finSuccEquiv d.1).symm φ, Quiver.Hom.op (toZero d.2.unop))

/-- The map of indices with a given label has that label. -/
theorem toFun_labelHom {d : Local.Index n} (φ : Option (Fin d.1)) :
    (Bridge.toCanonGamma.map (labelHom φ).1).toFun (0 : Fin 1) = φ :=
  (finSuccEquiv d.1).apply_symm_apply φ

/-- A map out of the index of objects is determined by its label. -/
theorem labelHom_toFun {d : Local.Index n} (p : objectIndex n ⟶ d) :
    labelHom ((Bridge.toCanonGamma.map p.1).toFun (0 : Fin 1)) = p :=
  Prod.ext (SegalGamma.hom_ext fun j ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact p.1.hom.map_point.symm
    · rw [Fin.fin_one_eq_zero i]
      exact (finSuccEquiv d.1).symm_apply_apply _)
    (Quiver.Hom.unop_inj (funext fun _ ↦ SimplexCategory.isTerminalZero.hom_ext _ _))

/-- Taking the label of a sheet. -/
def labelMap (d : Local.Index n) : T.toDiagram.obj d ⟶ (Local.corep (objectIndex n)).obj d where
  app L := ↾fun x ↦ labelHom (sheetLabel (Subtype.val x : StructuredFamily
    (fieldStructure (frameType n n)) d.1 (fun i ↦ (d.2.unop i).len) L.unop))
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg labelHom (((hT _).1 x.2).toIsSheet.sheetLabel_reindex f.unop)

/-- The homotopy deforming sheets to the standard ones. -/
def deformHomotopy (d : Local.Index n) : T.toDiagram.obj d ⊗ Δ[1] ⟶ T.toDiagram.obj d where
  app L := ↾fun x ↦ ⟨deform ((hT _).1 x.1.2) (edgeParam x.2), (hT _).2 (mem_deform _ _)⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Subtype.ext ?_
    refine Eq.trans ?_ (reindex_deform ((hT _).1 x.1.2) (edgeParam x.2) f.unop
      ((hT _).1 ((T.toDiagram.obj d).map f x.1).2)).symm
    change deform _ (edgeParam ((Δ[1] : SSet.{0}).map f x.2)) = _
    rw [edgeParam_map]
    rfl

/-- **Sheets of a shape are the point.** At every index the point maps to the sheets of a shape by
a weak equivalence. -/
theorem isWeakEquivalence_elementMap_app (d : Local.Index n) :
    HigherCat.IsWeakEquivalence
      ((CobordismLow.Slices.elementMap (S.standardPoint T hT)).app d) := by
  refine isWeakEquivalence_of_homotopyInverse _ (labelMap S T hT d) (congrArg _ ?_)
    (Quot.sound ?_).symm
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    change labelHom (sheetLabel (Subtype.val (((CobordismLow.Slices.elementMap
      (S.standardPoint T hT)).app d).app L p))) = p
    refine (congrArg (fun z : StructuredFamily (fieldStructure (frameType n n)) d.1
      (fun i ↦ (d.2.unop i).len) L.unop ↦ labelHom (d := d) (sheetLabel z))
        (elementMap_standardPoint S T hT p)).trans ?_
    exact (congrArg labelHom (GraphData.sheetLabel_bordism _)).trans (labelHom_toFun p)
  · refine ⟨{ h := deformHomotopy S T hT d, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
    rotate_left 2
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
    · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (deform_of_eq_zero _ _ fun s ↦ edgeParam_ι₀ x s)
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
      refine (deform_of_eq_one _ _ fun s ↦ edgeParam_ι₁ x s).trans ?_
      refine Eq.trans ?_ (elementMap_standardPoint S T hT (labelHom _)).symm
      rw [toFun_labelHom]
      rfl

end Diagram

end SheetShape

end CobordismProgram.Walls.Planar
